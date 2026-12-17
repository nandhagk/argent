(** * Maps, structure and code of union-find

    The data and the code of a union-find structure over a map.  The map has a signature in
    three layers.  [MAP_OPS] has the operations, [MAP] adds their laws, and [MAP_T] adds the time
    contracts.  [UnionFindCode] is the code, which assumes the operations only.  [find] walks to
    the root with a binary-fuel loop ([loopN]), then a second one points every key of the path
    at the root.  [union] links the root of lower rank under the other root.  Ranks, [top u] and
    the fuel are binary numbers in [N].  The fuel is [top u + 1], where [top u] bounds every
    rank.

    For example, [make x u] adds [x] as a class of its own, a root of rank 0, unless [x] is
    already an element.

    Builds on: Time Tactics Loop LoopN *)

From Stdlib Require Import List NArith.
From Argent Require Import Time Tactics Loop LoopN.
Import List.ListNotations.
Local Open Scope N_scope.

(** * Maps

    The code needs the operations of a map.  The functional proofs add its laws, and the time
    proofs add the time contracts. *)

(** The operations of a map from keys, which have a boolean equality, to values. *)
Module Type MAP_OPS.
  Parameter key : Type.
  Parameter eqb : key -> key -> bool.
  Parameter t : Type -> Type.
  Parameter empty : forall {A : Type}, t A.
  Parameter get : forall {A : Type}, key -> t A -> option A.
  Parameter set : forall {A : Type}, key -> A -> t A -> t A.
End MAP_OPS.

(** The laws of the operations. [eqb] decides equality, and [get] reads what [set] wrote. *)
Module Type MAP_LAWS (Import M : MAP_OPS).
  Parameter eqb_true_iff : forall a b, eqb a b = true <-> a = b.
  Parameter get_empty : forall A k, get k (@empty A) = None.
  Parameter get_set_same : forall A k (v : A) m, get k (set k v m) = Some v.
  Parameter get_set_other : forall A k k' (v : A) m, k <> k' -> get k' (set k v m) = get k' m.
End MAP_LAWS.

(** A map with its laws. *)
Module Type MAP := MAP_OPS <+ MAP_LAWS.

(** The time layer. Each of [eqb], [get] and [set] takes at most the constant [c_map] steps. *)
Module Type MAP_TIME (Import M : MAP).
  Parameter T_eqb : key -> key -> N.
  Parameter T_get : forall {A : Type}, key -> t A -> N.
  Parameter T_set : forall {A : Type}, key -> A -> t A -> N.
  Parameter c_map : N.
  Parameter T_eqb_le : forall a b, (T_eqb a b <= c_map)%N.
  Parameter T_get_le : forall A k (m : t A), (T_get k m <= c_map)%N.
  Parameter T_set_le : forall A k (v : A) m, (T_set k v m <= c_map)%N.
End MAP_TIME.

(** A map with its laws and its time contracts. *)
Module Type MAP_T := MAP <+ MAP_TIME.

(** * The structure

    Records hold data only, so the structure has the type of the map as a parameter. *)

(** A union-find structure. [parent] holds the link of each element that is not a root, [rank]
    the rank of each element, [top] is an upper bound on every rank, and [elems] lists the
    elements. *)
Record uf (K : Type) (Map : Type -> Type) : Type :=
  UF { parent : Map K; rank : Map N; top : N; elems : list K }.

Arguments UF {K Map}.
Arguments parent {K Map}.
Arguments rank {K Map}.
Arguments top {K Map}.
Arguments elems {K Map}.

TimeFun parent rank top elems.

Module UnionFindCode (M : MAP_OPS).
  (** The structure over the keys and the maps of [M]. *)
  Definition t : Type := uf M.key M.t.

  (** The structure with no element. *)
  Definition empty : t := UF M.empty M.empty 0 [].

  (** The link of [x] in [p], or [x] itself when [x] is a root. *)
  Definition parent_of (p : M.t M.key) (x : M.key) : M.key :=
    match M.get x p with
    | Some y => y
    | None => x
    end.

  (** The rank of [x] in [r], or 0 when [x] has none. *)
  Definition rank_of (r : M.t N) (x : M.key) : N :=
    match M.get x r with
    | Some k => k
    | None => 0
    end.

  (** [u] with the new element [x], a root of rank 0. *)
  Definition add_elem (x : M.key) (u : t) : t :=
    UF (parent u) (M.set x 0 (rank u)) (top u) (x :: elems u).

  (** [make x u] adds [x] as a class of its own, unless [x] is already an element. *)
  Definition make (x : M.key) (u : t) : t :=
    match M.get x (rank u) with
    | Some _ => u
    | None => add_elem x u
    end.

  (** [u] with the links [p]. *)
  Definition reparent (u : t) (p : M.t M.key) : t := UF p (rank u) (top u) (elems u).

  (** One step towards the root. It moves to the link of [x], or stops with [x] when [x] is a
      root. *)
  Definition root_step (p : M.t M.key) (x : M.key) : M.key + M.key :=
    match M.get x p with
    | Some y => inl y
    | None => inr x
    end.

  (** The root of [x], found by a loop with the binary fuel [top u + 1], one more than any
      rank. *)
  Definition root (u : t) (x : M.key) : M.key :=
    match loopN (root_step (parent u)) (N.succ (top u)) x with
    | inl y => y
    | inr y => y
    end.

  (** One step of compression. It points [cur] at the root [r] and moves to the old link of
      [cur], or stops with the links [p] when [cur] is a root. *)
  Definition compress_step (r : M.key) (s : M.key * M.t M.key)
      : (M.key * M.t M.key) + M.t M.key :=
    match s with
    | (cur, p) =>
      match M.get cur p with
      | Some nxt => inl (nxt, M.set cur r p)
      | None => inr p
      end
    end.

  (** The links after every element on the path from [x] is pointed at its root [r]. *)
  Definition compress (r x : M.key) (u : t) : M.t M.key :=
    match loopN (compress_step r) (N.succ (top u)) (x, parent u) with
    | inl s => snd s
    | inr p => p
    end.

  (** [find x u] is the root of [x], and [u] with the path of [x] compressed. *)
  Definition find (x : M.key) (u : t) : M.key * t :=
    let r := root u x in
    (r, reparent u (compress r x u)).

  (** [link x y u] links the root of lower rank under the other root. On a tie, [y] goes under
      [x] and the rank of [x] grows by one. *)
  Definition link (x y : M.key) (u : t) : t :=
    let kx := rank_of (rank u) x in
    let ky := rank_of (rank u) y in
    if kx <? ky then reparent u (M.set x y (parent u))
    else if ky <? kx then reparent u (M.set y x (parent u))
    else UF (M.set y x (parent u)) (M.set x (N.succ kx) (rank u)) (N.max (top u) (N.succ kx))
         (elems u).

  (** [union x y u] merges the classes of [x] and [y]. It does nothing when [x] or [y] is not an
      element. *)
  Definition union (x y : M.key) (u : t) : t :=
    match M.get x (rank u), M.get y (rank u) with
    | Some _, Some _ =>
      let '(rx, u1) := find x u in
      let '(ry, u2) := find y u1 in
      if M.eqb rx ry then u2 else link rx ry u2
    | _, _ => u
    end.
End UnionFindCode.
