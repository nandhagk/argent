(** * Union-find by rank with path compression

    A union-find structure keeps a partition of keys into classes, as a forest of links.
    [find] returns the root of the class of a key, and [union] merges two classes.
    - The keys and the maps are a functor parameter.  The code assumes only the laws of a
      map, and that [eqb], [get] and [set] take at most [c_map] steps.
    - [find] walks to the root with a fuel loop, then a second fuel loop points every key of
      the path at the root.  [union] links the root of lower rank under the other root.  The
      fuel is [top u + 1], where [top u] bounds every rank.
    - [UnionFind] proves the functional laws.  [find_repr] says that [find] returns the
      representative, [find_same] that it changes no class, and [union_merges] that [union]
      merges exactly the classes of its two arguments.
    - [UnionFindT] proves the time.  The proof is the textbook one.  Ranks grow along links
      ([ranked]), compression keeps that ([wf_shortcut]), and a root of rank [r] has at least
      [2 ^ r] elements ([size_rank]), so ranks are at most [log2 n] ([rank_log]).
    - The main results hold for [n] elements and a map whose operations take constant time.
      [find_complexity] and [union_complexity] say that [find] and [union] take time
      [𝑂(log n)], and [make_complexity] says that [make] takes time [𝑂(1)].  These are
      worst-case bounds, and they come from union by rank alone.

    For example, after [union ka kb] and [union kc kd], the union of the two classes has a
    root of rank 2, and [find kd] on the result takes 56 steps, within the bound
    [(3 * c_map + 19) * (log2 4 + 1)] of [find_time].

    Builds on: Time Tactics Loop Complexity Std Trie *)

From Stdlib Require Import List PArith NArith Arith Lia.
From Argent Require Import Time Tactics Loop Complexity Std.
From Argent.Examples Require Trie.
Import List.ListNotations ComplexityNotations.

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
  UF { parent : Map K; rank : Map nat; top : nat; elems : list K }.

Arguments UF {K Map}.
Arguments parent {K Map}.
Arguments rank {K Map}.
Arguments top {K Map}.
Arguments elems {K Map}.

TimeFun parent rank top elems.

(** A property of the result of a fuel loop follows from an invariant that every step keeps. *)
Lemma loop_fuel_inv {St R : Type} (step : St -> St + R) (Inv : St -> Prop)
    (Out : St + R -> Prop) :
  (forall s s1, Inv s -> step s = inl s1 -> Inv s1) ->
  (forall s r, Inv s -> step s = inr r -> Out (inr r)) ->
  (forall s, Inv s -> Out (inl s)) ->
  forall fuel s, Inv s -> Out (loop_fuel step fuel s).
Proof.
  intros Hgo Hstop Hlast fuel. induction fuel as [| fuel IH]; intros s Hinv; cbn [loop_fuel].
  - exact (Hlast s Hinv).
  - destruct (step s) as [s1 | r] eqn:Hstep.
    + exact (IH s1 (Hgo s s1 Hinv Hstep)).
    + exact (Hstop s r Hinv Hstep).
Qed.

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
  Definition rank_of (r : M.t nat) (x : M.key) : nat :=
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

  (** The root of [x], found by a loop with fuel [top u + 1], one more than any rank. *)
  Definition root (u : t) (x : M.key) : M.key :=
    match loop_fuel (root_step (parent u)) (S (top u)) x with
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
    match loop_fuel (compress_step r) (S (top u)) (x, parent u) with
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
    if Nat.ltb kx ky then reparent u (M.set x y (parent u))
    else if Nat.ltb ky kx then reparent u (M.set y x (parent u))
    else UF (M.set y x (parent u)) (M.set x (S kx) (rank u)) (Nat.max (top u) (S kx))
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

(** * The functional laws

    [UnionFind] defines the representative of a key, the invariant [wf], and the laws of
    [make], [find] and [union]. *)

Module UnionFind (M : MAP).
  Include UnionFindCode M.

  (** The link of [x], or [x] itself when [x] is a root. *)
  Definition par (u : t) (x : M.key) : M.key := parent_of (parent u) x.

  (** The rank of [x]. *)
  Definition rk (u : t) (x : M.key) : nat := rank_of (rank u) x.

  (** The representative of [x]. It follows [top u] links, which end at a root. *)
  Definition repr (u : t) (x : M.key) : M.key := Nat.iter (top u) (par u) x.

  (** The number of members of [l] that [f] maps to [r]. *)
  Fixpoint count (f : M.key -> M.key) (r : M.key) (l : list M.key) : nat :=
    match l with
    | [] => 0
    | x :: l1 => (if M.eqb (f x) r then 1 else 0) + count f r l1
    end.

  (** The number of elements whose representative is [r]. *)
  Definition cls (u : t) (r : M.key) : nat := count (repr u) r (elems u).

  (** Ranks grow along every link and stay at most [top u]. *)
  Record ranked (u : t) : Prop :=
    { rank_up : forall x y, M.get x (parent u) = Some y -> rk u x < rk u y;
      rank_top : forall x, rk u x <= top u }.

  (** The invariant. The forest is ranked. [elems] lists the keys that have a rank. Every link
      joins two elements. A root of rank [r] has at least [2 ^ r] elements in its class. The bound
      [top u] is at most [log2] of the number of elements. *)
  Record wf (u : t) : Prop :=
    { wf_ranked : ranked u;
      elems_rank : forall x, In x (elems u) <-> M.get x (rank u) <> None;
      parent_in : forall x y, M.get x (parent u) = Some y -> In x (elems u) /\ In y (elems u);
      size_rank : forall r, In r (elems u) -> M.get r (parent u) = None ->
        2 ^ rk u r <= cls u r;
      top_log : top u <= Nat.log2 (length (elems u)) }.

  (** * Keys *)

  (** Equality of keys as a case split that also gives the value of [eqb]. *)
  Lemma eqb_cases a b : (a = b /\ M.eqb a b = true) \/ (a <> b /\ M.eqb a b = false).
  Proof.
    destruct (M.eqb a b) eqn:Heqb.
    - left. split; [apply M.eqb_true_iff, Heqb | reflexivity].
    - right. split; [| reflexivity]. intros Heq. apply M.eqb_true_iff in Heq. congruence.
  Qed.

  (** A key equals itself. *)
  Lemma eqb_refl a : M.eqb a a = true.
  Proof.
    apply M.eqb_true_iff. reflexivity.
  Qed.

  (** Different keys have [eqb] false. *)
  Lemma eqb_neq a b : a <> b -> M.eqb a b = false.
  Proof.
    intros Hne. destruct (eqb_cases a b) as [[Heq _] | [_ Hfalse]]; [contradiction | exact Hfalse].
  Qed.

  (** * Parent links, ranks and representatives *)

  (** The link of a root is the root. *)
  Lemma par_none u x : M.get x (parent u) = None -> par u x = x.
  Proof.
    intros Hx. unfold par, parent_of. rewrite Hx. reflexivity.
  Qed.

  (** The link of a non-root is its stored parent. *)
  Lemma par_some u x y : M.get x (parent u) = Some y -> par u x = y.
  Proof.
    intros Hx. unfold par, parent_of. rewrite Hx. reflexivity.
  Qed.

  (** A key without a rank has rank 0. *)
  Lemma rk_none u x : M.get x (rank u) = None -> rk u x = 0.
  Proof.
    intros Hx. unfold rk, rank_of. rewrite Hx. reflexivity.
  Qed.

  (** Walking from a root stays at the root. *)
  Lemma iter_root u x : M.get x (parent u) = None -> forall d, Nat.iter d (par u) x = x.
  Proof.
    intros Hx d. induction d as [| d IH]; [reflexivity |].
    rewrite Nat.iter_succ. rewrite IH. apply par_none, Hx.
  Qed.

  (** After [d] steps from [x], either the walk has met a root, or the rank has grown by [d]. *)
  Lemma rank_chain u x : ranked u -> forall d,
    M.get (Nat.iter d (par u) x) (parent u) = None \/ rk u x + d <= rk u (Nat.iter d (par u) x).
  Proof.
    intros Hr d. induction d as [| d IH]; [right; cbn; lia |].
    rewrite Nat.iter_succ. destruct (M.get (Nat.iter d (par u) x) (parent u)) as [z |] eqn:Hy.
    - right. rewrite (par_some u _ z Hy). pose proof (rank_up u Hr _ z Hy) as Hup.
      destruct IH as [IH | IH]; [discriminate | lia].
    - left. rewrite (par_none u _ Hy). exact Hy.
  Qed.

  (** Ranks strictly increase along links and stay at most [top u], so [top u] steps reach a
      root. *)
  Lemma repr_root u x : ranked u -> M.get (repr u x) (parent u) = None.
  Proof.
    intros Hr. unfold repr.
    destruct (rank_chain u x Hr (top u)) as [Hroot | Hgrow]; [exact Hroot |].
    destruct (M.get (Nat.iter (top u) (par u) x) (parent u)) as [z |] eqn:Hy; [| reflexivity].
    pose proof (rank_up u Hr _ z Hy) as Hup. pose proof (rank_top u Hr z) as Htop. lia.
  Qed.

  (** A root is its own representative. *)
  Lemma repr_of_root u x : ranked u -> M.get x (parent u) = None -> repr u x = x.
  Proof.
    intros _ Hx. apply iter_root, Hx.
  Qed.

  (** A parent has the representative of its child. *)
  Lemma repr_par u x : ranked u -> repr u (par u x) = repr u x.
  Proof.
    intros Hr. unfold repr. rewrite <- Nat.iter_succ_r. rewrite Nat.iter_succ.
    apply par_none. exact (repr_root u x Hr).
  Qed.

  (** A link never lowers the rank. *)
  Lemma rk_par u x : ranked u -> rk u x <= rk u (par u x).
  Proof.
    intros Hr. destruct (M.get x (parent u)) as [y |] eqn:Hx.
    - rewrite (par_some u x y Hx). pose proof (rank_up u Hr _ _ Hx). lia.
    - rewrite (par_none u x Hx). lia.
  Qed.

  (** Walking along links never lowers the rank. *)
  Lemma rk_iter u x : ranked u -> forall d, rk u x <= rk u (Nat.iter d (par u) x).
  Proof.
    intros Hr d. induction d as [| d IH]; [reflexivity |].
    rewrite Nat.iter_succ. pose proof (rk_par u (Nat.iter d (par u) x) Hr). lia.
  Qed.

  (** The representative has at least the rank of the element. *)
  Lemma rk_repr u x : ranked u -> rk u x <= rk u (repr u x).
  Proof.
    intros Hr. apply rk_iter, Hr.
  Qed.

  (** The representative of an element is an element. *)
  Lemma repr_in u x : wf u -> In x (elems u) -> In (repr u x) (elems u).
  Proof.
    intros Hwf Hin. unfold repr. induction (top u) as [| d IH]; [exact Hin |].
    rewrite Nat.iter_succ. destruct (M.get (Nat.iter d (par u) x) (parent u)) as [y |] eqn:Hy.
    - rewrite (par_some u _ y Hy). exact (proj2 (parent_in u Hwf _ y Hy)).
    - rewrite (par_none u _ Hy). exact IH.
  Qed.

  (** A function that is constant along links and fixes the roots is the representative. *)
  Lemma repr_char u (f : M.key -> M.key) : ranked u ->
    (forall y, f (par u y) = f y) -> (forall y, M.get y (parent u) = None -> f y = y) ->
    forall z, repr u z = f z.
  Proof.
    intros Hr Hlink Hfix z.
    assert (Hiter : forall d, f (Nat.iter d (par u) z) = f z).
    { induction d as [| d IH]; [reflexivity |]. rewrite Nat.iter_succ. rewrite Hlink. exact IH. }
    rewrite <- (Hiter (top u)). symmetry. apply Hfix. exact (repr_root u z Hr).
  Qed.

  (** * Counting a class *)

  (** A count is at most the length of the list. *)
  Lemma count_le f r l : count f r l <= length l.
  Proof.
    induction l as [| x l IH]; cbn [count length]; [lia |].
    destruct (M.eqb (f x) r); lia.
  Qed.

  (** Functions that agree on the list give the same count. *)
  Lemma count_cong f g r l : (forall x, In x l -> f x = g x) -> count f r l = count g r l.
  Proof.
    intros Hfg. induction l as [| x l IH]; [reflexivity |]. cbn [count].
    rewrite (Hfg x (or_introl eq_refl)), IH; [reflexivity |].
    intros y Hy. apply Hfg. right. exact Hy.
  Qed.

  (** A key in the list that [f] fixes counts at least once. *)
  Lemma count_fixed f r l : In r l -> f r = r -> 1 <= count f r l.
  Proof.
    induction l as [| x l IH]; [intros [] |]. intros [Hx | Hin] Hfix; cbn [count].
    - subst x. rewrite Hfix, eqb_refl. lia.
    - specialize (IH Hin Hfix). destruct (M.eqb (f x) r); lia.
  Qed.

  (** Redirecting the class [lo] to [w] adds its count to the count of [w], and leaves the
      count of any other class alone. *)
  Lemma count_link f g lo w l :
    (forall x, In x l -> g x = if M.eqb (f x) lo then w else f x) -> w <> lo ->
    count g w l = count f w l + count f lo l /\
    (forall r, r <> w -> r <> lo -> count g r l = count f r l).
  Proof.
    intros Hg Hne. induction l as [| x l IH]; [split; [reflexivity | intros; reflexivity] |].
    destruct IH as [IHw IHr]; [intros y Hy; apply Hg; right; exact Hy |].
    cbn [count]. rewrite (Hg x (or_introl eq_refl)).
    destruct (eqb_cases (f x) lo) as [[Hlo Hb] | [Hlo Hb]]; rewrite Hb; cbn iota.
    - rewrite eqb_refl, Hlo, (eqb_neq lo w (not_eq_sym Hne)).
      split; [lia |]. intros r Hrw Hrl. rewrite (eqb_neq w r (not_eq_sym Hrw)).
      rewrite (eqb_neq lo r (not_eq_sym Hrl)). rewrite IHr by assumption. lia.
    - split; [| intros r Hrw Hrl; rewrite IHr by assumption; reflexivity].
      rewrite IHw. lia.
  Qed.

  (** * The empty structure and [make] *)

  (** The empty structure is well formed. *)
  Lemma wf_empty : wf empty.
  Proof.
    unfold empty. assert (Hrk : forall x, rk (UF M.empty M.empty 0 []) x = 0).
    { intros x. unfold rk, rank_of. cbn [rank]. rewrite M.get_empty. reflexivity. }
    split.
    - split; [intros x y Hx; cbn [parent] in Hx; rewrite M.get_empty in Hx; discriminate |].
      intros x. rewrite Hrk. lia.
    - intros x. cbn [elems rank]. rewrite M.get_empty.
      split; [intros [] | intros Hx; contradiction Hx; reflexivity].
    - intros x y Hx. cbn [parent] in Hx. rewrite M.get_empty in Hx. discriminate.
    - intros r [].
    - cbn. lia.
  Qed.

  (** Adding a new element changes no rank, because a missing rank is 0. *)
  Lemma rk_add_elem x u : M.get x (rank u) = None -> forall y, rk (add_elem x u) y = rk u y.
  Proof.
    intros Hx y. unfold rk, rank_of, add_elem. cbn [rank].
    destruct (eqb_cases x y) as [[-> _] | [Hne _]].
    - rewrite M.get_set_same, Hx. reflexivity.
    - rewrite (M.get_set_other _ x y 0 _ Hne). reflexivity.
  Qed.

  (** [make] adds a new key as a root of rank 0, and keeps the others. *)
  Lemma wf_make x u : wf u -> wf (make x u).
  Proof.
    intros Hwf. unfold make. destruct (M.get x (rank u)) as [k |] eqn:Hx; [exact Hwf |].
    assert (Hnew : ~ In x (elems u)).
    { intros Hin. apply (proj1 (elems_rank u Hwf x)) in Hin. congruence. }
    assert (Hroot : M.get x (parent u) = None).
    { destruct (M.get x (parent u)) as [y |] eqn:Hp; [| reflexivity].
      exfalso. apply Hnew. exact (proj1 (parent_in u Hwf x y Hp)). }
    pose proof (rk_add_elem x u Hx) as Hrk. pose proof (wf_ranked u Hwf) as Hr.
    split.
    - split.
      + intros y z Hy. rewrite !Hrk. exact (rank_up u Hr y z Hy).
      + intros y. rewrite Hrk. exact (rank_top u Hr y).
    - intros y. unfold add_elem. cbn [elems rank].
      destruct (eqb_cases x y) as [[-> _] | [Hne _]].
      + rewrite M.get_set_same. split; [intros _ Hbad; discriminate | intros _; left; reflexivity].
      + rewrite (M.get_set_other _ x y 0 _ Hne), <- (elems_rank u Hwf y). cbn [In].
        split; [intros [Hxy | Hin]; [contradiction | exact Hin] | intros Hin; right; exact Hin].
    - intros y z Hy. destruct (parent_in u Hwf y z Hy) as [Hiny Hinz]. split; right; assumption.
    - intros r Hin Hroot_r. unfold cls. change (repr (add_elem x u)) with (repr u).
      cbn [elems add_elem count]. rewrite Hrk.
      destruct (eqb_cases r x) as [[-> _] | [Hne _]].
      + rewrite (repr_of_root u x Hr Hroot), eqb_refl, (rk_none u x Hx). cbn. lia.
      + rewrite (repr_of_root u x Hr Hroot), (eqb_neq x r (not_eq_sym Hne)).
        destruct Hin as [Hin | Hin]; [contradiction Hne; symmetry; exact Hin |].
        pose proof (size_rank u Hwf r Hin Hroot_r) as Hsize. unfold cls in Hsize. lia.
    - pose proof (top_log u Hwf) as Hlog.
      pose proof (Nat.log2_le_mono (length (elems u)) (S (length (elems u)))
                    (Nat.le_succ_diag_r _)) as Hmono.
      cbn [top elems add_elem length]. lia.
  Qed.

  (** * Path compression *)

  (** [shortcut u c r] points [c] straight at [r]. *)
  Definition shortcut (u : t) (c r : M.key) : t := reparent u (M.set c r (parent u)).

  (** After the shortcut, [c] has the link [r]. *)
  Lemma get_shortcut_same u c r : M.get c (parent (shortcut u c r)) = Some r.
  Proof.
    apply M.get_set_same.
  Qed.

  (** The shortcut changes no other link. *)
  Lemma get_shortcut_other u c r y :
    c <> y -> M.get y (parent (shortcut u c r)) = M.get y (parent u).
  Proof.
    intros Hne. apply (M.get_set_other _ c y r (parent u) Hne).
  Qed.

  (** The shortcut changes no other link. *)
  Lemma par_shortcut_other u c r y : c <> y -> par (shortcut u c r) y = par u y.
  Proof.
    intros Hne. unfold par, parent_of. rewrite (get_shortcut_other u c r y Hne). reflexivity.
  Qed.

  (** Pointing a non-root [c] at its own representative keeps ranks increasing along links. *)
  Lemma ranked_shortcut u c y :
    wf u -> M.get c (parent u) = Some y -> ranked (shortcut u c (repr u c)).
  Proof.
    intros Hwf Hc. pose proof (wf_ranked u Hwf) as Hr. split.
    - intros a b Hab. destruct (eqb_cases c a) as [[Heq _] | [Hne _]].
      + subst a. rewrite get_shortcut_same in Hab. injection Hab as <-.
        pose proof (rank_up u Hr c y Hc) as Hup.
        pose proof (repr_par u c Hr) as Hpar. rewrite (par_some u c y Hc) in Hpar.
        pose proof (rk_repr u y Hr) as Hy. rewrite Hpar in Hy. exact (Nat.lt_le_trans _ _ _ Hup Hy).
      + rewrite (get_shortcut_other u c _ a Hne) in Hab. exact (rank_up u Hr a b Hab).
    - intros a. exact (rank_top u Hr a).
  Qed.

  (** Compression keeps every representative. *)
  Lemma repr_shortcut u c y :
    wf u -> M.get c (parent u) = Some y ->
    forall z, repr (shortcut u c (repr u c)) z = repr u z.
  Proof.
    intros Hwf Hc. pose proof (wf_ranked u Hwf) as Hr.
    apply repr_char; [exact (ranked_shortcut u c y Hwf Hc) | |].
    - intros a. destruct (eqb_cases c a) as [[Heq _] | [Hne _]].
      + subst a. unfold par at 1. unfold parent_of. rewrite get_shortcut_same.
        rewrite (repr_of_root u (repr u c) Hr (repr_root u c Hr)). reflexivity.
      + rewrite (par_shortcut_other u c _ a Hne). exact (repr_par u a Hr).
    - intros a Ha. destruct (eqb_cases c a) as [[Heq _] | [Hne _]].
      + subst a. rewrite get_shortcut_same in Ha. discriminate.
      + rewrite (get_shortcut_other u c _ a Hne) in Ha. exact (repr_of_root u a Hr Ha).
  Qed.

  (** Pointing a non-root at its representative keeps the structure well formed. *)
  Lemma wf_shortcut u c y :
    wf u -> M.get c (parent u) = Some y -> wf (shortcut u c (repr u c)).
  Proof.
    intros Hwf Hc. pose proof (repr_shortcut u c y Hwf Hc) as Hrepr.
    pose proof (wf_ranked u Hwf) as Hr.
    split; [exact (ranked_shortcut u c y Hwf Hc) | exact (elems_rank u Hwf) | | |
            exact (top_log u Hwf)].
    - intros a b Hab. destruct (eqb_cases c a) as [[Heq _] | [Hne _]].
      + subst a. rewrite get_shortcut_same in Hab. injection Hab as <-.
        split; [exact (proj1 (parent_in u Hwf c y Hc)) |].
        exact (repr_in u c Hwf (proj1 (parent_in u Hwf c y Hc))).
      + rewrite (get_shortcut_other u c _ a Hne) in Hab. exact (parent_in u Hwf a b Hab).
    - intros a Hin Ha. destruct (eqb_cases c a) as [[Heq _] | [Hne _]].
      + subst a. rewrite get_shortcut_same in Ha. discriminate.
      + rewrite (get_shortcut_other u c _ a Hne) in Ha.
        pose proof (size_rank u Hwf a Hin Ha) as Hsize. unfold cls in *.
        rewrite (count_cong _ (repr u) a _ (fun z _ => Hrepr z)). exact Hsize.
  Qed.

  (** Replacing the links by the same links changes nothing. *)
  Lemma reparent_id u : reparent u (parent u) = u.
  Proof.
    destruct u. reflexivity.
  Qed.

  (** The root loop stops at the root, which it reaches in [f] steps. *)
  Lemma loop_root u : ranked u -> forall f x,
    M.get (Nat.iter f (par u) x) (parent u) = None ->
    loop_fuel (root_step (parent u)) (S f) x = inr (Nat.iter f (par u) x).
  Proof.
    intros Hr f. induction f as [| f IH]; intros x Hroot.
    - cbn [loop_fuel]. unfold root_step.
      change (Nat.iter 0 (par u) x) with x in Hroot. rewrite Hroot. reflexivity.
    - rewrite Nat.iter_succ_r in Hroot |- *. cbn [loop_fuel]. unfold root_step.
      destruct (M.get x (parent u)) as [y |] eqn:Hx.
      + rewrite (par_some u x y Hx) in Hroot |- *. exact (IH y Hroot).
      + rewrite (par_none u x Hx), (iter_root u x Hx). reflexivity.
  Qed.

  (** [root] returns the representative. *)
  Lemma root_repr u x : ranked u -> root u x = repr u x.
  Proof.
    intros Hr. unfold root. rewrite (loop_root u Hr (top u) x (repr_root u x Hr)). reflexivity.
  Qed.

  (** [compress] keeps the forest well formed and every representative. *)
  Lemma wf_compress u r x :
    wf u -> repr u x = r ->
    wf (reparent u (compress r x u)) /\ forall z, repr (reparent u (compress r x u)) z = repr u z.
  Proof.
    intros Hwf Hx.
    set (P := fun p : M.t M.key =>
      wf (reparent u p) /\ forall z, repr (reparent u p) z = repr u z).
    set (Inv := fun s : M.key * M.t M.key => P (snd s) /\ repr u (fst s) = r).
    assert (Hloop : P (compress r x u)).
    { refine (loop_fuel_inv (compress_step r) Inv
                (fun o => P (match o with inl s => snd s | inr p => p end)) _ _ _
                (S (top u)) (x, parent u) _).
      - intros [cur p] s1 [[Hv Hrepr] Hcur] Hstep. cbn [fst snd] in *.
        unfold compress_step in Hstep.
        destruct (M.get cur p) as [nxt |] eqn:Hg; [| discriminate]. injection Hstep as <-.
        pose proof (wf_shortcut (reparent u p) cur nxt Hv Hg) as Hnew.
        pose proof (repr_shortcut (reparent u p) cur nxt Hv Hg) as Hnew_repr.
        pose proof (repr_par (reparent u p) cur (wf_ranked _ Hv)) as Hpar.
        rewrite (par_some (reparent u p) cur nxt Hg) in Hpar.
        rewrite (Hrepr cur), Hcur in Hnew, Hnew_repr. cbn [fst snd Inv P]. split; [split |].
        + exact Hnew.
        + intros z. rewrite Hnew_repr. apply Hrepr.
        + cbn [fst]. rewrite <- (Hrepr nxt), Hpar, (Hrepr cur). exact Hcur.
      - intros [cur p] r1 [HP _] Hstep. unfold compress_step in Hstep.
        destruct (M.get cur p) as [nxt |]; [discriminate |]. injection Hstep as <-. exact HP.
      - intros [cur p] [HP _]. exact HP.
      - unfold Inv, P. cbn [fst snd]. rewrite reparent_id.
        split; [split; [exact Hwf | reflexivity] | exact Hx]. }
    exact Hloop.
  Qed.

  (** [find] returns the representative and a well formed structure with the same classes, the
      same elements and the same bound on ranks. *)
  Lemma find_spec x u : wf u ->
    exists u1, find x u = (repr u x, u1) /\ wf u1 /\ (forall z, repr u1 z = repr u z) /\
      elems u1 = elems u /\ top u1 = top u.
  Proof.
    intros Hwf. pose proof (wf_compress u (repr u x) x Hwf eq_refl) as [Hw Hrepr].
    exists (reparent u (compress (repr u x) x u)). unfold find.
    rewrite (root_repr u x (wf_ranked u Hwf)).
    split; [reflexivity | split; [exact Hw | split; [exact Hrepr | split; reflexivity]]].
  Qed.

  (** * Linking two roots *)

  (** [linked u lo w u1] says that [u1] is [u] with the root [lo] linked under the root [w].
      The rank of [w] may grow by one, and only when [lo] had the rank of [w]. *)
  Record linked (u : t) (lo w : M.key) (u1 : t) : Prop :=
    { lo_root : M.get lo (parent u) = None;
      w_root : M.get w (parent u) = None;
      lo_in : In lo (elems u);
      w_in : In w (elems u);
      lo_ne_w : lo <> w;
      linked_parent : parent u1 = M.set lo w (parent u);
      linked_elems : elems u1 = elems u;
      linked_dom : forall y, M.get y (rank u1) <> None <-> M.get y (rank u) <> None;
      linked_rk : forall y, y <> w -> rk u1 y = rk u y;
      linked_rk_w : rk u w <= rk u1 w;
      linked_rk_lo : rk u lo < rk u1 w;
      linked_pow : 2 ^ rk u1 w <= 2 ^ rk u w + 2 ^ rk u lo;
      linked_top : top u1 = Nat.max (top u) (rk u1 w) }.

  (** After a link, [lo] has the link [w]. *)
  Lemma get_linked_same u lo w u1 : linked u lo w u1 -> M.get lo (parent u1) = Some w.
  Proof.
    intros Hl. rewrite (linked_parent u lo w u1 Hl). apply M.get_set_same.
  Qed.

  (** A link changes no other link. *)
  Lemma get_linked_other u lo w u1 y :
    linked u lo w u1 -> lo <> y -> M.get y (parent u1) = M.get y (parent u).
  Proof.
    intros Hl Hne. rewrite (linked_parent u lo w u1 Hl). apply (M.get_set_other _ lo y w _ Hne).
  Qed.

  (** A link never lowers a rank. *)
  Lemma linked_rk_le u lo w u1 z : linked u lo w u1 -> rk u z <= rk u1 z.
  Proof.
    intros Hl. destruct (eqb_cases z w) as [[-> _] | [Hne _]].
    - exact (linked_rk_w u lo w u1 Hl).
    - rewrite (linked_rk u lo w u1 Hl z Hne). lia.
  Qed.

  (** A link keeps ranks growing along links. *)
  Lemma ranked_linked u lo w u1 : wf u -> linked u lo w u1 -> ranked u1.
  Proof.
    intros Hwf Hl. pose proof (wf_ranked u Hwf) as Hr. split.
    - intros a b Hab. destruct (eqb_cases lo a) as [[Heq _] | [Hne _]].
      + subst a. rewrite (get_linked_same u lo w u1 Hl) in Hab. injection Hab as <-.
        rewrite (linked_rk u lo w u1 Hl lo (lo_ne_w u lo w u1 Hl)).
        exact (linked_rk_lo u lo w u1 Hl).
      + rewrite (get_linked_other u lo w u1 a Hl Hne) in Hab.
        assert (Hnw : a <> w).
        { intros ->. rewrite (w_root u lo w u1 Hl) in Hab. discriminate. }
        rewrite (linked_rk u lo w u1 Hl a Hnw). pose proof (rank_up u Hr a b Hab) as Hup.
        pose proof (linked_rk_le u lo w u1 b Hl). lia.
    - intros a. rewrite (linked_top u lo w u1 Hl).
      destruct (eqb_cases a w) as [[-> _] | [Hne _]].
      + apply Nat.le_max_r.
      + rewrite (linked_rk u lo w u1 Hl a Hne). pose proof (rank_top u Hr a). lia.
  Qed.

  (** Linking sends the class of [lo] to [w] and keeps every other representative. *)
  Lemma repr_linked u lo w u1 :
    wf u -> linked u lo w u1 ->
    forall z, repr u1 z = if M.eqb (repr u z) lo then w else repr u z.
  Proof.
    intros Hwf Hl. pose proof (wf_ranked u Hwf) as Hr.
    pose proof (lo_ne_w u lo w u1 Hl) as Hlw. pose proof (w_root u lo w u1 Hl) as Hw.
    apply (repr_char u1 (fun z => if M.eqb (repr u z) lo then w else repr u z)
             (ranked_linked u lo w u1 Hwf Hl)).
    - intros a. destruct (eqb_cases lo a) as [[Heq _] | [Hne _]].
      + subst a. rewrite (par_some u1 lo w (get_linked_same u lo w u1 Hl)).
        rewrite (repr_of_root u w Hr Hw), (repr_of_root u lo Hr (lo_root u lo w u1 Hl)).
        rewrite eqb_refl, (eqb_neq w lo (not_eq_sym Hlw)). reflexivity.
      + assert (Hpar : par u1 a = par u a).
        { unfold par, parent_of. rewrite (get_linked_other u lo w u1 a Hl Hne). reflexivity. }
        rewrite Hpar, (repr_par u a Hr). reflexivity.
    - intros a Ha. destruct (eqb_cases lo a) as [[Heq _] | [Hne _]].
      + subst a. rewrite (get_linked_same u lo w u1 Hl) in Ha. discriminate.
      + rewrite (get_linked_other u lo w u1 a Hl Hne) in Ha.
        rewrite (repr_of_root u a Hr Ha), (eqb_neq a lo (not_eq_sym Hne)). reflexivity.
  Qed.

  (** The class of [w] after the link holds the classes of [w] and [lo], so it has at least
      [2 ^ rank] elements. *)
  Lemma linked_size_w u lo w u1 : wf u -> linked u lo w u1 -> 2 ^ rk u1 w <= cls u1 w.
  Proof.
    intros Hwf Hl. unfold cls. rewrite (linked_elems u lo w u1 Hl).
    destruct (count_link (repr u) (repr u1) lo w (elems u)
                (fun x _ => repr_linked u lo w u1 Hwf Hl x)
                (not_eq_sym (lo_ne_w u lo w u1 Hl))) as [Hcount _].
    rewrite Hcount. pose proof (linked_pow u lo w u1 Hl) as Hpow.
    pose proof (size_rank u Hwf w (w_in u lo w u1 Hl) (w_root u lo w u1 Hl)) as Hsize_w.
    pose proof (size_rank u Hwf lo (lo_in u lo w u1 Hl) (lo_root u lo w u1 Hl)) as Hsize_lo.
    unfold cls in *. lia.
  Qed.

  (** A link keeps the structure well formed. *)
  Lemma wf_linked u lo w u1 : wf u -> linked u lo w u1 -> wf u1.
  Proof.
    intros Hwf Hl. pose proof (linked_size_w u lo w u1 Hwf Hl) as Hsize_w.
    pose proof (linked_elems u lo w u1 Hl) as Helems.
    split; [exact (ranked_linked u lo w u1 Hwf Hl) | | | |].
    - intros y. rewrite Helems, (linked_dom u lo w u1 Hl y). exact (elems_rank u Hwf y).
    - intros a b Hab. rewrite Helems. destruct (eqb_cases lo a) as [[Heq _] | [Hne _]].
      + subst a. rewrite (get_linked_same u lo w u1 Hl) in Hab. injection Hab as <-.
        exact (conj (lo_in u lo w u1 Hl) (w_in u lo w u1 Hl)).
      + rewrite (get_linked_other u lo w u1 a Hl Hne) in Hab. exact (parent_in u Hwf a b Hab).
    - intros a Hin Ha. rewrite Helems in Hin. destruct (eqb_cases a w) as [[-> _] | [Hne _]].
      + exact Hsize_w.
      + assert (Hlo : a <> lo).
        { intros ->. rewrite (get_linked_same u lo w u1 Hl) in Ha. discriminate. }
        rewrite (get_linked_other u lo w u1 a Hl (not_eq_sym Hlo)) in Ha.
        unfold cls. rewrite Helems.
        destruct (count_link (repr u) (repr u1) lo w (elems u)
                    (fun x _ => repr_linked u lo w u1 Hwf Hl x)
                    (not_eq_sym (lo_ne_w u lo w u1 Hl))) as [_ Hother].
        rewrite (Hother a Hne Hlo), (linked_rk u lo w u1 Hl a Hne).
        exact (size_rank u Hwf a Hin Ha).
    - rewrite (linked_top u lo w u1 Hl), Helems. pose proof (top_log u Hwf) as Hlog.
      pose proof (count_le (repr u1) w (elems u)) as Hle. unfold cls in Hsize_w.
      rewrite Helems in Hsize_w.
      assert (Hpos : 0 < length (elems u)).
      { destruct (elems u) as [| x l] eqn:Hel; [| cbn; lia].
        pose proof (w_in u lo w u1 Hl) as Hin. rewrite Hel in Hin. contradiction. }
      pose proof (proj1 (Nat.log2_le_pow2 _ (rk u1 w) Hpos) (Nat.le_trans _ _ _ Hsize_w Hle)).
      lia.
  Qed.

  (** [link] links one root under the other, and the one that [link] picks is the root of
      lower rank. *)
  Lemma link_linked u x y :
    wf u -> M.get x (parent u) = None -> M.get y (parent u) = None ->
    In x (elems u) -> In y (elems u) -> x <> y ->
    linked u x y (link x y u) \/ linked u y x (link x y u).
  Proof.
    intros Hwf Hx Hy Hinx Hiny Hne. pose proof (wf_ranked u Hwf) as Hr.
    unfold link. cbv zeta.
    change (rank_of (rank u) x) with (rk u x). change (rank_of (rank u) y) with (rk u y).
    destruct (Nat.ltb (rk u x) (rk u y)) eqn:Hlt.
    - apply Nat.ltb_lt in Hlt. left. split; try assumption.
      + reflexivity.
      + reflexivity.
      + intros z. apply iff_refl.
      + intros z _. reflexivity.
      + apply Nat.le_refl.
      + apply Nat.le_add_r.
      + symmetry. apply Nat.max_l. exact (rank_top u Hr y).
    - destruct (Nat.ltb (rk u y) (rk u x)) eqn:Hgt.
      + apply Nat.ltb_lt in Hgt. right. split; try (apply not_eq_sym; assumption); try assumption.
        * reflexivity.
        * reflexivity.
        * intros z. apply iff_refl.
        * intros z _. reflexivity.
        * apply Nat.le_refl.
        * apply Nat.le_add_r.
        * symmetry. apply Nat.max_l. exact (rank_top u Hr x).
      + apply Nat.ltb_ge in Hlt. apply Nat.ltb_ge in Hgt. right.
        assert (Hxy : rk u y = rk u x) by lia.
        assert (Hrk1 : forall z, rk (UF (M.set y x (parent u)) (M.set x (S (rk u x)) (rank u))
                                       (Nat.max (top u) (S (rk u x))) (elems u)) z =
                                 if M.eqb z x then S (rk u x) else rk u z).
        { intros z. unfold rk at 1, rank_of. cbn [rank].
          destruct (eqb_cases z x) as [[-> _] | [Hzx Hb]].
          - rewrite M.get_set_same, eqb_refl. reflexivity.
          - rewrite Hb, (M.get_set_other _ x z _ _ (not_eq_sym Hzx)). reflexivity. }
        split; try (apply not_eq_sym; assumption); try assumption.
        * reflexivity.
        * reflexivity.
        * intros z. cbn [rank]. destruct (eqb_cases x z) as [[-> _] | [Hxz _]].
          -- rewrite M.get_set_same. split; [intros _ | intros _ Hbad; discriminate].
             exact (proj1 (elems_rank u Hwf z) Hinx).
          -- rewrite (M.get_set_other _ x z _ _ Hxz). apply iff_refl.
        * intros z Hz. rewrite Hrk1, (eqb_neq z x Hz). reflexivity.
        * rewrite Hrk1, eqb_refl. lia.
        * rewrite Hrk1, eqb_refl. lia.
        * rewrite Hrk1, eqb_refl, Nat.pow_succ_r', Hxy. lia.
        * rewrite Hrk1, eqb_refl. reflexivity.
  Qed.

  (** * Union *)

  (** [merges u v x y] says that the classes of [v] are those of [u], except that the classes
      of [x] and [y] are one. *)
  Definition merges (u v : t) (x y : M.key) : Prop :=
    forall a b, repr v a = repr v b <->
      repr u a = repr u b \/ (repr u a = repr u x /\ repr u b = repr u y) \/
      (repr u a = repr u y /\ repr u b = repr u x).

  (** Sending the class [lo] to [w] makes two classes equal exactly when they were equal, or were
      [lo] and [w]. *)
  Lemma merge_iff (A B lo w : M.key) : lo <> w ->
    ((if M.eqb A lo then w else A) = (if M.eqb B lo then w else B) <->
     A = B \/ (A = lo /\ B = w) \/ (A = w /\ B = lo)).
  Proof.
    intros Hlw.
    destruct (eqb_cases A lo) as [[HA Hb1] | [HA Hb1]];
      destruct (eqb_cases B lo) as [[HB Hb2] | [HB Hb2]];
      rewrite Hb1, Hb2; split; intros H; subst; intuition congruence.
  Qed.

  (** A link of the two roots of [x] and [y] merges their classes. *)
  Lemma merges_linked u u2 u1 x y lo w :
    (forall z, repr u2 z = repr u z) -> lo <> w ->
    ((lo = repr u x /\ w = repr u y) \/ (lo = repr u y /\ w = repr u x)) ->
    (forall z, repr u1 z = if M.eqb (repr u2 z) lo then w else repr u2 z) ->
    merges u u1 x y.
  Proof.
    intros Hrepr Hlw Hends Hu1 a b. rewrite !Hu1, !Hrepr. rewrite (merge_iff _ _ lo w Hlw).
    destruct Hends as [[-> ->] | [-> ->]]; tauto.
  Qed.

  (** The union of two elements keeps the structure well formed and the elements, and merges
      their classes. *)
  Lemma union_members x y u :
    wf u -> In x (elems u) -> In y (elems u) ->
    wf (union x y u) /\ elems (union x y u) = elems u /\ merges u (union x y u) x y.
  Proof.
    intros Hwf Hinx Hiny.
    pose proof (proj1 (elems_rank u Hwf x) Hinx) as Hxr.
    pose proof (proj1 (elems_rank u Hwf y) Hiny) as Hyr.
    destruct (M.get x (rank u)) as [kx |] eqn:Hgx; [| contradiction Hxr; reflexivity].
    destruct (M.get y (rank u)) as [ky |] eqn:Hgy; [| contradiction Hyr; reflexivity].
    destruct (find_spec x u Hwf) as [u1 [Hf1 [Hw1 [Hr1 [He1 Ht1]]]]].
    destruct (find_spec y u1 Hw1) as [u2 [Hf2 [Hw2 [Hr2 [He2 Ht2]]]]].
    unfold union. rewrite Hgx, Hgy, Hf1. cbv iota. rewrite Hf2. cbv iota.
    rewrite (Hr1 y).
    assert (Hrepr : forall z, repr u2 z = repr u z) by (intros z; rewrite Hr2; apply Hr1).
    assert (Helems : elems u2 = elems u) by (rewrite He2; exact He1).
    destruct (eqb_cases (repr u x) (repr u y)) as [[Heq _] | [Hne Hb]].
    - rewrite (proj2 (M.eqb_true_iff _ _) Heq).
      split; [exact Hw2 | split; [exact Helems |]]. intros a b. rewrite !Hrepr, Heq.
      split; [intros H; left; exact H |]. intros [H | [[H1 H2] | [H1 H2]]]; congruence.
    - rewrite Hb.
      assert (Hrx : M.get (repr u x) (parent u2) = None).
      { rewrite <- (Hrepr x). exact (repr_root u2 x (wf_ranked u2 Hw2)). }
      assert (Hry : M.get (repr u y) (parent u2) = None).
      { rewrite <- (Hrepr y). exact (repr_root u2 y (wf_ranked u2 Hw2)). }
      assert (Hinrx : In (repr u x) (elems u2)).
      { rewrite <- (Hrepr x). apply repr_in; [exact Hw2 | rewrite Helems; exact Hinx]. }
      assert (Hinry : In (repr u y) (elems u2)).
      { rewrite <- (Hrepr y). apply repr_in; [exact Hw2 | rewrite Helems; exact Hiny]. }
      destruct (link_linked u2 (repr u x) (repr u y) Hw2 Hrx Hry Hinrx Hinry Hne) as [Hl | Hl].
      + split; [exact (wf_linked _ _ _ _ Hw2 Hl) | split].
        * rewrite (linked_elems _ _ _ _ Hl). exact Helems.
        * apply (merges_linked u u2 _ x y (repr u x) (repr u y) Hrepr Hne);
            [left; split; reflexivity | exact (repr_linked _ _ _ _ Hw2 Hl)].
      + split; [exact (wf_linked _ _ _ _ Hw2 Hl) | split].
        * rewrite (linked_elems _ _ _ _ Hl). exact Helems.
        * apply (merges_linked u u2 _ x y (repr u y) (repr u x) Hrepr (not_eq_sym Hne));
            [right; split; reflexivity | exact (repr_linked _ _ _ _ Hw2 Hl)].
  Qed.

  (** A union with a key that has no rank does nothing. *)
  Lemma union_missing x y u :
    M.get x (rank u) = None \/ M.get y (rank u) = None -> union x y u = u.
  Proof.
    intros Hmiss. unfold union. destruct Hmiss as [Hx | Hy].
    - rewrite Hx. reflexivity.
    - rewrite Hy. destruct (M.get x (rank u)); reflexivity.
  Qed.

  (** A union of two members goes through [union_members], and any other union does nothing. *)
  Lemma union_cases x y u :
    wf u ->
    union x y u = u \/
    (wf (union x y u) /\ elems (union x y u) = elems u /\
     (In x (elems u) -> In y (elems u) -> merges u (union x y u) x y)).
  Proof.
    intros Hwf.
    destruct (M.get x (rank u)) as [kx |] eqn:Hgx;
      [| left; apply union_missing; left; exact Hgx].
    destruct (M.get y (rank u)) as [ky |] eqn:Hgy;
      [| left; apply union_missing; right; exact Hgy].
    right. assert (Hinx : In x (elems u)).
    { apply (elems_rank u Hwf x). rewrite Hgx. discriminate. }
    assert (Hiny : In y (elems u)).
    { apply (elems_rank u Hwf y). rewrite Hgy. discriminate. }
    pose proof (union_members x y u Hwf Hinx Hiny) as [Hw [He Hm]].
    split; [exact Hw | split; [exact He | intros _ _; exact Hm]].
  Qed.

  (** Union keeps the structure well formed. *)
  Lemma wf_union x y u : wf u -> wf (union x y u).
  Proof.
    intros Hwf. destruct (union_cases x y u Hwf) as [Hsame | [Hw _]]; [rewrite Hsame |]; assumption.
  Qed.

  (** Union keeps the elements. *)
  Lemma elems_union x y u : wf u -> elems (union x y u) = elems u.
  Proof.
    intros Hwf. destruct (union_cases x y u Hwf) as [Hsame | [_ [He _]]]; [rewrite Hsame |]; auto.
  Qed.

  (** Union merges the classes of [x] and [y], and keeps every other class. *)
  Lemma union_merges x y u :
    wf u -> In x (elems u) -> In y (elems u) -> merges u (union x y u) x y.
  Proof.
    intros Hwf Hinx Hiny. exact (proj2 (proj2 (union_members x y u Hwf Hinx Hiny))).
  Qed.

  (** * The laws *)

  (** [find] returns the representative, whose parent link is absent. *)
  Theorem find_repr x u : wf u -> fst (find x u) = repr u x.
  Proof.
    intros Hwf. destruct (find_spec x u Hwf) as [u1 [Hf _]]. rewrite Hf. reflexivity.
  Qed.

  (** [find] compresses paths without changing any class, and keeps the forest well formed. *)
  Theorem find_same x u :
    wf u -> wf (snd (find x u)) /\ forall z, repr (snd (find x u)) z = repr u z.
  Proof.
    intros Hwf. destruct (find_spec x u Hwf) as [u1 [Hf [Hw [Hr _]]]]. rewrite Hf. cbn [snd].
    split; assumption.
  Qed.

  (** [make] adds [x] as a class of its own and leaves every other class alone. *)
  Theorem make_new x u :
    wf u -> wf (make x u) /\ (forall y, In y (elems (make x u)) <-> In y (elems u) \/ y = x) /\
    forall z, repr (make x u) z = repr u z.
  Proof.
    intros Hwf. split; [exact (wf_make x u Hwf) | split].
    - intros y. unfold make. destruct (M.get x (rank u)) as [k |] eqn:Hx.
      + assert (Hin : In x (elems u)).
        { apply (elems_rank u Hwf x). rewrite Hx. discriminate. }
        split; [intros Hy; left; exact Hy | intros [Hy | ->]; assumption].
      + cbn [add_elem elems In]. split.
        * intros [Hy | Hy]; [right; symmetry; exact Hy | left; exact Hy].
        * intros [Hy | Hy]; [right; exact Hy | left; symmetry; exact Hy].
    - intros z. unfold make. destruct (M.get x (rank u)); reflexivity.
  Qed.

  (** Every rank is at most [log2] of the number of elements. *)
  Theorem rank_log u x : wf u -> rk u x <= Nat.log2 (length (elems u)).
  Proof.
    intros Hwf. pose proof (rank_top u (wf_ranked u Hwf) x). pose proof (top_log u Hwf). lia.
  Qed.
End UnionFind.

(** * The time

    [TimeFun] derives the time functions of the code.  A call of [M.get], [M.set] or [M.eqb] is
    charged with [M.T_get], [M.T_set] or [M.T_eqb], found beside the functor parameter.  Each
    bound below follows from those contracts alone. *)

Module UnionFindT (M : MAP_T).
  Include UnionFind M.

  TimeFun empty parent_of rank_of add_elem make reparent root_step root compress_step compress
    find link union.

  Local Open Scope N_scope.

  (** A step towards the root costs one call and one lookup. *)
  Lemma T_root_step_le p x : T_root_step p x <= M.c_map + 1.
  Proof.
    time_bound.
  Qed.

  (** A step of compression costs one call, one lookup and one update. *)
  Lemma T_compress_step_le r s : T_compress_step r s <= 2 * M.c_map + 1.
  Proof.
    destruct s as [cur p]. time_unfold @T_compress_step. destruct (M.get cur p); time_bound.
  Qed.

  (** The loop that finds the root costs a constant per unit of fuel, which is [top u + 1]. *)
  Lemma T_root_le u x : T_root u x <= (M.c_map + 2) * (N.of_nat (top u) + 1) + 4.
  Proof.
    pose proof (T_loop_fuel_inv_le (root_step (parent u)) (fun s => T_root_step (parent u) s)
      (fun _ => True) (M.c_map + 1) (fun _ _ _ _ => I) (fun s _ => T_root_step_le _ s)
      (S (top u)) x I) as Hloop.
    time_bound.
  Qed.

  (** The loop that compresses the path costs a constant per unit of fuel. *)
  Lemma T_compress_le r x u : T_compress r x u <= (2 * M.c_map + 2) * (N.of_nat (top u) + 1) + 5.
  Proof.
    pose proof (T_loop_fuel_inv_le (compress_step r) (fun s => T_compress_step r s)
      (fun _ => True) (2 * M.c_map + 1) (fun _ _ _ _ => I) (fun s _ => T_compress_step_le r s)
      (S (top u)) (x, parent u) I) as Hloop.
    time_unfold @T_compress.
    destruct (loop_fuel (compress_step r) (S (top u)) (x, parent u)) as [s | p]; time_bound.
  Qed.

  (** Replacing the links costs a constant. *)
  Lemma T_reparent_le u p : T_reparent u p <= 4.
  Proof.
    time_bound.
  Qed.

  (** A find takes time linear in [top u + 1]. *)
  Lemma T_find_le x u : T_find x u <= (3 * M.c_map + 4) * (N.of_nat (top u) + 1) + 15.
  Proof.
    pose proof (T_root_le u x). pose proof (T_compress_le (root u x) x u). time_bound.
  Qed.

  (** Adding an element costs a constant. *)
  Lemma T_add_elem_le x u : T_add_elem x u <= M.c_map + 6.
  Proof.
    time_bound.
  Qed.

  (** [make] costs a constant. *)
  Lemma T_make_le x u : T_make x u <= 2 * M.c_map + 12.
  Proof.
    time_unfold @T_make. destruct (M.get x (rank u)); time_bound.
  Qed.

  (** Reading a rank costs one call and one lookup. *)
  Lemma T_rank_of_le r x : T_rank_of r x <= M.c_map + 1.
  Proof.
    time_bound.
  Qed.

  (** A link compares two ranks, each at most [top u], so it takes time linear in [top u]. *)
  Lemma T_link_le x y u : ranked u -> T_link x y u <= 4 * M.c_map + 3 * N.of_nat (top u) + 30.
  Proof.
    intros Hr. pose proof (rank_top u Hr x) as Hx. pose proof (rank_top u Hr y) as Hy.
    unfold rk in Hx, Hy.
    assert (Hx' : N.of_nat (rank_of (rank u) x) <= N.of_nat (top u)) by lia.
    assert (Hy' : N.of_nat (rank_of (rank u) y) <= N.of_nat (top u)) by lia.
    time_unfold @T_link. cbv zeta.
    destruct (Nat.ltb (rank_of (rank u) x) (rank_of (rank u) y));
      [| destruct (Nat.ltb (rank_of (rank u) y) (rank_of (rank u) x))]; time_bound.
  Qed.

  (** A union is two finds, one key comparison and one link, so it takes time linear in
      [top u + 1]. *)
  Lemma T_union_le x y u : wf u -> T_union x y u <= (13 * M.c_map + 75) * (N.of_nat (top u) + 1).
  Proof.
    intros Hwf. pose proof (T_find_le x u) as Hfx. time_unfold @T_union.
    destruct (M.get x (rank u)) as [kx |]; [| time_bound].
    destruct (M.get y (rank u)) as [ky |]; [| time_bound].
    destruct (find_spec x u Hwf) as [u1 [Hf1 [Hw1 [Hr1 [He1 Ht1]]]]]. rewrite Hf1. cbv iota.
    destruct (find_spec y u1 Hw1) as [u2 [Hf2 [Hw2 [Hr2 [He2 Ht2]]]]]. rewrite Hf2. cbv iota.
    pose proof (T_find_le y u1) as Hfy.
    pose proof (T_link_le (repr u x) (repr u1 y) u2 (wf_ranked u2 Hw2)) as Hlink.
    rewrite Ht1 in Hfy. rewrite Ht2, Ht1 in Hlink.
    destruct (M.eqb (repr u x) (repr u1 y)); time_bound.
  Qed.

  (** * Time in the number of elements *)

  (** The bound [top u] is at most [log2] of the number of elements. *)
  Lemma top_le_log u : wf u -> N.of_nat (top u) <= N.of_nat (Nat.log2 (length (elems u))).
  Proof.
    intros Hwf. pose proof (top_log u Hwf). lia.
  Qed.

  (** A find costs at most [3 * c_map + 19] per level, and there are [log2 n + 1] levels for [n]
      elements. *)
  Theorem T_find_log_le x u :
    wf u -> T_find x u <= (3 * M.c_map + 19) * (N.of_nat (Nat.log2 (length (elems u))) + 1).
  Proof.
    intros Hwf. pose proof (T_find_le x u) as Hfind. pose proof (top_le_log u Hwf).
    nia.
  Qed.

  (** A union costs at most [13 * c_map + 75] per level. *)
  Theorem T_union_log_le x y u :
    wf u -> T_union x y u <= (13 * M.c_map + 75) * (N.of_nat (Nat.log2 (length (elems u))) + 1).
  Proof.
    intros Hwf. pose proof (T_union_le x y u Hwf) as Hunion. pose proof (top_le_log u Hwf).
    nia.
  Qed.

  (** [make] takes constant time. *)
  Theorem make_complexity : T_make x u ∈ 𝑂(1) for (x, u).
  Proof.
    apply bigO_intro with (c := 2 * M.c_map + 12). intros [x u] _. pose proof (T_make_le x u). lia.
  Qed.

  (** [find] takes time [𝑂(log n)] for [n] elements. *)
  Theorem find_complexity :
    T_find x u ∈ 𝑂(N.of_nat (Nat.log2 (length (elems u)))) for (x, u) | wf u.
  Proof.
    apply bigO_intro with (c := 3 * M.c_map + 19). intros [x u] Hwf.
    pose proof (T_find_log_le x u Hwf). lia.
  Qed.

  (** [union] takes time [𝑂(log n)] for [n] elements. *)
  Theorem union_complexity :
    T_union x y u ∈ 𝑂(N.of_nat (Nat.log2 (length (elems u)))) for (x, y, u) | wf u.
  Proof.
    apply bigO_intro with (c := 13 * M.c_map + 75). intros [[x y] u] Hwf.
    pose proof (T_union_log_le x y u Hwf). lia.
  Qed.
End UnionFindT.

(** * An instance with constant-time maps *)

(** A key of at most 8 bits, so that a trie lookup takes at most 8 steps. *)
Record small_key : Type :=
  SmallKey { code : positive; small : Nat.leb (Pos.size_nat code) 8 = true }.

TimeFun code.

Module SmallMap <: MAP_T.
  (** The keys of the map. *)
  Definition key : Type := small_key.

  (** Keys are equal when their codes are. *)
  Definition eqb (a b : key) : bool := Pos.eqb (code a) (code b).

  (** The map is a trie on the codes. *)
  Definition t : Type -> Type := Trie.t.

  (** The operations are those of the trie, on the code of the key. *)
  Definition empty {A : Type} : t A := Trie.Leaf.

  Definition get {A : Type} (k : key) (m : t A) : option A := Trie.get (code k) m.

  Definition set {A : Type} (k : key) (v : A) (m : t A) : t A := Trie.set (code k) v m.

  TimeFun eqb get set.

  (** [eqb] decides equality, because the proof that a code is small is unique. *)
  Lemma eqb_true_iff a b : eqb a b = true <-> a = b.
  Proof.
    unfold eqb. rewrite Pos.eqb_eq. split; [| intros ->; reflexivity].
    destruct a as [p Hp], b as [q Hq]. cbn. intros ->. f_equal.
    apply Eqdep_dec.UIP_dec, Bool.bool_dec.
  Qed.

  (** The empty map has no key. *)
  Lemma get_empty A k : get k (@empty A) = None.
  Proof.
    apply Trie.get_leaf.
  Qed.

  (** A key reads the value that was set. *)
  Lemma get_set_same A k (v : A) m : get k (set k v m) = Some v.
  Proof.
    apply Trie.get_set_same.
  Qed.

  (** Setting a key leaves the other keys alone. *)
  Lemma get_set_other A k k' (v : A) m : k <> k' -> get k' (set k v m) = get k' m.
  Proof.
    intros Hne. apply Trie.get_set_other. intros Heq. apply Hne. apply eqb_true_iff.
    unfold eqb. apply Pos.eqb_eq, Heq.
  Qed.

  (** The constant of the time contracts. A lookup takes 1 step for the call, 1 for the code of
      the key and at most 8 for the trie, and the comparison of two codes takes at most 11. *)
  Definition c_map : N := 12%N.

  (** A key has at most 8 bits, so the trie takes at most 8 steps. *)
  Lemma size_code k : (N.of_nat (Pos.size_nat (code k)) <= 8)%N.
  Proof.
    destruct k as [p Hp]. cbn. apply Nat.leb_le in Hp. lia.
  Qed.

  Lemma T_eqb_le a b : (T_eqb a b <= c_map)%N.
  Proof.
    unfold c_map. pose proof (size_code a). time_step.
  Qed.

  Lemma T_get_le A k (m : t A) : (T_get k m <= c_map)%N.
  Proof.
    unfold c_map. pose proof (size_code k). time_step.
  Qed.

  Lemma T_set_le A k (v : A) m : (T_set k v m <= c_map)%N.
  Proof.
    unfold c_map. pose proof (size_code k). time_step.
  Qed.
End SmallMap.

(** The union-find over [SmallMap]. *)
Module U := UnionFindT SmallMap.

(** Five keys. *)
Definition ka : small_key := SmallKey 1 eq_refl.
Definition kb : small_key := SmallKey 2 eq_refl.
Definition kc : small_key := SmallKey 3 eq_refl.
Definition kd : small_key := SmallKey 4 eq_refl.
Definition ke : small_key := SmallKey 5 eq_refl.


(** * Examples

    Four keys, each in a class of its own.  [ab] joins [ka] and [kb], and [abcd1] joins [kc]
    and [kd].  [abcd] joins the two classes, which have rank 1, so the new root [ka] has
    rank 2 and [kd] hangs two links below it. *)

Definition four : U.t := U.make kd (U.make kc (U.make kb (U.make ka U.empty))).
Definition ab : U.t := U.union ka kb four.
Definition abcd1 : U.t := U.union kc kd ab.
Definition abcd : U.t := U.union ka kc abcd1.

(** A key that was made is its own representative. *)
Example make_is_a_class : SmallMap.eqb (fst (U.find kc four)) kc = true := eq_refl.

(** Union joins the classes of its two arguments. *)
Example union_joins_classes :
  SmallMap.eqb (fst (U.find ka ab)) (fst (U.find kb ab)) = true := eq_refl.

(** Union leaves the other classes alone. *)
Example union_keeps_other_classes :
  SmallMap.eqb (fst (U.find kc ab)) (fst (U.find ka ab)) = false := eq_refl.

(** Union of equal ranks adds one to the rank of the root, and the root is the first key. *)
Example union_raises_rank : U.rk abcd ka = 2 /\ top abcd = 2.
Proof.
  split; reflexivity.
Qed.

(** Union by rank links the root of the lower rank under the other, whichever the order of
    the arguments.  In [ab], [ka] has rank 1 and [kc] rank 0, so [kc] goes under [ka] and the
    rank of [ka] stays 1. *)
Example union_links_lower_rank :
  SmallMap.get kc (parent (U.union ka kc ab)) = Some ka /\
  SmallMap.get kc (parent (U.union kc ka ab)) = Some ka /\
  U.rk (U.union kc ka ab) ka = 1.
Proof.
  repeat split; reflexivity.
Qed.

(** A union with a key that was not made does nothing. *)
Example union_ignores_absent_key : U.union ka ke four = four.
Proof.
  vm_compute. reflexivity.
Qed.

(** Before the find, [kd] is two links below the root [ka].  The find returns [ka] and points
    [kd] at it. *)
Example find_compresses_path :
  SmallMap.get kd (parent abcd) = Some kc /\
  SmallMap.eqb (fst (U.find kd abcd)) ka = true /\
  SmallMap.get kd (parent (snd (U.find kd abcd))) = Some ka.
Proof.
  repeat split; reflexivity.
Qed.

(** A find costs 56 steps here, within the bound [(3 * c_map + 19) * (log2 n + 1)] with
    [c_map = 12] and [n = 4] elements. *)
Example find_time : U.T_find kd abcd = 56%N.
Proof.
  vm_compute. reflexivity.
Qed.

Example find_within_bound :
  (U.T_find kd abcd <= (3 * SmallMap.c_map + 19) * (N.of_nat (Nat.log2 4) + 1))%N.
Proof.
  vm_compute. discriminate.
Qed.

TimeAudit U.find U.union.
