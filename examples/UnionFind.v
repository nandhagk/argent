(** * Union-find by rank with path compression

    A union-find structure keeps a partition of keys into classes, as a forest of links.
    [find] returns the root of the class of a key, and [union] merges two classes.
    - The keys and the maps are a functor parameter.  The code assumes only the laws of a
      map, and that [eqb], [get] and [set] take at most [c_map] steps.
    - [find] walks to the root with a binary-fuel loop ([loopN]), then a second one points every
      key of the path at the root.  [union] links the root of lower rank under the other root.
      Ranks and fuel are numbers in [N].  The fuel is [top u + 1], where [top u] bounds every
      rank.
    - [UnionFindCode.v] has the map signatures and the code, and [UnionFindLaws.v] has the
      invariant and the functional proofs.  This file states the time and holds the examples.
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
    [(3 * c_map + 2 * c_loopN + 24) * (log2 4 + 1)] of [find_time].

    Builds on: Time Tactics Loop LoopN Complexity Std Trie UnionFindCode UnionFindLaws *)

From Stdlib Require Import List PArith NArith Arith Lia.
From Argent Require Import Time Tactics Loop LoopN Complexity Std.
From Argent.Examples Require Trie.
From Argent.Examples Require Import UnionFindCode UnionFindLaws.
Import List.ListNotations ComplexityNotations.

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

  (** The bit length of a rank is at most the rank, which is at most [top u]. *)
  Lemma size_rank_le u x : ranked u -> N.of_nat (N.size_nat (rk u x)) <= top u.
  Proof.
    intros Hr. pose proof (N.size_nat_le (rk u x)). pose proof (rank_top u Hr x). lia.
  Qed.

  (** The loop that finds the root costs, for each unit of the fuel [top u + 1], one step
      ([M.c_map + 1]), the decrement of the fuel ([c_loopN]), one for the bit length of the
      fuel and one for [N.succ (top u)].  The calls of [root], [parent] and [top] cost 3, and the
      loop costs 3 more. *)
  Lemma T_root_le u x : T_root u x <= (M.c_map + c_loopN + 3) * (top u + 1) + 6.
  Proof.
    pose proof (T_loopN_inv_le _ _ (root_step (parent u))
      (fun s => T_root_step (parent u) s) (fun _ => True) (M.c_map + 1) (N.succ (top u)) x
      (fun _ _ _ _ => I) (fun s _ => T_root_step_le _ s) I) as Hloop.
    pose proof (N.size_nat_le (N.succ (top u))). pose proof (N.size_nat_le (top u)).
    time_bound.
  Qed.

  (** The loop that compresses the path costs, for each unit of fuel, one step
      ([2 * M.c_map + 1]), the decrement of the fuel, one for its bit length and one for
      [N.succ (top u)].  The calls of [compress], [parent], [top] and [snd] cost 4, and the loop
      costs 3 more. *)
  Lemma T_compress_le r x u :
    T_compress r x u <= (2 * M.c_map + c_loopN + 3) * (top u + 1) + 7.
  Proof.
    pose proof (T_loopN_inv_le _ _ (compress_step r) (fun s => T_compress_step r s)
      (fun _ => True) (2 * M.c_map + 1) (N.succ (top u)) (x, parent u)
      (fun _ _ _ _ => I) (fun s _ => T_compress_step_le r s) I) as Hloop.
    pose proof (N.size_nat_le (N.succ (top u))). pose proof (N.size_nat_le (top u)).
    time_unfold @T_compress.
    destruct (loopN (compress_step r) (N.succ (top u)) (x, parent u)) as [s | p]; time_bound.
  Qed.

  (** Replacing the links costs a constant. *)
  Lemma T_reparent_le u p : T_reparent u p <= 4.
  Proof.
    time_bound.
  Qed.

  (** A find is a call, a root search, a compression and a replacement of the links, so it takes
      time linear in [top u + 1]. *)
  Lemma T_find_le x u :
    T_find x u <= (3 * M.c_map + 2 * c_loopN + 6) * (top u + 1) + 18.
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

  (** A link compares two ranks, each at most [top u], so it takes time linear in [top u].  The
      call and the two reads of a rank cost [2 * M.c_map + 5].  A tie, the dearest case, adds two
      comparisons, two increments of the rank and a maximum, each at most [top u] plus a
      constant (3, 3, 1, 1 and 3), two updates ([2 * M.c_map]), and 4 for the calls of [parent],
      [rank], [top] and [elems]. *)
  Lemma T_link_le x y u : ranked u -> T_link x y u <= 4 * M.c_map + 5 * top u + 20.
  Proof.
    intros Hr. pose proof (size_rank_le u x Hr) as Hx. pose proof (size_rank_le u y Hr) as Hy.
    pose proof (N.size_nat_le (top u)) as Htop. unfold rk in Hx, Hy.
    pose proof (N.size_nat_le (rank_of (rank u) x)) as Hx'.
    time_unfold @T_link. cbv zeta.
    destruct (rank_of (rank u) x <? rank_of (rank u) y);
      [| destruct (rank_of (rank u) y <? rank_of (rank u) x)]; time_bound.
  Qed.

  (** A union is two finds, one key comparison and one link.  The finds cost
      [3 * M.c_map + 2 * c_loopN + 6] per unit of [top u + 1] and 18 more each, the link costs
      [5 * top u + 4 * M.c_map + 20], and the calls, the lookups and the comparison of keys cost
      [3 * M.c_map + 3].  The sum is at most [13 * M.c_map + 4 * c_loopN + 76] per unit of
      [top u + 1]. *)
  Lemma T_union_le x y u :
    wf u -> T_union x y u <= (13 * M.c_map + 4 * c_loopN + 76) * (top u + 1).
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

  (** A find costs at most [3 * c_map + 2 * c_loopN + 24] per level, and there are [log2 n + 1]
      levels for [n] elements.  The 24 is the 6 of a level and the 18 of the calls. *)
  Theorem T_find_log_le x u :
    wf u -> T_find x u <=
      (3 * M.c_map + 2 * c_loopN + 24) * (N.log2 (N.of_nat (length (elems u))) + 1).
  Proof.
    intros Hwf. pose proof (T_find_le x u) as Hfind. pose proof (top_log u Hwf).
    nia.
  Qed.

  (** A union costs at most [13 * c_map + 4 * c_loopN + 76] per level. *)
  Theorem T_union_log_le x y u :
    wf u -> T_union x y u <=
      (13 * M.c_map + 4 * c_loopN + 76) * (N.log2 (N.of_nat (length (elems u))) + 1).
  Proof.
    intros Hwf. pose proof (T_union_le x y u Hwf) as Hunion. pose proof (top_log u Hwf).
    nia.
  Qed.

  (** [make] takes constant time. *)
  Theorem make_complexity : T_make x u ∈ 𝑂(1) for (x, u).
  Proof.
    apply bigO_intro with (c := 2 * M.c_map + 12). intros [x u] _. pose proof (T_make_le x u). lia.
  Qed.

  (** [find] takes time [𝑂(log n)] for [n] elements. *)
  Theorem find_complexity :
    T_find x u ∈ 𝑂(N.log2 (N.of_nat (length (elems u)))) for (x, u) | wf u.
  Proof.
    apply bigO_intro with (c := 3 * M.c_map + 2 * c_loopN + 24). intros [x u] Hwf.
    pose proof (T_find_log_le x u Hwf). lia.
  Qed.

  (** [union] takes time [𝑂(log n)] for [n] elements. *)
  Theorem union_complexity :
    T_union x y u ∈ 𝑂(N.log2 (N.of_nat (length (elems u)))) for (x, y, u) | wf u.
  Proof.
    apply bigO_intro with (c := 13 * M.c_map + 4 * c_loopN + 76). intros [[x y] u] Hwf.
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
Example union_raises_rank : U.rk abcd ka = 2%N /\ top abcd = 2%N.
Proof.
  split; reflexivity.
Qed.

(** Union by rank links the root of the lower rank under the other, whichever the order of
    the arguments.  In [ab], [ka] has rank 1 and [kc] rank 0, so [kc] goes under [ka] and the
    rank of [ka] stays 1. *)
Example union_links_lower_rank :
  SmallMap.get kc (parent (U.union ka kc ab)) = Some ka /\
  SmallMap.get kc (parent (U.union kc ka ab)) = Some ka /\
  U.rk (U.union kc ka ab) ka = 1%N.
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

(** A find costs 78 steps here, within the bound [(3 * c_map + 2 * c_loopN + 24) * (log2 n + 1)]
    with [c_map = 12], [c_loopN = 8] and [n = 4] elements. *)
Example find_time : U.T_find kd abcd = 78%N.
Proof.
  vm_compute. reflexivity.
Qed.

Example find_within_bound :
  (U.T_find kd abcd <=
    (3 * SmallMap.c_map + 2 * c_loopN + 24) * (N.log2 4 + 1))%N.
Proof.
  vm_compute. discriminate.
Qed.

TimeAudit U.find U.union.
