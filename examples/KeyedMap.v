(** * Maps over abstract keys

    Code that is generic over a module gets its bounds from the module's signature.
    - A signature has a functional layer, the operations and their laws, and a time layer.
    - The time layer declares, for each operation, its time function, a named constant and a
      contract that bounds the time function with that constant.
    - Every implementation proves the contracts for its own constant.
    - A client functor can use only the contracts, so its bounds hold for every
      implementation.
    - [TrieMap] implements [MAP] on the trie of Trie.v, for any [KEY].  [SumValues] is a
      client functor over [MAP].

    For example, [NSum.sum_values [0; 2; 5] m] adds the values that [m] holds at the keys
    0, 2 and 5.  Its time is linear in the lengths of the encoded keys, with a factor in the bit
    length of the sum, because each addition costs its bit length.

    Builds on: Time Tactics Std Trie *)

From Stdlib Require Import List PArith NArith Lia.
From Argent Require Import Time Tactics Std.
From Argent.Examples Require Trie.
Import List.ListNotations.

(** * Signatures *)

(** A key type with an injective encoding into [positive]. *)
Module Type KEY.
  Parameter t : Type.
  Parameter encode : t -> positive.
  Parameter encode_inj : forall a b, encode a = encode b -> a = b.
  (** The time layer: [encode k] takes at most [c_encode * (b + 1)] steps, where [b] is the
      bit length of [encode k]. *)
  Parameter T_encode : t -> N.
  Parameter c_encode : N.
  Parameter T_encode_le :
    forall k, (T_encode k <= c_encode * (N.of_nat (Pos.size_nat (encode k)) + 1))%N.
End KEY.

(** Finite maps from [K.t] to values. *)
Module Type MAP.
  Declare Module K : KEY.
  Parameter t : Type -> Type.
  Parameter empty : forall {A : Type}, t A.
  Parameter get : forall {A : Type}, K.t -> t A -> option A.
  Parameter set : forall {A : Type}, K.t -> A -> t A -> t A.
  Parameter get_empty : forall A k, get k (@empty A) = None.
  Parameter get_set_same : forall A k (v : A) m, get k (set k v m) = Some v.
  Parameter get_set_other : forall A k k' (v : A) m, k <> k' -> get k' (set k v m) = get k' m.
  (** The time layer: [get k m] and [set k v m] take at most [c_map * (b + 1)] steps, where
      [b] is the bit length of [K.encode k].  [T_get] and [T_set] are the names that [TimeFun]
      looks for, so a client's [TimeFun] charges a call of [M.get] with [M.T_get]. *)
  Parameter T_get : forall {A : Type}, K.t -> t A -> N.
  Parameter T_set : forall {A : Type}, K.t -> A -> t A -> N.
  Parameter c_map : N.
  Parameter T_get_le :
    forall A k (m : t A), (T_get k m <= c_map * (N.of_nat (Pos.size_nat (K.encode k)) + 1))%N.
  Parameter T_set_le :
    forall A k (v : A) m,
      (T_set k v m <= c_map * (N.of_nat (Pos.size_nat (K.encode k)) + 1))%N.
End MAP.

(** * A map on tries *)

Module TrieMap (K0 : KEY) <: MAP with Module K := K0.
  Module K := K0.

  Definition t : Type -> Type := Trie.t.

  Definition empty {A : Type} : t A := Trie.Leaf.

  Definition get {A : Type} (k : K.t) (m : t A) : option A := Trie.get (K.encode k) m.

  Definition set {A : Type} (k : K.t) (v : A) (m : t A) : t A := Trie.set (K.encode k) v m.

  (** [T_get k m = 1 + K.T_encode k + Trie.T_get (K.encode k) m]: one step for the call, the
      encoding of the key, and the trie lookup.  [T_set] has the same shape. *)
  TimeFun get set.

  Lemma get_empty A k : get k (@empty A) = None.
  Proof.
    apply Trie.get_leaf.
  Qed.

  Lemma get_set_same A k (v : A) m : get k (set k v m) = Some v.
  Proof.
    apply Trie.get_set_same.
  Qed.

  Lemma get_set_other A k k' (v : A) m : k <> k' -> get k' (set k v m) = get k' m.
  Proof.
    intros Hne. apply Trie.get_set_other. intros Heq. apply Hne, K.encode_inj, Heq.
  Qed.

  (** The encoding pays [K.c_encode] per bit, and the trie pays 1 per bit, plus 1 for the
      call of [get] or [set]. *)
  Definition c_map : N := (K.c_encode + 2)%N.

  (** [time_step] adds the contract [K.T_encode_le] and the trie bound [Trie.T_get_le], and
      the arithmetic gives the constant [c_map]. *)
  Lemma T_get_le A k (m : t A) :
    (T_get k m <= c_map * (N.of_nat (Pos.size_nat (K.encode k)) + 1))%N.
  Proof.
    unfold c_map. time_step.
  Qed.

  Lemma T_set_le A k (v : A) m :
    (T_set k v m <= c_map * (N.of_nat (Pos.size_nat (K.encode k)) + 1))%N.
  Proof.
    unfold c_map. time_step.
  Qed.
End TrieMap.

(** * Binary-number keys *)

(** [N.succ n] is the positive number [N.succ_pos n]. *)
Lemma succ_as_pos (n : N) : N.succ n = N.pos (N.succ_pos n).
Proof.
  destruct n; reflexivity.
Qed.

Module NKey <: KEY.
  Definition t : Type := N.

  (** The key [n] is encoded as [n + 1].  Its bit length is the bit length of [n + 1], so the
      encoding takes one step per bit. *)
  Definition encode (n : t) : positive := N.succ_pos n.

  TimeFun encode.

  Lemma encode_inj a b : encode a = encode b -> a = b.
  Proof.
    unfold encode. intros Heq. apply N.succ_inj. rewrite !succ_as_pos, Heq. reflexivity.
  Qed.

  (** The call costs 1, and [N.succ_pos] costs its bit length plus 1.  The bit length of [n] is
      at most that of [n + 1], so the total is at most [size + 2], within twice [size + 1]. *)
  Definition c_encode : N := 2%N.

  Lemma T_encode_le k : (T_encode k <= c_encode * (N.of_nat (Pos.size_nat (encode k)) + 1))%N.
  Proof.
    unfold c_encode. pose proof (N.T_succ_pos_le k) as Hsucc.
    assert (Hsize : (N.size_nat k <= Pos.size_nat (encode k))%nat).
    { pose proof (N.size_nat_mono k (N.succ k) (N.le_succ_diag_r k)) as Hmono.
      rewrite succ_as_pos in Hmono. exact Hmono. }
    time_unfold @T_encode. lia.
  Qed.
End NKey.

Module NMap := TrieMap NKey.

(** * A client of the signature *)

Module SumValues (M : MAP).

  (** The sum of the values held at the keys [ks]. *)
  Fixpoint sum_values (ks : list M.K.t) (m : M.t N) : N :=
    match ks with
    | [] => 0%N
    | k :: r =>
      match M.get k m with
      | Some v => N.add v (sum_values r m)
      | None => sum_values r m
      end
    end.

  (** [M.get] has no body here, because [M] is a functor parameter.  [TimeFun] charges a call
      of [M.get] with the time function that the signature declares, [M.T_get]. *)
  TimeFun sum_values.

  (** The total bit length of the encoded keys, each plus one. *)
  Fixpoint key_work (ks : list M.K.t) : nat :=
    match ks with
    | [] => 0
    | k :: r => Pos.size_nat (M.K.encode k) + 1 + key_work r
    end.

  (** For a bound [B] on the sum, each key costs one call, the lookup, and an addition of two
      numbers that are at most [B], so at most [2 * size B + 1].  The proof uses only the
      contract [M.T_get_le], so it holds for every implementation of [MAP]. *)
  Lemma T_sum_values_bound (ks : list M.K.t) (m : M.t N) (B : N) :
    (sum_values ks m <= B)%N ->
    (T_sum_values ks m <=
     (M.c_map + 2 * N.of_nat (N.size_nat B) + 2) * N.of_nat (key_work ks) + 1)%N.
  Proof.
    induction ks as [| k r IH]; intros HB; time_unfold @T_sum_values;
      cbn [key_work sum_values] in *; [lia |].
    pose proof (M.T_get_le N k m) as Hget.
    destruct (M.get k m) as [v |].
    - pose proof (N.T_add_le v (sum_values r m)) as Hadd.
      pose proof (N.size_nat_mono v B ltac:(lia)) as Hv.
      pose proof (N.size_nat_mono (sum_values r m) B ltac:(lia)) as Hr.
      pose proof (IH ltac:(lia)) as Hrest.
      rewrite Nat2N.inj_add in *. nia.
    - pose proof (IH HB) as Hrest. rewrite Nat2N.inj_add in *. nia.
  Qed.

  (** The time of [sum_values] is linear in the lengths of the encoded keys, with a factor that
      grows with the bit length of the sum, because each addition costs its bit length. *)
  Theorem T_sum_values_le (ks : list M.K.t) (m : M.t N) :
    (T_sum_values ks m <=
     (M.c_map + 2 * N.of_nat (N.size_nat (sum_values ks m)) + 2) * N.of_nat (key_work ks) + 1)%N.
  Proof.
    apply T_sum_values_bound. lia.
  Qed.

End SumValues.

Module NSum := SumValues NMap.

Example n_sum_runs :
  NSum.sum_values [0%N; 2%N; 5%N] (NMap.set 2%N 10%N (NMap.set 0%N 1%N NMap.empty)) = 11%N :=
  eq_refl.
