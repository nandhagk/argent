(** * Time functions of the standard library

    Code that calls the standard library needs the time functions of its callees.
    - [TimeFun] derives them for the common functions on booleans, pairs, lists, [nat],
      [positive], [N] and [Z], and for the well-founded recursors [Fix_F], [Fix], [Acc_rect]
      and [well_founded_induction_type].
    - Bounds for the common functions, and a potential lemma for each recursor.
    - [sum_N] adds a cost over the members of a list.  The bounds [T_g_sum_le] and [T_g_inv_le]
      of the list combinators give each element its own budget, and the [inv] forms carry an
      invariant on the accumulator.
    - The functions that client code calls most are registered with their bounds: [Bool.eqb],
      [Nat.max], [Nat.sub], [Nat.ltb], [Nat.pow], [Nat.pred], [Nat.iter], [nat_rect], [Pos.size],
      [Pos.of_succ_nat], [Pos.max], [N.mul], [N.max], [N.size], [N.of_nat], [Z.lnot], [Z.log2],
      [flat_map], [find], [concat] and [nth].
    - A time function lives in a module with the same last name as the module of its constant,
      because [TimeFun] looks for it there: [Datatypes.T_length], [List.T_rev], [Nat.T_add],
      [Pos.T_add], [N.T_add], [Z.T_add], [Wf.T_Fix].
    - A bound on [T_g] is named [T_g_le] and sits next to [T_g], so [time_pose] and
      [time_step] use it without registration.
    - Bounds are in the size of the arguments: the length of a list, or the bit length of a
      number ([Pos.size_nat], [N.size_nat], [Z.size_nat]).  These sizes are the reference for
      cost statements and proofs.  Code does not compute them, because they count in unary.
    - Times and bounds have type [N].  A size has type [nat] and enters a bound as [N.of_nat]
      of the size.  [N_scope] is open, and statements about sizes alone are marked [%nat].
    - No native numbers: [nat] arithmetic is unary, and each recursive call of binary
      arithmetic handles one bit.  Addition is linear in the number of bits; multiplication
      and division are quadratic.

    For example, [List.T_rev_le] says that reversing a list takes quadratic time:
    [List.T_rev l <= (N.of_nat (length l) + 1) * (N.of_nat (length l) + 1)].

    Builds on: Time Tactics *)

From Stdlib Require Import List Lia PArith NArith ZArith.
From Argent Require Import Time Tactics.
Import List.ListNotations.

Local Open Scope N_scope.

(** * Sums over lists

    The bound of a loop over a list is the sum of the bounds of its elements.  [sum_N f l] is
    that sum, with the algebra that the bounds of the list combinators use. *)

Fixpoint sum_N {X : Type} (f : X -> N) (l : list X) : N :=
  match l with
  | [] => 0
  | x :: l' => f x + sum_N f l'
  end.

(** A constant summand is counted once for each element. *)
Lemma sum_N_const {X : Type} (k : N) (l : list X) :
  sum_N (fun _ => k) l = k * N.of_nat (length l).
Proof.
  induction l as [| x l IH]; cbn [sum_N length]; [| rewrite IH, Nat2N.inj_succ]; lia.
Qed.

(** A pointwise bound on the members of [l] bounds the sums over [l]. *)
Lemma sum_N_le {X : Type} (f g : X -> N) (l : list X) :
  (forall x, In x l -> f x <= g x) -> sum_N f l <= sum_N g l.
Proof.
  intros Hfg. induction l as [| x l IH]; cbn [sum_N]; [lia |].
  pose proof (Hfg x (or_introl eq_refl)).
  pose proof (IH (fun y Hy => Hfg y (or_intror Hy))). lia.
Qed.

(** The sum of a pointwise sum is the sum of the sums. *)
Lemma sum_N_add {X : Type} (f g : X -> N) (l : list X) :
  sum_N (fun x => f x + g x) l = sum_N f l + sum_N g l.
Proof.
  induction l as [| x l IH]; cbn [sum_N]; [| rewrite IH]; lia.
Qed.

(** A constant factor passes through the sum. *)
Lemma sum_N_scale {X : Type} (k : N) (f : X -> N) (l : list X) :
  sum_N (fun x => k * f x) l = k * sum_N f l.
Proof.
  induction l as [| x l IH]; cbn [sum_N]; [| rewrite IH]; nia.
Qed.

(** The sum over an append is the sum over the two parts. *)
Lemma sum_N_app {X : Type} (f : X -> N) (l m : list X) :
  sum_N f (l ++ m) = sum_N f l + sum_N f m.
Proof.
  induction l as [| x l IH]; cbn [sum_N app]; [| rewrite IH]; lia.
Qed.

(** * Booleans, pairs and lists of the prelude

    These functions are defined in the module [Datatypes] of the prelude, so their time
    functions live in a module named [Datatypes]. *)

Module Datatypes.

TimeFun andb orb negb fst snd CompOpp length app.

Lemma T_andb_le (a b : bool) : T_andb a b <= 1.
Proof.
  time_step.
Qed.

Lemma T_orb_le (a b : bool) : T_orb a b <= 1.
Proof.
  time_step.
Qed.

Lemma T_negb_le (a : bool) : T_negb a <= 1.
Proof.
  time_step.
Qed.

Lemma T_fst_le {A B : Type} (p : A * B) : T_fst p <= 1.
Proof.
  time_step.
Qed.

Lemma T_snd_le {A B : Type} (p : A * B) : T_snd p <= 1.
Proof.
  time_step.
Qed.

Lemma T_CompOpp_le (c : comparison) : T_CompOpp c <= 1.
Proof.
  time_step.
Qed.

Lemma T_length_le {A : Type} (l : list A) : T_length l <= N.of_nat (length l) + 1.
Proof.
  induction l as [| x l IH]; time_step.
Qed.

Lemma T_app_le {A : Type} (l m : list A) : T_app l m <= N.of_nat (length l) + 1.
Proof.
  induction l as [| x l IH]; time_step.
Qed.


TimeFun nat_rect.

(** When every step costs at most [k], [nat_rect] over [n] costs at most [k + 1] per step, plus
    1. *)
Lemma T_nat_rect_le {P : nat -> Type} (base : P 0%nat) (go : forall m, P m -> P (S m))
    (T_go : forall m, P m -> N) (k : N) (n : nat) :
  (forall m x, T_go m x <= k) -> T_nat_rect P base go T_go n <= (k + 1) * N.of_nat n + 1.
Proof.
  intros Hgo. induction n as [| n IH]; time_unfold T_nat_rect; [lia |].
  pose proof (Hgo n (nat_rect P base go n)). rewrite Nat2N.inj_succ. nia.
Qed.
End Datatypes.

(** [Bool.eqb] is defined in the module [Bool] of the standard library, so its time function
    lives in a module named [Bool]. *)
Module Bool.

TimeFun Bool.eqb.

Lemma T_eqb_le (a b : bool) : T_eqb a b <= 1.
Proof.
  time_step.
Qed.

End Bool.

(** [map] is defined in the module [ListDef] of the standard library, so its time function lives
    in a module named [ListDef]. *)
Module ListDef.

TimeFun map.

(** When every call of [f] costs at most [k], [map f l] costs at most [k + 1] per element of
    [l], plus 1. *)
Lemma T_map_le {A B : Type} (f : A -> B) (T_f : A -> N) (k : N) (l : list A) :
  (forall a, T_f a <= k) -> T_map f T_f l <= (k + 1) * N.of_nat (length l) + 1.
Proof.
  intros Hf. induction l as [| x l IH]; time_step.
Qed.

(** With an invariant [Inv] on the elements and a budget per element, [map f l] costs 1 per
    element and the sum of the budgets, plus 1. *)
Lemma T_map_inv_le {A B : Type} (f : A -> B) (T_f : A -> N) (Inv : A -> Prop) (budget : A -> N)
    (l : list A) :
  (forall x, In x l -> Inv x) -> (forall x, In x l -> Inv x -> T_f x <= budget x) ->
  T_map f T_f l <= N.of_nat (length l) + sum_N budget l + 1.
Proof.
  intros HInv Hf. induction l as [| x l IH]; time_unfold @T_map; cbn [length sum_N]; [lia |].
  pose proof (Hf x (or_introl eq_refl) (HInv x (or_introl eq_refl))).
  pose proof (IH (fun y Hy => HInv y (or_intror Hy)) (fun y Hy => Hf y (or_intror Hy))).
  rewrite Nat2N.inj_succ. lia.
Qed.

(** With a budget per element, [map f l] costs 1 per element and the sum of the budgets, plus
    1. *)
Lemma T_map_sum_le {A B : Type} (f : A -> B) (T_f : A -> N) (budget : A -> N) (l : list A) :
  (forall x, In x l -> T_f x <= budget x) ->
  T_map f T_f l <= N.of_nat (length l) + sum_N budget l + 1.
Proof.
  intros Hf. apply (T_map_inv_le f T_f (fun _ => True)); auto.
Qed.


TimeFun List.nth.

Lemma T_nth_le {A : Type} (n : nat) (l : list A) (d : A) : T_nth n l d <= N.of_nat n + 1.
Proof.
  revert l. induction n as [| n IH]; intros [| x l]; time_step.
Qed.
End ListDef.

(** * Lists

    The bounds are linear in the length of the list, or in the index for [nth_error], except
    for [rev], which is quadratic because it appends each element at the end of the reversed
    tail.  A function argument [f] comes with its companion [T_f], and the bounds assume that
    every call of [f] costs at most [k]. *)

Module List.

TimeFun rev_append rev filter fold_left fold_right existsb forallb nth_error combine.

Lemma T_rev_append_le {A : Type} (l m : list A) : T_rev_append l m <= N.of_nat (length l) + 1.
Proof.
  revert m. induction l as [| x l IH]; intros m; time_step.
Qed.

Lemma T_rev_le {A : Type} (l : list A) :
  T_rev l <= (N.of_nat (length l) + 1) * (N.of_nat (length l) + 1).
Proof.
  induction l as [| x l IH]; time_step.
  rewrite length_rev in *. nia.
Qed.

Lemma T_filter_le {A : Type} (f : A -> bool) (T_f : A -> N) (k : N) (l : list A) :
  (forall a, T_f a <= k) -> T_filter f T_f l <= (k + 1) * N.of_nat (length l) + 1.
Proof.
  intros Hf. induction l as [| x l IH]; time_step.
Qed.

(** With an invariant [Inv] on the elements and a budget per element, [filter f l] costs 1 per
    element and the sum of the budgets, plus 1. *)
Lemma T_filter_inv_le {A : Type} (f : A -> bool) (T_f : A -> N) (Inv : A -> Prop)
    (budget : A -> N) (l : list A) :
  (forall x, In x l -> Inv x) -> (forall x, In x l -> Inv x -> T_f x <= budget x) ->
  T_filter f T_f l <= N.of_nat (length l) + sum_N budget l + 1.
Proof.
  intros HInv Hf. induction l as [| x l IH]; time_unfold @T_filter; cbn [length sum_N];
    [lia |].
  pose proof (Hf x (or_introl eq_refl) (HInv x (or_introl eq_refl))).
  pose proof (IH (fun y Hy => HInv y (or_intror Hy)) (fun y Hy => Hf y (or_intror Hy))).
  rewrite Nat2N.inj_succ. destruct (f x); lia.
Qed.

(** With a budget per element, [filter f l] costs 1 per element and the sum of the budgets,
    plus 1. *)
Lemma T_filter_sum_le {A : Type} (f : A -> bool) (T_f : A -> N) (budget : A -> N)
    (l : list A) :
  (forall x, In x l -> T_f x <= budget x) ->
  T_filter f T_f l <= N.of_nat (length l) + sum_N budget l + 1.
Proof.
  intros Hf. apply (T_filter_inv_le f T_f (fun _ => True)); auto.
Qed.

Lemma T_fold_left_le {A B : Type} (f : A -> B -> A) (T_f : A -> B -> N) (k : N)
    (l : list B) (a : A) :
  (forall a b, T_f a b <= k) -> T_fold_left f T_f l a <= (k + 1) * N.of_nat (length l) + 1.
Proof.
  intros Hf. revert a. induction l as [| x l IH]; intros a; time_step.
Qed.

Lemma T_fold_right_le {A B : Type} (f : B -> A -> A) (T_f : B -> A -> N) (k : N)
    (a : A) (l : list B) :
  (forall b a, T_f b a <= k) -> T_fold_right f T_f a l <= (k + 1) * N.of_nat (length l) + 1.
Proof.
  intros Hf. induction l as [| x l IH]; time_step.
Qed.

(** The accumulator of [fold_left f l a] keeps [Inv] when every step does, and the fold costs 1
    per element and the sum of the budgets, plus 1, when each step [f st x] on a member [x]
    from an accumulator that satisfies [Inv] costs at most [budget x]. *)
Lemma T_fold_left_inv_le {A B : Type} (f : A -> B -> A) (T_f : A -> B -> N) (Inv : A -> Prop)
    (budget : B -> N) (l : list B) (a : A) :
  Inv a ->
  (forall st x, Inv st -> In x l -> Inv (f st x) /\ T_f st x <= budget x) ->
  Inv (fold_left f l a) /\
  T_fold_left f T_f l a <= N.of_nat (length l) + sum_N budget l + 1.
Proof.
  revert a. induction l as [| x l IH]; intros a Ha Hstep; cbn [fold_left length sum_N];
    time_unfold @T_fold_left; [split; [exact Ha | lia] |].
  destruct (Hstep a x Ha (or_introl eq_refl)) as [Ha1 Hx].
  destruct (IH (f a x) Ha1 (fun st y Hst Hy => Hstep st y Hst (or_intror Hy))) as [Hinv Ht].
  rewrite Nat2N.inj_succ. split; [exact Hinv | lia].
Qed.

(** With a budget per element, [fold_left f l a] costs 1 per element and the sum of the
    budgets, plus 1. *)
Lemma T_fold_left_sum_le {A B : Type} (f : A -> B -> A) (T_f : A -> B -> N) (budget : B -> N)
    (l : list B) (a : A) :
  (forall x, In x l -> forall st, T_f st x <= budget x) ->
  T_fold_left f T_f l a <= N.of_nat (length l) + sum_N budget l + 1.
Proof.
  intros Hf. refine (proj2 (T_fold_left_inv_le f T_f (fun _ => True) budget l a I _)).
  intros st x _ Hx. split; [exact I | exact (Hf x Hx st)].
Qed.

(** The result of [fold_right f a l] keeps [Inv] when every step does, and the fold costs 1 per
    element and the sum of the budgets, plus 1, when each step [f x st] on a member [x] from
    an accumulator that satisfies [Inv] costs at most [budget x]. *)
Lemma T_fold_right_inv_le {A B : Type} (f : B -> A -> A) (T_f : B -> A -> N) (Inv : A -> Prop)
    (budget : B -> N) (a : A) (l : list B) :
  Inv a ->
  (forall x st, In x l -> Inv st -> Inv (f x st) /\ T_f x st <= budget x) ->
  Inv (fold_right f a l) /\
  T_fold_right f T_f a l <= N.of_nat (length l) + sum_N budget l + 1.
Proof.
  intros Ha. induction l as [| x l IH]; intros Hstep; cbn [fold_right length sum_N];
    time_unfold @T_fold_right; [split; [exact Ha | lia] |].
  destruct (IH (fun y st Hy => Hstep y st (or_intror Hy))) as [Hinv Ht].
  destruct (Hstep x _ (or_introl eq_refl) Hinv) as [Hinv1 Hx].
  rewrite Nat2N.inj_succ. split; [exact Hinv1 | lia].
Qed.

(** With a budget per element, [fold_right f a l] costs 1 per element and the sum of the
    budgets, plus 1. *)
Lemma T_fold_right_sum_le {A B : Type} (f : B -> A -> A) (T_f : B -> A -> N) (budget : B -> N)
    (a : A) (l : list B) :
  (forall x, In x l -> forall st, T_f x st <= budget x) ->
  T_fold_right f T_f a l <= N.of_nat (length l) + sum_N budget l + 1.
Proof.
  intros Hf. refine (proj2 (T_fold_right_inv_le f T_f (fun _ => True) budget a l I _)).
  intros x st Hx _. split; [exact I | exact (Hf x Hx st)].
Qed.

Lemma T_existsb_le {A : Type} (f : A -> bool) (T_f : A -> N) (k : N) (l : list A) :
  (forall a, T_f a <= k) -> T_existsb f T_f l <= (k + 2) * N.of_nat (length l) + 1.
Proof.
  intros Hf. induction l as [| x l IH]; time_step.
Qed.

Lemma T_forallb_le {A : Type} (f : A -> bool) (T_f : A -> N) (k : N) (l : list A) :
  (forall a, T_f a <= k) -> T_forallb f T_f l <= (k + 2) * N.of_nat (length l) + 1.
Proof.
  intros Hf. induction l as [| x l IH]; time_step.
Qed.

Lemma T_nth_error_le {A : Type} (l : list A) (n : nat) : T_nth_error l n <= N.of_nat n + 1.
Proof.
  revert l. induction n as [| n IH]; intros [| x l]; time_step.
Qed.

Lemma T_combine_le {A B : Type} (l : list A) (m : list B) :
  T_combine l m <= N.of_nat (length l) + 1.
Proof.
  revert m. induction l as [| x l IH]; intros [| y m]; time_step.
Qed.


TimeFun flat_map find concat.

(** When every call of [f] costs at most [k] and returns a list of at most [L] elements,
    [flat_map f l] costs at most [k + L + 2] per element of [l], plus 1. *)
Lemma T_flat_map_le {A B : Type} (f : A -> list B) (T_f : A -> N) (k : N) (L : nat) (l : list A) :
  (forall a, T_f a <= k) -> (forall a, (length (f a) <= L)%nat) ->
  T_flat_map f T_f l <= (k + N.of_nat L + 2) * N.of_nat (length l) + 1.
Proof.
  intros Hf HL. induction l as [| x l IH]; time_unfold @T_flat_map; cbn [length]; [lia |].
  pose proof (Hf x). pose proof (HL x). pose proof (Datatypes.T_app_le (f x) (flat_map f l)).
  assert (N.of_nat (length (f x)) <= N.of_nat L) by lia. rewrite Nat2N.inj_succ. nia.
Qed.

Lemma T_find_le {A : Type} (f : A -> bool) (T_f : A -> N) (k : N) (l : list A) :
  (forall a, T_f a <= k) -> T_find f T_f l <= (k + 1) * N.of_nat (length l) + 1.
Proof.
  intros Hf. induction l as [| x l IH]; time_unfold @T_find; cbn [length]; [lia |].
  pose proof (Hf x). rewrite Nat2N.inj_succ. destruct (f x); nia.
Qed.

(** [concat] appends each list to the concatenation of the rest, so it costs the sum of the
    lengths of the lists, plus 2 per list, plus 1. *)
Lemma T_concat_le {A : Type} (ll : list (list A)) :
  T_concat ll <=
  2 * N.of_nat (length ll) + sum_N (fun l => N.of_nat (length l)) ll + 1.
Proof.
  induction ll as [| x ll IH]; time_unfold @T_concat; cbn [length sum_N]; [lia |].
  pose proof (Datatypes.T_app_le x (concat ll)). rewrite Nat2N.inj_succ. lia.
Qed.
End List.

(** * Unary natural numbers

    [nat] is unary, so [Nat.add n m] takes at most [n + 1] steps, and [Nat.mul n m] at most
    [(n + 1) * (m + 2)]. *)

Module Nat.

TimeFun Nat.add Nat.mul Nat.eqb Nat.leb.

Lemma T_add_le (n m : nat) : T_add n m <= N.of_nat n + 1.
Proof.
  induction n as [| n IH]; time_step.
Qed.

Lemma T_mul_le (n m : nat) : T_mul n m <= (N.of_nat n + 1) * (N.of_nat m + 2).
Proof.
  induction n as [| n IH]; time_step.
Qed.

Lemma T_eqb_le (n m : nat) : T_eqb n m <= N.of_nat n + 1.
Proof.
  revert m. induction n as [| n IH]; intros [| m]; time_step.
Qed.

Lemma T_leb_le (n m : nat) : T_leb n m <= N.of_nat n + 1.
Proof.
  revert m. induction n as [| n IH]; intros [| m]; time_step.
Qed.


(** * Registered functions of the standard library *)

TimeFun Nat.max Nat.sub Nat.ltb Nat.pow Nat.pred Nat.iter.

Lemma T_max_le (n m : nat) : T_max n m <= N.of_nat n + 1.
Proof.
  revert m. induction n as [| n IH]; intros [| m]; time_step.
Qed.

Lemma T_sub_le (n m : nat) : T_sub n m <= N.of_nat n + 1.
Proof.
  revert m. induction n as [| n IH]; intros [| m]; time_step.
Qed.

Lemma T_ltb_le (n m : nat) : T_ltb n m <= N.of_nat n + 3.
Proof.
  pose proof (T_leb_le (S n) m). time_unfold T_ltb. rewrite Nat2N.inj_succ in *. lia.
Qed.

Lemma T_pred_le (n : nat) : T_pred n <= 1.
Proof.
  time_step.
Qed.

(** [Nat.pow n m] multiplies [n] into the power of the exponent below, so its time depends on
    the size of the powers.  When every power [n ^ j] with [j <= m] is at most [B], it takes at
    most [N.of_nat (m + 1) * ((n + 1) * (B + 2) + 1)]. *)
Lemma T_pow_le (n m B : nat) :
  (forall j, (j <= m)%nat -> (n ^ j <= B)%nat) ->
  T_pow n m <= N.of_nat m * ((N.of_nat n + 1) * (N.of_nat B + 2) + 1) + 1.
Proof.
  intros HB. induction m as [| m IH]; time_unfold T_pow; [lia |].
  pose proof (IH (fun j Hj => HB j (Nat.le_trans _ _ _ Hj (Nat.le_succ_diag_r m)))).
  pose proof (T_mul_le n (n ^ m)). pose proof (HB m (Nat.le_succ_diag_r m)).
  rewrite Nat2N.inj_succ.
  assert (N.of_nat (n ^ m) <= N.of_nat B) by lia. nia.
Qed.

Lemma T_iter_le {A : Type} (n : nat) (f : A -> A) (T_f : A -> N) (k : N) (x : A) :
  (forall y, T_f y <= k) -> T_iter n f T_f x <= (k + 2) * N.of_nat n + 2.
Proof.
  intros Hf. time_unfold T_iter.
  pose proof (Datatypes.T_nat_rect_le x (fun _ => f) (fun _ y => 1 + T_f y) (k + 1) n).
  assert ((forall (m : nat) (y : A), (1 + T_f y <= k + 1))) by (intros m y; pose proof (Hf y); lia).
  specialize (H H0). nia.
Qed.
End Nat.

(** * Binary positive numbers

    Most bounds are linear in the bit length [Pos.size_nat p] of an argument, because each
    recursive call handles one bit.  [Pos.mul] and [Pos.gcd] are quadratic, and [Pos.iter f x n]
    is linear in the value of [n]. *)

Module Pos.

TimeFun Pos.succ Pos.add Pos.pred_double Pos.pred_N Pos.eqb Pos.compare_cont Pos.compare
  Pos.leb Pos.ltb Pos.size_nat Pos.mul Pos.double_mask Pos.succ_double_mask
  Pos.double_pred_mask Pos.sub_mask Pos.sub Pos.Ndouble Pos.Nsucc_double Pos.land Pos.lor
  Pos.lxor Pos.ldiff Pos.iter Pos.div2 Pos.div2_up Pos.pred Pos.gcdn Pos.gcd Pos.shiftl.

Lemma T_succ_le (p : positive) : T_succ p <= N.of_nat (Pos.size_nat p).
Proof.
  induction p as [p IH | p IH |]; time_step.
Qed.

(** [Pos.add] and [Pos.add_carry] are one mutual block, so their bounds are proved together. *)
Lemma T_add_carry_both (p q : positive) :
  T_add p q <= N.of_nat (Pos.size_nat p + Pos.size_nat q) /\
  T_add_carry p q <= N.of_nat (Pos.size_nat p + Pos.size_nat q).
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |];
    time_unfold T_add; time_unfold T_add_carry; cbn [Pos.size_nat]; try specialize (IH q);
    try pose proof (T_succ_le p); try pose proof (T_succ_le q); lia.
Qed.

Lemma T_add_le (p q : positive) : T_add p q <= N.of_nat (Pos.size_nat p + Pos.size_nat q).
Proof.
  exact (proj1 (T_add_carry_both p q)).
Qed.

Lemma T_add_carry_le (p q : positive) :
  T_add_carry p q <= N.of_nat (Pos.size_nat p + Pos.size_nat q).
Proof.
  exact (proj2 (T_add_carry_both p q)).
Qed.

Lemma T_pred_double_le (p : positive) : T_pred_double p <= N.of_nat (Pos.size_nat p).
Proof.
  induction p as [p IH | p IH |]; time_step.
Qed.

Lemma T_eqb_le (p q : positive) : T_eqb p q <= N.of_nat (Pos.size_nat p).
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |]; time_step.
Qed.

Lemma T_compare_cont_le (r : comparison) (p q : positive) :
  T_compare_cont r p q <= N.of_nat (Pos.size_nat p).
Proof.
  revert q r. induction p as [p IH | p IH |]; intros [q | q |] r; time_step.
Qed.

Lemma T_compare_le (p q : positive) : T_compare p q <= N.of_nat (Pos.size_nat p) + 1.
Proof.
  time_step.
Qed.

Lemma T_size_nat_le (p : positive) : T_size_nat p <= N.of_nat (Pos.size_nat p).
Proof.
  induction p as [p IH | p IH |]; time_step.
Qed.

(** [Pos.size_nat p] is the bit length of [p]: [p] is below [2 ^ Pos.size_nat p], and it is the
    least such exponent. *)
Lemma size_nat_upper (p : positive) : (Pos.to_nat p < 2 ^ Pos.size_nat p)%nat.
Proof.
  induction p as [p IH | p IH |]; cbn [Pos.size_nat Nat.pow];
    rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO, ?Pos2Nat.inj_1; lia.
Qed.

Lemma size_nat_least (p : positive) (k : nat) :
  (Pos.to_nat p < 2 ^ k -> Pos.size_nat p <= k)%nat.
Proof.
  revert k. induction p as [p IH | p IH |]; intros [| k] Hlt; cbn [Pos.size_nat Nat.pow] in *;
    rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO, ?Pos2Nat.inj_1 in Hlt;
    try pose proof (Pos2Nat.is_pos p); try lia.
  - specialize (IH k). lia.
  - specialize (IH k). lia.
Qed.

Lemma size_nat_mul (p q : positive) :
  (Pos.size_nat (p * q) <= Pos.size_nat p + Pos.size_nat q)%nat.
Proof.
  apply size_nat_least. rewrite Pos2Nat.inj_mul, Nat.pow_add_r.
  pose proof (size_nat_upper p). pose proof (size_nat_upper q). nia.
Qed.

Lemma T_mul_le (p q : positive) :
  T_mul p q <=
  N.of_nat (Pos.size_nat p) * (N.of_nat (Pos.size_nat p) + 2 * N.of_nat (Pos.size_nat q) + 2).
Proof.
  induction p as [p IH | p IH |]; time_unfold T_mul; cbn [Pos.size_nat].
  - pose proof (T_add_le q (p * q)~0). pose proof (size_nat_mul p q).
    cbn [Pos.size_nat] in *. nia.
  - nia.
  - lia.
Qed.


Lemma size_nat_pos (p : positive) : (1 <= Pos.size_nat p)%nat.
Proof.
  destruct p; cbn [Pos.size_nat]; lia.
Qed.

Lemma T_pred_N_le (p : positive) : T_pred_N p <= N.of_nat (Pos.size_nat p) + 1.
Proof.
  destruct p; time_step.
Qed.

Lemma T_div2_le (p : positive) : T_div2 p <= 1.
Proof.
  time_step.
Qed.

Lemma T_div2_up_le (p : positive) : T_div2_up p <= N.of_nat (Pos.size_nat p) + 1.
Proof.
  destruct p; time_step.
Qed.

(** * Bitwise operations *)

Lemma T_land_le (p q : positive) : T_land p q <= 2 * N.of_nat (Pos.size_nat p).
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |]; time_step.
Qed.

Lemma T_lor_le (p q : positive) : T_lor p q <= N.of_nat (Pos.size_nat p).
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |]; time_step.
Qed.

Lemma T_lxor_le (p q : positive) : T_lxor p q <= 2 * N.of_nat (Pos.size_nat p).
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |]; time_step.
Qed.

Lemma T_ldiff_le (p q : positive) : T_ldiff p q <= 2 * N.of_nat (Pos.size_nat p).
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |]; time_step.
Qed.

(** * Subtraction *)

Lemma T_double_mask_le (m : Pos.mask) : T_double_mask m <= 1.
Proof.
  destruct m; time_step.
Qed.

Lemma T_succ_double_mask_le (m : Pos.mask) : T_succ_double_mask m <= 1.
Proof.
  destruct m; time_step.
Qed.

Lemma T_double_pred_mask_le (p : positive) : T_double_pred_mask p <= N.of_nat (Pos.size_nat p) + 1.
Proof.
  destruct p; time_step.
Qed.

(** [Pos.sub_mask] and [Pos.sub_mask_carry] are one mutual block, so their bounds are proved
    together. *)
Lemma T_sub_mask_both (p q : positive) :
  T_sub_mask p q <= N.of_nat (Pos.size_nat p + Pos.size_nat q) /\
  T_sub_mask_carry p q <= N.of_nat (Pos.size_nat p + Pos.size_nat q).
Proof.
  revert p. induction q as [q IH | q IH |]; intros [p | p |];
    time_unfold T_sub_mask; time_unfold T_sub_mask_carry; cbn [Pos.size_nat];
    try specialize (IH p);
    try pose proof (T_double_mask_le (Pos.sub_mask p q));
    try pose proof (T_succ_double_mask_le (Pos.sub_mask p q));
    try pose proof (T_double_mask_le (Pos.sub_mask_carry p q));
    try pose proof (T_succ_double_mask_le (Pos.sub_mask_carry p q));
    try pose proof (T_pred_double_le p); try pose proof (T_double_pred_mask_le p); lia.
Qed.

Lemma T_sub_le (p q : positive) : T_sub p q <= N.of_nat (Pos.size_nat p + Pos.size_nat q) + 1.
Proof.
  pose proof (proj1 (T_sub_mask_both p q)). time_step.
Qed.

Lemma size_nat_sub (p q : positive) : (Pos.size_nat (p - q) <= Pos.size_nat p)%nat.
Proof.
  destruct (Pos.lt_total q p) as [Hlt | [Heq | Hgt]].
  - apply Pos.size_nat_monotone, Pos.sub_decr, Hlt.
  - subst. rewrite Pos.sub_diag. apply size_nat_pos.
  - rewrite Pos.sub_le by (apply Pos.lt_le_incl, Hgt). apply size_nat_pos.
Qed.

(** * Iteration and the greatest common divisor *)

(** The strict form of [T_iter_le], which the induction needs. *)
Lemma T_iter_lt {A : Type} (f : A -> A) (T_f : A -> N) (Inv : A -> Prop) (k : N)
    (x : A) (n : positive) :
  (forall y, Inv y -> Inv (f y)) -> (forall y, Inv y -> T_f y <= k) -> Inv x ->
  T_iter f T_f x n < (k + 2) * N.pos n.
Proof.
  intros Hinv Hf. revert x. induction n as [n IH | n IH |]; intros x Hx;
    time_unfold @T_iter.
  - pose proof (Pos.iter_invariant n A f Inv Hinv x Hx) as Hx1.
    pose proof (Pos.iter_invariant n A f Inv Hinv _ Hx1) as Hx2.
    pose proof (IH x Hx). pose proof (IH _ Hx1). pose proof (Hf _ Hx2). nia.
  - pose proof (Pos.iter_invariant n A f Inv Hinv x Hx) as Hx1.
    pose proof (IH x Hx). pose proof (IH _ Hx1). nia.
  - pose proof (Hf x Hx). lia.
Qed.

(** [Pos.iter f x n] calls [f] [n] times, so its time is linear in the value of [n] when [f]
    keeps the invariant [Inv] and takes at most [k] steps on every state that satisfies it. *)
Lemma T_iter_le {A : Type} (f : A -> A) (T_f : A -> N) (Inv : A -> Prop) (k : N)
    (x : A) (n : positive) :
  (forall y, Inv y -> Inv (f y)) -> (forall y, Inv y -> T_f y <= k) -> Inv x ->
  T_iter f T_f x n <= (k + 2) * N.pos n.
Proof.
  intros Hinv Hf Hx. pose proof (T_iter_lt f T_f Inv k x n Hinv Hf Hx). lia.
Qed.

(** Each step of [Pos.gcdn] compares and subtracts its arguments, whose total bit length [s]
    never grows, so [n] steps take [O(n * s)] time. *)
Lemma T_gcdn_le (n : nat) (a b : positive) (s : nat) :
  (Pos.size_nat a + Pos.size_nat b <= s)%nat ->
  T_gcdn n a b <= (N.of_nat n + 1) * (2 * N.of_nat s + 3).
Proof.
  revert a b. induction n as [| n IH]; intros a b Hs; time_unfold T_gcdn; [lia |].
  rewrite time_of_nat_succ, (N.mul_add_distr_r (N.of_nat n + 1) 1), N.mul_1_l.
  destruct a as [a | a |], b as [b | b |]; cbn [Pos.size_nat] in Hs;
    try (pose proof (T_compare_le a b); pose proof (T_sub_le a b); pose proof (T_sub_le b a);
         pose proof (size_nat_sub a b); pose proof (size_nat_sub b a);
         destruct (a ?= b)%positive);
    repeat match goal with
           | |- context [T_gcdn n ?x ?y] =>
             let Hrec := fresh "Hrec" in
             let t := fresh "t" in
             assert (Hrec : T_gcdn n x y <= (N.of_nat n + 1) * (2 * N.of_nat s + 3))
               by (apply IH; cbn [Pos.size_nat]; lia);
             set (t := T_gcdn n x y) in *; clearbody t
           end; lia.
Qed.

(** [Pos.gcd] runs [Pos.gcdn] for the total bit length of its arguments, so it is quadratic. *)
Lemma T_gcd_le (a b : positive) :
  T_gcd a b <=
  (N.of_nat (Pos.size_nat a + Pos.size_nat b) + 2) *
  (2 * N.of_nat (Pos.size_nat a + Pos.size_nat b) + 3).
Proof.
  pose proof (T_gcdn_le (Pos.size_nat a + Pos.size_nat b) a b _ (le_n _)).
  pose proof (T_size_nat_le a). pose proof (T_size_nat_le b).
  pose proof (Nat.T_add_le (Pos.size_nat a) (Pos.size_nat b)).
  time_unfold T_gcd. nia.
Qed.


(** * Registered functions of the standard library *)

TimeFun Pos.size Pos.of_succ_nat Pos.max.

Lemma T_max_le (p q : positive) : T_max p q <= N.of_nat (Pos.size_nat p) + 2.
Proof.
  pose proof (T_compare_le p q). time_unfold T_max. lia.
Qed.

(** The number of bits of [p] as a [positive] is [Pos.size_nat p]. *)
Lemma to_nat_size (p : positive) : Pos.to_nat (Pos.size p) = Pos.size_nat p.
Proof.
  induction p as [p IH | p IH |]; cbn [Pos.size Pos.size_nat]; try rewrite Pos2Nat.inj_succ, IH;
    reflexivity.
Qed.

(** A positive number is at least its bit length. *)
Lemma size_nat_le_to_nat (p : positive) : (Pos.size_nat p <= Pos.to_nat p)%nat.
Proof.
  induction p as [p IH | p IH |]; cbn [Pos.size_nat];
    rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO, ?Pos2Nat.inj_1; lia.
Qed.

(** [Pos.size p] is at most as long as [p]. *)
Lemma size_nat_size (p : positive) : (Pos.size_nat (Pos.size p) <= Pos.size_nat p)%nat.
Proof.
  pose proof (to_nat_size p). pose proof (size_nat_le_to_nat (Pos.size p)). lia.
Qed.

(** Each bit costs the loop and a successor of the bit length so far. *)
Lemma T_size_le (p : positive) :
  T_size p <= N.of_nat (Pos.size_nat p) * N.of_nat (Pos.size_nat p) + 1.
Proof.
  induction p as [p IH | p IH |]; time_unfold T_size; cbn [Pos.size_nat]; [| | lia];
    pose proof (T_succ_le (Pos.size p)); pose proof (size_nat_size p);
    assert (N.of_nat (Pos.size_nat (Pos.size p)) <= N.of_nat (Pos.size_nat p)) by lia;
    rewrite Nat2N.inj_succ; nia.
Qed.

Lemma to_nat_of_succ_nat (n : nat) : Pos.to_nat (Pos.of_succ_nat n) = S n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  cbn [Pos.of_succ_nat]. rewrite Pos2Nat.inj_succ, IH. reflexivity.
Qed.

Lemma T_of_succ_nat_le (n : nat) : T_of_succ_nat n <= (N.of_nat n + 1) * (N.of_nat n + 1).
Proof.
  induction n as [| n IH]; time_unfold T_of_succ_nat; [lia |].
  pose proof (T_succ_le (Pos.of_succ_nat n)).
  pose proof (size_nat_le_to_nat (Pos.of_succ_nat n)).
  rewrite to_nat_of_succ_nat in *. rewrite Nat2N.inj_succ.
  assert (N.of_nat (Pos.size_nat (Pos.of_succ_nat n)) <= N.of_nat n + 1) by lia. nia.
Qed.
End Pos.

(** * Binary natural numbers

    An operation on [N] handles [0] and calls the operation on [positive] for [N.pos p], so its
    bound is the one on [positive] plus a constant. *)

Module N.

TimeFun N.succ_pos N.double N.succ_double N.add N.sub N.eqb N.compare N.leb N.ltb N.succ N.pred
  N.pos_div_eucl N.land N.lor N.lxor N.ldiff N.div2 N.shiftl N.shiftr N.ones N.lnot N.size_nat.

Lemma T_add_le (n m : N) : T_add n m <= N.of_nat (N.size_nat n + N.size_nat m) + 1.
Proof.
  destruct n, m; time_step.
Qed.

Lemma T_eqb_le (n m : N) : T_eqb n m <= N.of_nat (N.size_nat n) + 1.
Proof.
  destruct n, m; time_step.
Qed.

Lemma T_compare_le (n m : N) : T_compare n m <= N.of_nat (N.size_nat n) + 2.
Proof.
  destruct n, m; time_step.
Qed.


Lemma T_size_nat_le (n : N) : T_size_nat n <= N.of_nat (N.size_nat n) + 1.
Proof.
  destruct n; time_step.
Qed.

Lemma T_succ_pos_le (n : N) : T_succ_pos n <= N.of_nat (N.size_nat n) + 1.
Proof.
  destruct n; time_step.
Qed.

Lemma T_succ_le (n : N) : T_succ n <= N.of_nat (N.size_nat n) + 1.
Proof.
  destruct n; time_step.
Qed.

Lemma T_pred_le (n : N) : T_pred n <= N.of_nat (N.size_nat n) + 2.
Proof.
  destruct n; time_step.
Qed.

Lemma T_leb_le (n m : N) : T_leb n m <= N.of_nat (N.size_nat n) + 3.
Proof.
  time_step.
Qed.

Lemma T_ltb_le (n m : N) : T_ltb n m <= N.of_nat (N.size_nat n) + 3.
Proof.
  time_step.
Qed.

Lemma T_div2_le (n : N) : T_div2 n <= 1.
Proof.
  destruct n as [| [p | p |]]; time_step.
Qed.

Lemma T_land_le (n m : N) : T_land n m <= 2 * N.of_nat (N.size_nat n) + 1.
Proof.
  destruct n, m; time_step.
Qed.

Lemma T_lor_le (n m : N) : T_lor n m <= N.of_nat (N.size_nat n) + 1.
Proof.
  destruct n, m; time_step.
Qed.

Lemma T_lxor_le (n m : N) : T_lxor n m <= 2 * N.of_nat (N.size_nat n) + 1.
Proof.
  destruct n, m; time_step.
Qed.

Lemma T_ldiff_le (n m : N) : T_ldiff n m <= 2 * N.of_nat (N.size_nat n) + 1.
Proof.
  destruct n, m; time_step.
Qed.

(** * Bit lengths of results *)

(** Simplify the bit lengths of doubled numbers in the goal and the hypotheses. *)
Local Ltac size_simpl :=
  cbn [Pos.land Pos.lor Pos.lxor Pos.ldiff Pos.pred_N Pos.Ndouble Pos.Nsucc_double
    N.size_nat Pos.size_nat] in *.

Lemma size_nat_pred_double (p : positive) :
  (Pos.size_nat (Pos.pred_double p) <= Pos.size_nat p + 1)%nat.
Proof.
  induction p as [p IH | p IH |]; cbn [Pos.pred_double Pos.size_nat]; lia.
Qed.

Lemma size_nat_pred_N (p : positive) :
  (N.size_nat (Pos.pred_N p) <= Pos.size_nat p)%nat.
Proof.
  destruct p as [p | p |]; size_simpl; try pose proof (size_nat_pred_double p); lia.
Qed.

Lemma size_nat_land (p q : positive) :
  (N.size_nat (Pos.land p q) <= Pos.size_nat p)%nat.
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |]; size_simpl;
    try (specialize (IH q); destruct (Pos.land p q)); size_simpl; lia.
Qed.

Lemma size_nat_lor (p q : positive) :
  (Pos.size_nat (Pos.lor p q) <= Pos.size_nat p + Pos.size_nat q)%nat.
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |]; size_simpl;
    try specialize (IH q); lia.
Qed.

Lemma size_nat_lxor (p q : positive) :
  (N.size_nat (Pos.lxor p q) <= Pos.size_nat p + Pos.size_nat q)%nat.
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |]; size_simpl;
    try (specialize (IH q); destruct (Pos.lxor p q)); size_simpl; lia.
Qed.

Lemma size_nat_ldiff (p q : positive) :
  (N.size_nat (Pos.ldiff p q) <= Pos.size_nat p)%nat.
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |]; size_simpl;
    try (specialize (IH q); destruct (Pos.ldiff p q)); size_simpl; lia.
Qed.

Lemma size_nat_N_land (n m : N) :
  (N.size_nat (N.land n m) <= N.size_nat n)%nat.
Proof.
  destruct n as [| p], m as [| q]; cbn [N.land N.size_nat]; try lia. apply size_nat_land.
Qed.

Lemma size_nat_N_lor (n m : N) :
  (N.size_nat (N.lor n m) <= N.size_nat n + N.size_nat m)%nat.
Proof.
  destruct n as [| p], m as [| q]; cbn [N.lor N.size_nat]; try lia. apply size_nat_lor.
Qed.

Lemma size_nat_N_lxor (n m : N) :
  (N.size_nat (N.lxor n m) <= N.size_nat n + N.size_nat m)%nat.
Proof.
  destruct n as [| p], m as [| q]; cbn [N.lxor N.size_nat]; try lia. apply size_nat_lxor.
Qed.

Lemma size_nat_N_ldiff (n m : N) :
  (N.size_nat (N.ldiff n m) <= N.size_nat n)%nat.
Proof.
  destruct n as [| p], m as [| q]; cbn [N.ldiff N.size_nat]; try lia. apply size_nat_ldiff.
Qed.


(** * Registered functions of the standard library *)

(** The bit length of a number is at most the number. *)
Lemma size_nat_le (n : N) : N.of_nat (N.size_nat n) <= n.
Proof.
  destruct n as [| p]; cbn [N.size_nat]; [lia |].
  pose proof (Pos.size_nat_le_to_nat p). rewrite <- positive_nat_N. lia.
Qed.

(** A larger number has at least as many bits. *)
Lemma size_nat_mono (n m : N) : n <= m -> (N.size_nat n <= N.size_nat m)%nat.
Proof.
  intros Hle. destruct n as [| p]; cbn [N.size_nat]; [lia |].
  destruct m as [| q]; [lia |]. cbn [N.size_nat].
  destruct (Pos.eq_dec p q) as [-> | Hne]; [lia |].
  apply Pos.size_nat_monotone. lia.
Qed.

TimeFun N.mul N.size N.of_nat N.max.

Lemma T_max_le (n m : N) : T_max n m <= N.of_nat (N.size_nat n) + 3.
Proof.
  pose proof (T_compare_le n m). time_unfold T_max. lia.
Qed.

Lemma T_mul_le (n m : N) :
  T_mul n m <=
  N.of_nat (N.size_nat n) * (N.of_nat (N.size_nat n) + 2 * N.of_nat (N.size_nat m) + 2) + 1.
Proof.
  destruct n as [| p]; destruct m as [| q]; time_unfold T_mul; cbn [N.size_nat]; try lia.
  pose proof (Pos.T_mul_le p q). nia.
Qed.

Lemma T_size_le (n : N) : T_size n <= N.of_nat (N.size_nat n) * N.of_nat (N.size_nat n) + 2.
Proof.
  destruct n as [| p]; time_unfold T_size; cbn [N.size_nat]; [lia |].
  pose proof (Pos.T_size_le p). lia.
Qed.

Lemma T_of_nat_le (n : nat) : T_of_nat n <= N.of_nat n * N.of_nat n + 1.
Proof.
  destruct n as [| n]; time_unfold T_of_nat; [lia |].
  pose proof (Pos.T_of_succ_nat_le n). rewrite Nat2N.inj_succ in *. nia.
Qed.

(** * Amortised increments

    The cost of [N.succ] is the number of trailing one bits plus one, so a run of increments
    costs a constant each in total.  The number of one bits pays for the carries. *)

(** The number of one bits of a positive number. *)
Fixpoint popcount_pos (p : positive) : N :=
  match p with
  | xI q => 1 + popcount_pos q
  | xO q => popcount_pos q
  | xH => 1
  end.

(** The number of one bits of a binary number. *)
Definition popcount (n : N) : N :=
  match n with
  | N0 => 0
  | N.pos p => popcount_pos p
  end.

Lemma popcount_pos_le_size (p : positive) : popcount_pos p <= N.of_nat (Pos.size_nat p).
Proof.
  induction p as [p IH | p IH |]; cbn [popcount_pos Pos.size_nat]; rewrite ?Nat2N.inj_succ; lia.
Qed.

(** The one bits are at most the bit length. *)
Lemma popcount_le_size (n : N) : popcount n <= N.of_nat (N.size_nat n).
Proof.
  destruct n as [| p]; cbn [popcount N.size_nat]; [lia |]. apply popcount_pos_le_size.
Qed.

Lemma succ_credit_pos (p : positive) :
  Pos.T_succ p + popcount_pos (Pos.succ p) <= popcount_pos p + 2.
Proof.
  induction p as [p IH | p IH |]; time_unfold Pos.T_succ; cbn [Pos.succ popcount_pos] in *; lia.
Qed.

(** The cost of an increment plus the one bits after it is at most the one bits before it plus 3. *)
Lemma succ_credit (n : N) : T_succ n + popcount (N.succ n) <= popcount n + 3.
Proof.
  destruct n as [| p].
  { pose proof (T_succ_le N0). cbn [N.succ popcount popcount_pos N.size_nat] in *. lia. }
  time_unfold T_succ; cbn [N.succ popcount].
  pose proof (succ_credit_pos p). lia.
Qed.
End N.

(** * Binary integers *)

Module Z.

TimeFun Z.double Z.succ_double Z.pred_double Z.pos_sub Z.add Z.opp Z.sub Z.compare Z.eqb
  Z.leb Z.ltb Z.min Z.max Z.mul Z.abs Z.of_N Z.pos_div_eucl Z.div_eucl Z.div Z.modulo Z.gcd
  Z.land Z.lor Z.lxor Z.div2 Z.shiftl Z.shiftr Z.succ Z.pred.

(** The bit length of the absolute value of an integer. *)
Definition size_nat (z : Z) : nat :=
  match z with
  | Z0 => 0%nat
  | Zpos p => Pos.size_nat p
  | Zneg p => Pos.size_nat p
  end.

Lemma T_double_le (z : Z) : T_double z <= 1.
Proof.
  time_step.
Qed.

Lemma T_succ_double_le (z : Z) : T_succ_double z <= N.of_nat (size_nat z) + 1.
Proof.
  destruct z; time_step.
Qed.

Lemma T_pred_double_le (z : Z) : T_pred_double z <= N.of_nat (size_nat z) + 1.
Proof.
  destruct z; time_step.
Qed.

(** The number of trailing zero bits of [p]. *)
Fixpoint trailing_zeros (p : positive) : nat :=
  match p with
  | xO p => S (trailing_zeros p)
  | _ => 0%nat
  end.

(** The trailing zero bits of the absolute value of an integer. *)
Definition trailing_zeros_z (z : Z) : nat :=
  match z with
  | Z0 => 0%nat
  | Zpos p => trailing_zeros p
  | Zneg p => trailing_zeros p
  end.

Lemma trailing_zeros_lt (p : positive) : (trailing_zeros p < Pos.size_nat p)%nat.
Proof.
  induction p as [p IH | p IH |]; cbn [trailing_zeros Pos.size_nat]; lia.
Qed.

Lemma trailing_zeros_pred_double (p : positive) : trailing_zeros (Pos.pred_double p) = 0%nat.
Proof.
  destruct p; reflexivity.
Qed.

Lemma T_pred_double_zeros (p : positive) : Pos.T_pred_double p <= N.of_nat (trailing_zeros p) + 1.
Proof.
  induction p as [p IH | p IH |]; time_step.
Qed.

(** [Z.pos_sub] takes linear time, but the proof needs a potential.  At a level whose result is
    about to be decremented, [Pos.pred_double] walks the trailing zeros of the result so far.
    The lemma pays for those zeros with the potential [trailing_zeros_z] of the result, which
    grows by at most one per level.  [T_pos_sub_le] below drops the potential. *)
Lemma T_pos_sub_zeros (p q : positive) :
  T_pos_sub p q + N.of_nat (trailing_zeros_z (Z.pos_sub p q)) <=
  3 * N.of_nat (Pos.size_nat p + Pos.size_nat q).
Proof.
  revert q. induction p as [p IH | p IH |]; intros [q | q |];
    time_unfold T_pos_sub; cbn [Z.pos_sub Pos.size_nat];
    try (generalize (IH q); destruct (Z.pos_sub p q) as [| r | r]; intros Hq);
    unfold T_double, T_succ_double, T_pred_double in *;
    cbn [Z.double Z.succ_double Z.pred_double trailing_zeros_z trailing_zeros] in *;
    rewrite ?trailing_zeros_pred_double;
    try pose proof (T_pred_double_zeros r); try pose proof (T_pred_double_zeros p);
    try pose proof (T_pred_double_zeros q);
    try pose proof (trailing_zeros_lt p); try pose proof (trailing_zeros_lt q); lia.
Qed.

Lemma T_pos_sub_le (p q : positive) :
  T_pos_sub p q <= 3 * N.of_nat (Pos.size_nat p + Pos.size_nat q).
Proof.
  pose proof (T_pos_sub_zeros p q). lia.
Qed.

Lemma T_add_le (x y : Z) : T_add x y <= 3 * N.of_nat (size_nat x + size_nat y) + 1.
Proof.
  destruct x, y; time_step.
Qed.

Lemma T_opp_le (x : Z) : T_opp x <= 1.
Proof.
  time_step.
Qed.

Lemma T_sub_le (x y : Z) : T_sub x y <= 3 * N.of_nat (size_nat x + size_nat y) + 3.
Proof.
  destruct x, y; time_step.
Qed.

Lemma T_compare_le (x y : Z) : T_compare x y <= N.of_nat (size_nat x) + 3.
Proof.
  destruct x, y; time_step.
Qed.

Lemma T_eqb_le (x y : Z) : T_eqb x y <= N.of_nat (size_nat x) + 1.
Proof.
  destruct x, y; time_step.
Qed.

Lemma T_leb_le (x y : Z) : T_leb x y <= N.of_nat (size_nat x) + 4.
Proof.
  time_step.
Qed.

Lemma T_ltb_le (x y : Z) : T_ltb x y <= N.of_nat (size_nat x) + 4.
Proof.
  time_step.
Qed.

Lemma T_min_le (x y : Z) : T_min x y <= N.of_nat (size_nat x) + 4.
Proof.
  time_step.
Qed.

Lemma T_max_le (x y : Z) : T_max x y <= N.of_nat (size_nat x) + 4.
Proof.
  time_step.
Qed.

Lemma T_mul_le (x y : Z) :
  T_mul x y <=
  (N.of_nat (size_nat x) + 1) * (N.of_nat (size_nat x) + 2 * N.of_nat (size_nat y) + 2).
Proof.
  destruct x, y; time_step.
Qed.


(** * Absolute value, successor, predecessor and halving *)

Lemma T_abs_le (x : Z) : T_abs x <= 1.
Proof.
  destruct x; time_step.
Qed.

Lemma T_of_N_le (n : N) : T_of_N n <= 1.
Proof.
  destruct n; time_step.
Qed.

Lemma T_succ_le (x : Z) : T_succ x <= 3 * N.of_nat (size_nat x) + 5.
Proof.
  time_step.
Qed.

Lemma T_pred_le (x : Z) : T_pred x <= 3 * N.of_nat (size_nat x) + 5.
Proof.
  time_step.
Qed.

Lemma T_div2_le (x : Z) : T_div2 x <= N.of_nat (size_nat x) + 2.
Proof.
  destruct x as [| [p | p |] | p]; time_step.
Qed.

(** * Bitwise operations *)

Lemma T_land_le (x y : Z) : T_land x y <= 4 * N.of_nat (size_nat x + size_nat y) + 8.
Proof.
  destruct x as [| a | a], y as [| b | b]; time_unfold T_land; time_pose;
    try pose proof (N.size_nat_pred_N a); try pose proof (N.size_nat_pred_N b);
    try pose proof (N.size_nat_N_lor (Pos.pred_N a) (Pos.pred_N b));
    cbn [size_nat N.size_nat] in *; lia.
Qed.

Lemma T_lor_le (x y : Z) : T_lor x y <= 4 * N.of_nat (size_nat x + size_nat y) + 8.
Proof.
  destruct x as [| a | a], y as [| b | b]; time_unfold T_lor; time_pose;
    try pose proof (N.size_nat_pred_N a); try pose proof (N.size_nat_pred_N b);
    try pose proof (N.size_nat_N_ldiff (Pos.pred_N a) (N.pos b));
    try pose proof (N.size_nat_N_ldiff (Pos.pred_N b) (N.pos a));
    try pose proof (N.size_nat_N_land (Pos.pred_N a) (Pos.pred_N b));
    cbn [size_nat N.size_nat] in *; lia.
Qed.

Lemma T_lxor_le (x y : Z) : T_lxor x y <= 4 * N.of_nat (size_nat x + size_nat y) + 8.
Proof.
  destruct x as [| a | a], y as [| b | b]; time_unfold T_lxor; time_pose;
    try pose proof (N.size_nat_pred_N a); try pose proof (N.size_nat_pred_N b);
    try pose proof (N.size_nat_N_lxor (N.pos a) (Pos.pred_N b));
    try pose proof (N.size_nat_N_lxor (Pos.pred_N a) (N.pos b));
    cbn [size_nat N.size_nat] in *; lia.
Qed.


(** * Shifts *)

Lemma T_mul_two_le (x : Z) : T_mul 2 x <= 3.
Proof.
  destruct x; time_unfold T_mul; cbn; [lia | |];
    time_unfold Pos.T_mul; time_unfold Pos.T_mul; cbn; lia.
Qed.

Lemma size_nat_succ (p : positive) :
  (Pos.size_nat (Pos.succ p) <= Pos.size_nat p + 1)%nat.
Proof.
  induction p as [p IH | p IH |]; cbn [Pos.succ Pos.size_nat]; lia.
Qed.

Lemma size_nat_div2 (x : Z) : (size_nat (Z.div2 x) <= size_nat x)%nat.
Proof.
  destruct x as [| [p | p |] | [p | p |]]; cbn [Z.div2 Pos.div2 Pos.div2_up size_nat Pos.size_nat];
    try pose proof (size_nat_succ p); lia.
Qed.

(** [Z.shiftl a n] calls [Z.mul 2] or [Z.div2] [|n|] times.  A halving of a negative number
    may carry through its bits, so a right shift of a negative [a] is bounded by the product of
    the bit length of [a] and the shift amount. *)
Lemma T_shiftl_le (a n : Z) : T_shiftl a n <= (N.of_nat (size_nat a) + 5) * Z.abs_N n + 1.
Proof.
  time_unfold T_shiftl. destruct n as [| p | p]; cbn [Z.abs_N]; [lia | |].
  - pose proof (Pos.T_iter_le (Z.mul 2) (fun x => T_mul 2 x) (fun _ => True) 3 a p
      (fun _ _ => I) (fun x _ => T_mul_two_le x) I). nia.
  - pose proof (Pos.T_iter_le Z.div2 (fun x => T_div2 x)
      (fun x => (size_nat x <= size_nat a)%nat) (N.of_nat (size_nat a) + 2) a p) as Hiter.
    assert (Hk : forall x, (size_nat x <= size_nat a -> size_nat (Z.div2 x) <= size_nat a)%nat)
      by (intros x Hx; pose proof (size_nat_div2 x); lia).
    assert (Hf : forall x,
        (size_nat x <= size_nat a)%nat -> T_div2 x <= N.of_nat (size_nat a) + 2)
      by (intros x Hx; pose proof (T_div2_le x); lia).
    specialize (Hiter Hk Hf (le_n _)). nia.
Qed.

Lemma T_shiftr_le (a n : Z) : T_shiftr a n <= (N.of_nat (size_nat a) + 5) * Z.abs_N n + 3.
Proof.
  destruct n; time_step.
Qed.

(** * Division *)

Lemma size_nat_mono (x y : Z) : (0 <= x <= y)%Z -> (size_nat x <= size_nat y)%nat.
Proof.
  intros [Hx Hxy]. destruct x as [| p | p], y as [| q | q]; cbn [size_nat]; try lia.
  destruct (proj1 (Pos.le_lteq p q) Hxy) as [Hlt | Heq].
  - apply Pos.size_nat_monotone, Hlt.
  - subst. lia.
Qed.

Lemma size_nat_double (x : Z) :
  (0 <= x)%Z -> (size_nat (2 * x) <= size_nat x + 1)%nat.
Proof.
  intros Hx. destruct x; cbn [Z.mul Pos.mul size_nat Pos.size_nat]; lia.
Qed.

Lemma size_nat_succ_double (x : Z) :
  (0 <= x)%Z -> (size_nat (2 * x + 1) <= size_nat x + 1)%nat.
Proof.
  intros Hx. destruct x; cbn [Z.mul Z.add Pos.mul Pos.add size_nat Pos.size_nat]; lia.
Qed.

(** The quotient and the remainder of [Z.pos_div_eucl a b] are no longer than [a] and [b]. *)
Lemma pos_div_eucl_sizes (a : positive) (b : Z) :
  (0 < b)%Z ->
  (0 <= fst (Z.pos_div_eucl a b))%Z /\ (0 <= snd (Z.pos_div_eucl a b))%Z /\
  (size_nat (fst (Z.pos_div_eucl a b)) <= Pos.size_nat a)%nat /\
  (size_nat (snd (Z.pos_div_eucl a b)) <= size_nat b)%nat.
Proof.
  intros Hb. pose proof (Z.pos_div_eucl_bound a b Hb) as Hr.
  pose proof (Z.pos_div_eucl_eq a b Hb) as Heq.
  destruct (Z.pos_div_eucl a b) as [q r]. cbn [fst snd] in *.
  assert (Hq : (0 <= q <= Z.pos a)%Z) by nia.
  split; [lia | split; [lia | split]].
  - apply (size_nat_mono q (Z.pos a)), Hq.
  - apply size_nat_mono. lia.
Qed.

(** Each bit of [a] costs a doubling, a comparison and a subtraction, which are linear in the
    bit lengths of the partial quotient and remainder, so the division takes quadratic time. *)
Lemma T_pos_div_eucl_le (a : positive) (b : Z) :
  (0 < b)%Z ->
  T_pos_div_eucl a b <=
  16 * N.of_nat (Pos.size_nat a) * (N.of_nat (Pos.size_nat a + size_nat b) + 1).
Proof.
  intros Hb. induction a as [a IH | a IH |]; time_unfold T_pos_div_eucl;
    cbn [Pos.size_nat].
  - destruct (pos_div_eucl_sizes a b Hb) as (Hq0 & Hr0 & Hq & Hr).
    destruct (Z.pos_div_eucl a b) as [q r]. cbn [fst snd] in *.
    pose proof (T_mul_two_le r). pose proof (T_mul_two_le q).
    pose proof (T_add_le (2 * r) 1). pose proof (T_add_le (2 * q) 1).
    pose proof (T_ltb_le (2 * r + 1) b). pose proof (T_sub_le (2 * r + 1) b).
    pose proof (size_nat_double r Hr0). pose proof (size_nat_double q Hq0).
    pose proof (size_nat_succ_double r Hr0). cbn [size_nat Pos.size_nat] in *.
    destruct (2 * r + 1 <? b)%Z; lia.
  - destruct (pos_div_eucl_sizes a b Hb) as (Hq0 & Hr0 & Hq & Hr).
    destruct (Z.pos_div_eucl a b) as [q r]. cbn [fst snd] in *.
    pose proof (T_mul_two_le r). pose proof (T_mul_two_le q).
    pose proof (T_add_le (2 * q) 1).
    pose proof (T_ltb_le (2 * r) b). pose proof (T_sub_le (2 * r) b).
    pose proof (size_nat_double r Hr0). pose proof (size_nat_double q Hq0).
    cbn [size_nat Pos.size_nat] in *.
    destruct (2 * r <? b)%Z; lia.
  - pose proof (T_leb_le 2 b). cbn [size_nat Pos.size_nat] in *. lia.
Qed.


(** [Z.div_eucl] divides the absolute values with [Z.pos_div_eucl] and then corrects the signs.
    The correction is linear, so the whole division is quadratic, like [Z.pos_div_eucl]. *)
Lemma T_div_eucl_le (a b : Z) :
  T_div_eucl a b <= 16 * (N.of_nat (size_nat a) + 1) * (N.of_nat (size_nat a + size_nat b) + 2).
Proof.
  destruct a as [| a | a], b as [| b | b]; time_unfold T_div_eucl; cbn [size_nat];
    try lia;
    pose proof (T_pos_div_eucl_le a _ (eq_refl : (0 < Z.pos b)%Z));
    destruct (pos_div_eucl_sizes a (Z.pos b) eq_refl) as (Hq0 & Hr0 & Hq & Hr);
    destruct (Z.pos_div_eucl a (Z.pos b)) as [q r]; cbn [fst snd size_nat] in *;
    pose proof (T_opp_le q); pose proof (T_opp_le r); pose proof (T_opp_le (q + 1));
    pose proof (T_add_le q 1); pose proof (T_add_le (Z.pos b) r);
    pose proof (T_add_le (Z.neg b) r); pose proof (T_sub_le (Z.pos b) r);
    destruct r; cbn [size_nat Pos.size_nat] in *; lia.
Qed.

Lemma T_div_le (a b : Z) :
  T_div a b <= 16 * (N.of_nat (size_nat a) + 1) * (N.of_nat (size_nat a + size_nat b) + 2) + 1.
Proof.
  time_step.
Qed.

Lemma T_modulo_le (a b : Z) :
  T_modulo a b <= 16 * (N.of_nat (size_nat a) + 1) * (N.of_nat (size_nat a + size_nat b) + 2) + 1.
Proof.
  time_step.
Qed.

(** [Z.gcd] runs [Pos.gcd] on the absolute values, so it is quadratic. *)
Lemma T_gcd_le (a b : Z) :
  T_gcd a b <=
  (N.of_nat (size_nat a + size_nat b) + 2) * (2 * N.of_nat (size_nat a + size_nat b) + 3) + 2.
Proof.
  destruct a, b; time_step.
Qed.


(** * Registered functions of the standard library *)

TimeFun Z.lnot Z.log2.

Lemma T_lnot_le (a : Z) : T_lnot a <= 3 * N.of_nat (size_nat a) + 7.
Proof.
  pose proof (T_opp_le a). pose proof (T_pred_le (- a)).
  assert (Hsize : size_nat (- a) = size_nat a) by (destruct a; reflexivity).
  rewrite Hsize in *. time_unfold T_lnot. lia.
Qed.

Lemma T_log2_le (z : Z) : T_log2 z <= N.of_nat (size_nat z) * N.of_nat (size_nat z) + 2.
Proof.
  destruct z as [| [p | p |] | p]; time_unfold T_log2; cbn [size_nat Pos.size_nat]; try lia;
    pose proof (Pos.T_size_le p); rewrite Nat2N.inj_succ; nia.
Qed.
End Z.

(** * Well-founded recursion

    [Fix_F] recurses structurally on an accessibility proof, so [TimeFun] derives its time
    function like any other.  The functional [F] gets its companion [T_F], which receives the
    companion [T_rec] of the recursive calls.  The proofs [Rwf x] and [Acc_inv a h] are
    erased, so they cost nothing.

    Each lemma below bounds a whole recursion by a potential [Phi].  Its premise is about one
    step: when every recursive call on [y] costs at most [Phi y + 1], the step at [x] plus 1
    costs at most [Phi x].  For [well_founded_induction_type] the premise asks for plus 2,
    because it goes through one more closure. *)

Module Wf.

TimeFun Fix_F Fix Acc_rect Acc_rec well_founded_induction_type well_founded_induction.

Section Bounds.

Context {A : Type} {R : A -> A -> Prop} (P : A -> Type).

(** The potential lemma of [Fix_F]: when every step pays for itself from [Phi], the recursion
    from [x] costs at most [Phi x], whatever the accessibility proof. *)
Lemma T_Fix_F_le (F : forall x, (forall y, R y x -> P y) -> P x)
    (T_F : forall x, (forall y, R y x -> P y) -> (forall y, R y x -> N) -> N)
    (Phi : A -> N) :
  (forall x rec T_rec,
     (forall y h, T_rec y h <= Phi y + 1) -> T_F x rec T_rec + 1 <= Phi x) ->
  forall x (a : Acc R x), T_Fix_F P F T_F a <= Phi x.
Proof.
  intros HF. fix IH 2. intros x [Hacc]. time_unfold @T_Fix_F. cbn [Acc_inv].
  rewrite N.add_comm. apply HF. intros y h. specialize (IH y (Hacc y h)). lia.
Qed.

(** The potential lemma of [Fix].  [Fix] adds one call to [Fix_F], so the bound is
    [Phi x + 1]. *)
Lemma T_Fix_le (Rwf : well_founded R) (F : forall x, (forall y, R y x -> P y) -> P x)
    (T_F : forall x, (forall y, R y x -> P y) -> (forall y, R y x -> N) -> N)
    (Phi : A -> N) :
  (forall x rec T_rec,
     (forall y h, T_rec y h <= Phi y + 1) -> T_F x rec T_rec + 1 <= Phi x) ->
  forall x, T_Fix Rwf P F T_F x <= Phi x + 1.
Proof.
  intros HF x. time_unfold @T_Fix. pose proof (T_Fix_F_le F T_F Phi HF x (Rwf x)). lia.
Qed.

(** The potential lemma of [Fix_F] for a step whose cost depends on the results of its calls.  A
    predicate [Post] on results holds for the result of the step when it holds for the results of
    its recursive calls, and the step pays for itself from [Phi] under that assumption. *)
Lemma T_Fix_F_post_le (Post : forall x, P x -> Prop)
    (F : forall x, (forall y, R y x -> P y) -> P x)
    (T_F : forall x, (forall y, R y x -> P y) -> (forall y, R y x -> N) -> N)
    (Phi : A -> N) :
  (forall x rec T_rec,
     (forall y h, Post y (rec y h)) -> (forall y h, T_rec y h <= Phi y + 1) ->
     Post x (F x rec) /\ T_F x rec T_rec + 1 <= Phi x) ->
  forall x (a : Acc R x), Post x (Fix_F P F a) /\ T_Fix_F P F T_F a <= Phi x.
Proof.
  intros HF. fix IH 2. intros x [Hacc]. time_unfold @T_Fix_F. cbn [Fix_F Acc_inv].
  assert (Hrec : forall y h, 1 + T_Fix_F P F T_F (Hacc y h) <= Phi y + 1).
  { intros y h. pose proof (proj2 (IH y (Hacc y h))). lia. }
  destruct (HF x (fun y h => Fix_F P F (Hacc y h))
    (fun y h => 1 + T_Fix_F P F T_F (Hacc y h))
    (fun y h => proj1 (IH y (Hacc y h))) Hrec) as [Hpost Hstep].
  split; [exact Hpost |]. rewrite N.add_comm. exact Hstep.
Qed.

(** The potential lemma of [Fix] for a step whose cost depends on the results of its calls. *)
Lemma T_Fix_post_le (Rwf : well_founded R) (Post : forall x, P x -> Prop)
    (F : forall x, (forall y, R y x -> P y) -> P x)
    (T_F : forall x, (forall y, R y x -> P y) -> (forall y, R y x -> N) -> N)
    (Phi : A -> N) :
  (forall x rec T_rec,
     (forall y h, Post y (rec y h)) -> (forall y h, T_rec y h <= Phi y + 1) ->
     Post x (F x rec) /\ T_F x rec T_rec + 1 <= Phi x) ->
  forall x, Post x (Fix Rwf P F x) /\ T_Fix Rwf P F T_F x <= Phi x + 1.
Proof.
  intros HF x. time_unfold @T_Fix. unfold Fix.
  destruct (T_Fix_F_post_le Post F T_F Phi HF x (Rwf x)) as [Hpost Hcost].
  split; [exact Hpost | lia].
Qed.

(** The potential lemma of [Acc_rect], whose step also receives the accessibility proofs of
    the smaller elements. *)
Lemma T_Acc_rect_le
    (f : forall x, (forall y, R y x -> Acc R y) -> (forall y, R y x -> P y) -> P x)
    (T_f : forall x, (forall y, R y x -> Acc R y) -> (forall y, R y x -> P y) ->
       (forall y, R y x -> N) -> N)
    (Phi : A -> N) :
  (forall x acc rec T_rec,
     (forall y h, T_rec y h <= Phi y + 1) -> T_f x acc rec T_rec + 1 <= Phi x) ->
  forall x (a : Acc R x), T_Acc_rect P f T_f a <= Phi x.
Proof.
  intros Hf. fix IH 2. intros x [Hacc]. time_unfold @T_Acc_rect.
  rewrite N.add_comm. apply Hf. intros y h. specialize (IH y (Hacc y h)). lia.
Qed.

(** The potential lemma of [well_founded_induction_type], whose step passes through one more
    closure than that of [Fix], so it must pay 2. *)
Lemma T_well_founded_induction_type_le (Rwf : well_founded R)
    (F : forall x, (forall y, R y x -> P y) -> P x)
    (T_F : forall x, (forall y, R y x -> P y) -> (forall y, R y x -> N) -> N)
    (Phi : A -> N) :
  (forall x rec T_rec,
     (forall y h, T_rec y h <= Phi y + 1) -> T_F x rec T_rec + 2 <= Phi x) ->
  forall x, T_well_founded_induction_type Rwf P F T_F x <= Phi x + 1.
Proof.
  intros HF x. time_unfold @T_well_founded_induction_type.
  enough (T_Acc_rect P (fun x _ rec => F x rec) (fun x _ rec T_rec => 1 + T_F x rec T_rec)
    (Rwf x) <= Phi x) by lia.
  apply T_Acc_rect_le. intros y acc rec T_rec Hrec. specialize (HF y rec T_rec Hrec). lia.
Qed.

End Bounds.

End Wf.
