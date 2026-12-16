(** * Tests of [time_bound]

    [time_bound] proves [T_f args <= e] by unfolding [T_f] once, adding the bounds of the
    callees and closing the goal with [lia].
    - Standard-library functions: [length], [app] and [rev].
    - A callee whose bound leaves a constant free, taken from a hypothesis.
    - The parameter of a functor, through [T_g_le] and [T_g_sum_le].
    - A conditional bound, a named constant, [nia] and the goals that must be rejected.

    For example, [length_bound] proves the bound of [T_length] by induction and one call of
    [time_bound] in each case.

    Builds on: Time Tactics Std *)

From Stdlib Require Import List Lia NArith Arith.
From Argent Require Import Time Tactics Std Loop.
Import List.ListNotations.

Local Open Scope N_scope.

(** * Standard-library functions *)

(** The call of [length] and the bound of its recursive call are enough. *)
Lemma length_bound {A : Type} (l : list A) : Datatypes.T_length l <= N.of_nat (length l) + 1.
Proof.
  induction l as [| x l IH]; time_bound.
Qed.

(** The same proof bounds [app], whose bound uses the first list only. *)
Lemma app_bound {A : Type} (l m : list A) : Datatypes.T_app l m <= N.of_nat (length l) + 1.
Proof.
  induction l as [| x l IH]; time_bound.
Qed.

(** [rev] is quadratic, so its step needs [nia] and the length of the reversed tail. *)
Lemma rev_bound {A : Type} (l : list A) :
  List.T_rev l <= (N.of_nat (length l) + 1) * (N.of_nat (length l) + 1).
Proof.
  induction l as [| x l IH]; [time_bound |].
  pose proof (length_rev l). time_bound nia.
Qed.

(** * A bound with a free constant

    [Std] bounds [map] by [(k + 1) * length + 1] for every [k] with [T_f a <= k].  [time_bound]
    finds [k] in the hypothesis. *)

(** The constant [k = 3] comes from the hypothesis [Hf]. *)
Lemma map_bound (f : nat -> nat) (T_f : nat -> N) (Hf : forall a, T_f a <= 3) (l : list nat) :
  ListDef.T_map f T_f l <= 4 * N.of_nat (length l) + 1.
Proof.
  induction l as [| x l IH]; time_bound.
Qed.

(** [time_pose] does not add [T_map_le], because its constant [k] comes before the list.  So
    [lia] fails after [time_pose], and [time_bound] still proves the goal. *)
Example pose_skips_free_constant (f : nat -> nat) (T_f : nat -> N) (Hf : forall a, T_f a <= 3)
    (l : list nat) : ListDef.T_map f T_f l <= 4 * N.of_nat (length l) + 1.
Proof.
  time_pose. Fail lia. time_bound.
Qed.

(** A callback that is a closure has the companion [fun m => 1 + Nat.T_add n m].  The hypothesis
    [Hcall] about one call is read up to beta reduction. *)
Definition add_to_all (n : nat) (l : list nat) : list nat := map (fun m => (n + m)%nat) l.

TimeFun add_to_all.

Lemma add_to_all_bound (n : nat) (l : list nat) :
  T_add_to_all n l <= (N.of_nat n + 3) * N.of_nat (length l) + 2.
Proof.
  assert (Hcall : forall m, 1 + Nat.T_add n m <= N.of_nat n + 2).
  { intros m. pose proof (Nat.T_add_le n m). lia. }
  time_bound.
Qed.

(** Without a hypothesis for the callback, the callee bound is not added and the goal stays. *)
Example map_unbounded (f : nat -> nat) (T_f : nat -> N) (x : nat) :
  ListDef.T_map f T_f [x] <= 4.
Proof.
  Fail time_bound.
Abort.

(** * The parameter of a functor *)

Module Type LATTICE.
  Parameter t : Type.
  Parameter join : t -> t -> t.
  Parameter T_join : t -> t -> N.
  Parameter c_join : N.
  Parameter T_join_le : forall a b, T_join a b <= c_join.
  Parameter each : (t -> t) -> list t -> list t.
  Parameter T_each : (t -> t) -> (t -> N) -> list t -> N.
  Parameter T_each_sum_le : forall f (T_f : t -> N) l,
    T_each f T_f l <= N.of_nat (length l) + sum_N T_f l + 1.
End LATTICE.

Module Client (L : LATTICE).

  Fixpoint join_all (acc : L.t) (l : list L.t) : L.t :=
    match l with
    | [] => acc
    | y :: r => join_all (L.join acc y) r
    end.

  TimeFun join_all.

  (** The contract [L.T_join_le] of the parameter is found beside [L.T_join]. *)
  Lemma join_all_bound (acc : L.t) (l : list L.t) :
    T_join_all acc l <= (L.c_join + 1) * N.of_nat (length l) + 1.
  Proof.
    revert acc. induction l as [| y r IH]; intros acc; time_bound.
  Qed.

  Definition run (f : L.t -> L.t) (l : list L.t) : list L.t := L.each f l.

  TimeFun run.

  (** The contract [L.T_each_sum_le] is found by its suffix [_sum_le]. *)
  Lemma run_bound (f : L.t -> L.t) (T_f : L.t -> N) (l : list L.t) :
    T_run f T_f l <= N.of_nat (length l) + sum_N T_f l + 2.
  Proof.
    time_bound.
  Qed.

End Client.

(** * Conditional bounds *)

Definition triple (n : nat) : nat := n + n + n.

TimeFun triple.

Lemma triple_small (n : nat) : (n <= 5)%nat -> T_triple n <= 18.
Proof.
  intros Hn. time_bound.
Qed.

TimeBound triple_small.

Definition use_triple (n : nat) : nat := triple n.

TimeFun use_triple.

(** The premise [n <= 5] of the registered bound is discharged from the hypothesis. *)
Lemma conditional_bound (n : nat) : (n <= 5)%nat -> T_use_triple n <= 19.
Proof.
  intros Hn. time_bound.
Qed.

(** Without the premise, the registered bound does not apply and the goal stays. *)
Example conditional_without_premise (n : nat) : T_use_triple n <= 19.
Proof.
  Fail time_bound.
Abort.

(** * Named constants *)

Definition k_unit : N := 1.

Definition succ_twice (n : nat) : nat := S (S n).

TimeFun succ_twice.

(** [lia] does not read the product by the constant [k_unit] until [time_bound [k_unit]]
    unfolds it. *)
Lemma named_constant (n : nat) : T_succ_twice n <= k_unit * (N.of_nat n + 1).
Proof.
  Fail time_bound. time_bound [k_unit].
Qed.

(** A bound that multiplies two unknowns needs [nia], which [time_bound nia] runs after [lia]. *)
Lemma product_bound (n m : nat) :
  (n <= 5)%nat -> (m <= 5)%nat -> T_succ_twice n + N.of_nat n * N.of_nat m <= 26.
Proof.
  intros Hn Hm. Fail time_bound. time_bound nia.
Qed.

(** The two options combine. *)
Lemma named_constant_nia (n m : nat) :
  (n <= 5)%nat -> (m <= 5)%nat -> T_succ_twice n + k_unit * (N.of_nat n * N.of_nat m) <= 26.
Proof.
  intros Hn Hm. Fail time_bound nia. time_bound nia [k_unit].
Qed.

(** * Goals that must be rejected *)

(** The goal is false for the empty list, and the message names no bound. *)
Example rejected_false (l : list nat) : Datatypes.T_length l <= 3.
Proof.
  Fail time_bound.
Abort.

(** A bound that needs the case split of a conditional is rejected, because [time_bound] never
    destructs a term. *)
Definition twice_if (b : bool) (n : nat) : nat := if b then n + n else n.

TimeFun twice_if.

Example rejected_cases (b : bool) (n : nat) : T_twice_if b n <= N.of_nat n + 3.
Proof.
  Fail time_bound.
  destruct b; time_bound.
Qed.

(** A goal that is not a bound on a time function is rejected. *)
Example rejected_shape (n : nat) : (n <= 3)%nat.
Proof.
  Fail time_bound.
Abort.

(** * A time function that was unfolded by hand *)

Definition len_if (b : bool) (l : list nat) : nat := if b then length l else 0.

TimeFun len_if.

(** After [time_unfold] and [destruct], the left side is no longer headed by [T_len_if].  The
    case [false] has no time function left, and in the case [true] the callee [T_length] must
    stay folded, so that its bound applies. *)
Example unfolded_by_hand (b : bool) (l : list nat) : T_len_if b l <= N.of_nat (length l) + 3.
Proof.
  time_unfold @T_len_if. destruct b; time_bound.
Qed.

(** * Patterns *)

(** A [match] on a lookup.  Unfold the time function, split on the lookup, and call
    [time_bound] in each case. *)
Definition nth_or_zero (k : nat) (l : list nat) : nat :=
  match nth_error l k with
  | Some x => x
  | None => 0
  end.

TimeFun nth_or_zero.

Example match_on_lookup (k : nat) (l : list nat) : T_nth_or_zero k l <= N.of_nat k + 3.
Proof.
  time_unfold @T_nth_or_zero. destruct (nth_error l k); time_bound.
Qed.

(** A fuel loop.  [T_loop_fuel_inv_le] needs the invariant and the cost of a step, which
    [time_bound] cannot guess, so pose the bound and close with [time_bound].  The step cost is
    written as [time_bound] leaves it in the goal.  Here a step costs 1, so it is [fun _ => 1]. *)
Definition down_step (n : nat) : nat + nat :=
  match n with
  | 0%nat => inr 0%nat
  | S m => inl m
  end.

Definition down (n : nat) : nat + nat := loop_fuel down_step (S n) n.

TimeFun down_step down.

Example fuel_loop (n : nat) : T_down n <= 2 * N.of_nat n + 6.
Proof.
  pose proof (T_loop_fuel_inv_le down_step (fun _ => 1) (fun _ => True) 1
    (fun _ _ _ _ => I) (fun s _ => N.le_refl 1) (S n) n I) as Hloop.
  time_bound.
Qed.
