(** * Loops bounded by a potential

    Loop provides two loops for recursion that isn't structural.  Both use binary numbers.
    - [loop] recurses on a proof that the state decreases, an accessibility proof.  It needs
      no fuel, and extraction erases the proof.
    - [loopN] takes a binary bound on the number of iterations, called fuel.  Its reference is
      [loop_fuel], which takes unary fuel and serves specifications and proofs.
    - The time of [loop] comes from a potential [Phi] on the states ([T_loop_le]).  If every step
      that continues makes [Phi] drop by more than the step costs, the loop costs at most [Phi]
      of the first state, plus the cost of the last step, plus one.  [T_loopN_le] is the same
      for [loopN], with the cost of counting the fuel down.
    - The bounds hold for every accessibility proof and every amount of fuel.
    - A decrement or an increment of a binary number costs its bit length at worst, but a run
      of them costs a constant each on average.  The zero bits or the one bits of the counter pay
      for the carries, so the bounds below are linear.

    For example, [countdown 3] steps from 3 to 2, 1 and 0, and stops there.  The bit length of
    3 is 2, so with the potential [5 * k + zero bits of k] its time is at most
    [5 * 3 + 2 + 3].

    Builds on: Time Tactics Loop LoopN Std *)

From Stdlib Require Import List Lia NArith.
From Argent Require Import Time Tactics Loop LoopN Std.
Import List.ListNotations.

Local Open Scope N_scope.

(** * A loop over an accessibility proof *)

(** Decrementing a positive number makes it smaller. *)
Lemma pred_lt (p : positive) : N.pred (N.pos p) < N.pos p.
Proof.
  lia.
Qed.

(** One step of the countdown.  From a positive [n] it continues with [n - 1], together with a
    proof that [n - 1 < n].  At 0 it stops with the result 0. *)
Definition count_step (n : N) : {m : N | m < n} + N :=
  match n as k return {m : N | m < k} + N with
  | N0 => inr 0
  | N.pos p => inl (exist _ (N.pred (N.pos p)) (pred_lt p))
  end.

TimeFun count_step.

(** [Acc_intro_generator 32 N.lt_wf_0] puts [2 ^ 32] constructors in front of the proof
    [N.lt_wf_0], built lazily.  [loop] recurses on those constructors, so a countdown of fewer
    than [2 ^ 32] steps runs under [vm_compute] without reducing [N.lt_wf_0] itself.  That
    matters when a well-foundedness proof doesn't compute, as in Halving.v. *)
Definition countdown (n : N) : N := loop N.lt count_step n (Acc_intro_generator 32 N.lt_wf_0 n).

TimeFun countdown.

Example countdown_runs : countdown 1000 = 0.
Proof.
  vm_compute. reflexivity.
Qed.

(** [T_countdown] calls the time function of [loop], with [T_count_step] as the companion of
    the step function. *)
Lemma T_countdown_unfold (n : N) :
  T_countdown n = 1 + T_loop N.lt count_step T_count_step n (Acc_intro_generator 32 N.lt_wf_0 n).
Proof.
  reflexivity.
Qed.

(** A step costs 1 for the call and at most the bit length of [k] for the decrement.  The zero
    bits of [k] pay for the carries of a run of decrements: the step plus the zero bits of
    [k - 1] cost at most the zero bits of [k], plus 3 for [N.pred] and 1 for the call. *)
Lemma T_count_step_credit (k : N) :
  T_count_step k + loopN_zero_bits (N.pred k) <= loopN_zero_bits k + 4.
Proof.
  destruct k as [| p]; time_unfold @T_count_step; [cbn; lia |].
  pose proof (loopN_pred_credit (N.pos p)) as Hcredit. lia.
Qed.

(** The countdown from [n] costs at most [5 * n + size n + 3], linear in [n].  The potential
    [5 * k + zero bits of k] drops by at least 1 more than the step costs at each step: 5 pays for
    the call (1), the constant of the decrement (3) and the strict decrease (1), and the zero
    bits pay for the carries.  The bit length [size n] bounds the zero bits at the start. *)
Theorem T_countdown_le (n : N) :
  T_countdown n <= 5 * n + N.of_nat (N.size_nat n) + 3.
Proof.
  rewrite T_countdown_unfold.
  (* [T_loop_le] bounds the loop by [Phi n + Tstop + 1], with [Phi k = 5 * k + zero bits of k]
     and [Tstop = 1]. *)
  enough (Hloop : T_loop N.lt count_step T_count_step n (Acc_intro_generator 32 N.lt_wf_0 n)
                  <= 5 * n + loopN_zero_bits n + 1 + 1).
  { pose proof (loopN_zero_bits_le_size n). lia. }
  apply (T_loop_le N.lt count_step T_count_step (fun _ => True)
    (fun k => 5 * k + loopN_zero_bits k) 1).
  - (* A step from a positive [k] continues with [k - 1]. *)
    intros k s1 Hlt _ Hstep. destruct k as [| p]; cbn in Hstep; [discriminate |].
    injection Hstep as <-. split; [exact I |].
    pose proof (T_count_step_credit (N.pos p)) as Hcredit. cbn [N.pred] in *. lia.
  - (* The step at 0 stops, and costs 1. *)
    intros k r _ Hstep. destruct k as [| p]; [| cbn in Hstep; discriminate].
    time_unfold @T_count_step. lia.
  - (* The invariant is [True]. *)
    exact I.
Qed.

(** * A loop with binary fuel *)

(** One step of counting the elements of a list.  The state is the count so far and the rest
    of the list. *)
Definition count_step_fuel {A : Type} (s : N * list A) : (N * list A) + N :=
  match s with
  | (c, []) => inr c
  | (c, _ :: r) => inl (N.succ c, r)
  end.

TimeFun count_step_fuel.

(** Each step removes one element, so a fuel of [length l + 1] is enough.  The caller supplies
    the fuel.  [T_loopN_le] bounds a fuel loop for any amount of fuel, because a loop that runs
    out of fuel only stops earlier. *)
Definition count {A : Type} (fuel : N) (l : list A) : (N * list A) + N :=
  loopN count_step_fuel fuel (0, l).

TimeFun count.

Example count_runs : count 4 [true; false; true] = inr 3 := eq_refl.

(** With too little fuel the loop returns the state where the fuel ran out. *)
Example count_runs_out : count 2 [true; false; true] = inl (2, [true]) := eq_refl.

(** [T_count] is 1, plus the cost of the loop. *)
Lemma T_count_unfold {A : Type} (fuel : N) (l : list A) :
  T_count fuel l = 1 + T_loopN count_step_fuel T_count_step_fuel fuel (0, l).
Proof.
  reflexivity.
Qed.

(** An increment of the count costs its trailing one bits, so the one bits of the count pay for
    a run of increments: the step plus the one bits after it cost at most the one bits before
    it, plus 3 for [N.succ] and 1 for the call. *)
Lemma T_count_step_fuel_credit {A : Type} (c : N) (x : A) (r : list A) :
  T_count_step_fuel (c, x :: r) + N.popcount (N.succ c) <= N.popcount c + 4.
Proof.
  pose proof (N.succ_credit c). time_unfold @T_count_step_fuel. lia.
Qed.

(** Counting a list of length [L] costs at most [c_loopN * (5 * L + size fuel + 2) + 1], linear
    in [L] and in the bit length of the fuel.  The potential is 5 for each element left, which
    pays for the call (1), the constant of the increment (3) and the strict decrease (1), plus
    the one bits of the count, which pay for the carries of the increments.  Each unit of fuel
    pays the amortised decrement [c_loopN]. *)
Theorem T_count_le {A : Type} (fuel : N) (l : list A) :
  T_count fuel l <=
  c_loopN * (5 * N.of_nat (length l) + N.of_nat (N.size_nat fuel) + 2) + 1.
Proof.
  rewrite T_count_unfold.
  (* [T_loopN_le] bounds the loop by [c_loopN * (Phi s + Tstop + size fuel + 1)], with the
     potential [Phi s = 5 * length (snd s) + one bits of (fst s)] and [Tstop = 1]. *)
  enough (Hloop : T_loopN count_step_fuel T_count_step_fuel fuel (0, l) <=
    c_loopN * (5 * N.of_nat (length l) + N.popcount 0 + 1 + N.of_nat (N.size_nat fuel) + 1))
    by (cbn [N.popcount] in Hloop; lia).
  apply (T_loopN_le (N * list A) N count_step_fuel T_count_step_fuel (fun _ => True)
    (fun s => 5 * N.of_nat (length (snd s)) + N.popcount (fst s)) 1 fuel (0, l)).
  - (* A step that continues removes one element and increments the count. *)
    intros [c [| x r]] s1 _ Hstep; cbn in Hstep; [discriminate |].
    injection Hstep as <-. split; [exact I |].
    pose proof (T_count_step_fuel_credit c x r) as Hcredit. cbn [fst snd length].
    rewrite Nat2N.inj_succ. lia.
  - (* The step on an empty list stops, and costs 1. *)
    intros [c [| x r]] res _ Hstep; cbn in Hstep; [| discriminate].
    time_unfold @T_count_step_fuel. lia.
  - (* The invariant is [True]. *)
    exact I.
Qed.
