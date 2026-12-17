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
    - A binary operation costs its bit length, so a step that decrements a number costs more
      for a longer number, and the bounds below say so.

    For example, [countdown 3] steps from 3 to 2, 1 and 0, and stops there.  The bit length of
    3 is 2, so with the potential [6 * k] its time is at most [6 * 3 + 3].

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

(** A step from a number [k] below [n] costs 1 for the call and at most [size n + 2] for the
    decrement, where [size n] is the bit length of [n]. *)
Lemma T_count_step_le (n k : N) :
  k <= n -> T_count_step k <= N.of_nat (N.size_nat n) + 3.
Proof.
  intros Hk. pose proof (N.size_nat_mono k n Hk) as Hsize.
  destruct k as [| p]; time_unfold @T_count_step; [lia |].
  pose proof (N.T_pred_le (N.pos p)). lia.
Qed.

(** The countdown from [n] costs at most [(size n + 4) * n + 3].  The potential [(size n + 4) * k]
    drops by [size n + 4] at each step, which pays for the step, [size n + 3] at most, and for its
    recursive call. *)
Theorem T_countdown_le (n : N) :
  T_countdown n <= (N.of_nat (N.size_nat n) + 4) * n + 3.
Proof.
  rewrite T_countdown_unfold.
  (* [T_loop_le] bounds the loop by [Phi n + Tstop + 1], with [Phi k = (size n + 4) * k] and
     [Tstop = 1]. *)
  enough (Hloop : T_loop N.lt count_step T_count_step n (Acc_intro_generator 32 N.lt_wf_0 n)
                  <= (N.of_nat (N.size_nat n) + 4) * n + 1 + 1) by lia.
  apply (T_loop_le N.lt count_step T_count_step (fun k => k <= n)
    (fun k => (N.of_nat (N.size_nat n) + 4) * k) 1).
  - (* A step from a positive [k] continues with [k - 1]: it costs at most [size n + 3], and
       the potential drops by [size n + 4]. *)
    intros k s1 Hlt Hk Hstep. destruct k as [| p]; cbn in Hstep; [discriminate |].
    injection Hstep as <-. split; [lia |].
    pose proof (T_count_step_le n (N.pos p) Hk). nia.
  - (* The step at 0 stops, and costs 1. *)
    intros k r _ Hstep. destruct k as [| p]; [| cbn in Hstep; discriminate].
    time_unfold @T_count_step. lia.
  - (* The invariant holds at the start. *)
    lia.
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

(** Counting a list costs at most [c_loopN * ((size L + 3) * L + size fuel + 2) + 1], where [L]
    is the length of the list and [size] is the bit length.  Each step costs at most
    [size L + 2] for the increment of a count that is at most [L], and each unit of fuel pays
    the amortised decrement [c_loopN]. *)
Theorem T_count_le {A : Type} (fuel : N) (l : list A) :
  T_count fuel l <=
  c_loopN * ((N.of_nat (N.size_nat (N.of_nat (length l))) + 3) * N.of_nat (length l)
             + N.of_nat (N.size_nat fuel) + 2) + 1.
Proof.
  rewrite T_count_unfold.
  (* [T_loopN_le] bounds the loop by [c_loopN * (Phi s + Tstop + size fuel + 1)], with the
     potential [Phi s = (size L + 3) * length (snd s)] and [Tstop = 1].  The invariant says that
     the count and the rest of the list add up to [L]. *)
  enough (Hloop : T_loopN count_step_fuel T_count_step_fuel fuel (0, l) <=
    c_loopN * ((N.of_nat (N.size_nat (N.of_nat (length l))) + 3) * N.of_nat (length l)
               + 1 + N.of_nat (N.size_nat fuel) + 1)) by lia.
  apply (T_loopN_le (N * list A) N count_step_fuel T_count_step_fuel
    (fun s => fst s + N.of_nat (length (snd s)) = N.of_nat (length l))
    (fun s => (N.of_nat (N.size_nat (N.of_nat (length l))) + 3) * N.of_nat (length (snd s)))
    1 fuel (0, l)).
  - (* A step that continues removes one element: it costs at most [size L + 2], and the
       potential drops by [size L + 3]. *)
    intros [c [| x r]] s1 Hinv Hstep; cbn in Hstep; [discriminate |].
    injection Hstep as <-. cbn [fst snd length] in *. split; [lia |].
    assert (Hc : c <= N.of_nat (length l)) by lia.
    pose proof (N.size_nat_mono c (N.of_nat (length l)) Hc) as Hsize.
    pose proof (N.T_succ_le c). time_unfold @T_count_step_fuel. cbn [fst snd length].
    nia.
  - (* The step on an empty list stops, and costs 1. *)
    intros [c [| x r]] res _ Hstep; cbn in Hstep; [| discriminate].
    time_unfold @T_count_step_fuel. lia.
  - (* The invariant holds at the start. *)
    cbn [fst snd]. lia.
Qed.
