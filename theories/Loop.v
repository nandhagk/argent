(** * Loops

    A loop whose state doesn't get structurally smaller is not a [Fixpoint] that Rocq accepts.
    Ways to write one, each with a lemma that bounds its time:
    - [loop] takes a step function that returns either a smaller state, with a proof that it is
      smaller, or a result.  It recurses on an accessibility proof.  Extraction erases the
      proof, so the extracted code is a plain recursive function without fuel.
    - [loop_fuel] runs the step function at most [fuel] times, with unary fuel.  It is the
      reference for specifications and proofs.  Code uses [loop] or [loopN], the loop of
      [LoopN] with binary fuel, which [loopN_fuel_eq] equates with [loop_fuel].
    - Both bounds come from a potential [Phi]: each step pays its own cost and the cost of its
      call from a strict decrease of [Phi].  The bounds hold for every accessibility proof and
      every amount of fuel.
    - The fuel loop has two more bounds that count the fuel: [T_loop_fuel_inv_le] charges at most
      [c] for each step under an invariant, and [T_loop_fuel_amort_le] lets the potential rise by
      an allowance for each step.
    - [loop_fuel_inv] proves a property of the result of a fuel loop from an invariant that
      every continuing step keeps.

    For example, a countdown whose step goes from [n + 1] to [n] and costs 1 meets the premises
    of [T_loop_le] with the potential [fun n => 2 * n] and a last step of cost 1.  So the loop
    from [n] costs at most [2 * n + 2].

    Builds on: Time *)

From Stdlib Require Import Lia NArith.
From Argent Require Import Time.

(** Induction on accessibility proofs, with a motive that depends on the proof.  The proof of
    [T_loop_le] uses it. *)
Scheme Acc_ind_dep := Induction for Acc Sort Prop.

(** * The accessibility loop *)

(** Run [step] from [s] until it returns a result [inr r].  A step that continues returns a
    smaller state [s1] with a proof [Hlt : lt s1 s], so the recursion follows the accessibility
    proof [H] down. *)
Fixpoint loop {S R : Type} (lt : S -> S -> Prop) (step : forall s, {s1 : S | lt s1 s} + R)
    (s : S) (H : Acc lt s) {struct H} : R :=
  match step s with
  | inl (exist _ s1 Hlt) => loop lt step s1 (Acc_inv H Hlt)
  | inr r => r
  end.

TimeFun loop.

(** When each continuing step keeps [Inv] and pays its cost and its call from a strict decrease
    of [Phi], and the last step costs at most [Tstop], the whole loop from [s] costs at most
    [Phi s + Tstop + 1]. *)
Theorem T_loop_le {S R : Type} (lt : S -> S -> Prop)
    (step : forall s, {s1 : S | lt s1 s} + R) (T_step : S -> N) (Inv : S -> Prop)
    (Phi : S -> N) (Tstop : N) :
  (forall s s1 Hlt, Inv s -> step s = inl (exist _ s1 Hlt) ->
    Inv s1 /\ (T_step s + Phi s1 < Phi s)%N) ->
  (forall s r, Inv s -> step s = inr r -> (T_step s <= Tstop)%N) ->
  forall s (H : Acc lt s), Inv s -> (T_loop lt step T_step s H <= Phi s + Tstop + 1)%N.
Proof.
  intros Hgo Hstop s H. induction H as [s Hacc IH] using Acc_ind_dep. intros Hinv.
  time_unfold @T_loop. cbn [Acc_inv]. destruct (step s) as [[s1 Hlt] | r] eqn:Hstep.
  - destruct (Hgo s s1 Hlt Hinv Hstep) as [Hinv1 Hdec].
    specialize (IH s1 Hlt Hinv1). lia.
  - specialize (Hstop s r Hinv Hstep). lia.
Qed.

(** * The fuel loop *)

(** Iterate [step] from [s] at most [fuel] times.  [inl s] is the state where the fuel ran
    out, and [inr r] is a result.  The fuel is unary, so this loop is the reference for
    specifications and proofs.  Code uses [loop] or [loopN]. *)
Fixpoint loop_fuel {St R : Type} (step : St -> St + R) (fuel : nat) (s : St) : St + R :=
  match fuel with
  | 0 => inl s
  | S f =>
    match step s with
    | inl s1 => loop_fuel step f s1
    | inr r => inr r
    end
  end.

TimeFun loop_fuel.

(** The bound of [T_loop_le] for the fuel loop.  It holds for every amount of fuel. *)
Theorem T_loop_fuel_le {St R : Type} (step : St -> St + R) (T_step : St -> N)
    (Inv : St -> Prop) (Phi : St -> N) (Tstop : N) :
  (forall s s1, Inv s -> step s = inl s1 -> Inv s1 /\ (T_step s + Phi s1 < Phi s)%N) ->
  (forall s r, Inv s -> step s = inr r -> (T_step s <= Tstop)%N) ->
  forall fuel s, Inv s -> (T_loop_fuel step T_step fuel s <= Phi s + Tstop + 1)%N.
Proof.
  intros Hgo Hstop fuel. induction fuel as [| fuel IH]; intros s Hinv;
    time_unfold @T_loop_fuel.
  - lia.
  - destruct (step s) as [s1 | r] eqn:Hstep.
    + destruct (Hgo s s1 Hinv Hstep) as [Hinv1 Hdec]. specialize (IH s1 Hinv1). lia.
    + specialize (Hstop s r Hinv Hstep). lia.
Qed.

(** The bound of [T_loop_fuel_le] with a state invariant and a cost per step.  When every
    continuing step keeps [Inv] and every step from a state with [Inv] costs at most [c], the
    loop costs at most [c + 1] per unit of fuel, plus 1.  The bound does not depend on the
    state. *)
Theorem T_loop_fuel_inv_le {St R : Type} (step : St -> St + R) (T_step : St -> N)
    (Inv : St -> Prop) (c : N) :
  (forall s s1, Inv s -> step s = inl s1 -> Inv s1) ->
  (forall s, Inv s -> (T_step s <= c)%N) ->
  forall fuel s, Inv s -> (T_loop_fuel step T_step fuel s <= (c + 1) * N.of_nat fuel + 1)%N.
Proof.
  intros Hkeep Hcost fuel. induction fuel as [| fuel IH]; intros s Hinv;
    time_unfold @T_loop_fuel; [lia |].
  rewrite Nat2N.inj_succ. pose proof (Hcost s Hinv).
  destruct (step s) as [s1 | r] eqn:Hstep.
  - pose proof (IH s1 (Hkeep s s1 Hinv Hstep)). nia.
  - nia.
Qed.

(** The bound of [T_loop_fuel_le] with a non-strict potential.  Each continuing step pays for
    itself, and for the rise of the potential, from an allowance [allow] per step, and the last
    step costs at most [stop].  Then the loop from [s] costs at most [Phi s], plus [allow + 1]
    per unit of fuel, plus [stop + 1]. *)
Theorem T_loop_fuel_amort_le {St R : Type} (step : St -> St + R) (T_step : St -> N)
    (Inv : St -> Prop) (Phi : St -> N) (allow stop : N) :
  (forall s s1, Inv s -> step s = inl s1 ->
    Inv s1 /\ (T_step s + Phi s1 <= Phi s + allow)%N) ->
  (forall s r, Inv s -> step s = inr r -> (T_step s <= stop)%N) ->
  forall fuel s, Inv s ->
    (T_loop_fuel step T_step fuel s <= Phi s + (allow + 1) * N.of_nat fuel + stop + 1)%N.
Proof.
  intros Hgo Hstop fuel. induction fuel as [| fuel IH]; intros s Hinv;
    time_unfold @T_loop_fuel; [lia |].
  rewrite Nat2N.inj_succ. destruct (step s) as [s1 | r] eqn:Hstep.
  - destruct (Hgo s s1 Hinv Hstep) as [Hinv1 Hpay]. pose proof (IH s1 Hinv1). nia.
  - pose proof (Hstop s r Hinv Hstep). nia.
Qed.

(** An invariant that every continuing step keeps holds of the result of a fuel loop. *)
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
