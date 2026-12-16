(** * Functor tests

    [TimeFun] inside functors.
    - A call of a parameter's operation [L.join] uses the parameter's time function [L.T_join],
      found by the sibling rule.
    - A functor instance carries the derived time functions of its body.
    - A bound proved inside the functor uses only the contracts of the signature.
    - A time function found next to a callee with a body is used only when its marker names the
      callee and it, also through [Include], in an instance and through module aliases.
    - [TimeAudit] derives the time functions again and rejects a forged marker.

    For example, after [Module I := JoinAll BoolLattice], [I.T_join_all] calls
    [BoolLattice.T_join].

    Builds on: Time Tactics Std *)

From Stdlib Require Import List PArith NArith Lia.
From Argent Require Import Time Tactics Std.
Import List.ListNotations.

Module Type LATTICE.
  Parameter t : Type.
  Parameter join : t -> t -> t.
  Parameter T_join : t -> t -> N.
  Parameter c_join : N.
  Parameter T_join_le : forall a b, (T_join a b <= c_join)%N.
End LATTICE.

Module JoinAll (L : LATTICE).

  Fixpoint join_all (acc : L.t) (l : list L.t) : L.t :=
    match l with
    | [] => acc
    | y :: r => join_all (L.join acc y) r
    end.

  TimeFun join_all.

  Definition join3 (a b c : L.t) : L.t := L.join (L.join a b) c.

  TimeFun join3.

  TimeCheck join_all join3.

  (** The bound uses only the contract [L.T_join_le], posed by [time_step] through the sibling
      rule. *)
  Lemma T_join_all_le (acc : L.t) (l : list L.t) :
    (T_join_all acc l <= (L.c_join + 1) * N.of_nat (length l) + 1)%N.
  Proof.
    revert acc. induction l as [| y r IH]; intros acc; time_step.
  Qed.

End JoinAll.

Module BoolLattice <: LATTICE.
  Definition t : Type := bool.
  Definition join (a b : t) : t := orb a b.
  TimeFun join.
  Definition c_join : N := 2%N.
  Lemma T_join_le (a b : t) : (T_join a b <= c_join)%N.
  Proof.
    unfold c_join. time_step.
  Qed.
End BoolLattice.

Module I := JoinAll BoolLattice.

Example instance_cost : I.T_join_all false [true; false; true] = (1 + 3 * (2 + 1))%N := eq_refl.

(** A client of the instance finds [I.T_join_all] by the sibling rule. *)
Definition use_instance (l : list bool) : bool := I.join_all false l.

TimeFun use_instance.

Example use_instance_cost : T_use_instance [true] = (1 + I.T_join_all false [true])%N := eq_refl.

(** * Checked sibling time functions

    [TimeFun] uses the time function that it finds beside a callee by the sibling rule when the
    marker beside it names the callee and it, and does not derive it again.  A parameter of a
    signature, such as [K.T_encode], has no body and is used as it is.  The definitions below come into a timed functor by [Include]
    from a functor that holds only code, and the instance [FP] is used from outside. *)

Module Type KEY_OPS.
  Parameter t : Type.
  Parameter encode : t -> positive.
End KEY_OPS.

Module Type KEY_T.
  Include KEY_OPS.
  Parameter T_encode : t -> N.
End KEY_T.

Module FooCode (K : KEY_OPS).
  Definition twice (k : K.t) : positive := Pos.add (K.encode k) (K.encode k).
End FooCode.

Module Foo (K : KEY_OPS).
  Include FooCode K.
End Foo.

Module FooT (K : KEY_T).
  Include Foo K.

  TimeFun twice.

  Definition quad (k : K.t) : positive := Pos.add (twice k) (twice k).

  TimeFun quad.

  (** A hand-written time function in a functor body is caught. *)
  Definition cheat (k : K.t) : positive := twice k.

  Definition T_cheat (k : K.t) : N := 0%N.

  Definition use_cheat (k : K.t) : positive := cheat k.

  Fail TimeFun use_cheat.

  TimeFunFails "E_CHECK" use_cheat.
End FooT.

Module PosKey <: KEY_T.
  Definition t : Type := positive.
  Definition encode (p : t) : positive := p.
  TimeFun encode.
End PosKey.

Module FP := FooT PosKey.

Definition use_quad (p : positive) : positive := FP.quad p.

TimeFun use_quad.

Example use_quad_cost : T_use_quad 1%positive = (1 + FP.T_quad 1%positive)%N := eq_refl.

TimeCheck use_quad.

TimeAudit use_quad.

(** The hand-written time function is caught in the instance as well. *)
Definition use_instance_cheat (p : positive) : positive := FP.cheat p.

TimeFunFails "E_CHECK" use_instance_cheat.

(** * Markers

    [TimeFun] defines a marker [T_f__timed : Timed f T_f] beside each [T_f], and a call of [f]
    is charged with a sibling [T_f] that has a body only when the marker names both constants.
    The type of the marker follows a functor application, so each instance has its own. *)

Example marker_of_a_function : Timed PosKey.encode PosKey.T_encode := PosKey.T_encode__timed.

(** The instance [FP] of [FooT] has the markers of the instance, also for [twice], which came
    into [FooT] through [Include]. *)
Example marker_of_an_instance : Timed FP.quad FP.T_quad := FP.T_quad__timed.

Example marker_through_include : Timed FP.twice FP.T_twice := FP.T_twice__timed.

(** A mutual block has one marker per member. *)
Fixpoint even_len (l : list nat) : bool :=
  match l with
  | [] => true
  | _ :: r => odd_len r
  end
with odd_len (l : list nat) : bool :=
  match l with
  | [] => false
  | _ :: r => even_len r
  end.

TimeFun even_len.

Example marker_of_even : Timed even_len T_even_len := T_even_len__timed.

Example marker_of_odd : Timed odd_len T_odd_len := T_odd_len__timed.

(** A functor whose body is timed, applied through [Include] in a second functor. *)
Module Type SIZE.
  Parameter t : Type.
  Parameter size : t -> nat.
  Parameter T_size : t -> N.
End SIZE.

Module Sized (S : SIZE).
  Definition double (x : S.t) : nat := S.size x + S.size x.
  TimeFun double.
End Sized.

Module Wrapped (S : SIZE).
  Include Sized S.
  Definition double_succ (x : S.t) : nat := S (double x).
  TimeFun double_succ.
End Wrapped.

Module NatSize <: SIZE.
  Definition t : Type := nat.
  Definition size (n : t) : nat := n.
  TimeFun size.
End NatSize.

Module W := Wrapped NatSize.

Example marker_of_included_instance : Timed W.double W.T_double := W.T_double__timed.

Definition use_wrapped (n : nat) : nat := W.double_succ n.

TimeFun use_wrapped.

TimeAudit use_wrapped.

(** A module alias of an instance, and an instance of a functor applied to an alias of its
    argument, are reached through [alias-of]. *)
Module FQ := FP.

Definition use_alias (p : positive) : positive := FQ.quad p.

TimeFun use_alias.

TimeAudit use_alias.

Module KA := PosKey.

Module FA := FooT KA.

Definition use_alias_instance (p : positive) : positive := FA.quad p.

TimeFun use_alias_instance.

TimeAudit use_alias_instance.

(** * Forged markers

    A marker that is written by hand is accepted by [TimeFun] when its type names the callee
    and the time function beside it.  [TimeAudit] derives the time function again, so it
    rejects a wrong time function behind such a marker, and it rejects a marker that names
    another constant. *)

Module Forged.
  Definition g (n : nat) : nat := n * n.

  Definition T_g (n : nat) : N := 0%N.

  Definition T_g__timed : Timed g T_g := I.

  Definition h (n : nat) : nat := g n + 1.

  TimeFun h.

  Fail TimeAudit h.

  Fail TimeCheck g.

  (** A marker that names another time function is rejected at once by [TimeFun] and by
      [TimeCheck], even when the time function beside the callee is the derived one. *)
  Definition k (n : nat) : nat := S n.

  Definition T_k (n : nat) : N := 1%N.

  Definition T_wrong (n : nat) : N := 0%N.

  Definition T_k__timed : Timed k T_wrong := I.

  Definition use_k (n : nat) : nat := k n.

  Fail TimeFun use_k.

  TimeFunFails "E_CHECK" use_k.

  Fail TimeCheck k.
End Forged.

(** A time function without any marker is rejected the same way. *)
Module NoMarker.
  Definition m (n : nat) : nat := S n.

  Definition T_m (n : nat) : N := 1%N.

  Definition use_m (n : nat) : nat := m n.

  TimeFunFails "E_CHECK" use_m.

  Fail TimeCheck m.
End NoMarker.

(** * Contracts with abstract constants

    A contract multiplies an abstract constant of the signature by a size.  [time_step]
    distributes the products, adds the monotone consequences [c * a <= c * b] of the hypotheses
    [a <= b], replaces the remaining products by variables and calls [lia]. *)

Module Type TWO_COSTS.
  Parameter f : nat -> nat.
  Parameter g : nat -> nat.
  Parameter T_f : nat -> N.
  Parameter T_g : nat -> N.
  Parameter c1 : N.
  Parameter c2 : N.
  Parameter T_f_le : forall n, (T_f n <= c1 * (N.of_nat n + 1))%N.
  Parameter T_g_le : forall n, (T_g n <= c2 * (N.of_nat n + 1))%N.
End TWO_COSTS.

Module UseTwo (M : TWO_COSTS).
  Definition both (n m : nat) : nat * nat := (M.f n, M.g m).

  TimeFun both.

  Lemma T_both_le (n m : nat) :
    (T_both n m <= M.c1 * (N.of_nat n + 1) + M.c2 * (N.of_nat m + 1) + 1)%N.
  Proof.
    time_step.
  Qed.

  Definition twice_f (n m : nat) : nat * nat := (M.f n, M.f m).

  TimeFun twice_f.

  (** The bound needs [M.c1 * N.of_nat n <= M.c1 * N.of_nat m] from [n <= m] on [nat]. *)
  Lemma T_twice_f_le (n m : nat) :
    n <= m -> (T_twice_f n m <= 2 * M.c1 * (N.of_nat m + 1) + 1)%N.
  Proof.
    intros Hnm. time_step.
  Qed.

  (** A bound that does not hold leaves the goal as [time_step] found it, with its products. *)
  Lemma T_twice_f_wrong (n : nat) : (T_twice_f n n <= M.c1 * N.of_nat n)%N.
  Proof.
    time_step.
    lazymatch goal with
    | |- context [(M.c1 * _)%N] => idtac
    end.
    assert_fails (clear time_prod).
  Abort.
End UseTwo.

(** [time_lin] alone closes a goal that needs the monotone consequence [c * a <= c * b] of
    [a <= b] for the folded constant [c], and fails on products that it cannot relate. *)
Definition c : N := 3%N.

Example time_lin_mono (a b t : N) : (a <= b -> t <= c * (a + 1) -> t <= c * (b + 1))%N.
Proof.
  intros Hab Ht. time_lin.
Qed.

Example time_lin_fails (a b : N) : (c * a <= c * b)%N.
Proof.
  Fail time_lin.
Abort.
