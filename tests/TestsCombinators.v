(** * Tests of sums, combinator bounds and registered functions

    The additions of Std and Loop that bound loops over lists and fuel loops:
    - [sum_N] and its algebra;
    - the bounds [T_fold_left_sum_le], [T_fold_left_inv_le] and their versions for
      [fold_right], [map] and [filter];
    - [T_loop_fuel_inv_le], [T_loop_fuel_amort_le] and [loop_fuel_inv];
    - the standard-library functions that Std registers.

    For example, [fold_left_sum] bounds a fold whose step costs [x + 1] on the element [x] by
    the sum of these costs over the list.

    Builds on: Time Tactics Std Loop *)

From Stdlib Require Import List Lia PArith NArith ZArith Arith.
From Argent Require Import Time Tactics Std Loop.
Import List.ListNotations.

Local Open Scope N_scope.

(** * Sums over lists *)

(** [sum_N] adds the values of the function over the list. *)
Example sum_N_value : sum_N (fun x => N.of_nat x) [1; 2; 3]%nat = 6 := eq_refl.

(** A constant summand is counted once for each element. *)
Example sum_N_const_example : sum_N (fun _ => 3) [1; 2; 3; 4]%nat = 12 :=
  sum_N_const 3 [1; 2; 3; 4]%nat.

(** A pointwise bound on the members gives a bound on the sums. *)
Example sum_N_le_example :
  sum_N (fun x => N.of_nat x) [1; 2; 3]%nat <= sum_N (fun x => N.of_nat x + 1) [1; 2; 3]%nat :=
  sum_N_le _ _ _ (fun x _ => N.le_add_r _ _).

(** The pointwise bound is needed only on members of the list. *)
Example sum_N_le_members (l : list nat) :
  (forall x, In x l -> (x <= 5)%nat) ->
  sum_N (fun x => N.of_nat x) l <= sum_N (fun _ => 5) l.
Proof.
  intros Hl. apply sum_N_le. intros x Hx. specialize (Hl x Hx). lia.
Qed.

(** The sum of a pointwise sum is the sum of the sums. *)
Example sum_N_add_example (l : list nat) :
  sum_N (fun x => N.of_nat x + 2) l = sum_N (fun x => N.of_nat x) l + sum_N (fun _ => 2) l :=
  sum_N_add (fun x => N.of_nat x) (fun _ => 2) l.

(** A constant factor passes through the sum. *)
Example sum_N_scale_example (l : list nat) :
  sum_N (fun x => 3 * N.of_nat x) l = 3 * sum_N (fun x => N.of_nat x) l :=
  sum_N_scale 3 (fun x => N.of_nat x) l.

(** The sum over an append is the sum over its two parts. *)
Example sum_N_app_example (l m : list nat) :
  sum_N (fun x => N.of_nat x) (l ++ m) =
  sum_N (fun x => N.of_nat x) l + sum_N (fun x => N.of_nat x) m :=
  sum_N_app (fun x => N.of_nat x) l m.

(** * Folds *)

(** [fold_left] with a step that costs [x + 1] on the element [x] costs the sum of these. *)
Example fold_left_sum (l : list nat) :
  List.T_fold_left (fun a x => Nat.add x a) (fun a x => Nat.T_add x a) l 0%nat <=
  N.of_nat (length l) + sum_N (fun x => N.of_nat x + 1) l + 1 :=
  List.T_fold_left_sum_le _ _ (fun x => N.of_nat x + 1) l 0%nat (fun x _ st => Nat.T_add_le x st).

(** The invariant that the accumulator is at most 5 carries through [fold_left] and lets the
    step cost depend on it. *)
Example fold_left_inv (l : list nat) :
  (forall x, In x l -> (x <= 5)%nat) ->
  (fold_left Nat.max l 0 <= 5)%nat /\
  List.T_fold_left Nat.max Nat.T_max l 0%nat <= N.of_nat (length l) + sum_N (fun _ => 6) l + 1.
Proof.
  intros Hl.
  apply (List.T_fold_left_inv_le Nat.max Nat.T_max (fun a => (a <= 5)%nat) (fun _ => 6) l 0%nat).
  - lia.
  - intros st x Hst Hx. specialize (Hl x Hx). split.
    + apply Nat.max_lub; assumption.
    + pose proof (Nat.T_max_le st x). lia.
Qed.

(** [fold_right] with a step that costs [x + 1] on the element [x] costs the sum of these. *)
Example fold_right_sum (l : list nat) :
  List.T_fold_right (fun x a => Nat.add x a) (fun x a => Nat.T_add x a) 0%nat l <=
  N.of_nat (length l) + sum_N (fun x => N.of_nat x + 1) l + 1 :=
  List.T_fold_right_sum_le _ _ (fun x => N.of_nat x + 1) 0%nat l (fun x _ st => Nat.T_add_le x st).

(** The invariant carries through [fold_right] from the end of the list. *)
Example fold_right_inv (l : list nat) :
  (forall x, In x l -> (x <= 5)%nat) ->
  (fold_right Nat.max 0 l <= 5)%nat /\
  List.T_fold_right Nat.max Nat.T_max 0%nat l <= N.of_nat (length l) + sum_N (fun _ => 6) l + 1.
Proof.
  intros Hl.
  apply (List.T_fold_right_inv_le Nat.max Nat.T_max (fun a => (a <= 5)%nat) (fun _ => 6) 0%nat l).
  - lia.
  - intros x st Hx Hst. specialize (Hl x Hx). split.
    + apply Nat.max_lub; assumption.
    + pose proof (Nat.T_max_le x st). lia.
Qed.

(** * Maps and filters *)

(** [map] with a callback that costs [x + 1] on the element [x] costs the sum of these. *)
Example map_sum (l : list nat) :
  ListDef.T_map (fun x => S x) (fun x => 1) l <= N.of_nat (length l) + sum_N (fun _ => 1) l + 1 :=
  ListDef.T_map_sum_le _ _ (fun _ => 1) l (fun x _ => N.le_refl 1).

(** The element invariant lets the budget of [map] hold only on the elements that satisfy it. *)
Example map_inv (l : list nat) :
  (forall x, In x l -> (x <= 5)%nat) ->
  ListDef.T_map S (fun x => N.of_nat x) l <=
  N.of_nat (length l) + sum_N (fun _ => 5) l + 1.
Proof.
  intros Hl. apply (ListDef.T_map_inv_le S _ (fun x => (x <= 5)%nat) (fun _ => 5) l Hl).
  intros x _ Hx. lia.
Qed.

(** [filter] with a callback that costs 1 costs the sum of the budgets. *)
Example filter_sum (l : list nat) :
  List.T_filter (fun x => Nat.leb x 3) (fun x => 1) l <=
  N.of_nat (length l) + sum_N (fun _ => 1) l + 1 :=
  List.T_filter_sum_le _ _ (fun _ => 1) l (fun x _ => N.le_refl 1).

(** The element invariant lets the budget of [filter] hold only on the elements that satisfy
    it. *)
Example filter_inv (l : list nat) :
  (forall x, In x l -> (x <= 5)%nat) ->
  List.T_filter (fun x => Nat.leb x 3) (fun x => N.of_nat x) l <=
  N.of_nat (length l) + sum_N (fun _ => 5) l + 1.
Proof.
  intros Hl. apply (List.T_filter_inv_le _ _ (fun x => (x <= 5)%nat) (fun _ => 5) l Hl).
  intros x _ Hx. lia.
Qed.

(** * Fuel loops *)

Definition count_step (n : nat) : nat + nat :=
  match n with
  | 0%nat => inr 0%nat
  | S m => inl m
  end.

TimeFun count_step.

(** Each step of the countdown costs 1, so the loop costs 2 per unit of fuel, plus 1. *)
Example loop_fuel_inv (fuel n : nat) :
  T_loop_fuel count_step T_count_step fuel n <= (1 + 1) * N.of_nat fuel + 1 :=
  T_loop_fuel_inv_le count_step T_count_step (fun _ => True) 1
    (fun _ _ _ _ => I) (fun n _ => N.le_refl 1) fuel n I.

(** The invariant bounds the cost of a step that depends on the state. *)
Example loop_fuel_inv_bounded (fuel n : nat) :
  (n <= 7)%nat ->
  T_loop_fuel count_step (fun s => N.of_nat s) fuel n <= (7 + 1) * N.of_nat fuel + 1.
Proof.
  intros Hn.
  apply (T_loop_fuel_inv_le count_step (fun s => N.of_nat s) (fun s => (s <= 7)%nat) 7).
  - intros s s1 Hs Hstep. destruct s as [| m]; cbn in Hstep; [discriminate |].
    injection Hstep as <-. lia.
  - intros s Hs. lia.
  - exact Hn.
Qed.

(** The countdown from a state at most 7 ends in a state at most 7, or in the result 0. *)
Example loop_fuel_inv_result (fuel n : nat) :
  (n <= 7)%nat ->
  match loop_fuel count_step fuel n with
  | inl s => (s <= 7)%nat
  | inr r => r = 0%nat
  end.
Proof.
  intros Hn.
  apply (Loop.loop_fuel_inv count_step (fun s => (s <= 7)%nat)
    (fun o => match o with inl s => (s <= 7)%nat | inr r => r = 0%nat end)).
  - intros s s1 Hs Hstep. destruct s as [| m]; cbn in Hstep; [discriminate |].
    injection Hstep as <-. lia.
  - intros s r Hs Hstep. destruct s as [| m]; cbn in Hstep; [| discriminate].
    injection Hstep as <-. reflexivity.
  - intros s Hs. exact Hs.
  - exact Hn.
Qed.

(** With the number [n] as the potential, the countdown pays for each step from the potential
    and needs no allowance. *)
Example loop_fuel_amort (fuel n : nat) :
  T_loop_fuel count_step T_count_step fuel n <= N.of_nat n + (0 + 1) * N.of_nat fuel + 1 + 1.
Proof.
  apply (T_loop_fuel_amort_le count_step T_count_step (fun _ => True) (fun s => N.of_nat s) 0 1).
  - intros s s1 _ Hstep. split; [exact I |]. destruct s as [| m]; cbn in Hstep;
      [discriminate |].
    injection Hstep as <-. unfold T_count_step. time_cbn. lia.
  - intros s r _ _. destruct s; unfold T_count_step; time_cbn; lia.
  - exact I.
Qed.

(** * Registered functions

    The time function of each registered function bounds a call on concrete arguments, and a
    client that calls the functions needs no registration of its own. *)

(** [Bool.eqb] costs 1. *)
Example eqb_time : Bool.T_eqb true false <= 1 := Bool.T_eqb_le true false.

(** [Nat.max] is linear in its first argument. *)
Example nat_max_time : Nat.T_max 3 5 <= 4 := Nat.T_max_le 3 5.

(** [Nat.sub] is linear in its first argument. *)
Example nat_sub_time : Nat.T_sub 6 2 <= 7 := Nat.T_sub_le 6 2.

(** [Nat.ltb] is linear in its first argument. *)
Example nat_ltb_time : Nat.T_ltb 2 9 <= 5 := Nat.T_ltb_le 2 9.

(** [Nat.pred] costs 1. *)
Example nat_pred_time : Nat.T_pred 9 <= 1 := Nat.T_pred_le 9.

(** [Nat.pow] multiplies once for each unit of the exponent, and the bound takes a bound on the
    powers. *)
Example nat_pow_time :
  Nat.T_pow 2 3 <= N.of_nat 3 * ((N.of_nat 2 + 1) * (N.of_nat 8 + 2) + 1) + 1 :=
  Nat.T_pow_le 2 3 8 (fun j Hj => ltac:(destruct j as [| [| [| [| j]]]]; cbn; lia)).

(** [Nat.iter] costs [k + 2] for each iteration when the function costs at most [k]. *)
Example nat_iter_time (n x : nat) :
  Nat.T_iter n S (fun _ => 1) x <= (1 + 2) * N.of_nat n + 2 :=
  Nat.T_iter_le n S (fun _ => 1) 1 x (fun _ => N.le_refl 1).

(** [nat_rect], on which [Nat.iter] is defined, costs [k + 1] for each step. *)
Example nat_rect_time (n : nat) :
  Datatypes.T_nat_rect (fun _ => nat) 0%nat (fun _ r => S r) (fun _ _ => 1) n <=
  (1 + 1) * N.of_nat n + 1 :=
  Datatypes.T_nat_rect_le 0%nat (fun _ r => S r) (fun _ _ => 1) 1 n (fun _ _ => N.le_refl 1).

(** [Pos.size] is quadratic in the bit length. *)
Example pos_size_time : Pos.T_size 13 <= N.of_nat 4 * N.of_nat 4 + 1 := Pos.T_size_le 13.

(** [Pos.of_succ_nat] is quadratic in its argument. *)
Example pos_of_succ_nat_time :
  Pos.T_of_succ_nat 4 <= (N.of_nat 4 + 1) * (N.of_nat 4 + 1) := Pos.T_of_succ_nat_le 4.

(** [Pos.max] compares its arguments. *)
Example pos_max_time : Pos.T_max 9 5 <= N.of_nat (Pos.size_nat 9) + 2 := Pos.T_max_le 9 5.

(** [N.mul] is quadratic in the bit lengths. *)
Example n_mul_time :
  N.T_mul 6 5 <=
  N.of_nat (N.size_nat 6) * (N.of_nat (N.size_nat 6) + 2 * N.of_nat (N.size_nat 5) + 2) + 1 :=
  N.T_mul_le 6 5.

(** [N.size] is quadratic in the bit length. *)
Example n_size_time :
  N.T_size 100 <= N.of_nat (N.size_nat 100) * N.of_nat (N.size_nat 100) + 2 := N.T_size_le 100.

(** [N.of_nat] is quadratic in its argument. *)
Example n_of_nat_time : N.T_of_nat 5 <= N.of_nat 5 * N.of_nat 5 + 1 := N.T_of_nat_le 5.

(** [Z.lnot] is linear in the bit length. *)
Example z_lnot_time (z : Z) : Z.T_lnot z <= 3 * N.of_nat (Z.size_nat z) + 7 := Z.T_lnot_le z.

(** [Z.log2] is quadratic in the bit length. *)
Example z_log2_time (z : Z) :
  Z.T_log2 z <= N.of_nat (Z.size_nat z) * N.of_nat (Z.size_nat z) + 2 := Z.T_log2_le z.

(** [flat_map] costs [k + L + 2] for each element when the callback costs at most [k] and returns
    at most [L] elements. *)
Example flat_map_time (l : list nat) :
  List.T_flat_map (fun x => [x; x]) (fun _ => 1) l <=
  (1 + N.of_nat 2 + 2) * N.of_nat (length l) + 1 :=
  List.T_flat_map_le (fun x => [x; x]) (fun _ => 1) 1 2 l (fun _ => N.le_refl 1)
    (fun _ => Nat.le_refl 2).

(** [find] costs [k + 1] for each element when the callback costs at most [k]. *)
Example find_time (l : list nat) :
  List.T_find (fun x => Nat.eqb x 3) (fun x => 1) l <= (1 + 1) * N.of_nat (length l) + 1 :=
  List.T_find_le _ _ 1 l (fun _ => N.le_refl 1).

(** [concat] costs the lengths of the lists, plus 2 for each list, plus 1. *)
Example concat_time (ll : list (list nat)) :
  List.T_concat ll <=
  2 * N.of_nat (length ll) + sum_N (fun l => N.of_nat (length l)) ll + 1 := List.T_concat_le ll.

(** [nth] is linear in the index. *)
Example nth_time (l : list nat) : ListDef.T_nth 2 l 0%nat <= N.of_nat 2 + 1 :=
  ListDef.T_nth_le 2 l 0%nat.

(** A client that calls the registered functions derives its time function without registering
    them, and its bound follows from the bounds of the callees. *)
Definition use_registered (a b : nat) (z : Z) : nat * nat * nat * Z * Z :=
  (Nat.max a b, Nat.sub a b, Nat.pred a, Z.lnot z, Z.log2 z).

TimeFun use_registered.

Example use_registered_time (a b : nat) (z : Z) :
  T_use_registered a b z <=
  2 * N.of_nat a + 2 + (3 * N.of_nat (Z.size_nat z) + 7) +
  (N.of_nat (Z.size_nat z) * N.of_nat (Z.size_nat z) + 2) + 4.
Proof.
  time_bound.
Qed.
