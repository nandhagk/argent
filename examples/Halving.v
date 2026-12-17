(** * Well-founded recursion by halving

    [log2] and [halves] recurse on half of their argument.  Half of a number is not a
    structural subterm, so both use [Fix] over [N.lt].
    - [TimeFun] derives their time functions like any others.
    - [Wf.T_Fix_le] bounds a [Fix] with a potential [Phi].  If each step, plus 1 for its own
      call, costs at most [Phi x] when every recursive call on [y] costs at most [Phi y + 1],
      the whole recursion from [x] costs at most [Phi x + 1].
    - [log2] makes one recursive call and adds one to its result, a binary number.  A single
      addition costs the bit length of the result, but the results are 0, 1, 2, ... so the one
      bits of the results pay for the carries, and the time is linear in the bit length of the
      argument ([T_log2_le]).  [Wf.T_Fix_post_le] bounds such a [Fix]: it also takes a predicate
      on results that every step keeps, here "the result is the bit length less one".
    - [halves] makes two recursive calls and no arithmetic on results, so its time is linear in
      the value of its argument ([T_halves_le]).

    For example, [log2 1000] is 9, and its time is at most
    [7 * size + 4 = 74] steps, where [size = N.size_nat 1000 = 10].

    Builds on: Time Tactics Std *)

From Stdlib Require Import Lia PArith NArith.
From Argent Require Import Time Tactics Std.

Local Open Scope N_scope.

(** Halving a positive number makes it smaller. *)
Lemma div2_lt (x : N) (q : positive) : x = N.pos q -> (N.div2 x < x)%N.
Proof.
  intros ->. destruct q; cbn [N.div2]; lia.
Qed.

(** * One recursive call *)

(** One step of the binary logarithm: 0 at 0 and at 1, and one more than the logarithm of the
    half otherwise.  The recursive call [rec] needs a proof that the half is smaller.  That
    proof is [div2_lt x q E], where [E : x = N.pos q] comes from the match itself: the clause
    [return x = x' -> nat] makes each branch take an equation for its own case, and
    [eq_refl] at the end provides it.  This is called a convoy match. *)
Definition log2_step (x : N) (rec : forall y : N, (y < x)%N -> N) : N :=
  match x as x' return x = x' -> N with
  | N0 => fun _ => 0
  | N.pos q => fun E =>
    match q with
    | xH => 0
    | _ => N.succ (rec (N.div2 x) (div2_lt x q E))
    end
  end eq_refl.

(** [T_log2_step x rec T_rec] has an extra argument [T_rec], the companion of [rec]: a
    recursive call [rec y h] costs [T_rec y h].  Proofs cost nothing. *)
TimeFun log2_step.

(** [N.lt_wf_0] is built from a lemma that ends in [Qed], so it never reduces to a
    constructor, and a [Fix] over it gets stuck under [vm_compute].
    [Acc_intro_generator 64] puts [2 ^ 64] constructors in front of it, built lazily, so
    that [log2] runs. *)
Definition log2 (x : N) : N :=
  Fix (Acc_intro_generator 64 N.lt_wf_0) (fun _ => N) log2_step x.

TimeFun log2.

Example log2_runs : log2 1000 = 9.
Proof.
  vm_compute. reflexivity.
Qed.


(** [log2 x] is the bit length of [x], less one, for positive [x]. *)
Definition log2_result (x : N) : N := N.pred (N.of_nat (N.size_nat x)).

(** The potential of [log2].  With [s] the bit length of [x], it is [6 * s + (s - ones) + 2],
    where [ones] counts the one bits of the result [s - 1].  The result grows by one at each
    level, and the one bits of the results pay for the carries of those increments. *)
Definition log2_phi (x : N) : N :=
  let s := N.of_nat (N.size_nat x) in
  6 * s + (s - N.popcount (N.pred s)) + 2.

(** [log2] takes at most [7 * size + 4] steps, where [size] is the bit length of the argument.
    A level costs the call of the step (1), the halving (1), the call of the recursive closure
    (1) and the strict step of the bound (1), which make 4, and the increment of the result
    costs 3 more than the one bits that it changes ([N.succ_credit]).  The potential carries
    these 7 per level, with 6 in [6 * s] and 1 in [s - ones].  The results, [0, 1, ..., size - 1],
    are known exactly, so [Wf.T_Fix_post_le] takes the predicate that the result is
    [log2_result]. *)
Theorem T_log2_le (x : N) : T_log2 x <= 7 * N.of_nat (N.size_nat x) + 4.
Proof.
  time_unfold @T_log2.
  enough (Hfix : Wf.T_Fix (Acc_intro_generator 64 N.lt_wf_0) (fun _ => N) log2_step
    (fun x rec T_rec => T_log2_step x rec T_rec) x <= log2_phi x + 1).
  { pose proof (N.popcount_le_size (N.pred (N.of_nat (N.size_nat x)))).
    unfold log2_phi in Hfix. lia. }
  refine (proj2 (Wf.T_Fix_post_le (fun _ => N) _ (fun y r => r = log2_result y) _ _
    log2_phi _ x)).
  intros y rec T_rec Hpost Hrec. time_unfold T_log2_step.
  destruct y as [| q].
  - (* At 0 the step stops at once. *)
    cbn [log2_step]. unfold log2_result, log2_phi.
    cbn [N.size_nat N.of_nat N.popcount N.pred]. split; lia.
  - (* At [N.pos q], the step halves its argument and calls [rec] on the half, unless
       [q = 1].  The half has one bit fewer, and the result of the call is its bit length less
       one, so the step adds one to it. *)
    pose proof (Hrec (N.div2 (N.pos q)) (div2_lt (N.pos q) q eq_refl)) as Hhalf.
    pose proof (Hpost (N.div2 (N.pos q)) (div2_lt (N.pos q) q eq_refl)) as Hbits.
    pose proof (N.T_div2_le (N.pos q)) as Hdiv2.
    destruct q as [q | q |].
    all: cbn [log2_step log2_result N.div2 N.size_nat Pos.size_nat] in *;
      unfold log2_result, log2_phi in *; cbn [N.div2 N.size_nat Pos.size_nat] in *;
      rewrite ?Nat2N.inj_succ in *.
    1,2: (pose proof (Pos.size_nat_pos q) as Hpos;
      rewrite Hbits;
      pose proof (N.succ_credit (N.pred (N.of_nat (Pos.size_nat q)))) as Hcredit;
      rewrite (N.succ_pred (N.of_nat (Pos.size_nat q)) ltac:(lia)) in Hcredit;
      rewrite ?N.pred_succ;
      pose proof (N.popcount_le_size (N.pred (N.of_nat (Pos.size_nat q)))) as Hp1;
      pose proof (N.popcount_le_size (N.of_nat (Pos.size_nat q))) as Hp2;
      pose proof (N.size_nat_le (N.of_nat (Pos.size_nat q))) as Hs;
      pose proof (N.size_nat_le (N.pred (N.of_nat (Pos.size_nat q)))) as Hs1;
      split; lia).
    rewrite N.pred_succ. cbn [N.of_nat N.popcount]. split; lia.
Qed.

(** * Two recursive calls *)

Inductive tree : Type :=
  | Leaf
  | Node (l r : tree).

(** One step of [halves]: a leaf at 0 and at 1, and otherwise a node whose two children are
    the trees of the half, each computed by its own recursive call. *)
Definition halves_step (x : N) (rec : forall y : N, (y < x)%N -> tree) : tree :=
  match x as x' return x = x' -> tree with
  | N0 => fun _ => Leaf
  | N.pos q => fun E =>
    match q with
    | xH => Leaf
    | _ => Node (rec (N.div2 x) (div2_lt x q E)) (rec (N.div2 x) (div2_lt x q E))
    end
  end eq_refl.

TimeFun halves_step.

Definition halves (x : N) : tree :=
  Fix (Acc_intro_generator 64 N.lt_wf_0) (fun _ => tree) halves_step x.

TimeFun halves.

(** The potential of [halves].  [8 * x - 6] pays for two calls on [x / 2], each costing at
    most [8 * (x / 2) - 6 + 1], plus the step itself. *)
Definition halves_phi (x : N) : N :=
  match x with
  | N0 => 2
  | N.pos p => 8 * N.pos p - 6
  end.

(** [halves x] takes time linear in the value of [x]. *)
Theorem T_halves_le (x : N) : T_halves x <= 8 * x + 4.
Proof.
  time_unfold @T_halves.
  (* [Wf.T_Fix_le] bounds the recursion by [halves_phi x + 1]. *)
  enough (Hfix : Wf.T_Fix (Acc_intro_generator 64 N.lt_wf_0) (fun _ => tree) halves_step
    (fun x rec T_rec => T_halves_step x rec T_rec) x <= halves_phi x + 1).
  { destruct x as [| p]; cbn [halves_phi] in *; lia. }
  apply (Wf.T_Fix_le (fun _ => tree) _ _ _ halves_phi).
  intros y rec T_rec Hrec. time_unfold T_halves_step.
  destruct y as [| q].
  - (* At 0 the step stops at once. *)
    cbn [halves_phi]. lia.
  - (* At [N.pos q], the step makes two equal recursive calls on the half, unless [q = 1]. *)
    pose proof (Hrec (N.div2 (N.pos q)) (div2_lt (N.pos q) q eq_refl)) as Hhalf.
    pose proof (N.T_div2_le (N.pos q)) as Hdiv2.
    destruct q as [q | q |]; cbn [N.div2 halves_phi] in *; lia.
Qed.
