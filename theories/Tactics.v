(** * Tactics for time bounds

    Tactics for goals [T_f args <= bound].
    - [time_step] unfolds the time function on the left by one step, computes the sizes in
      the goal, adds the known bounds of the time functions left in the goal, and tries to
      finish with arithmetic.  A bound on a structurally recursive function usually needs only
      an induction and [time_step].
    - The steps of [time_step] are tactics of their own, for proofs by hand: [time_unfold] (in
      Time), [time_simpl], [time_cbn], [time_pose] and [time_lin].
    - [time_bound] proves a goal [T_f args <= e] in one call, with a fixed sequence of steps and
      [lia] at the end.
    - [loop_bound] and [amortise] apply the potential lemmas of Loop and Amortised.

    For example, Std proves [T_length l <= N.of_nat (length l) + 1] by induction on [l] and
    [time_step].  In the case [x :: l], [time_step] turns [T_length (x :: l)] into
    [1 + T_length l] and [N.of_nat (length (x :: l))] into [N.of_nat (length l) + 1], and [nia]
    closes the goal with the induction hypothesis.

    Builds on: Time Loop Amortised *)

From Stdlib Require Import PeanoNat Lia NArith.
From elpi Require Import elpi.
From Argent Require Import Time Loop Amortised.

(** Hints for the premises of conditional bounds.  When [time_pose] adds a bound
    [P x -> T_g x <= B], it tries to prove [P x] with [assumption], [lia] or
    [eauto with time_inv].  Add lemmas about invariants to [time_inv].  A premise that none of
    them proves stays in the hypothesis. *)
Create HintDb time_inv.

(** * Constant time functions

    Many time functions do not depend on their arguments.  For example, [T_negb b] is [1]
    whatever [b] is: the call of [negb] costs 1, and its body makes no other call.
    [time_simpl] replaces each such application by its numeral. *)

Elpi Tactic time_consts.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate lp:{{
% [const-app H As R]: H is a time function whose body, applied to As, is the numeral R.
pred const-app i:term, i:list term, o:term.
const-app H As R :- head-gref H (const C), coq.gref->id (const C) Id,
  rex.match "^T_" Id, coq.env.const-body C (some Bo), strip-lams Bo As R, numeral R.

pred strip-lams i:term, i:list term, o:term.
strip-lams (fun _ _ B) [A|As] R :- !, strip-lams (B A) As R.
strip-lams R [] R.

pred numeral i:term.
numeral {{ N0 }} :- !.
numeral {{ Npos lp:P }} :- pos-numeral P.

pred pos-numeral i:term.
pos-numeral {{ xH }} :- !.
pos-numeral {{ xO lp:P }} :- !, pos-numeral P.
pos-numeral {{ xI lp:P }} :- pos-numeral P.

solve (goal _ _ Ty _ _ as G) GL :-
  ((pi h xs r\ copy (app [h|xs]) r :- const-app h xs r, !) =>
   (pi h r\ copy h r :- const-app h [] r, !) => copy Ty Ty2),
  coq.ltac.call "time_change" [trm Ty2] G GL.
}}.

(** Replace each application of a time function whose body is a numeral, such as [T_negb b],
    by the numeral, then reduce beta, iota and zeta redexes. *)
Ltac time_simpl := elpi time_consts; cbn beta iota zeta.

(** * Posing bounds

    [time_pose] looks at each application [T_g args] in the goal and adds the bounds that it
    knows for it as hypotheses, instantiated at [args].  It knows three kinds of bounds: lemmas
    registered with [TimeBound], the lemma [T_g_le] beside [T_g], and quantified hypotheses
    whose conclusion bounds [T_g], such as an induction hypothesis or a bound on a companion. *)

(** Split the conjunction [H] of posed bounds into hypotheses, discharging the premises of each
    conditional bound when [assumption], [lia] or [eauto with time_inv] proves them. *)
Ltac time_split H :=
  lazymatch type of H with
  | True => clear H
  | ?A /\ ?B =>
    let Hb := fresh "Htime" in
    destruct H as [Hb H];
    repeat (specialize (Hb ltac:(solve [assumption | lia | eauto with time_inv])));
    time_split H
  end.

(** Add the proof [p] of a conjunction of bounds as separate hypotheses. *)
Ltac time_pose_conj p := let H := fresh "Htime" in pose proof p as H; time_split H.

(** The predicates that find the bounds of the time functions in a goal.  [time_pose] and
    [time_bound] share them. *)
Elpi File argent.time.pose lp:{{
% The search for instances is deterministic and uses no findall, because type checking and
% unification of universe-polymorphic terms may declare constraints, which findall forbids.  The
% findall in global-provers only reads facts of the database.

% [subs T Acc R]: R is Acc plus the applications in T that use no variable bound inside T.
pred subs i:term, i:list term, o:list term.
subs (app L as T) Acc [T|R] :- !, subs-list L Acc R.
subs (fun _ T B) Acc R :- !, subs T Acc Acc1, under B Acc1 R.
subs (prod _ T B) Acc R :- !, subs T Acc Acc1, under B Acc1 R.
subs (let _ T V B) Acc R :- !, subs T Acc Acc1, subs V Acc1 Acc2, under B Acc2 R.
subs (match E _ Bs) Acc R :- !, subs E Acc Acc1, subs-list Bs Acc1 R.
subs _ Acc Acc.

pred subs-list i:list term, i:list term, o:list term.
subs-list [] Acc Acc.
subs-list [X|Xs] Acc R :- subs X Acc Acc1, subs-list Xs Acc1 R.

% The subterms under a binder, keeping those that do not mention the bound variable.
pred under i:(term -> term), i:list term, o:list term.
under B Acc R :- (pi x\ subs (B x) [] (L x)), keep-closed L Acc R.

pred keep-closed i:(term -> list term), i:list term, o:list term.
keep-closed (_\ []) Acc Acc :- !.
keep-closed (x\ [T|Ts x]) Acc R :- !, keep-closed Ts [T|Acc] R.
keep-closed (x\ [Y_ x|Ts x]) Acc R :- keep-closed Ts Acc R.

% [provers Ctx H Ps]: the proofs, with their types, of bounds of the form
% forall x̄, [premises ->] H ā <= B: registered lemmas, the sibling lemma T_g_le, and quantified
% hypotheses such as induction hypotheses.
pred provers i:list prop, i:term, o:list (pair term term).
provers Ctx H Ps :- global-provers H Gs, local-provers Ctx H Ls, std.append Gs Ls Ps.

pred global-provers i:term, o:list (pair term term).
global-provers H Ps :- head-gref H G, !, std.findall (bound G L_) Bs,
  std.map Bs (b\ l\ b = bound _ l) Ls0, sibling-prover G Ls0 Ls, std.map Ls lemma-prover Ps.
global-provers _ [].

pred sibling-prover i:gref, i:list gref, o:list gref.
sibling-prover G Ls [L|Ls] :- G = const _, sibling G "" "_le" L, !.
sibling-prover _ Ls Ls.

pred lemma-prover i:gref, o:pair term term.
lemma-prover L (pr LT Ty) :- coq.env.global L LT, coq.env.typeof L Ty.

pred local-provers i:list prop, i:term, o:list (pair term term).
local-provers [] _ [].
local-provers [decl V _ Ty|Ctx] H [pr V Ty|Ps] :- local-bound Ty H, !, local-provers Ctx H Ps.
local-provers [_|Ctx] H Ps :- local-provers Ctx H Ps.

pred local-bound i:term, i:term.
local-bound (prod _ _ _ as Ty) H :- inst-ty Ty _ C, lhs C L, L = app [H|_].

% [instances Ps S Acc R]: R adds to Acc each prover in Ps instantiated on the arguments of S,
% possibly still waiting for premises.
pred instances i:list (pair term term), i:term, i:list term, o:list term.
instances [] _ Acc Acc.
instances [pr LT Ty|Ps] S Acc R :- instance LT Ty S P, !, instances Ps S [P|Acc] R.
instances [_|Ps] S Acc R :- instances Ps S Acc R.

pred instance i:term, i:term, i:term, o:term.
instance LT Ty S P :- inst-ty Ty Xs C, lhs C Lhs, Lhs = S, determined Xs Ys,
  coq.mk-app LT Ys P, coq.typecheck P _ ok.

pred all-instances i:list prop, i:list term, i:list term, o:list term.
all-instances _ [] Acc Acc.
all-instances Ctx [(app [H|_] as S)|Ss] Acc R :- !, provers Ctx H Ps, instances Ps S Acc Acc1,
  all-instances Ctx Ss Acc1 R.
all-instances Ctx [_|Ss] Acc R :- all-instances Ctx Ss Acc R.

pred inst-ty i:term, o:list term, o:term.
inst-ty (prod _ _ B) [X|Xs] C :- !, inst-ty (B X) Xs C.
inst-ty C [] C.

pred lhs i:term, o:term.
lhs T L :- time-le T L.

% The quantified variables fixed by the left-hand side, followed only by premises.
pred determined i:list term, o:list term.
determined [] [] :- !.
determined [X|Xs] [] :- var X, !, std.forall Xs var.
determined [X|Xs] [X|Ys] :- determined Xs Ys.

pred uniq i:list term, i:list term, o:list term.
uniq [] _ [] :- !.
uniq [X|Xs] Seen Ys :- std.mem! Seen X, !, uniq Xs Seen Ys.
uniq [X|Xs] Seen [X|Ys] :- uniq Xs [X|Seen] Ys.

pred conj-of i:list term, o:term.
conj-of [] {{ I }}.
conj-of [P|Ps] {{ conj lp:P lp:Q }} :- conj-of Ps Q.

% The first time function applied in the left-hand side of the goal.
pred first-time i:term, o:gref.
first-time (app [H|_]) G :- head-gref H G, coq.gref->id G Id, rex.match "^T_" Id, !.
first-time (app L) G :- std.mem L X, first-time X G, !.

}}.

Elpi Tactic time_pose.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate File argent.time.pose.
Elpi Accumulate lp:{{
solve (goal Ctx _ Ty _ _ as G) GL :-
  subs Ty [] Ss0, uniq Ss0 [] Ss, all-instances Ctx Ss [] Ps0, uniq Ps0 [] Ps,
  (Ps = [], !, GL = [seal G] ;
   conj-of Ps Pf, std.assert-ok! (coq.elaborate-skeleton Pf _ Pf2) "time_pose",
   coq.ltac.call "time_pose_conj" [trm Pf2] G GL).
}}.

(** * Unfolding one time function *)

(** Destruct the scrutinee of every match left in the goal. *)
Ltac time_cases :=
  repeat
    match goal with
    | |- context [match ?e with _ => _ end] => destruct e
    end.

(** * Linear arithmetic over products

    A contract of a module type, such as [T_get k m <= c_map * (bits k + 1)], multiplies an
    abstract constant [c_map] by a size.  Once the products are distributed, such a goal is
    linear in products such as [c_map * bits k].  [time_lin] adds the facts that multiplying by
    [c_map] keeps an inequality, replaces each product by a fresh variable, and calls [lia]. *)

(** A marker for a factor whose monotone consequences are already posed. *)
Definition time_done (c : N) : Prop := True.

(** Succeed when [p] is a numeral of [positive]. *)
Ltac time_pos_numeral p :=
  lazymatch p with
  | xH => idtac
  | xO ?q => time_pos_numeral q
  | xI ?q => time_pos_numeral q
  end.

(** Succeed when [n] is a numeral of [N].  The leading [idtac] makes the match run when the
    tactic runs, so that [assert_fails] catches its failure. *)
Ltac time_numeral n :=
  idtac;
  lazymatch n with
  | N0 => idtac
  | Npos ?p => time_pos_numeral p
  end.

(** Distribute products over sums in the goal and in every hypothesis. *)
Ltac time_distribute :=
  rewrite ?N.mul_add_distr_l, ?N.mul_add_distr_r, ?N.mul_succ_r, ?N.mul_1_r,
    ?N.mul_1_l, ?N.mul_0_r, ?N.mul_0_l, ?N.add_0_l, ?N.add_0_r in *.

(** [N.of_nat] is monotone, so a hypothesis on sizes of type [nat] gives one on [N]. *)
Lemma time_of_nat_le (a b : nat) : (a <= b)%nat -> (N.of_nat a <= N.of_nat b)%N.
Proof.
  lia.
Qed.

(** Add [c * a <= c * b] for each hypothesis [a <= b] or [a < b] on [N] that mentions no
    product by [c], and [c * N.of_nat a <= c * N.of_nat b] for each such hypothesis on sizes of
    type [nat].  The new hypotheses mention a product by [c], so this runs one round. *)
Ltac time_mono_with c :=
  repeat
    match goal with
    | H : (?a <= ?b)%N |- _ =>
      assert_fails (idtac; match type of H with context [(c * _)%N] => idtac end);
      assert_fails (idtac; match goal with _ : (c * a <= c * b)%N |- _ => idtac end);
      pose proof (N.mul_le_mono_l a b c H)
    | H : (?a < ?b)%N |- _ =>
      assert_fails (idtac; match type of H with context [(c * _)%N] => idtac end);
      assert_fails (idtac; match goal with _ : (c * a <= c * b)%N |- _ => idtac end);
      pose proof (N.mul_le_mono_l a b c (N.lt_le_incl a b H))
    | H : (?a <= ?b)%nat |- _ =>
      assert_fails (idtac;
        match goal with _ : (c * N.of_nat a <= c * N.of_nat b)%N |- _ => idtac end);
      pose proof (N.mul_le_mono_l _ _ c (time_of_nat_le a b H))
    | H : (?a < ?b)%nat |- _ =>
      assert_fails (idtac;
        match goal with _ : (c * N.of_nat a <= c * N.of_nat b)%N |- _ => idtac end);
      pose proof (N.mul_le_mono_l _ _ c (time_of_nat_le a b (Nat.lt_le_incl a b H)))
    end.

(** Run [time_mono_with] once for every abstract constant [c], such as a [Parameter] of a
    signature or a definition that stays folded, that multiplies a term of the goal or of a
    hypothesis.  Factors that are not constants, such as bit lengths, get no consequences, so
    that a goal that needs [nia] reaches it quickly. *)
Ltac time_mono :=
  repeat
    match goal with
    | |- context [(?c * _)%N] =>
      is_const c;
      assert_fails (idtac; match goal with _ : time_done c |- _ => idtac end);
      time_mono_with c; assert (time_done c) by exact I
    | _ : context [(?c * _)%N] |- _ =>
      is_const c;
      assert_fails (idtac; match goal with _ : time_done c |- _ => idtac end);
      time_mono_with c; assert (time_done c) by exact I
    end.

(** Replace every product of two terms that are not numerals by a fresh variable, in the goal
    and in the hypotheses alike. *)
Ltac time_generalise :=
  repeat
    match goal with
    | |- context [(?x * ?y)%N] =>
      assert_fails (idtac; time_numeral x); assert_fails (idtac; time_numeral y);
      let v := fresh "time_prod" in
      set (v := (x * y)%N) in *; clearbody v
    | _ : context [(?x * ?y)%N] |- _ =>
      assert_fails (idtac; time_numeral x); assert_fails (idtac; time_numeral y);
      let v := fresh "time_prod" in
      set (v := (x * y)%N) in *; clearbody v
    end.

(** Succeed when an abstract constant multiplies a term of the goal or of a hypothesis. *)
Ltac time_has_const :=
  match goal with
  | |- context [(?c * _)%N] => is_const c
  | _ : context [(?c * _)%N] |- _ => is_const c
  end.

(** Close a goal that is linear over products, or fail and leave the goal as it was.  It runs
    only when an abstract constant multiplies a term, so that other goals reach [nia] at once. *)
Ltac time_lin :=
  solve [time_has_const; time_distribute; time_mono; time_distribute; time_generalise; lia].

(** A size enters a bound as [N.of_nat] of a [nat], and [cbn] turns the size of a constructor,
    such as [length (x :: l)], into a successor [S (length l)].  [time_cbn] rewrites with this
    lemma, so that [lia] sees [N.of_nat (length l) + 1]. *)
Lemma time_of_nat_succ (n : nat) : N.of_nat (S n) = (N.of_nat n + 1)%N.
Proof.
  lia.
Qed.

(** [time_cbn] computes the functions of the specification in the goal, such as
    [length (x :: l)], and leaves the arithmetic of [N] alone.  A plain [cbn] would turn
    [1 + t] into a match on [t], which [lia] cannot read.  So [time_cbn] keeps [N.add], [N.mul],
    [N.sub], [N.succ], [N.pred], [N.max], [N.min], [N.div], [N.modulo], [N.pow] and [N.of_nat]
    folded, and then rewrites [N.of_nat (S n)] to [N.of_nat n + 1].  Size functions such as
    [N.size_nat] and conversions such as [Z.abs_N] and [N.to_nat] still compute. *)
Ltac time_cbn :=
  cbn -[N.add N.mul N.sub N.succ N.pred N.max N.min N.div N.modulo N.pow N.of_nat];
  rewrite ?time_of_nat_succ.

(** [time_cbn] in the goal and in every hypothesis. *)
Ltac time_cbn_all :=
  cbn -[N.add N.mul N.sub N.succ N.pred N.max N.min N.div N.modulo N.pow N.of_nat] in *;
  rewrite ?time_of_nat_succ in *.

(** On the goal [t], which unfolds one time function of the original goal by one step: simplify,
    compute the specification functions, pose the callee bounds and try [time_lin] and then
    [nia], first as is and then after case analysis on the remaining matches. *)
Ltac time_step_rest t :=
  time_change t; time_simpl; time_cbn; elpi time_pose; time_cbn_all;
  try first [time_lin | nia];
  try (time_cases; elpi time_pose; time_cbn_all; first [time_lin | nia]).

Elpi Tactic time_step.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate File argent.time.pose.
Elpi Accumulate File argent.time.unfold.
Elpi Accumulate lp:{{
pred step i:gref, i:goal, o:list sealed-goal.
step TG (goal _ _ Ty _ _ as G) GL :- unfold-heads [TG] Ty Ty2,
  coq.ltac.call "time_step_rest" [trm Ty2] G GL.

solve (goal _ _ _ _ [trm F] as G) GL :- !, head-gref F GR,
  (lookup GR TG, ! ; coq.ltac.fail _ "time_step: no time function for" {coq.term->string F}),
  step TG G GL.
solve (goal _ _ Ty _ [] as G) GL :-
  time-le Ty L, !,
  (first-time L TG, ! ; coq.ltac.fail _ "time_step: no time function in the left-hand side"),
  step TG G GL.
solve _ _ :- coq.ltac.fail _ "time_step: the goal must have the form T_f args <= bound".
}}.

(** [time_step] works on a goal [T_f args <= e].  It unfolds [T_f] by one step, simplifies,
    adds the known bounds with [time_pose], and tries [time_lin] and then [nia].  If they fail,
    it destructs the scrutinees of the matches left in the goal and tries again in every case.
    When that fails too, it leaves the simplified goal from before the case split.
    [time_step f] unfolds the time function of [f] instead of the first one on the left. *)
Tactic Notation "time_step" := elpi time_step.
Tactic Notation "time_step" constr(f) := elpi time_step ltac_term:(f).

(** Pose the bounds of the time functions applied in the goal. *)
Tactic Notation "time_pose" := elpi time_pose.

(** * Bounding a time function in one step

    [time_bound] proves a goal [T_f args <= e] in a fixed sequence of steps, none of which
    guesses.  It unfolds [T_f] once, simplifies, turns [N.of_nat] of sums, products, successors,
    [Nat.max] and [Nat.min] into the same operations on [N], adds the bounds of the callees,
    and closes the goal with [lia].  It never destructs a term and never calls [nia] unless
    asked.  When the goal does not close, it fails, so the goal stays as it was, and the message
    names the bounds that it added. *)

(** Push [N.of_nat] through the arithmetic of [nat], in the goal and in the hypotheses. *)
Ltac time_nat :=
  rewrite ?Nat2N.inj_add, ?Nat2N.inj_mul, ?Nat2N.inj_succ, ?Nat2N.inj_max, ?Nat2N.inj_min in *.

(** Unfold the constants in [cs], a tuple [(c1, (c2, tt))], in the goal and in the hypotheses. *)
Ltac time_delta cs :=
  lazymatch cs with
  | (?c, ?rest) => try (unfold c in *); time_delta rest
  | _ => idtac
  end.

(** Add the bounds [pf], unfold the constants [cs], normalise, and close the goal with [closer]. *)
Ltac time_bound_close closer pf cs :=
  time_pose_conj pf; time_delta cs; time_cbn_all; time_nat; solve [closer].

Ltac time_bound_close_lia pf cs :=
  time_bound_close ltac:(first [lia | time_lin]) pf cs.

Ltac time_bound_close_nia pf cs :=
  time_bound_close ltac:(first [lia | time_lin | nia]) pf cs.

Elpi Tactic time_bound_pose.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate File argent.time.pose.
Elpi Accumulate File argent.time.unfold.
Elpi Accumulate lp:{{
% [bound-siblings G Ls Out]: Out adds to Ls the bounds that sit beside the time function G and
% are named T_g_le, T_g_sum_le or T_g_inv_le.  A functor parameter M has M.T_g_sum_le beside
% M.T_g, and the lookup finds it by name.
pred bound-siblings i:gref, i:list gref, o:list gref.
bound-siblings G Ls Out :- G = const _, !,
  siblings G ["_le", "_sum_le", "_inv_le"] Ss, std.append Ss Ls Out.
bound-siblings _ Ls Ls.

pred siblings i:gref, i:list string, o:list gref.
siblings _ [] [].
siblings G [S|Ss] [L|Ls] :- sibling G "" S L, !, siblings G Ss Ls.
siblings G [_|Ss] Ls :- siblings G Ss Ls.

pred global-provers-ext i:term, o:list (pair term term).
global-provers-ext H Ps :- head-gref H G, !, std.findall (bound G L_) Bs,
  std.map Bs (b\ l\ b = bound _ l) Ls0, bound-siblings G Ls0 Ls, std.map Ls lemma-prover Ps.
global-provers-ext _ [].

% [inst-tys Ty Xs Ts C]: Ty is forall x̄, C, where Xs are fresh variables for x̄ and Ts are
% their types.
pred inst-tys i:term, o:list term, o:list term, o:term.
inst-tys (prod _ T B) [X|Xs] [T|Ts] C :- !, inst-tys (B X) Xs Ts C.
inst-tys C [] [] C.

% [fill-premises Ctx Xs Ts]: a variable X whose type T is a quantified premise, such as
% forall a, T_f a <= k, becomes a hypothesis of Ctx of that type.  The match also finds the
% constant k that the lemma leaves free.
pred fill-premises i:list prop, i:list term, i:list term.
fill-premises _ [] _.
fill-premises Ctx [X|Xs] [T|Ts] :- var X, T = prod _ _ _, hyp-of Ctx T X, !,
  fill-premises Ctx Xs Ts.
fill-premises Ctx [_|Xs] [_|Ts] :- fill-premises Ctx Xs Ts.

% [hyp-of Ctx T V]: V is the first hypothesis of Ctx whose type unifies with T, read up to beta
% reduction.  A companion such as (fun m => 1 + T_g m) makes T mention a beta redex.
pred hyp-of i:list prop, i:term, o:term.
hyp-of [decl V _ Ty|_] T V :- betaiota T Tn, Ty = Tn, !.
hyp-of [_|Ctx] T V :- hyp-of Ctx T V.

% [instance-ctx Ctx LT Ty S P]: P is the bound LT, of type Ty, instantiated on S, with the
% premises that a hypothesis of Ctx proves.
pred instance-ctx i:list prop, i:term, i:term, i:term, o:term.
instance-ctx Ctx LT Ty S P :- inst-tys Ty Xs Ts C, lhs C Lhs, Lhs = S,
  fill-premises Ctx Xs Ts, determined Xs Ys, coq.mk-app LT Ys P, coq.typecheck P _ ok.

pred instances-ctx i:list prop, i:list (pair term term), i:term, i:list term, o:list term.
instances-ctx _ [] _ Acc Acc.
instances-ctx Ctx [pr LT Ty|Ps] S Acc R :- instance-ctx Ctx LT Ty S P, !,
  instances-ctx Ctx Ps S [P|Acc] R.
instances-ctx Ctx [_|Ps] S Acc R :- instances-ctx Ctx Ps S Acc R.

pred all-instances-ctx i:list prop, i:list term, i:list term, o:list term.
all-instances-ctx _ [] Acc Acc.
all-instances-ctx Ctx [(app [H|_] as S)|Ss] Acc R :- !,
  global-provers-ext H Gs, local-provers Ctx H Ls, std.append Gs Ls Ps,
  instances-ctx Ctx Ps S Acc Acc1, all-instances-ctx Ctx Ss Acc1 R.
all-instances-ctx Ctx [_|Ss] Acc R :- all-instances-ctx Ctx Ss Acc R.

% [names Ps S]: S lists the heads of the added bounds Ps once each.
pred names i:list term, o:string.
names [] "none" :- !.
names Ps S :- std.map Ps head-name Ns, dedup Ns [] Ds, std.string.concat ", " Ds S.

pred head-name i:term, o:string.
head-name (app [H|_]) S :- !, coq.term->string H S.
head-name H S :- coq.term->string H S.

pred dedup i:list string, i:list string, o:list string.
dedup [] Seen Out :- std.rev Seen Out.
dedup [S|Ss] Seen Out :- std.mem! Seen S, !, dedup Ss Seen Out.
dedup [S|Ss] Seen Out :- dedup Ss [S|Seen] Out.

% [tuple-of Cs T]: T is the tuple (c1, (c2, tt)) of the constants Cs.
pred tuple-of i:list argument, o:term.
tuple-of [] {{ tt }}.
tuple-of [trm C|Cs] {{ pair lp:C lp:T }} :- tuple-of Cs T.

solve (goal Ctx _ Ty _ [str Mode|Cs] as G) GL :-
  tuple-of Cs T0, std.assert-ok! (coq.elaborate-skeleton T0 _ Tuple) "time_bound",
  subs Ty [] Ss0, uniq Ss0 [] Ss, all-instances-ctx Ctx Ss [] Ps0, uniq Ps0 [] Ps,
  names Ps Names, conj-of Ps Pf,
  std.assert-ok! (coq.elaborate-skeleton Pf _ Pf2) "time_bound",
  Closer is "time_bound_close_" ^ Mode,
  (coq.ltac.call Closer [trm Pf2, trm Tuple] G GL, ! ;
   coq.ltac.fail _ {calc ("time_bound: arithmetic does not close the goal; bounds added: " ^
     Names)}).
}}.

Elpi Tactic time_bound_unfold.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate File argent.time.pose.
Elpi Accumulate File argent.time.unfold.
Elpi Accumulate lp:{{
% [time-head L TG]: the left side L is an application of the time function TG.
pred time-head i:term, o:gref.
time-head (app [H|_]) G :- head-gref H G, coq.gref->id G Id, rex.match "^T_" Id, !.

% [unfold-apps G T R]: R unfolds by one step each application of G in T whose structural
% argument is a constructor, and leaves the others folded.
pred unfold-apps i:gref, i:term, o:term.
unfold-apps G T R :-
  ((pi h xs r\ copy (app [h|xs]) r :- head-gref h G, unfold-once (app [h|xs]) r, !) => copy T R).

solve (goal _ _ Ty _ _ as G) GL :- time-le Ty L, time-head L TG, !,
  unfold-apps TG Ty Ty2, coq.ltac.call "time_change" [trm Ty2] G GL.
solve (goal _ _ Ty _ _ as G) [seal G] :- time-le Ty _, !.
solve _ _ :- coq.ltac.fail _ "time_bound: the goal must have the form T_f args <= bound".
}}.

(** [time_bound] proves [T_f args <= e].  It unfolds [T_f] once when the left side is headed by
    [T_f], and leaves a goal that was unfolded by hand as it is.  It computes the sizes, adds the
    bounds of the callees, and closes the goal with [lia] (or, when the goal multiplies an
    abstract constant, with [time_lin]).  The callee bounds are the lemmas of [TimeBound], the
    lemmas [T_g_le], [T_g_sum_le] and [T_g_inv_le] beside [T_g] (also for a functor parameter),
    and the quantified hypotheses that bound a time function.  A bound that leaves a constant
    free, such as [T_map_le], takes it from a hypothesis [forall a, T_f a <= c].
    - [time_bound nia] closes with [nia] as a last resort.
    - [time_bound [k1; k2]] unfolds the constants [k1] and [k2] after adding the bounds.
    The tactic never destructs a term.  When it fails, the goal is unchanged. *)
Tactic Notation "time_bound" :=
  elpi time_bound_unfold; time_simpl; time_cbn; time_nat; elpi time_bound_pose "lia".
Tactic Notation "time_bound" "nia" :=
  elpi time_bound_unfold; time_simpl; time_cbn; time_nat; elpi time_bound_pose "nia".
Tactic Notation "time_bound" "[" ne_constr_list_sep(cs, ";") "]" :=
  elpi time_bound_unfold; time_simpl; time_cbn; time_nat;
  elpi time_bound_pose "lia" ltac_term_list:(cs).
Tactic Notation "time_bound" "nia" "[" ne_constr_list_sep(cs, ";") "]" :=
  elpi time_bound_unfold; time_simpl; time_cbn; time_nat;
  elpi time_bound_pose "nia" ltac_term_list:(cs).

(** * Loops and amortisation *)

(** On a goal [T_loop ... s H <= e] or [T_loop_fuel ... s <= e], [loop_bound Inv Phi Tstop]
    applies [T_loop_le] or [T_loop_fuel_le] with the invariant [Inv], the potential [Phi] and
    the cost [Tstop] of the last step.  It leaves three goals: every continuing step keeps [Inv]
    and pays for itself from [Phi], the last step costs at most [Tstop], and [Inv s].  It also
    needs [Phi s + Tstop + 1 <= e], which it tries with [lia] and leaves as a fourth goal when
    [lia] fails. *)
Ltac loop_bound Inv Phi Tstop :=
  eapply N.le_trans;
  [ first
      [ eapply (T_loop_le _ _ _ Inv Phi Tstop)
      | eapply (T_loop_fuel_le _ _ Inv Phi Tstop) ]
  | try lia ].

(** On a goal [total op T os s <= e], apply [amortised_uniform] with the invariant [Inv], the
    potential [Phi], the amortised cost [A] and its cap [k].  It leaves [amortised], the cap
    [A o s <= k], [Inv s] and the arithmetic goal [k * N.of_nat (length os) + Phi s <= e], after
    trying [lia] on the last. *)
Ltac amortise Inv Phi A k :=
  eapply N.le_trans;
  [ eapply (amortised_uniform _ _ A Phi Inv k) | try lia ].
