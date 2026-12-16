(** * Time functions

    [TimeFun f] reads the definition of [f] and defines a new function [T_f].
    - [T_f] takes the arguments of [f], plus a time function after each function argument.
    - [T_f] returns the number of steps that [f] takes on them.  A step is one call, of a
      defined function or of the body of a closure.
    - The count has type [N], a binary number, so [vm_compute] can evaluate [T_f] even when
      the count is large.

    Other commands, and the tactic [time_unfold]:
    - [TimeCheck] and [TimeAudit] check time functions;
    - [TimePrim] and [TimePrimTable] declare costs by hand;
    - [TimeUnfold] steers the translation, and [TimeBound] registers a bound for the tactics;
    - [TimeFunFails] tests a rejection;
    - [time_unfold] unfolds a time function by one step.

    For example, Std runs [TimeFun length] in a module named [Datatypes], the module of
    [length].  [Print Datatypes.T_length] then shows:

      fun A : Type =>
      fix T_length (l : list A) : N :=
        (1 + match l with
             | [] => 0
             | _ :: l' => T_length l'
             end)%N

    The count is 1 for the call of [length], plus, for a non-empty list, the count of the
    recursive call on its tail.  So [T_length l = N.of_nat (length l) + 1].

    Builds on: Stdlib NArith, rocq-elpi *)

From Stdlib Require Import NArith.
From elpi Require Import elpi.

(** * Databases

    The commands share one Elpi database, with four kinds of facts.
    - [timed f T_f]: [TimeFun] defined [T_f], the time function of [f].
    - [prim c e]: [TimePrim] declared that a call of [c] costs [e].
    - [unfold-const c]: [TimeUnfold] asked the translation to inline [c].
    - [bound T_g L]: [TimeBound] registered the lemma [L], a bound on [T_g], for [time_pose].

    Facts recorded inside a functor are dropped when the functor ends.  So when there is no
    [timed] fact for [f], the lookup falls back to the constant named [T_f] in the module of
    [f], which the code calls the sibling rule.  That is how a call [M.f] of a functor parameter
    [M] is charged with [M.T_f].

    A fact cannot say that a sibling is trustworthy, so [TimeFun] also defines a marker constant
    [T_f__timed : Timed f T_f] beside each [T_f].  The type of the marker names both constants,
    so a functor application gives each instance a marker that names the constants of the
    instance.  A call of [f] is charged with the sibling [T_f] only when the type of the marker
    names [f] and [T_f].  The lookup reads that type and derives nothing, and [TimeAudit]
    derives each reached time function again.  A marker only records that [TimeFun] defined the
    constant, and [TimeAudit] checks it. *)

(** A marker [Timed f t] says that [t] is the time function of [f].  Its only proof is [I]. *)
#[universes(polymorphic)]
Definition Timed {A B : Type} (f : A) (t : B) : Prop := True.

Elpi Db argent.time.db lp:{{
pred timed i:gref, o:gref.
pred prim o:gref, o:term.
pred unfold-const i:gref.
pred bound i:gref, o:gref.
}}.

(** * The translator

    The translator turns the body of a definition into the body of its time function.  It
    implements the rules of docs/design.md, section 2 (The translation).

    Each binder and each argument has a shape, which decides how the translation treats it.
    - [sh-irr]: a type, a proof or a predicate.  Extraction erases it, so it costs nothing.
    - [sh-fn Ss]: a function, whose own binders have the shapes [Ss].  It is followed by its
      companion, which is its time function.
    - [sh-val]: data.
    For example, the binders of [map] are [(A B : Type) (f : A -> B) (l : list A)], with the
    shapes [sh-irr], [sh-irr], [sh-fn [sh-val]] and [sh-val].  So [T_map] takes
    [A B f T_f l], where [T_f : A -> N] is the companion of [f].  Shapes are computed on the
    generic type of the callee, so that they agree with the type of its time function. *)

Elpi File argent.time.lib lp:{{

kind shape type.
type sh-irr shape.
type sh-val shape.
type sh-fn list shape -> shape.

% The predicates below hold only while a part of the translation runs: they are added with =>.
%
% [currec H Nc TF]: inside the body of a fixpoint, a call with head H is a recursive call.  It
% becomes a call of the time function TF without its first Nc arguments, which are the
% parameters of the definition and their companions.
pred currec i:term, o:int, o:term.
% [tfun X TX]: the local function X has the companion TX.
pred tfun i:term, o:term.
% While TimeFunFails runs, an error records its code in the safe and fails, instead of stopping
% the command.
pred expect-error o:safe.
% While TimeAudit runs, each callee charged with its time function or its TimePrim cost is
% recorded in the safe, so that the audit visits it next.
pred callee-safe o:safe.
% [deriving GR]: the time function of GR is being derived.  Error messages name it.
pred deriving o:gref.

% ---------------------------------------------------------------------------------------------
% Errors
%
% [err Code Msg] stops the command with the message "Argent [Code]: Msg".  Under expect-error,
% it records the error and fails instead.

pred err i:string, i:string.
err Code _ :- expect-error S, !, stash_in_safe S Code, fail.
err Code Msg :- coq.error {calc ("Argent [" ^ Code ^ "]: " ^ Msg)}.

% Terms and global references as text, for messages.
pred tstr i:term, o:string.
tstr T S :- coq.term->string T S.

pred gstr i:gref, o:string.
gstr GR S :- coq.gref->string GR S.

% ---------------------------------------------------------------------------------------------
% Types, shapes and time types
%
% The time type of a function type is the type of its time functions.  For example, the time
% type of (A -> B) -> list A -> list B is (A -> B) -> (A -> N) -> list A -> N: the result
% becomes N, and the function argument gets its companion.

% [wh T R]: R is the weak head normal form of T.
pred wh i:term, o:term.
wh T R :- (T = prod _ _ _ ; T = sort _), !, R = T.
wh T R :- coq.reduction.lazy.whd T R.

% [ends-sort T]: T is an arity, a type that ends in a sort, such as Type or A -> Prop.
pred ends-sort i:term.
ends-sort T :- wh T T1, ends-sort-whd T1.

pred ends-sort-whd i:term.
ends-sort-whd (sort _).
ends-sort-whd (prod N D B) :- pi x\ decl x N D => ends-sort (B x).

% [irr D]: a binder of type D is irrelevant: extraction erases it, so it costs nothing.  D is
% an arity (the binder is a type or a predicate), or D lives in Prop or SProp (a proof).
pred irr i:term.
irr D :- ends-sort D, !.
irr D :- coq.typecheck D S ok, wh S S1, (S1 = sort prop ; S1 = sort sprop), !.

% [shape-of D S]: S is the shape of a binder of type D.
pred shape-of i:term, o:shape.
% The output is unified after the cuts, so that a caller with a bound output cannot skip a guard.
shape-of D S :- irr D, !, S = sh-irr.
shape-of D S :- wh D (prod _ _ _), !, binder-shapes D Ss, S = sh-fn Ss.
shape-of _ S :- S = sh-val.

% [binder-shapes T Ss]: Ss are the shapes of the binders of T, in order.
pred binder-shapes i:term, o:list shape.
binder-shapes T Ss :- wh T T1, binder-shapes-whd T1 Ss.

pred binder-shapes-whd i:term, o:list shape.
binder-shapes-whd (prod N D B) [S|Ss] :- !, shape-of D S,
  pi x\ decl x N D => binder-shapes (B x) Ss.
binder-shapes-whd _ [].

pred is-fn i:shape.
is-fn (sh-fn _).

% [tname X TX]: the companion of the binder X is named T_X.
pred tname i:name, o:name.
tname N TN :- coq.name->id N S, coq.id->name {calc ("T_" ^ S)} TN.

% [tau T Ss TT]: TT is the time type of T, whose binders have the shapes Ss.
pred tau i:term, i:list shape, o:term.
tau _ [] {{ N }} :- !.
tau T [S|Ss] R :- wh T (prod N D B), tau-binder N D S B Ss R.

pred tau-binder i:name, i:term, i:shape, i:(term -> term), i:list shape, o:term.
tau-binder N D (sh-fn Sub) B Ss (prod N D (x\ prod TN TD (_\ R x))) :- !,
  tau D Sub TD, tname N TN, pi x\ decl x N D => tau (B x) Ss (R x).
tau-binder N D _ B Ss (prod N D R) :- pi x\ decl x N D => tau (B x) Ss (R x).

% [shift Ss I J]: the structural argument of a fix moves from index I to index J once the
% companions are inserted.  For example, (f : A -> B) (l : list A) with l at index 1 becomes
% (f : A -> B) (T_f : A -> N) (l : list A) with l at index 2.
pred shift i:list shape, i:int, o:int.
shift _ 0 0 :- !.
shift [S|Ss] I J :- I1 is I - 1, shift Ss I1 J1, shift-step S J1 J.

pred shift-step i:shape, i:int, o:int.
shift-step (sh-fn _) J1 J :- !, J is J1 + 2.
shift-step _ J1 J :- J is J1 + 1.

% ---------------------------------------------------------------------------------------------
% Small term utilities

% [zero C]: C is the literal 0 of N.
pred zero i:term.
zero {{ 0%N }}.

% [plus A B C]: C is A + B in N, leaving out a literal 0.
pred plus i:term, i:term, o:term.
plus A B B :- zero A, !.
plus A B A :- zero B, !.
plus A B {{ (lp:A + lp:B)%N }}.

% [beta-app F Xs R]: R is F applied to Xs, with the redexes of the leading lambdas of F
% reduced.
pred beta-app i:term, i:list term, o:term.
beta-app (fun _ _ B) [X|Xs] R :- !, beta-app (B X) Xs R.
beta-app F Xs R :- coq.mk-app F Xs R.

% [head-gref H GR]: H is the global reference GR, with or without a universe instance.
pred head-gref i:term, o:gref.
head-gref (global GR) GR.
head-gref (pglobal GR _) GR.

% List helpers.  take-exact fails when the list is too short.
pred take-exact i:int, i:list A, o:list A.
take-exact 0 _ [] :- !.
take-exact N [X|Xs] [X|Ys] :- M is N - 1, take-exact M Xs Ys.

pred drop-n i:int, i:list A, o:list A.
drop-n 0 L L :- !.
drop-n N [_|Xs] Ys :- M is N - 1, drop-n M Xs Ys.

pred last-of i:list A, o:A.
last-of [X] X :- !.
last-of [_|Xs] X :- last-of Xs X.

pred suffix i:list string, o:list string.
suffix L L.
suffix [_|L] S :- suffix L S.

% [mk-let N T V B R]: a let, dropped when the body does not use the variable.
pred mk-let i:name, i:term, i:term, i:(term -> term), o:term.
mk-let _ _ _ B R :- B = (_\ R), !.
mk-let N T V B (let N T V B).

% ---------------------------------------------------------------------------------------------
% Lookup
%
% A callee f is charged with the time function that TimeFun recorded for it, or else with the
% constant T_f in the module of f (the sibling rule).  A sibling that has a body is checked
% before it is used: it must be what the translator derives from the body of f.

% [sibling GR Pre Suf TGR]: TGR is the constant named Pre ^ id ^ Suf in the module of GR, where
% id is the name of GR.  For example, the sibling of M.get with Pre = "T_" and Suf = "" is
% M.T_get.  The name is looked up under every suffix of the module path, longest first, and a
% hit counts only when it lives in the module of GR.
pred sibling i:gref, i:string, i:string, o:gref.
sibling GR Pre Suf TGR :-
  coq.gref->path GR P, coq.gref->id GR Id, Name is Pre ^ Id ^ Suf,
  suffix P Q, std.append Q [Name] L, std.string.concat "." L S,
  coq.locate-all S Locs, std.mem Locs (loc-gref TGR), coq.gref->path TGR P, !.

% [lookup GR TGR]: TGR is the time function of GR, recorded by TimeFun or found as a sibling.
pred lookup i:gref, o:gref.
lookup GR TGR :- timed GR TGR, !.
lookup GR TGR :- GR = const _, sibling GR "T_" "" TGR, !.

% [record GR]: during an audit, remember that the translation charged the callee GR.
pred record i:gref.
record GR :- callee-safe S, !, stash_in_safe S GR.
record _.

% [check-callee GR TGR]: TGR, the time function that lookup found for the callee GR, may be
% used.  A time function recorded by TimeFun in this command is used as it is, and so is one
% without a body, such as a Parameter of a module type.  A sibling that has a body must carry
% the marker that TimeFun defined beside it, whose type names GR and TGR.  An alias, such as a
% constant of Module K := K0, is checked through the constant it names.  Anything else fails
% with E_CHECK.  The check reads one type and derives nothing.  TimeAudit derives the time
% function again, which checks that its body is right.
pred check-callee i:gref, i:gref.
check-callee GR TGR :- timed GR TGR, !.
check-callee _ (const TC) :- coq.env.const-body TC none, !.
check-callee GR TGR :- marked GR TGR, !.
check-callee (const C) (const TC) :- alias-of C G, alias-of TC TG, lookup G TG, !,
  check-callee G TG.
check-callee GR TGR :-
  err "E_CHECK" {calc ({caller-name} ^ " calls " ^ {gstr GR} ^ ", whose time function " ^
    {gstr TGR} ^ " has no marker that names both; define it with TimeFun")}.

% [marked GR TGR]: the marker beside TGR, named <TGR>__timed, has a type that names GR and TGR,
% up to aliases.  TimeFun defines it, as (Timed f T_f).  A functor application gives an instance
% a marker whose type names the constants of the instance.
pred marked i:gref, i:gref.
marked GR TGR :- sibling TGR "" "__timed" M, coq.env.typeof M Ty, timed-type Ty F TF, !,
  same-or-alias F GR, same-or-alias TF TGR.

% [timed-type Ty F TF]: Ty is (Timed F TF) for two global constants F and TF.
pred timed-type i:term, o:gref, o:gref.
timed-type (app [Timed, _, _, F, TF]) G TG :- head-gref Timed {{:gref Timed}},
  head-gref F G, head-gref TF TG.

% [same-or-alias A B]: A and B are one constant, or one is an alias of the other.
pred same-or-alias i:gref, i:gref.
same-or-alias G G :- !.
same-or-alias G (const C) :- alias-of C G1, same-or-alias G G1, !.
same-or-alias (const C) G :- alias-of C G1, same-or-alias G1 G.

% [alias-of C G]: the body of C is the constant G.  The constants of a module alias such as
% Module K := K0 read this way, and so do Definition f := g and Definition T_f := T_g.
% Extraction defines f as g, so a call of f costs what a call of g costs.
pred alias-of i:constant, o:gref.
alias-of C G :- coq.env.const-body C (some Bo), (Bo = global G ; Bo = pglobal G _), !.

% The name of the definition being derived, for messages.
pred caller-name o:string.
caller-name S :- deriving GR, !, gstr GR S.
caller-name "the definition".

% [unfold-head H Bo]: H is a constant marked by TimeUnfold, and Bo is its body.
pred unfold-head i:term, o:term.
unfold-head (global (const C)) Bo :- unfold-const (const C), !, coq.env.const-body C (some Bo).
unfold-head (pglobal (const C) I) Bo :- unfold-const (const C), !,
  @uinstance! I => coq.env.const-body C (some Bo).

% The names of the well-founded recursors of the standard library.  A call of one that has no
% time function is rejected with E_WF and advice on how to write the definition.
pred wf-name i:string.
wf-name Id :- std.mem! ["Fix_F", "Fix", "Fix_F_2", "Fix2", "Fix_sub", "Fix_F_sub", "Acc_rect",
  "Acc_rec", "Acc_iter", "well_founded_induction", "well_founded_induction_type",
  "well_founded_induction_type_2"] Id.

% ---------------------------------------------------------------------------------------------
% Cost of a term in a value position: T⟦e⟧
%
% [cost E C]: C is T⟦E⟧, the number of steps that evaluating E takes, as a term of type N.
% Variables, types, proofs and constructors are free, and a call costs its arguments plus what
% the time function of the callee says.  For example, the cost of x :: append r l2 is
% T_append r l2.

pred cost i:term, o:term.
cost (app [H]) C :- !, cost H C.
cost (app [app L|As]) C :- !, std.append L As L2, cost (app L2) C.
cost (app [fun N T B, A|As]) C :- !, redex N T B A As R, cost R C.
cost (app [let N T V B|As]) C :- !, cost (let N T V (x\ app [B x|As])) C.
cost (app [match E R Bs|Xs]) C :- !, convoy-args Xs, costm E R Bs Xs C.
cost (app [primitive (proj _ _), S|Rest]) C :- !, proj-cost S Rest C.
cost (app [H|As]) C :- !, head-call H As C.
cost (let N T V B) C :- !, cost-let N T V B C.
cost (match E R Bs) C :- !, costm E R Bs [] C.
cost (global GR) C :- !, head-call (global GR) [] C.
cost (pglobal GR I) C :- !, head-call (pglobal GR I) [] C.
cost (fun _ _ _ as F) _ :- !,
  err "E_CLOSURE" {calc ("closure in a value position: " ^ {tstr F})}.
cost (fix _ _ _ _ as F) _ :- !,
  err "E_CLOSURE" {calc ("local fix in a value position, not applied: " ^ {tstr F})}.
cost (mfix _ _ _ as F) _ :- !,
  err "E_CLOSURE" {calc ("local fix in a value position, not applied: " ^ {tstr F})}.
cost X {{ 0%N }} :- name X, !.
cost (sort _) {{ 0%N }} :- !.
cost (prod _ _ _) {{ 0%N }} :- !.
cost (primitive _) {{ 0%N }} :- !.
cost T _ :- err "E_TERM" {calc ("unsupported term: " ^ {tstr T})}.

% A beta-redex (fun x => k) m is read as let x := m in k.  Variables, closures and irrelevant
% arguments are substituted, since evaluating them costs nothing.
pred redex i:name, i:term, i:(term -> term), i:term, i:list term, o:term.
redex _ T B A As R :- subst-ok T A, !, coq.mk-app (B A) As R.
redex N T B A As (let N T A R) :- pi x\ coq.mk-app (B x) As (R x).

pred subst-ok i:term, i:term.
subst-ok _ A :- name A, !.
subst-ok _ (fun _ _ _) :- !.
subst-ok T _ :- irr T.

% let x := v in b costs v once, plus b.  A let of a type or a proof is substituted, and a let
% of a function also binds its companion (fn-let).
pred cost-let i:name, i:term, i:term, i:(term -> term), o:term.
cost-let _ T V B C :- irr T, !, cost (B V) C.
cost-let N T V B C :- shape-of T (sh-fn Ss), !, fn-let N T V B Ss C.
cost-let N T V B C :- cost V CV,
  (pi x\ def x N T V => cost (B x) (CB x)), mk-let N T V CB L, plus CV L C.

% let g := v in b, with g a function: C⟦v⟧ + let g := v in let T_g := F⟦v⟧ in T⟦b⟧.
pred fn-let i:name, i:term, i:term, i:(term -> term), i:list shape, o:term.
fn-let N T V B Ss C :-
  fntime V Ss T CV TV, tau T Ss TT, tname N TN,
  (pi x\ def x N T V => pi tx\ def tx TN TT TV => tfun x tx => cost (B x) (CB x tx)),
  plus CV (let N T V (x\ let TN TT TV (CB x))) C.

% A match applied to arguments is accepted when the arguments are types or proofs (a convoy).
% A match that returns a function, applied to data, is rejected with E_MATCH_FN.
pred convoy-args i:list term.
convoy-args Xs :- std.forall Xs (x\ sigma T\ coq.typecheck x T ok, irr T), !.
convoy-args _ :-
  err "E_MATCH_FN" "a match returns a function that is applied to data; eta-expand the match".

% A primitive projection s.(p) costs what s costs.  A function taken from a record field has
% no time function, so a call of it is rejected with E_NO_TIME.
pred proj-cost i:term, i:list term, o:term.
proj-cost S [] C :- !, cost S C.
proj-cost S _ _ :-
  err "E_NO_TIME" {calc ("call of a function projected from the record " ^ {tstr S})}.

% ---------------------------------------------------------------------------------------------
% Calls

% [head-call H As C]: C is the cost of the call H As: the cost of the arguments plus the cost
% of the call itself.  A TimeUnfold constant is inlined first.  A call with fewer arguments than
% binders is a partial application, which is rejected here with E_CLOSURE, and one with more
% arguments is rejected by overapp.
pred head-call i:term, i:list term, o:term.
head-call H As C :- unfold-head H Bo, !, coq.mk-app Bo As T, cost T C.
head-call H As C :-
  head-type H HTy, binder-shapes HTy HSs, std.length As N,
  (take-exact N HSs Ks, ! ;
   overapp H),
  (std.length HSs N, ! ;
   err "E_CLOSURE" {calc ("partial application of " ^ {tstr H} ^ " in a value position")}),
  check-constructor H Ks, check-wf H HTy Ks As,
  args HTy Ks As CA As2,
  call H Ks As2 CC, plus CA CC C.

% A call with more arguments than the callee's type has binders.  Well-founded recursion whose
% result is a function gets its own message.
pred overapp i:term.
overapp H :- head-gref H GR, coq.gref->id GR Id, wf-name Id, !,
  err "E_WF" {calc ("well-founded recursion through " ^ {tstr H} ^ " returns a function, " ^
    "which is then called; only a result type that is not a function is supported")}.
overapp H :- err "E_OVERAPP" {calc ("over-application of " ^ {tstr H} ^ ": its type has " ^
  "fewer binders than arguments, and the result of a polymorphic function cannot be called")}.

% Well-founded recursion whose result type is instantiated to a function: the functional returns
% a function where the generic type of the recursor has data, so it is rejected here with a
% message that names the cause.
pred check-wf i:term, i:term, i:list shape, i:list term.
check-wf H HTy Ks As :- head-gref H GR, coq.gref->id GR Id, wf-name Id, !, wf-args H HTy Ks As.
check-wf _ _ _ _.

pred wf-args i:term, i:term, i:list shape, i:list term.
wf-args _ _ [] [] :- !.
wf-args H HTy [S|Ss] [A|As] :- wh HTy (prod _ D B), wf-arg H S D, wf-args H (B A) Ss As.

pred wf-arg i:term, i:shape, i:term.
wf-arg H (sh-fn Sub) D :- returns-fn Sub D, !,
  err "E_WF" {calc ("well-founded recursion through " ^ {tstr H} ^ " has a result type " ^
    "that is a function; only a result type that is not a function is supported")}.
wf-arg _ _ _.

% [returns-fn Ss D]: after the binders with shapes Ss, the type D is still a function type.
pred returns-fn i:list shape, i:term.
returns-fn [] D :- not (irr D), wh D (prod _ _ _).
returns-fn [_|Ss] D :- wh D (prod N T B), pi x\ decl x N T => returns-fn Ss (B x).

% The type of the head of a call.
pred head-type i:term, o:term.
head-type H Ty :- coq.typecheck H Ty ok, !.
head-type H _ :- err "E_TERM" {calc ("cannot type the head " ^ {tstr H})}.

% A constructor with a function argument would store a closure in data: E_CLOSURE_DATA.
pred check-constructor i:term, i:list shape.
check-constructor H Ks :- head-gref H (indc _), std.exists Ks is-fn, !,
  err "E_CLOSURE_DATA" {calc ("closure stored in data, constructor " ^ {tstr H})}.
check-constructor _ _.

% [args HTy Ks As C As2]: the cost C of evaluating the arguments As, and As2, the arguments
% with a companion inserted after each function argument.
pred args i:term, i:list shape, i:list term, o:term, o:list term.
args _ [] [] {{ 0%N }} [] :- !.
args HTy [S|Ss] [A|As] C As2 :- wh HTy (prod _ D B),
  arg S D A CA As2a, args (B A) Ss As C0 As2b, plus CA C0 C, std.append As2a As2b As2.

% One argument.  A type or a proof costs nothing.  A function costs the creation of its
% closure and is followed by its time function.  Data costs its evaluation.
pred arg i:shape, i:term, i:term, o:term, o:list term.
arg sh-irr _ A {{ 0%N }} [A] :- !.
arg (sh-fn Sub) D A CA [A, TA] :- !, fntime A Sub D CA TA.
arg sh-val D A CA [A] :- val-arg D A CA.

% A data argument.  A function passed where the generic type of the callee has data is
% rejected with E_CLOSURE_DATA, because the time function of the callee has no companion for
% it.
pred val-arg i:term, i:term, o:term.
val-arg D _ {{ 0%N }} :- irr D, !.
val-arg D A _ :- wh D (prod _ _ _), !,
  err "E_CLOSURE_DATA" {calc ("closure stored in data: " ^ {tstr A} ^
    " is passed where the callee expects data of type " ^ {tstr D})}.
val-arg _ A C :- cost A C.

% [call H Ks As2 R]: R is the cost of the call itself, given the arguments As2 with their
% companions.  The clauses, in order: a constructor is free; a recursive call becomes a call of
% the time function under translation; a constant applied only to types and proofs is free,
% because extraction evaluates it once at start-up; a constant with a time function calls it,
% after the check; a local function calls its companion; a TimePrim constant costs its declared
% cost; a local fix gets a time function of its own; anything else has no time function.
pred call i:term, i:list shape, i:list term, o:term.
call H _ _ {{ 0%N }} :- head-gref H (indc _), !.
call H _ As2 R :- currec H Nc TF, !, drop-n Nc As2 Rest, beta-app TF Rest R.
call H Ks _ {{ 0%N }} :- head-gref H (const _), std.forall Ks (k\ k = sh-irr), !.
call H _ As2 R :- head-gref H GR, lookup GR TGR, !, check-callee GR TGR, record GR,
  coq.env.global TGR TH, coq.mk-app TH As2 R.
call H _ As2 R :- tfun H TH, !, coq.mk-app TH As2 R.
call H _ As2 R :- head-gref H GR, prim GR E, !, record GR, beta-app E As2 R.
call H _ As2 R :- local-fix-time H TH, !, coq.mk-app TH As2 R.
call H _ _ _ :- no-time H.

% The error for a callee without a time function, naming the likely cause.
pred no-time i:term.
no-time H :- head-gref H (const C), coq.env.opaque? C, !,
  err "E_OPAQUE" {calc ("the opaque constant " ^ {tstr H} ^
    " has no time function; make it transparent or declare its cost with TimePrim" ^
    {functor-hint})}.
no-time H :- head-gref H (const C), coq.env.section-variables Vs, std.mem! Vs C, !,
  err "E_SECTION" {calc ("call of the section variable " ^ {tstr H} ^
    "; make it a functor parameter or run TimeFun after the section is closed")}.
no-time H :- head-gref H GR, coq.gref->id GR Id, wf-name Id, !,
  err "E_WF" {calc ("well-founded recursion through " ^ {tstr H} ^ " has no time function; " ^
    "write it with Fix, Fix_F or well_founded_induction_type, whose time functions Argent.Std " ^
    "derives, or with Argent.Loop.loop or loop_fuel")}.
no-time H :- head-gref H GR, coq.gref->id GR Id, rex.match ".*_terminate$" Id, !,
  err "E_WF" {calc ("no time function for " ^ {tstr H} ^ ", which looks like the termination " ^
    "term of a definition by Function; write the definition with Fix, Fix_F or " ^
    "well_founded_induction_type, or with Argent.Loop.loop or loop_fuel")}.
no-time H :- head-gref H (const C), coq.env.const C none _, !,
  err "E_NO_TIME" {calc ("no time function for " ^ {tstr H} ^
    ", which has no body; declare its cost with TimePrim" ^ {functor-hint})}.
no-time H :- head-gref H _, !,
  err "E_NO_TIME" {calc ("no time function for " ^ {tstr H} ^ "; run TimeFun on it first" ^
    {functor-hint})}.
no-time H :- name H, !,
  err "E_NO_TIME" {calc ("call of the local function " ^ {tstr H} ^
    ", which has no time function (a closure stored in data?)")}.
no-time H :- err "E_NO_TIME" {calc ("call of " ^ {tstr H} ^ ", which has no time function")}.

% rocq-elpi gives no way to tell that a command runs inside a functor, where the facts that
% TimeFun, TimePrim, TimeUnfold and TimeBound record are dropped at its end, so the message of a
% missing time function names that cause.
pred functor-hint o:string.
functor-hint S :- S is "; a TimeFun for a constant of another library, a TimePrim or a " ^
  "TimeUnfold that ran inside a functor is lost at the end of the functor, so run it outside".

% ---------------------------------------------------------------------------------------------
% Function values: C⟦e⟧ and F⟦e⟧
%
% A function passed as an argument has two costs.  C⟦e⟧ is paid once, when the closure is
% created, and F⟦e⟧ is its time function, which is passed as its companion.  For example, the
% closure fun n => n + n has C = 0 and F = fun n => 1 + Nat.T_add n n, and the partial
% application Nat.add k has C = T⟦k⟧ and F = fun n => Nat.T_add k n.

% [fntime E Ss D C F]: C is C⟦E⟧ and F is F⟦E⟧, for a slot whose binders have the shapes Ss and
% whose instantiated type is D.  F is eta-expanded over those binders.
pred fntime i:term, i:list shape, i:term, o:term, o:term.
fntime X _ _ {{ 0%N }} TX :- tfun X TX, !.
fntime (app [H]) Ss D C F :- !, fntime H Ss D C F.
fntime (app [app L|As]) Ss D C F :- !, std.append L As L2, fntime (app L2) Ss D C F.
fntime (app [fun N T B, A|As]) Ss D C F :- !, redex N T B A As R, fntime R Ss D C F.
fntime (app [let N T V B|As]) Ss D C F :- !, fntime (let N T V (x\ app [B x|As])) Ss D C F.
fntime (let N T V B) Ss D C F :- !, fn-let-val N T V B Ss D C F.
fntime (fun _ _ _ as L) Ss D {{ 0%N }} F :- !, eta Ss D [] [] (lam-body L) F.
fntime (match _ _ _ as M) _ _ _ _ :- !,
  err "E_MATCH_FN" {calc ("a match returns a function; eta-expand it: " ^ {tstr M})}.
fntime (app [match _ _ _|_] as M) _ _ _ _ :- !,
  err "E_MATCH_FN" {calc ("a match returns a function; eta-expand it: " ^ {tstr M})}.
fntime (app [primitive (proj _ _)|_] as P) _ _ _ _ :- !,
  err "E_NO_TIME" {calc ("a function projected from a record has no time function: " ^
    {tstr P})}.
fntime (app [H|As]) Ss D C F :- !, partial-app H As Ss D C F.
fntime H Ss D C F :- partial-app H [] Ss D C F.

% A let in front of a function value.  A let of a type or a proof is substituted, a let of
% data is kept in both C and F, and a let of a function is not supported there.
pred fn-let-val i:name, i:term, i:term, i:(term -> term), i:list shape, i:term, o:term,
  o:term.
fn-let-val _ T V B Ss D C F :- irr T, !, fntime (B V) Ss D C F.
fn-let-val N T V B Ss D C F :- shape-of T sh-val, !, cost V CV,
  (pi x\ def x N T V => fntime (B x) Ss D (CX x) (FX x)),
  mk-let N T V CX CL, plus CV CL C, mk-let N T V FX F.
fn-let-val _ _ _ _ _ _ _ _ :-
  err "E_TERM" "a let of a function in a function position is not supported".

% Partial application h ā: the arguments are paid once, when the closure is created.
pred partial-app i:term, i:list term, i:list shape, i:term, o:term, o:term.
partial-app H As Ss D C F :- unfold-head H Bo, !, coq.mk-app Bo As T, fntime T Ss D C F.
partial-app H As Ss D C F :-
  head-type H HTy, binder-shapes HTy HSs, std.length As N,
  (take-exact N HSs Ks, ! ;
   overapp H),
  check-constructor H Ks, check-wf H HTy Ks As,
  args HTy Ks As C _,
  partial-body H As K,
  eta Ss D [] [] K F.

% The body of F for h ā: 1 when h is a constructor, else the cost of the call of h on ā and
% the new arguments.
pred partial-body i:term, i:list term, o:(pred i:list term, i:list term, o:term).
partial-body H _ (_\ _\ r\ r = {{ 1%N }}) :- head-gref H (indc _), !.
partial-body H As (xs\ _\ r\ full-call H As xs r).

% The call cost of h (ā ++ x̄), with the cost of ā already paid at closure creation.
pred full-call i:term, i:list term, i:list term, o:term.
full-call H As Xs R :-
  std.append As Xs All, head-type H HTy, binder-shapes HTy HSs, std.length All N,
  (take-exact N HSs Ks, ! ; overapp H),
  args HTy Ks All _ As2, call H Ks As2 R.

% The body of F for a closure fun x̄ => b: 1 + T⟦b⟧, where the 1 is the call of the closure.
pred lam-body i:term, i:list term, i:list term, o:term.
lam-body L Xs _ R :- coq.mk-app L Xs T, cost T C, plus {{ 1%N }} C R.

% [eta Ss D Xs Xps K F]: F is fun x̄⁺ => K x̄ x̄⁺ over the binders of D, whose shapes are Ss.
% In x̄⁺, each function binder is followed by its companion.  Xs and Xps collect x̄ and x̄⁺.
pred eta i:list shape, i:term, i:list term, i:list term,
  i:(pred i:list term, i:list term, o:term), o:term.
eta [] _ Xs Xps K R :- !, K Xs Xps R.
eta [S|Ss] D Xs Xps K R :- wh D (prod N Dx B), eta-binder N Dx S B Ss Xs Xps K R.

pred eta-binder i:name, i:term, i:shape, i:(term -> term), i:list shape, i:list term,
  i:list term, i:(pred i:list term, i:list term, o:term), o:term.
eta-binder N Dx (sh-fn Sub) B Ss Xs Xps K (fun N Dx R) :- !, tau Dx Sub TD, tname N TN,
  pi x\ decl x N Dx => (R x = fun TN TD (R1 x),
    pi tx\ decl tx TN TD => tfun x tx =>
      eta Ss (B x) {std.append Xs [x]} {std.append Xps [x, tx]} K (R1 x tx)).
eta-binder N Dx _ B Ss Xs Xps K (fun N Dx R) :-
  pi x\ decl x N Dx => eta Ss (B x) {std.append Xs [x]} {std.append Xps [x]} K (R x).

% ---------------------------------------------------------------------------------------------
% Matches
%
% A match costs its scrutinee plus the branch that runs.  So match e with p => b end becomes
% T⟦e⟧ + match e return N with p => T⟦b⟧ end, and the match is left out when every branch
% costs 0.

% [costm E R Bs Xs C]: C is the cost of the match on E with return clause R and branches Bs,
% applied to the convoy arguments Xs.
pred costm i:term, i:term, i:list term, i:list term, o:term.
costm E Rty Bs Xs C :-
  std.length Xs K, scrut-cost E CE, retnat K Rty Rty2 I,
  coq.env.indt I _ NP _ _ _ KTs,
  std.map KTs (kt\ n\ sigma M\ nprods kt M, n is M - NP) Ar,
  std.map2 Ar Bs (a\ b\ c\ br a K b c) Bs2,
  match-result E Rty2 Bs2 Xs M, plus CE M C.

% A scrutinee that is a proof costs nothing.
pred scrut-cost i:term, o:term.
scrut-cost E {{ 0%N }} :- coq.typecheck E T ok, irr T, !.
scrut-cost E C :- cost E C.

% A match whose branches all cost 0 costs 0.
pred match-result i:term, i:term, i:list term, i:list term, o:term.
match-result _ _ Bs _ {{ 0%N }} :- std.forall Bs zb, !.
match-result E R Bs Xs M :- coq.mk-app (match E R Bs) Xs M.

pred zb i:term.
zb (fun _ _ B) :- !, pi x\ zb (B x).
zb Z :- zero Z.

% [nprods T N]: T has N leading products.
pred nprods i:term, o:int.
nprods (prod _ _ B) N :- !, pi x\ nprods (B x) M, N is M + 1.
nprods _ 0.

% The inductive type of a type such as list A.
pred ind-of i:term, o:inductive.
ind-of (global (indt I)) I.
ind-of (pglobal (indt I) _) I.
ind-of (app [global (indt I)|_]) I.
ind-of (app [pglobal (indt I) _|_]) I.

% The return clause of the match becomes N, or Π ȳ. N for a convoy of K proofs.
pred retnat i:int, i:term, o:term, o:inductive.
retnat K (fun N T B) (fun N T R) I :- (pi x\ sigma A B1 C1\ B x = fun A B1 C1), !,
  pi x\ decl x N T => retnat K (B x) (R x) I.
retnat K (fun N T B) (fun N T R) I :- wh T Ti, ind-of Ti I, !,
  pi x\ decl x N T => retk K (B x) (R x).
retnat _ R _ _ :- err "E_TERM" {calc ("unsupported match return clause: " ^ {tstr R})}.

% After the K convoy binders, a return type that is a function is rejected with E_MATCH_FN.
pred retk i:int, i:term, o:term.
retk 0 T _ :- wh T (prod _ _ _), not (ends-sort T), !,
  err "E_MATCH_FN" {calc ("a match returns a function of type " ^ {tstr T} ^
    "; eta-expand the match")}.
retk 0 _ {{ N }} :- !.
retk K T (prod N D R) :- wh T (prod N D B), !, K1 is K - 1,
  pi x\ decl x N D => retk K1 (B x) (R x).
retk _ T _ :- err "E_TERM" {calc ("unsupported convoy return type: " ^ {tstr T})}.

% [br N K B C]: C is the cost of the branch B, under its N constructor arguments and K convoy
% binders.
pred br i:int, i:int, i:term, o:term.
br 0 0 B C :- !, cost B C.
br 0 K (fun Na T B) (fun Na T C) :- !, K1 is K - 1, pi x\ decl x Na T => br 0 K1 (B x) (C x).
br N K (fun Na T B) (fun Na T C) :- N > 0, !, M is N - 1,
  pi x\ decl x Na T => br M K (B x) (C x).
br _ _ B _ :- err "E_TERM" {calc ("unsupported match branch: " ^ {tstr B})}.

% ---------------------------------------------------------------------------------------------
% Fixpoints
%
% The time function of a fixpoint is a fixpoint over the same binders, plus companions.  In its
% body, a recursive call of f becomes a call of T_f, and the other uses of f stay uses of f, so
% that T_rev mentions rev l' and no bound fix variable.

kind member type.
% mem Key Value Nc: a member of a fix block, the head term that calls it, the value that
% replaces its variable, and the number of leading arguments to drop from calls of Key.
type mem term -> term -> int -> member.

% [fix-body Bo TBo]: the body of a recursive function, its binders followed by 1 + T⟦body⟧.
pred fix-body i:term, o:term.
fix-body (fun N D B) R :- !, shape-of D S, fix-binder N D S B R.
fix-body Bo R :- body-time Bo R.

pred fix-binder i:name, i:term, i:shape, i:(term -> term), o:term.
fix-binder N D (sh-fn Sub) B (fun N D R) :- !, tau D Sub TD, tname N TN,
  pi x\ decl x N D => (R x = fun TN TD (R1 x),
    pi tx\ decl tx TN TD => tfun x tx => fix-body (B x) (R1 x tx)).
fix-binder N D _ B (fun N D R) :- pi x\ decl x N D => fix-body (B x) (R x).

% The base of a function: 1 + T⟦body⟧, or, when the body returns a function,
% λ x̄⁺. 1 + C⟦body⟧ + F⟦body⟧ x̄⁺.
pred body-time i:term, o:term.
body-time Bo R :- head-type Bo Ty, binder-shapes Ty Ss, body-time-ss Bo Ty Ss R.

pred body-time-ss i:term, i:term, i:list shape, o:term.
body-time-ss Bo _ [] R :- !, cost Bo C, plus {{ 1%N }} C R.
body-time-ss Bo Ty Ss R :- fntime Bo Ss Ty C F, eta Ss Ty [] [] (eta-top C F) R.

pred eta-top i:term, i:term, i:list term, i:list term, o:term.
eta-top C F _ Xps R :- beta-app F Xps FX, plus C FX R0, plus {{ 1%N }} R0 R.

% [tfix N I Ty B Key Val Nc TF]: TF is the time function of the fix with name N, structural
% index I, type Ty and body B.  The fix variable is replaced by Val, and a call with head Key
% becomes a recursive call of TF.
pred tfix i:name, i:int, i:term, i:(term -> term), i:term, i:term, i:int, o:term.
tfix N I Ty B Key Val Nc (fix TN I2 TTy R) :-
  binder-shapes Ty Ss, tau Ty Ss TTy, shift Ss I I2, tname N TN,
  pi tf\ decl tf TN TTy => currec Key Nc tf => fix-body (B Val) (R tf).

% The same for a mutual block, one member at a time.
pred tblock i:list member, i:mfix-block, o:mfix-block.
tblock [mem K V Nc|Ms] (mfix-ty N R Ty B) (mfix-ty TN R2 TTy TB) :- !,
  binder-shapes Ty Ss, tau Ty Ss TTy, shift Ss R R2, tname N TN,
  pi tf\ decl tf TN TTy => currec K Nc tf => tblock Ms (B V) (TB tf).
tblock [] (mfix-bo Bs) (mfix-bo TBs) :- std.map Bs fix-body TBs.

% The names and structural indices of the members of a block.
pred block-names i:mfix-block, o:list name, o:list int.
block-names (mfix-ty N R _ B) [N|Ns] [R|Rs] :- pi f\ block-names (B f) Ns Rs.
block-names (mfix-bo _) [] [].

% The structural index of member J of a block.
pred block-rno i:mfix-block, i:int, o:int.
block-rno (mfix-ty _ R _ _) 0 R :- !.
block-rno (mfix-ty _ _ _ B) J R :- J1 is J - 1, pi f\ block-rno (B f) J1 R.

% A local fix in head position: its time function is the translated fix.
pred local-fix-time i:term, o:term.
local-fix-time (fix N I Ty B as F) TF :- !, tfix N I Ty B F F 0 TF.
local-fix-time (mfix J _ Blk) (mfix J I2 TBlk) :-
  block-names Blk Ns Rs, local-members Blk 0 Ns Rs Ms,
  tblock Ms Blk TBlk, block-rno TBlk J I2.

% Each member of a local block stands for itself, the closed fix term.
pred local-members i:mfix-block, i:int, i:list name, i:list int, o:list member.
local-members _ _ [] [] [] :- !.
local-members Blk K [_|Ns] [R|Rs] [mem (mfix K R Blk) (mfix K R Blk) 0|Ms] :-
  K1 is K + 1, local-members Blk K1 Ns Rs Ms.

% ---------------------------------------------------------------------------------------------
% The top-level rule
%
% TimeFun f takes f := fun params => [fix F args] body and produces
% T_f := fun params⁺ => [fix T_F args⁺] 1 + T⟦body⟧, where ⁺ inserts the companions.

kind result type.
% res F TBo: the body of the time function of the constant F.
type res gref -> term -> result.

% [lams F Ps Nc Target Bo TBo Ms]: Bo is the body of the definition F under the parameters Ps,
% which number Nc with their companions, and TBo is its time function.  lams walks the rest of
% the lambdas, then translates the fix, the mutual block or the plain body.  For a mutual block,
% Target selects the member to translate (none: the one that F names), and Ms lists the members
% that have a constant of their own, with their index in the block.
pred lams i:term, i:list term, i:int, i:option int, i:term, o:term, o:list (pair int gref).
lams F Ps Nc T (fun N D B) R Ms :- !, shape-of D S, lam-binder F Ps Nc T N D S B R Ms.
lams F Ps Nc _ (fix N I Ty B) R [pr 0 GR] :- !, head-gref F GR,
  coq.mk-app F Ps V, tfix N I Ty B F V Nc R.
lams F Ps Nc T (mfix J _ Blk) (mfix TI I2 TBlk) Ms :- !,
  block-names Blk Ns Rs, head-gref F GR,
  top-members GR F Ps Nc Blk J 0 Ns Rs Mems Ms, tblock Mems Blk TBlk,
  target-index T J TI, block-rno TBlk TI I2.
lams F _ _ _ Bo R [pr 0 GR] :- head-gref F GR, body-time Bo R.

pred target-index i:option int, i:int, o:int.
target-index none J J.
target-index (some K) _ K.

% One parameter.  A function parameter also gets its companion.
pred lam-binder i:term, i:list term, i:int, i:option int, i:name, i:term, i:shape,
  i:(term -> term), o:term, o:list (pair int gref).
lam-binder F Ps Nc T N D (sh-fn Sub) B (fun N D R) Ms :- !, tau D Sub TD, tname N TN,
  Nc2 is Nc + 2,
  pi x\ decl x N D => (R x = fun TN TD (R1 x),
    pi tx\ decl tx TN TD => tfun x tx =>
      lams F {std.append Ps [x]} Nc2 T (B x) (R1 x tx) Ms).
lam-binder F Ps Nc T N D _ B (fun N D R) Ms :- Nc1 is Nc + 1,
  pi x\ decl x N D => lams F {std.append Ps [x]} Nc1 T (B x) (R x) Ms.

% Each member of a top-level mutual block is replaced by its own constant, found by the
% sibling rule on the name of its fix binder, or else by the closed fix term itself.
pred top-members i:gref, i:term, i:list term, i:int, i:mfix-block, i:int, i:int, i:list name,
  i:list int, o:list member, o:list (pair int gref).
top-members _ _ _ _ _ _ _ [] [] [] [] :- !.
top-members GR F Ps Nc Blk J K [N|Ns] [R|Rs] [M|Mems] Ms :-
  member-of GR F Ps Nc Blk J K N R M Found, K1 is K + 1,
  top-members GR F Ps Nc Blk J K1 Ns Rs Mems Ms0, std.append Found Ms0 Ms.

% Member K of the block stands for F itself when F names it, for its own constant when one with
% the name of its fix binder exists and has the same body, and for the closed fix term
% otherwise.
pred member-of i:gref, i:term, i:list term, i:int, i:mfix-block, i:int, i:int, i:name, i:int,
  o:member, o:list (pair int gref).
member-of GR F Ps Nc _ J J _ _ (mem F V Nc) [pr J GR] :- !, coq.mk-app F Ps V.
member-of GR _ Ps Nc Blk _ K N R (mem G V Nc) [pr K SGR] :-
  coq.name->id N Id, coq.gref->path GR P, std.append P [Id] L, std.string.concat "." L S,
  coq.locate-all S Locs, std.mem Locs (loc-gref SGR), SGR = const SC,
  coq.gref->path SGR P, coq.env.const-body SC (some SBo),
  strip-params Ps SBo (mfix K R Blk), !,
  coq.env.global SGR G, coq.mk-app G Ps V.
member-of _ _ _ _ Blk _ K _ R (mem (mfix K R Blk) (mfix K R Blk) 0) [].

% [strip-params Ps Bo M]: Bo applied to the parameters Ps is convertible to M.
pred strip-params i:list term, i:term, i:term.
strip-params [] Bo M :- coq.unify-eq Bo M ok.
strip-params [P|Ps] (fun _ _ B) M :- strip-params Ps (B P) M.

% [derive GR Rs]: the time function bodies for GR and for the other members of its block.
pred derive i:gref, o:list result.
derive GR Rs :-
  GR = const C, coq.env.global GR F, const-body-at F C Bo,
  deriving GR => (lams F [] 0 none Bo R0 Ms, derive-others F Bo GR R0 Ms Rs).

% The body of a constant, at the universe instance of its head term.
pred const-body-at i:term, i:constant, o:term.
const-body-at (pglobal _ I) C Bo :- !, @uinstance! I => coq.env.const-body C (some Bo).
const-body-at _ C Bo :- coq.env.const-body C (some Bo).

% The time functions of the other members of the block, each translated on its own.
pred derive-others i:term, i:term, i:gref, i:term, i:list (pair int gref), o:list result.
derive-others _ _ _ _ [] [] :- !.
derive-others F Bo GR R0 [pr _ GR|Ms] [res GR R0|Rs] :- !, derive-others F Bo GR R0 Ms Rs.
derive-others F Bo GR R0 [pr K G|Ms] [res G R|Rs] :-
  lams F [] 0 (some K) Bo R _, derive-others F Bo GR R0 Ms Rs.

% ---------------------------------------------------------------------------------------------
% Checks before translation

% Only a transparent constant with a body that computes data gets a time function.  An opaque
% constant or one without a body gives E_OPAQUE, and a type, a predicate, a proof or a reference
% that is not a constant gives E_NOT_CODE.
pred check-code i:gref, o:constant.
check-code (const C) C :- coq.env.opaque? C, !,
  err "E_OPAQUE" {calc ("cannot derive a time function for the opaque constant " ^
    {gstr (const C)})}.
check-code (const C) C :- coq.env.const C none _, !,
  err "E_OPAQUE" {calc ({gstr (const C)} ^ " has no body (an axiom or a parameter)")}.
check-code (const C) C :- coq.env.typeof (const C) Ty, irr Ty, !,
  err "E_NOT_CODE" {calc ({gstr (const C)} ^ " is a type, a predicate or a proof")}.
check-code (const C) C :- !.
check-code GR _ :- err "E_NOT_CODE" {calc ({gstr GR} ^ " is not a defined constant")}.

% A constant gets one time function: E_TIMED when it already has one, or a TimePrim cost.
pred check-untimed i:gref.
check-untimed GR :- lookup GR TGR, !,
  err "E_TIMED" {calc ({gstr GR} ^ " already has the time function " ^ {gstr TGR})}.
check-untimed GR :- prim GR _, !,
  err "E_TIMED" {calc ({gstr GR} ^ " already has a cost declared with TimePrim")}.
check-untimed _.

% A definition that uses a section variable changes arity when the section closes.
pred check-section i:constant.
check-section C :- coq.env.section-variables Vs, std.mem Vs V,
  coq.env.const-body C (some Bo), coq.env.term-dependencies Bo Deps,
  coq.gref.set.mem (const V) Deps, !, coq.env.typeof (const V) VTy, shape-of VTy S,
  section-kind S Kind,
  err "E_SECTION" {calc ({gstr (const C)} ^ " uses the " ^ Kind ^ " section variable " ^
    {gstr (const V)} ^ "; make it a functor parameter or run TimeFun after the section")}.
check-section _.

pred section-kind i:shape, o:string.
section-kind (sh-fn _) "function-typed" :- !.
section-kind _ "data".

% A definition that uses a well-founded recursor without a time function, such as the Fix_sub
% that Program Fixpoint generates, is rejected before translation with a message that says how
% to write it.
pred check-wf-deps i:constant.
check-wf-deps C :- coq.env.const-body C (some Bo), coq.env.term-dependencies Bo Deps,
  coq.gref.set.elements Deps L, std.mem L G, untimed-wf G, !,
  err "E_WF" {calc ({gstr (const C)} ^ " uses well-founded recursion through " ^ {gstr G} ^
    ", which has no time function; write it with Fix, Fix_F or well_founded_induction_type, " ^
    "whose time functions Argent.Std derives, or with Argent.Loop.loop or loop_fuel")}.
check-wf-deps _.

% A well-founded recursor with neither a time function nor a TimePrim cost.
pred untimed-wf i:gref.
untimed-wf G :- coq.gref->id G Id, wf-name Id, not (lookup G _), not (prim G _).

% A time function lives beside its constant, or, for a constant of another library, in a module
% with the same last name as the module of the constant.  For example, TimeFun Nat.add runs in
% a module named Nat and defines Nat.T_add there.
pred check-placement i:gref.
check-placement GR :- coq.gref->path GR P, coq.env.current-path P, !.
check-placement GR :- coq.gref->path GR P, last-of P M, coq.env.current-path CP,
  last-of CP M, !.
check-placement GR :- coq.gref->path GR P, last-of P M,
  err "E_PLACE" {calc ("the time function of " ^ {gstr GR} ^
    " belongs beside it; for a constant of another library, run TimeFun inside a module " ^
    "named " ^ M)}.

% ---------------------------------------------------------------------------------------------
% Declaring time functions

% The derived time function must type-check, or the command fails with E_ILLTYPED.
pred check-typed i:gref, i:term, o:term.
check-typed _ TBo Ty :- coq.typecheck TBo Ty ok, !.
check-typed GR TBo _ :- coq.typecheck TBo _ (error Msg), !,
  err "E_ILLTYPED" {calc ("the time function of " ^ {gstr GR} ^ " is ill-typed: " ^ Msg ^
    "; a function was probably passed where a polymorphic callee expects data")}.

% [declare R P]: add the constant T_<id> and its marker, give T_<id> the implicit arguments of its
% constant, make it simpl never, and record it in the database.
pred declare i:result, o:pair gref gref.
declare (res GR TBo) (pr GR (const TC)) :-
  check-typed GR TBo Ty, coq.gref->id GR Id, TId is "T_" ^ Id,
  add-time-const GR TId TBo Ty TC,
  add-marker GR TId (const TC),
  copy-implicits GR (const TC),
  (@global! => coq.arguments.set-simplification (const TC) never),
  @global! => coq.elpi.accumulate execution-site "argent.time.db"
    (clause _ _ (timed GR (const TC))).

% [add-marker GR TId TGR]: add T_<id>__timed : Timed f T_f := I, for the time function TGR of
% GR.  It is universe polymorphic when GR is.
pred add-marker i:gref, i:id, i:gref.
add-marker GR TId TGR :- MId is TId ^ "__timed",
  coq.env.global GR F, coq.env.global TGR TF, Ty = {{ Timed lp:F lp:TF }}, Bo = {{ I }},
  coq.typecheck Ty _ ok, coq.typecheck Bo Ty ok, add-marker-const GR MId Bo Ty.

pred add-marker-const i:gref, i:id, i:term, i:term.
add-marker-const GR MId Bo Ty :- coq.env.univpoly? GR _, !,
  @univpoly! => coq.env.add-const MId Bo Ty @transparent! _.
add-marker-const _ MId Bo Ty :- coq.env.add-const MId Bo Ty @transparent! _.

% T_f is universe polymorphic when f is.
pred add-time-const i:gref, i:id, i:term, i:term, o:constant.
add-time-const GR TId TBo Ty TC :- coq.env.univpoly? GR _, !,
  @univpoly! => coq.env.add-const TId TBo Ty @transparent! TC.
add-time-const _ TId TBo Ty TC :- coq.env.add-const TId TBo Ty @transparent! TC.

% A time function never unfolds under cbn and simpl, so that a plain cbn in a proof computes the
% specification functions and leaves every callee time function folded, where its bound applies.
% The tactics time_unfold and time_step unfold time functions one step at a time.

% T_f copies the implicit status of f, and every companion is explicit.
pred copy-implicits i:gref, i:gref.
copy-implicits GR TGR :- coq.arguments.implicit GR [Imps|_], !,
  coq.env.typeof GR Ty, binder-shapes Ty Ss, with-companions Ss Imps Out,
  @global! => coq.arguments.set-implicit TGR [Out].
copy-implicits _ _.

pred with-companions i:list shape, i:list implicit_kind, o:list implicit_kind.
with-companions [] _ [] :- !.
with-companions [S|Ss] [] Out :- !, with-companions [S|Ss] [explicit] Out.
with-companions [sh-fn _|Ss] [I|Is] [I, explicit|Out] :- !, with-companions Ss Is Out.
with-companions [_|Ss] [I|Is] [I|Out] :- with-companions Ss Is Out.

% [timefun S Ns]: run the checks, then derive and declare the time functions of the constant
% named S and of the other members of its block.  Ns pairs each constant with its new time
% function, so that the later names of the same command can call them.
pred timefun i:string, o:list (pair gref gref).
timefun S Ns :-
  coq.locate S GR, check-code GR C, check-untimed GR, check-section C, check-wf-deps C,
  check-placement GR,
  derive GR Rs, std.forall Rs check-untimed-res, std.map Rs declare Ns.

pred check-untimed-res i:result.
check-untimed-res (res GR _) :- check-untimed GR.

% ---------------------------------------------------------------------------------------------
% Checking and bounds

% [owner GR TGR G0]: G0 is the constant with the name of GR in the module of the time function
% TGR.  Through a module alias, such as the parameter of a functor instance, GR names the same
% constant as G0, but Elpi reads the body of GR as a call of G0, so the check derives G0.
pred owner i:gref, i:gref, o:gref.
owner GR TGR G0 :- coq.gref->path TGR P, coq.gref->id GR Id, std.append P [Id] L,
  std.string.concat "." L S, coq.locate-all S Locs, std.mem Locs (loc-gref G0),
  coq.gref->path G0 P, !.
owner GR _ GR.

% [check-marker GR TGR]: the marker beside TGR names GR and TGR.  An alias of a time function,
% such as Definition T_g := T_f, has no marker of its own, and its audit reaches T_f.
pred check-marker i:gref, i:gref.
check-marker GR TGR :- marked GR TGR, !.
check-marker (const C) (const TC) :- alias-of C _, alias-of TC _, !.
check-marker GR TGR :-
  err "E_CHECK" {calc ("TimeCheck: the time function " ^ {gstr TGR} ^ " of " ^ {gstr GR} ^
    " has no marker that names both")}.

% [timecheck GR]: derive the time function of GR again and require it to be convertible with
% the stored one, and require its marker to name GR and it, or fail with E_CHECK.
pred timecheck i:gref.
timecheck GR :- lookup GR (const TC), coq.env.const-body TC (some Old), !,
  owner GR (const TC) G0, derive G0 Rs, std.mem Rs (res G0 New), !,
  (coq.unify-eq Old New ok, ! ;
   err "E_CHECK" {calc ("TimeCheck: the stored time function of " ^ {gstr GR} ^
     " differs from the derived one")}),
  check-marker GR (const TC).
timecheck GR :- lookup GR _, !,
  err "E_CHECK" {calc ("TimeCheck: the time function of " ^ {gstr GR} ^ " has no body")}.
timecheck GR :- err "E_CHECK" {calc ("TimeCheck: " ^ {gstr GR} ^ " has no time function")}.

% [time-le T L]: T is the bound L <= B on time values, of type N.
pred time-le i:term, o:term.
time-le (app [H, L, _]) L :- H = {{ N.le }}.

% [bound-head Ty TG]: Ty is forall x̄, [P x̄ ->] T_g ā <= B, and TG is T_g.
pred bound-head i:term, o:gref.
bound-head (prod N D B) G :- !, pi x\ decl x N D => bound-head (B x) G.
bound-head T G :- time-le T L, head-gref-app L G, !.
bound-head _ _ :-
  coq.error "TimeBound: the conclusion must have the form (T_g args <= bound)%N".

% The head constant of a term, applied or not.
pred head-gref-app i:term, o:gref.
head-gref-app (app [H|_]) G :- head-gref H G.
head-gref-app H G :- head-gref H G.

}}.

(** * Commands *)

(** [TimeFun f g ...] derives and declares [T_f], [T_g], ..., one name after the other, so a
    later name may call an earlier one.  For a function of a mutual block, it derives a time
    function for every member of the block that is a constant.  Beside each [T_f] it defines the
    marker [T_f__timed : Timed f T_f].  A callee whose time function is not from this command
    must carry such a marker, or [TimeFun] fails with [E_CHECK].  [TimeFun] reads the marker
    and does not derive the callee again.  [TimeAudit] does. *)

Elpi Command TimeFun.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate lp:{{
main Args :- time-args Args.

pred time-args i:list argument.
time-args [] :- !.
time-args [str S|As] :- !, timefun S Ns, with-timed Ns As.
time-args [A|_] :- coq.error "TimeFun: expected constant names, got" A.

pred with-timed i:list (pair gref gref), i:list argument.
with-timed [] As :- time-args As.
with-timed [pr G T|Ns] As :- timed G T => with-timed Ns As.
}}.

Elpi Export TimeFun.

(** [TimeCheck f ...] derives the time function of each [f] again and fails unless the result
    is convertible with the stored [T_f] and the marker [T_f__timed] has the type [Timed f T_f].
    So it catches a time function that was written or edited by hand, and a marker that names
    another constant. *)

Elpi Command TimeCheck.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate lp:{{
main Args :- std.forall Args check-arg.

pred check-arg i:argument.
check-arg (str S) :- !, coq.locate S GR, timecheck GR.
check-arg A :- coq.error "TimeCheck: expected constant names, got" A.
}}.

Elpi Export TimeCheck.

(** [TimeAudit r ...] follows the calls from the roots [r], transitively.  It runs [TimeCheck]
    on every time function that it meets, which derives it again and checks its marker, and
    fails on a called constant that has neither a time function nor a [TimePrim] cost.  It is
    the full check, because [TimeFun] trusts the markers.  Run it on the roots of every
    extraction. *)

Elpi Command TimeAudit.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate lp:{{
main Args :- std.map Args root-gref Roots, audit Roots [] N,
  coq.say "TimeAudit: checked" N "time functions".

pred root-gref i:argument, o:gref.
root-gref (str S) GR :- !, coq.locate S GR.
root-gref A _ :- coq.error "TimeAudit: expected constant names, got" A.

pred audit i:list gref, i:list gref, o:int.
audit [] Seen N :- !, std.length Seen N.
audit [G|Gs] Seen N :- std.mem! Seen G, !, audit Gs Seen N.
audit [G|Gs] Seen N :- audit-one G Callees, std.append Gs Callees Gs2, audit Gs2 [G|Seen] N.

pred audit-one i:gref, o:list gref.
audit-one G [] :- prim G _, !.
audit-one (const C) Callees :- lookup (const C) _, coq.env.const C (some _) _, !,
  new_safe S, (callee-safe S => timecheck (const C)), open_safe S Callees.
audit-one G [] :- lookup G _, !.
audit-one G _ :- err "E_AUDIT" {calc ("TimeAudit: " ^ {gstr G} ^
  " is reachable from the roots and has neither a time function nor a TimePrim cost")}.
}}.

Elpi Export TimeAudit.

(** [TimePrim c := (e)] declares that a call of [c] costs [e].  Use it for a constant without a
    usable body, such as an opaque constant or one that extraction replaces with native code.
    The cost [e] has the time type of [c]: the type of [c], with result [N] and a companion
    after each function argument.  [TimePrim c := n] declares the constant cost [n].  This is
    the only way to write a cost by hand, so its uses are the places to review. *)

Elpi Command TimePrim.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate lp:{{
main [str S, str ":=", trm E] :- !, coq.locate S GR, check-untimed GR, prim-type GR TTy,
  (coq.elaborate-skeleton E TTy E2 ok, ! ;
   coq.error "TimePrim: the cost of" S "must have type" {coq.term->string TTy}),
  declare-prim GR E2.
main [str S, str ":=", int N] :- !, coq.locate S GR, check-untimed GR, prim-type GR TTy,
  n-of N K, const-fun TTy K E, declare-prim GR E.
main _ :- coq.error "TimePrim: expected TimePrim c := (e) or TimePrim c := n".

pred prim-type i:gref, o:term.
prim-type GR TTy :- coq.env.typeof GR Ty, binder-shapes Ty Ss, tau Ty Ss TTy.

% [n-of N K]: K is the binary literal of type N for the integer N.
pred n-of i:int, o:term.
n-of N _ :- N < 0, !, coq.error "TimePrim: the cost" N "is negative".
n-of 0 {{ N0 }} :- !.
n-of N {{ Npos lp:P }} :- pos-of N P.

pred pos-of i:int, o:term.
pos-of 1 {{ xH }} :- !.
pos-of N {{ xO lp:P }} :- 0 is N mod 2, !, M is N div 2, pos-of M P.
pos-of N {{ xI lp:P }} :- M is N div 2, pos-of M P.

pred const-fun i:term, i:term, o:term.
const-fun (prod N D B) K (fun N D R) :- !, pi x\ decl x N D => const-fun (B x) K (R x).
const-fun _ K K.

pred declare-prim i:gref, i:term.
declare-prim GR E :-
  @global! => coq.elpi.accumulate execution-site "argent.time.db" (clause _ _ (prim GR E)).
}}.

Elpi Export TimePrim.

(** [TimePrimTable] prints every cost declared with [TimePrim], sorted by the full name of its
    constant.  [TimePrimTable c ...] also fails unless the constants with a declared cost are
    exactly [c ...].  A test can run it on the constants of the project's [Extract Constant]
    directives, so that a cost and its native realisation are added and removed together. *)

Elpi Command TimePrimTable.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate lp:{{
main Args :- std.findall (prim G_ E_) Facts, std.map Facts to-entry Entries,
  sort Entries Sorted, std.forall Sorted print-entry, expect-names Args Sorted.

kind entry type.
type ent string -> term -> entry.

pred to-entry i:prop, o:entry.
to-entry (prim GR E) (ent S E) :- gstr GR S.

pred print-entry i:entry.
print-entry (ent S E) :- coq.say S ":=" {tstr E}.

% Insertion sort by name.
pred sort i:list entry, o:list entry.
sort [] [].
sort [X|Xs] Ys :- sort Xs Zs, insert X Zs Ys.

pred insert i:entry, i:list entry, o:list entry.
insert X [] [X].
insert (ent S E) [ent T F|Ys] [ent S E, ent T F|Ys] :- S =< T, !.
insert X [Y|Ys] [Y|Zs] :- insert X Ys Zs.

pred expect-names i:list argument, i:list entry.
expect-names [] _ :- !.
expect-names Args Sorted :- std.map Args arg-name Names,
  std.map Names (n\ e\ e = ent n {{ 0%N }}) Es, sort Es SortedEs,
  std.map SortedEs entry-name Want, std.map Sorted entry-name Have,
  (Want = Have, ! ;
   coq.error "TimePrimTable: the constants with a declared cost are" Have "and not" Want).

pred arg-name i:argument, o:string.
arg-name (str S) N :- !, coq.locate S GR, gstr GR N.
arg-name A _ :- coq.error "TimePrimTable: expected constant names, got" A.

pred entry-name i:entry, o:string.
entry-name (ent S _) S.
}}.

Elpi Export TimePrimTable.

(** [TimeUnfold c ...] makes the translation inline [c] at every call, before translating it.
    Then, for example, an identity-monad [bind m (fun x => k)] costs what [let x := m in k]
    costs.  A recursive constant is rejected, because inlining its fixpoint would hide its time
    function from its bound; run [TimeFun] on it instead. *)

Elpi Command TimeUnfold.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate lp:{{
main Args :- std.forall Args unfold-arg.

pred unfold-arg i:argument.
unfold-arg (str S) :- !, coq.locate S GR, unfold-ok GR,
  @global! => coq.elpi.accumulate execution-site "argent.time.db"
    (clause _ _ (unfold-const GR)).
unfold-arg A :- coq.error "TimeUnfold: expected constant names, got" A.

pred unfold-ok i:gref.
unfold-ok (const C) :- coq.env.const C (some Bo) _, recursive Bo, !,
  coq.error "TimeUnfold:" {gstr (const C)} "is recursive. Unfolding it would inline its"
    "fixpoint at every call, which costs what a call of its own time function costs; run"
    "TimeFun on it instead".
unfold-ok (const C) :- coq.env.const C (some _) _, !.
unfold-ok GR :- coq.error "TimeUnfold:" {gstr GR} "is not a transparent constant".

% A recursive constant: its body under its parameters is a fixpoint.
pred recursive i:term.
recursive (fun _ _ B) :- !, pi x\ recursive (B x).
recursive (fix _ _ _ _).
recursive (mfix _ _ _).
}}.

Elpi Export TimeUnfold.

(** [TimeBound L] registers the lemma [L : forall x, [P x ->] (T_g x <= B x)%N] as a bound on
    [T_g] for [time_pose].  A lemma named [T_g_le] beside [T_g] needs no registration.  Inside a
    functor, name the lemma [T_g_le], because a registration made there is lost when the
    functor ends. *)

Elpi Command TimeBound.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate lp:{{
main Args :- std.forall Args bound-arg.

pred bound-arg i:argument.
bound-arg (str S) :- !, coq.locate S L, coq.env.typeof L Ty, bound-head Ty TG,
  @global! => coq.elpi.accumulate execution-site "argent.time.db" (clause _ _ (bound TG L)).
bound-arg A :- coq.error "TimeBound: expected lemma names, got" A.
}}.

Elpi Export TimeBound.

(** [TimeFunFails "E_CODE" f] succeeds when [TimeFun f] fails with the error code [E_CODE], and
    declares nothing.  Tests use it to check rejections. *)

Elpi Command TimeFunFails.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate lp:{{
main [str Code, str S] :- !, coq.locate S GR, new_safe Safe,
  ((expect-error Safe => dry-run GR), ! ; true), open_safe Safe Codes, expect Code S Codes.
main _ :- coq.error "TimeFunFails: expected TimeFunFails \"E_CODE\" f".

pred dry-run i:gref.
dry-run GR :- check-code GR C, check-untimed GR, check-section C, check-wf-deps C,
  check-placement GR,
  derive GR Rs, std.forall Rs (r\ sigma G T Ty\ r = res G T, check-typed G T Ty).

pred expect i:string, i:string, i:list string.
expect Code S [Code|_] :- !, coq.say "TimeFunFails:" S "is rejected with" Code.
expect Code S [Other|_] :- !,
  coq.error "TimeFunFails:" S "is rejected with" Other "instead of" Code.
expect Code S [] :- coq.error "TimeFunFails:" S "is accepted, expected" Code.
}}.

Elpi Export TimeFunFails.

(** * Unfolding time functions

    [unfold-once T R] unfolds an application of a time function by one step, writes its
    recursive calls as calls of the time function again, and reduces beta, iota and zeta
    redexes.  For example, it turns [T_length (x :: l)] into [1 + T_length l], where a plain
    [unfold] would show the [fix].  The tactics [time_unfold] and [time_step] use it, because
    [cbn] and [simpl] never unfold a time function. *)

Elpi File argent.time.unfold lp:{{

pred unfold-once i:term, o:term.
unfold-once (app [H|As]) R :- head-gref H (const C), const-body-at H C Bo, !,
  unfold-body H [] Bo As R.
unfold-once H R :- head-gref H (const C), const-body-at H C Bo, unfold-body H [] Bo [] R.

% Take the parameters, then unfold the fix only when its structural argument is a constructor.
pred unfold-body i:term, i:list term, i:term, i:list term, o:term.
unfold-body H Ps (fun _ _ B) [A|As] R :- !, unfold-body H {std.append Ps [A]} (B A) As R.
unfold-body H Ps (fix _ I _ B) As R :- !, constructor-at I As, coq.mk-app H Ps HP,
  coq.mk-app (B HP) As R0, betaiota R0 R.
unfold-body H Ps (mfix J I Blk) As R :- !, constructor-at I As, member-values H Ps Blk Vs,
  block-body Blk Vs J BJ, coq.mk-app BJ As R0, betaiota R0 R.
unfold-body _ _ Bo As R :- coq.mk-app Bo As R0, betaiota R0 R.

% A recursive function unfolds by conversion only when its structural argument is a
% constructor.
pred constructor-at i:int, i:list term.
constructor-at I As :- std.length As N, I < N, std.nth I As A, coq.reduction.lazy.whd A W,
  constructor-head W.

pred constructor-head i:term.
constructor-head (global (indc _)).
constructor-head (pglobal (indc _) _).
constructor-head (app [H|_]) :- constructor-head H.

% Reduce beta, iota and zeta redexes.
pred betaiota i:term, o:term.
betaiota T R :- @redflags! coq.redflags.betaiotazeta => coq.reduction.lazy.norm T R.

% The members of a mutual time function, each refolded to its sibling constant when there is
% one, or else kept as the closed fix term.
pred member-values i:term, i:list term, i:mfix-block, o:list term.
member-values H Ps Blk Vs :- block-names Blk Ns Rs, head-gref H GR, coq.gref->path GR P,
  member-values-from P Ps Blk 0 Ns Rs Vs.

pred member-values-from i:list string, i:list term, i:mfix-block, i:int, i:list name,
  i:list int, o:list term.
member-values-from _ _ _ _ [] [] [] :- !.
member-values-from P Ps Blk K [N|Ns] [R|Rs] [V|Vs] :-
  member-value P Ps Blk K N R V, K1 is K + 1, member-values-from P Ps Blk K1 Ns Rs Vs.

pred member-value i:list string, i:list term, i:mfix-block, i:int, i:name, i:int, o:term.
member-value P Ps _ _ N _ V :- coq.name->id N Id, std.append P [Id] L,
  std.string.concat "." L S, coq.locate-all S Locs, std.mem Locs (loc-gref G),
  coq.gref->path G P, !, coq.env.global G GT, coq.mk-app GT Ps V.
member-value _ _ Blk K _ R (mfix K R Blk).

pred block-body i:mfix-block, i:list term, i:int, o:term.
block-body (mfix-ty _ _ _ B) [V|Vs] J R :- !, block-body (B V) Vs J R.
block-body (mfix-bo Bs) [] J R :- std.nth J Bs R.

% [unfold-heads Gs T R]: unfold by one step every application in T of a constant in Gs.
pred unfold-heads i:list gref, i:term, o:term.
unfold-heads Gs T R :-
  ((pi h xs r\ copy (app [h|xs]) r :- head-gref h G, std.mem! Gs G,
     unfold-once (app [h|xs]) r, !) =>
   (pi h r\ copy h r :- head-gref h G, std.mem! Gs G, unfold-once h r, !) => copy T R).

}}.

(** Replace the goal by the convertible type [t]. *)
Ltac time_change t := change t.

Elpi Tactic time_unfold.
Elpi Accumulate Db argent.time.db.
Elpi Accumulate File argent.time.lib.
Elpi Accumulate File argent.time.unfold.
Elpi Accumulate lp:{{
pred arg-gref i:argument, o:gref.
arg-gref (trm T) G :- head-gref T G, !.
arg-gref A _ :- coq.ltac.fail _ "time_unfold: expected time functions, got" A.

solve (goal _ _ Ty _ Args as G) GL :- std.map Args arg-gref Gs,
  unfold-heads Gs Ty Ty2, coq.ltac.call "time_change" [trm Ty2] G GL.
}}.

(** [time_unfold @T_f] unfolds by one step every application of [T_f] in the goal.  When [T_f]
    is recursive, it unfolds only the applications whose structural argument is a constructor.
    For example, it turns [T_length (x :: l)] into [1 + T_length l] and leaves [T_length l] as
    it is.  [cbn] and [simpl] never unfold a time function. *)
Tactic Notation "time_unfold" constr(t) := elpi time_unfold ltac_term:(t).
