(** * Extracted code names no unary number

    The extraction of the loops, the union-find code and the examples that [TestsExtraction]
    extracts maps [nat] to a marker, [Unary.forbidden].  The dune rule beside this file fails
    when the extracted [nat_free.ml] contains the marker, so code that computes with [nat]
    breaks [just test].

    For example, a step function over [nat] given to [loopN] would extract to
    [Unary.forbidden] and fail the rule.

    Builds on: Loop LoopN Loops Halving UnionFindCode UnionFind *)

From Stdlib Require Extraction.
From Argent Require Loop LoopN.
From Argent.Examples Require Loops Halving UnionFindCode UnionFind.

Extraction Language OCaml.

Set Extraction Output Directory ".".


Extract Inductive nat => "Unary.forbidden" [ "Unary.zero" "Unary.succ" ] "Unary.case".

(** The union-find code over the constant-time map of the examples. *)
Module Forest := UnionFindCode.UnionFindCode UnionFind.SmallMap.

Extraction "nat_free" Loop.loop LoopN.loopN Loops.countdown Halving.log2
  Forest.make Forest.find Forest.union.
