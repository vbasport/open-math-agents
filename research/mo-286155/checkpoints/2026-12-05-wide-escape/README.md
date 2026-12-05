# MO-286155 four-mirror escape checkpoint

This checkpoint concerns four disjoint segment mirrors with exactly one
parallel pair and a source in the exterior obtuse triangle. A transverse ray
hitting a mirror tip reflects. The
[merged MO-286155 statement](https://github.com/lefttosolve2/open-math-agents/pull/93816)
uses open reflecting segments.

- Lean proves that for any proposed reflection limit, there is a layout in
  this family with no escape within that limit. See
  [no_uniform_reflection_budget](ObtuseWideWestObstruction.lean).
- Lean verifies escaping rays at widening factors 4, 8, 16, 24, 32, and 48.
  These routes use 110, 223, 449, 676, 902, and 1,354 reflections, respectively.
  See [the verified examples](ObtuseWiderTraceExamples.lean).
- At widening factor 54871/165, Lean proves that every escaping ray requires
  at least 83 reflections. The included
  [exact integer replay](check_wide_route.py) verifies a 9,400-reflection
  escape in Python. The replay is an independent computation.

The lower bound rules out settling the case by fixing a single reflection
limit in advance. Whether every layout has an escaping ray remains open.

The [source bundle](ObtuseWideEscapeTraceProof.tar.gz) includes the Lean
dependencies for these results, instructions for Lean 4.33.1 and Mathlib,
and the build order. The [axiom audit](Axioms.txt) lists 653 declarations
using Lean's standard axioms. The adjacent source files show the central
statements and proofs.
