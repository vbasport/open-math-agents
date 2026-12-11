# MO-286155 research checkpoint — December 11, 2026

The four-mirror case with a parallel pair, an interior source in the exterior obtuse triangle, and reflecting tips remains open. This checkpoint records local Lean results on the finite- and infinite-direction cases.

- **Finite direction orbits.** Escape exists under both tip conventions for any finite collection of disjoint segments with finite direction orbits. The proof also covers segments on coincident supporting lines and matches the proposed H1 reduction in [upstream PR #249747](https://github.com/lefttosolve2/open-math-agents/pull/249747).
- **Angular constraints on trapping.** If all source directions are trapped, a fixed open slope band on one of the horizontal mirrors must support at least linearly many distinct unfolded terminal segments as the reflection depth grows.
- **Checking a finite reflection sequence.** Terminal endpoints bound the slope range at each reflection. Requiring a common starting position across the whole sequence gives a stricter check. Lean uses it to exclude a left-then-right sequence across the slope band from −1/10 to 1/10 in a near-closed rational example.
- **An actual angular gap.** In the normalized obtuse wedge, sufficiently eastward downward rays from anywhere on the far horizontal segment escape after at most one reflection. The result covers the case when the far segment reaches the right support and disjointness leaves the gap in the tilt. For the near-closed example, every normalized slope above 300000 lies outside the closed two-reflection survival set.
- **Additional all-source escape families.** The bundle checks paths that make a bounded sequence of right–far returns and escape east after the last right reflection. One exact example escapes from every interior source and has a five-reflection trace at the recorded sample source.

The local source bundle contains 860 Lean modules and 2,224 audited declarations. The audit lists `propext`, `Classical.choice`, and `Quot.sound`. The remaining infinite-direction escape step requires a proof for arbitrary layouts.

## Download and reproduce

- [Complete Lean source bundle](lean-proof-bundle.tar.gz)
- [Detailed results and theorem references](RESULTS.md)
- [Axiom audit](Axioms.txt)
- [Build order](build-order.txt)

The source bundle was built with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Extract the bundle and make the compiled Mathlib available through `LEAN_PATH`. From the extracted directory, run:

```bash
set -e
mkdir -p _build
export LEAN_PATH="$PWD/_build${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r module; do
  lean --root="$PWD" -o "_build/$module.olean" "$module.lean"
done < build-order.txt
```

Bundle SHA-256

```text
e6dd0dd6a8e4efeea672e68a23587f69681e19a7b72346f854e5e71bd01620dd
```
