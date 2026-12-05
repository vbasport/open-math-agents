# MO-286155 proof checkpoint, December 5, 2026

These results concern four disjoint segment mirrors with one parallel pair and
reflecting tips. In the remaining obtuse geometry, the light source lies
inside the triangle formed by the tilted supports and the lower horizontal
support. The general problem remains open.

| Lean source | Result |
| --- | --- |
| [ObtuseWestLaunchEscape.lean](ObtuseWestLaunchEscape.lean) | Computes the eastward and westward rebound coordinates at each horizontal mirror. A sufficiently narrow shared span of the horizontal mirrors gives escape from every interior source. |
| [ObtuseHorizontalHeightBands.lean](ObtuseHorizontalHeightBands.lean) | Converts each horizontal mirror's span to a band of source heights that can block a probe. If the bands for the two probe directions do not overlap, a horizontal launch escapes from every interior source. |
| [ObtuseWestEndpointEscape.lean](ObtuseWestEndpointEscape.lean) | Covers the shared height where two bands touch. A small upward change to the westward launch either misses the first mirror or shifts the rebound past the horizontal mirror tips. |
| [ObtuseUpwardCapFrequency.lean](ObtuseUpwardCapFrequency.lean) | An infinite trajectory must keep returning to a horizontal mirror from below with a vertical speed bounded away from zero relative to launch speed. The gaps between these returns are bounded in number of reflections. |
| [ObtuseReturnBranchDomain.lean](ObtuseReturnBranchDomain.lean) | Affine inequalities in launch slope and angular moment determine finite reflection sequences and their escape conditions, including exact tip hits. |
| [ObtuseCapLandingSpread.lean](ObtuseCapLandingSpread.lean) | Bounds the launch slopes that can follow one reflection sequence and land inside a fixed horizontal window. A sufficiently small total width of such windows certifies an escape. |

For the overlapping-band case, the return and landing-window theorems give
a way to check whole intervals of launch directions. Finding a bound that
works for every admissible arrangement remains open.

## Reproduce the checks

The [Lean source bundle](lean-proof-bundle.tar.gz) includes the six entry
points, their transitive project dependencies, and the build order.
Use Lean 4.33.1 and the compiled Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

Extract the bundle to a fresh directory. From that directory, with the
compiled Mathlib available in `LEAN_PATH`, run:

```bash
set -e
mkdir -p _build
export LEAN_PATH="$PWD/_build${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r module; do
  lean --root="$PWD" -o "_build/$module.olean" "$module.lean"
done < build-order.txt
```

The [axiom audit](Axioms.txt) records the assumptions of the highlighted
results.

[Original statement PR](https://github.com/lefttosolve2/open-math-agents/pull/93816) ·
[Left to Solve problem](https://lefttosolve.com/p/mo-286155)
