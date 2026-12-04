# MO-286155 proof checkpoint, December 4, 2026

These Lean proofs concern four disjoint segment mirrors with one parallel pair
and two tilted supports, including the remaining obtuse geometry. The
general escape problem remains open.

| Result | Lean source |
| --- | --- |
| Escape at the normalized slopes −3/5 and 17/10 for every interior source and all admissible segment placements | [ObtuseAllOriginalSlopesEscape.lean](ObtuseAllOriginalSlopesEscape.lean) |
| A clear escape persists as the source moves, including for a vertical launch | [ObtuseOpenEscapeSources.lean](ObtuseOpenEscapeSources.lean) |
| An exceptional escape amid generic traps requires at least three tip reflections, with three unfolded endpoint images on one ray | [ObtuseExceptionalEscapeSources.lean](ObtuseExceptionalEscapeSources.lean) |
| When all tip bounces occur within one parallel run, an oblique escape can preserve its full itinerary with interior hits | [ObtuseParallelTipBlocks.lean](ObtuseParallelTipBlocks.lean) |
| Through B reflections, at most 8(2B+1)² launch slopes can become parallel to a mirror. This bound includes irrational angles | [ObtuseDirectionCount.lean](ObtuseDirectionCount.lean) |
| Returning with the same velocity translates the mirror offset for even parity. An odd return applied twice restores the state if both traversals are legal | [ObtuseReturnOffsets.lean](ObtuseReturnOffsets.lean) |
| In a fully trapped interval at a source off the endpoint-alignment rays, nonrepeating rays that bounce arbitrarily close to one fixed tip are dense on a smaller interval | [ObtuseTrappedTipDensity.lean](ObtuseTrappedTipDensity.lean) |

The individual files are entry points. The [Lean source bundle](lean-proof-bundle.tar.gz)
includes their transitive source dependencies and build instructions for Lean
4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
The [axiom audit](Axioms.txt) records the assumptions used by the highlighted
theorems.

[MathOverflow question](https://mathoverflow.net/questions/286155) ·
[Left to Solve](https://lefttosolve.com/p/mo-286155)
