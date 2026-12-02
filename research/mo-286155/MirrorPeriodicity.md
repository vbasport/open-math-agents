# What would a trapped ray have to do?

For a finite family of disjoint segment mirrors on distinct supporting lines, Lean verifies the following alternative from every source and in every open interval of launch slopes. Some direction in the interval either escapes or produces an infinite trajectory whose mirror sequence never settles into a repeated block. A slope (u) represents the launch vector ((1,u)). That applies to the remaining four-mirror case of MO-286155.

## Repeating mirror labels forces a repeating ray

Suppose a ray follows the same finite block of mirror labels indefinitely. Start a new cycle just after the last reflection of the first block. Each later cycle crosses the same gap from that last mirror to the first mirror of the block.

Reflecting successive copies of the plane converts the broken path for a block into one straight line. This gives a single distance-preserving transformation determined by the block. Using the block twice makes its linear part a rotation, even if the original block uses an odd number of reflections.

Each cycle crosses the same gap between disjoint segments. The first flight of every cycle therefore points into the same half-plane, with a strictly positive lower bound on one component of its direction. A nonidentity rotation cannot keep all iterates within that bound. Lean proves this by finding a linear quantity that would decrease by a fixed positive amount at every cycle while the velocities stay bounded.

The unfolded transformation for the doubled block is consequently a translation. All returns lie on the same supporting line, and the direction is transverse to that line, so the travel time for each doubled block is fixed. Any nonzero displacement along the mirror would run off its finite length. Thus the position and direction repeat after two traversals. The translation also fixes the launch direction up to positive scaling.

## What this rules out

A finite initial word and an endlessly repeated block allow at most one launch direction. There are finitely many such pairs of words up to any fixed length. Lean constructs a slope missing every listed direction inside any chosen open slope interval. It uses nested intervals and avoids one finite list at each step.

That slope either escapes or follows an infinite sequence that never becomes periodic. Ruling out finitely many loops, or even every possible repeated block, still leaves aperiodic trajectories to analyze.

The principal Lean results are `MirrorWordPeriod.after_first_block` and `MirrorWordAvoidance.escape_or_aperiodic`. They use actual first hits on reflecting interiors. A repeated block in a finite simulation does not meet the hypothesis that the block continues indefinitely.
