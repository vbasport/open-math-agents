# When trapped rays stay below the far level

Write the tilted supports as `x = p y` and `x = q y`, with `p < 0 < q`, and put the horizontal mirrors at `0 < H < K`. The source is below `H` in the obtuse wedge, and the left mirror reflects at the apex. Lean gives a ceiling if either of these inequalities holds.

    2q + p(q² − 1) ≥ 0
    (q² − 1)(1 − p²) − 4pq ≥ 0

In the obtuse wedge the second inequality covers the first. Its left side equals `(q − p)² − (1 + pq)²`, so it is equivalent to `q − p ≥ −(1 + pq)`. The two sides are the absolute determinant and absolute dot product of the upward vectors on the supports. This corresponds to a wedge opening of at most 135 degrees and includes every shallow right support with `0 < q ≤ 1`.

## A hypothetical first high contact

The earlier height result already excludes left reflections and inside right reflections at or above `K`. If the right mirror stops at or below `K`, its reflecting interior lies strictly below `K`, so all contacts stay at or below the far level.

Now suppose the right mirror extends above `K`. In a hypothetical trap, both horizontal mirrors lie strictly to the left of the right support at their own levels. For the near mirror this is the corner reduction. For the far mirror, a forced contact lies inside the right support and disjointness prevents the segment from crossing the point `(q K,K)` on the right mirror.

Take the first right reflection that reaches `K` or higher. It has to be on the outside. Its preceding state cannot be the original source or a point on either horizontal mirror, since those positions start inside the right support. It cannot be a point just reflected on the right mirror, since a transverse straight ray cannot hit the same supporting line twice. The preceding state must therefore come from the left mirror below the apex. The flight into that below-apex reflection started on or inside the right support, at a positive height `c ≤ K`, by the same list of possible preceding mirrors.

## The two-leg velocity comparison

Write `(Z,c)` for that earlier point, `(X,−B)` for its downward velocity, and `(Y,V)` for its velocity after reflecting below the apex. Suppose the next straight contact on the right support is at height `h ≥ c`. The two support intersections give

    (q V − Y)h = Z B + c X.

Since `Z ≤ q c`, `B > 0`, and `q V − Y > 0`, this implies `q V − Y ≤ q B + X`. The left reflection also gives the exact identity

    (q B + X − (q V − Y))(1 + p²) = 2(q − p)(−p Y − V).

Consequently `V ≤ −p Y`. At the high exterior contact on the right mirror the reflected vertical component has numerator `(1 − q²)V + 2q Y`. The first inequality makes that numerator nonnegative, so the ray escapes upward into the right exterior.

If the first inequality fails, the reflected rate of separation from the left support has numerator

    (q² − 1 − 2pq)Y + [2q + p(q² − 1)]V.

The coefficient of `V` is negative. Substituting the upper bound `−pY` gives a lower bound of `[(q² − 1)(1 − p²) − 4pq]Y`, which is nonnegative under the second inequality. The ray starts on the right of the left support and keeps that separation. It moves into the exterior of the right support, where neither horizontal mirror lies. Thus it escapes even if it descends.

Lean gives `y ≤ K` throughout each first-hit flight and `y < K` at every reflection on either tilted mirror under either inequality.

## Exact check with a steeper right mirror

Take `p = −3/2`, `q = 3/2`, `H = 9/4`, `K = 5/2`, and source `(5/2,2)`. The left and right tilted mirrors span heights `[-2,6]` and `[7/4,6]`. The near and far horizontal mirrors have ranges `[-2,3]` and `[-3,7/2]`. The angle expression is `9/8 > 0`.

The launch `(-1/2,-1)` misses the right lower end and reflects below the apex at `(9/8,-3/4)`, leaving with velocity `(19/26,11/13)`. It then hits the outside of the right mirror at `(117/28,39/14)`, above `K`. Its reflected velocity `(359/338,59/169)` takes it upward into the exterior and the ray escapes. Exact rational tracing checks both first hits and the clear final leg.

## Exact check with a descending departure

Take `p = −2`, `q = 2`, `H = 5/2`, `K = 8/3`, and source `(739/162,7/3)`. The tilted ranges are `[-2,6]` and `[23/10,6]` in height. The near and far horizontal ranges are `[-2,4]` and `[-3,5]` in horizontal position. The two angle expressions are `−2` and `7`.

The launch `(-11/25,-27/25)` reflects on the left at `(3,-3/2)`, then on the right at `(39/7,39/14)`. Its final velocity `(29/25,-3/25)` descends above the far level into the right exterior. The rate of separation from the left support is `23/25`. The exact rational check confirms that no further reflection occurs.

The main Lean results are `ObtuseShallowCeiling.two_legs_high_requires_slope`, `high_right_angle_escapes`, `high_right_support_escapes`, `angle_trap_confined` and `shallow_trap_confined`. The ceiling limits where a trap could operate. It leaves open whether an arrangement can trap every launch within that region, as well as the remaining range of slope pairs.
