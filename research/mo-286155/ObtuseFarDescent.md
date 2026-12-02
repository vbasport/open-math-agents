# What happens when a ray descends from the far mirror

Put the apex at the origin and write the tilted supports as `x = p y` and `x = q y`, with `p < 0 < q`. The horizontal mirrors are at `H < K`. Suppose the left inclined segment contains the apex and the right segment reaches its near corner. Disjointness forces the entire right segment above the apex, since a segment on that line joining a positive height to a nonpositive height would contain the apex too.

## Crossing the apex side

After a far reflection, write the ray's position as `(p K + d, K)` and its direction as `(X, −B)`, with `B > 0` and the position strictly inside the wedge. The ray crosses the left support at or above the near level precisely when its straight continuation to height `H` is at or left of `p H`. Equivalently,

    d B ≤ (K − H) U,   where U = −(X + p B).

When this inequality holds, `U > 0`. The left contact is at height `M = K − d B / U`, including `M = H` when equality holds. A potential meeting with the right support must then be below the apex. To see this, the ray is left of the right support from the far level until the left crossing. Thereafter, at nonnegative heights, it is left of the left support, which is itself at or left of the right support. The right segment cannot reflect it below the apex. The near mirror cannot reflect it either, since that segment lies strictly between the near corners. A gap at the left contact therefore gives escape, including at a transparent endpoint. This works even when the ray's signed distance from the right supporting line is decreasing.

If the left contact does reflect, write the new velocity as `(Y,V)`. When `V > 0` and `Y ≤ q V`, there is just one possible next reflection, at far coordinate `p K + d B / V`. A gap there certifies escape. The condition is on the direction **after** the tilted reflection. The earlier same-side result imposed its direction test before this reflection.

## Exact tests across a gap fan

For a left gap launch aimed at `(p L,L)`, let `(X,B)` be the upward velocity after the first tilted reflection. At the first far bounce, `d B = (K − L)(x − p y)`, where `(x,y)` is the source. The signed horizontal distance from the line `x = a y` at any fixed level `h` on the downward straight continuation, multiplied by the positive speed `B`, is

    (p − a) K B + (K − L)(x − p y) + (K − h)(X + a B).

This is affine in `L`. Taking `h = H` and `a = p` or `a = q` selects which side the straight descent would cross before the near level, or whether it would reach that level between the two supports. For the apex side, the crossing test, the two tests on the outgoing direction, and the test of whether the final far crossing lies beyond a specified endpoint all reduce to affine inequalities in `L` after multiplication by the positive speed.

If the straight continuation reaches height `H` strictly between the supports, it cannot hit a tilted mirror before that level. If it also finds a gap in the near mirror, the escape question transfers to the exact state at height `H`, with the same velocity. Lean checks this in `interior_prefix` and `through_near_gap`. The later motion below that level, and paths with additional changes of reflection pattern, still require analysis.

## An example beyond the earlier direction test

Reflect the known three-reflection arrangement left to right and shorten the far mirror to the interval `[-25,39]` at height `10`. The source is `(6,2)`, the near mirror covers `[-11,15]` at height `4`, and the tilted mirrors lie on `x = -3 y` for `-21 ≤ y ≤ 21` and `x = 4 y` for `1 ≤ y ≤ 21`. The left gap fan is `4 ≤ L ≤ 46/11`. Throughout it, `X + 4 B = L + 86/5 > 0`, so the earlier incoming direction test fails. Yet the ray crosses the apex side above the near level and reflects up into the wedge. For every launch in the fan, the first far crossing lies strictly between `-25` and `39` and the second lies to the left of `-25`.

For the launch through the near endpoint, `L = 46/11`, the three reflecting contacts are `(-138/11,46/11)`, `(-970/43,10)`, and `(-5130/203,1710/203)`. The next crossing of the far support is at `x = -5110/197`, past the reflecting segment. Exact rational first-hit calculations reproduce that path. The general Lean criterion is `ObtuseFarDescent.escape_if_second_far_gap`, with the disjointness and geometric steps in `positive_from_apex`, `left_passage`, and `second_far_required`.
