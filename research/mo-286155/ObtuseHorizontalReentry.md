# The next horizontal reflection after re-entry

Use the same coordinates as in the exterior-return proof. The left and right tilted supports are `x = p y` and `x = q y`, with `p < 0 < q`. The horizontal mirrors lie at `0 < H < K`. The lower branch begins when a ray clears the near mirror while descending, passes to the right of the apex, and misses the lower end of the right tilted mirror.

## From the exterior to a horizontal mirror

After a below-apex reflection in this branch, a trapped ray returns through the right support after finitely many exterior reflections. At the crossing, it is travelling upward and its signed horizontal distance from the left support is increasing.

For a rightward exterior path, the positive horizontal speed is preserved or increased. The crossing from the right then requires positive vertical speed, and the ray is automatically moving away from the left support. For a direct ascent with nonpositive horizontal velocity, the reflection below the apex already sends the ray away from the left support. The previous lower-endpoint calculation gives the crossing before any other reflection.

Write the crossing point as `(q h,h)` and its velocity as `(Y,V)`, with `V > 0`. The ray also moves away from the right support after crossing it. Its only possible subsequent hits are at horizontal levels `c` equal to `H` or `K` with `c > h`. The exact contact point is

    (q h + (c − h) Y / V, c).

It is a reflection precisely when it belongs to the reflecting interior of that horizontal segment. The earliest such contact is the next reflection. If both contacts are absent, the ray has a clear final leg. In particular, a trapped return must cross the right support at height `h < K`.

The right crossing itself has to be outside the reflecting interior of the right mirror. Lean checks this even for a crossing at time zero. At an origin shared with a previous reflection, disjointness and the reflection direction rule exclude a simultaneous inward departure from the right reflecting interior. If the top of the right tilted segment reaches `K`, the bound `h < K` leaves only its lower aperture or its transparent lower endpoint available for re-entry.

## Direct returns move left

Let the original downward ray cross height `H` at `(Z,H)` with velocity `(X,−B)`. If the reflection below the apex sends the ray upward with horizontal component `Y ≤ 0`, then `X < Y` and `V > B`. Its upward crossing at height `H` has horizontal coordinate

    Z′ = [Z B + H(X + Y)] / V < Z.

There is also a bound on successive returns of this type. When a horizontal bounce sends the ray down again, it preserves the horizontal velocity and the vertical speed magnitude. The next below-apex reflection increases the horizontal velocity by at least `c B`, where `c = −2p/(1 + p²) > 0`. If the first velocity is `(X₀,−B₀)` and after `N` repetitions the ray is still nonrightward, then

    N ≤ −X₀/(c B₀).

These are constraints on this particular reflection pattern. A ray can leave it and continue through another branch.

## Exact check in the seven-reflection example

In the earlier example with `p = −8`, `q = 3/4`, `H = 4`, and `K = 5`, the descending near-gap coordinate is `1437/586`. The ray re-enters the right support at height `2067/1214`, below the right segment's lower endpoint at `7/2`. The formula predicts `48733/39486` for the next near-mirror contact. Exact rational arithmetic gives that same first hit, strictly left of the downward crossing. The bound on consecutive nonrightward repetitions is `20865/18752`, which is less than two. The next below-apex reflection in this trajectory sends the ray rightward, and the full seven-reflection path escapes.

The Lean results are `ObtuseHorizontalReentry.trapped_lower_next_horizontal`, `only_lower_opening_when_top_reaches_far`, `direct_return_moves_left`, and `direct_branch_bound`. The remaining problem is to control arbitrary switches among the reflection patterns over the full set of launch angles.
