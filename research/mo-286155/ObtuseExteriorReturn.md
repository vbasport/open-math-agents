# A ray cannot stay in the right exterior indefinitely

Let the inclined supports be `x = p y` and `x = q y`, where `p < 0 < q`, and put the horizontal supports at `H < K`. The right exterior consists of the points with `x ≥ p y` and `x ≥ q y`. At a tilted mirror hit from this sector, the incoming direction has nonpositive signed rate `vₓ − k vᵧ` for that mirror's slope `k`. Reflection adds a nonnegative amount to `vₓ`. Horizontal mirrors preserve `vₓ`.

Once `vₓ` is positive, each reflection in this sector preserves that positive lower bound on the rightward speed. At fixed total speed, the minimum separation between the disjoint mirrors supplies a positive lower bound on flight time between hits. Every such flight increases `x` by a fixed minimum amount. The mirrors are bounded, so there can only be finitely many reflections here. The ray either escapes or crosses an inclined support without a reflection. Lean gives a uniform reflection budget at fixed speed and fixed positive lower bound on `vₓ`.

## Returning from a reflection below the apex

Suppose the ray clears the near mirror at `(Z,H)` while travelling down with velocity `(X,−B)`. It passes to the right of the apex and misses the right mirror's lower endpoint at height `ℓ`. As in the earlier lower-exit proof, a trapped ray then needs a reflection on the left support at height `m < 0`. Write its new velocity as `(Y,V)`. A trapped ray needs `V > 0`.

- If `Y > 0`, the reflected ray starts in the right exterior and the finite-phase bound applies. An unobstructed crossing of the left support is itself an escape. At positive `x` that contact is below the apex, and crossing inward while moving right requires a downward velocity. There are no horizontal mirrors or right-mirror points down there. A trapped ray therefore has to cross the right support while rising.
- If `Y ≤ 0`, the tilted reflection has increased the horizontal velocity, so `X < Y ≤ 0`. Speed conservation gives `V > B`. Set `a = Z B + H X`, which is positive. The nonpositive margin at the right endpoint gives `a ≤ ℓ(X + q B)`. On the return, the crossing of the right support is at height `h = a/(q V − Y)`. The denominator is strictly greater than `X + q B`, so `0 < h < ℓ`. The ray crosses below the right mirror before meeting any other reflector.

Thus a hypothetical trap taking this branch must first hit the left mirror below the apex and then re-enter through an unobstructed crossing of the right support. This is a bound on a single visit to the exterior. A ray can still go through several such visits or alternate with other reflection patterns.

## An exact example with further reflections after re-entry

Take `p = −8`, `q = 3/4`, `H = 4`, `K = 5`, and source `(-123/40,39/10)`. The left tilted mirror spans heights `[-3,7]` and the right one spans `[7/2,7]`. The near mirror covers `[-28,9/4]` and the far mirror covers `[-39,7/2]`. The four closed segments are disjoint.

Aim at `(3,4)` on the right tilted support. The ray reflects there and at the far mirror, then descends through the near gap at `x = 1437/586`. Its third reflection is on the left support at height `−1590/9697`. The outgoing velocity is `(-1471/13000,19743/3250)`. The exact right-support crossing is at height `2067/1214`, below the right mirror's endpoint at `7/2`. The ray then reflects from the near mirror, the left mirror, the near mirror again, and the left mirror again before escaping. Exact first-hit tracing verifies all seven reflections for this launch.

The formal results are `ObtuseExteriorReturn.uniform_exit`, `left_crossing_escapes`, `below_crossing_height`, and `trapped_lower_reentry`. The latter uses the finite-segment `Hit` and `Escapes` definitions from MO-286155.
