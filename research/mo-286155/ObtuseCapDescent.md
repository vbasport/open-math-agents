# The next contact after a horizontal reflection

Use the normalized four-mirror layout with tilted supports `x = p y` and `x = q y`, where `p < 0 < q`. The horizontal mirrors are at `H < K). Start a downward leg at `(Z,c)`, strictly between the supports, with `c` equal to `H` or `K` and velocity `(X,−B)) for `B > 0`.

## Which support does the descent reach?

The sign of `A = Z B + c X` is the sign of the horizontal coordinate the straight line would reach at apex height. When `A > 0`, the ray reaches the right support first at a positive height. When `A ≤ 0`, it reaches the left support first, including the apex when `A = 0`. Write `a` for the selected support slope. The crossing time and height are

    T = (a c − Z)/(X + a B)
    h = A/(X + a B).

The ray stays strictly between both supports before `T`. A descent from `K` can reflect earlier at `H` exactly when the crossing of that level occurs before `T` and its point belongs to the near mirror’s reflecting interior.

## What a trapped trajectory can do

With no earlier near reflection, the selected support either reflects the ray at the crossing or the ray passes through a gap. Passing through the left support would give escape. On the right, an unreflected crossing must be at or below the lower endpoint. The next hit is then on the left mirror below the apex, followed by a return through the lower gap to a horizontal mirror. This uses the existing first-hit and escape definitions, including transparent endpoints.

Every such downward departure reaches the next horizontal mirror after at most two tilted reflections. The positive-height contact uses the earlier two-tilt bound. A ray reflected at the apex starts on both inclined supports and cannot meet either one transversely on its next straight leg. The lower-gap passage has one tilted reflection.

## The ordered descent of the lower-gap fan

For the rays previously unfolded across the left mirror, let `o` be the reflected source and let `u` be the ratio of horizontal to vertical speed on the upward leg. It is also the ratio of horizontal speed to downward speed just after the next horizontal reflection. The horizontal coordinate during that straight descent at level `h` is

    x(h) = o.x + (2c − h − o.y)u.

At each fixed level at or below `c`, this coordinate increases with `u`. For the same horizontal mirror, the first right crossing moves higher as `u` increases, and the first left crossing moves lower. The apex sign and near-segment obstruction are therefore ordered tests on that fan. Later reflected legs can still switch between the two sides.

## Exact contact checks

Take `p = −2`, `q = 1`, `H = 2`, and `K = 3`. Give the tilted mirrors height ranges `[-2,4]` and `[1,5/2]`, and the horizontal mirrors ranges `[-1,9/5]` and `[-4,2]` in horizontal position. Exact rational tracing gives these first contacts.

| Departure position | Velocity | Geometric crossing height | First reflection |
| --- | --- | ---: | --- |
| `(3/2,2)` | `(1,−1)` | `7/4` | Right mirror at `(7/4,7/4)` |
| `(−1,2)` | `(−1,−1)` | `1` | Left mirror at `(−2,1)` |
| `(1,2)` | `(−1/2,−1)` | `0` | Left mirror at the apex |
| `(0,3)` | `(1/4,−1)` | `3/5` | Near mirror at `(1/4,2)` |
| `(13/10,2)` | `(−3/5,−1)` | `1/4` | Left mirror below the apex at `(1/13,−1/26)` |

The last ray uses the lower gap and returns through it at height `5/32`. Its next hit is on the near mirror at `(49/54,2)`.

A vertical departure from `(5/4,2)` at velocity `(0,−1)` uses both tilted mirrors. It reflects on the right at `(5/4,5/4)`, on the left at `(−5/2,5/4)`, and then on the far mirror at `(−61/16,3)`.

The Lean results are `ObtuseCapDescent.near_intercepts`, `ObtuseCapDescent.trapped_descent`, `ObtuseCapDescent.next_horizontal_within_two`, and the monotonicity of the fixed-height coordinates and side-crossing heights. The remaining question is whether repeated inside reflections and these ordered returns can trap every launch direction.
