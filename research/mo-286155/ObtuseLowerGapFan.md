# The return map through the right mirror’s lower gap

Write the tilted supports as `x = p y` and `x = q y`, with `p < 0 < q), and put the horizontal mirrors at heights `H < K`. Use `(x,y)` for the source and `L` for the lower endpoint height of the right mirror. The left mirror reflects at the apex.

## An exact rule for a return

Suppose a downward ray with velocity `(X,−B)` exits through the right support at height `h`. It reflects once on the left support below the apex and returns to the right support with velocity `(Y,V)` at height `h′`. Define `N = X + qB` and `D = qV − Y`. For this crossing and return, both are positive. Lean verifies

    h′ D = h N
    (h′ − h) D (1 + p²) = −2(q − p) h (pX − B).

The first identity follows from the signed angular moment about the apex. A straight flight preserves it, and reflection in a line through the apex reverses its sign. The second follows from the reflection formula on the left mirror. The sign of the incident velocity component along the left support determines whether the return moves up or down.

## A necessary position for the source

The shot aimed exactly through the right mirror’s lower endpoint leaves at height `L`. In a hypothetical all-direction trap the return must have height at most `L`. The identity then gives the necessary inequality

    y − L ≤ (−p)(x − qL).

This means the source must lie on or to the right of the line through `(qL,L)` parallel to the left mirror’s inward normal. In particular, the right endpoint must be to the left of the source. For a strictly obtuse pair it also gives `x > y/(−p)` and `L ≤ ((−p)x − y)/((−p)q − 1)`.

## The entire downward fan through the gap

In a hypothetical trap the shots aimed at heights `0 < h ≤ L` each hit the left mirror once below the apex, return through the gap, and reach a horizontal mirror. The source inequality forces a return no higher than the exit. For `h < L` the return is strictly lower.

Let `S*` be the image of the source across the left support and let `w(h)` be the reflected launch direction for aim height `h`. At horizontal level `c` the candidate landing has coordinate

    S*.x + (c − S*.y) w(h).x / w(h).y.

The virtual source `S*` lies below the apex, and the outgoing vector has positive vertical component. The candidate coordinate is strictly increasing in `h` at both `H` and `K`. Thus the aims whose near-level candidate lies in the reflecting interior form an interval. Lean checks the coordinate of the actual first horizontal hit.

## Exact example when the source condition fails

Take `p = −2`, `q = 1`, `H = 2`, `K = 3`, and source `(7/6,3/2)`. The tilted mirror height ranges are `[-1,4]` and `[1,7/2]`. The near and far horizontal ranges are `[-2,9/5]` and `[-4,5/2]`. The margin would require `1/2 ≤ 1/3`.

The launch `(-1,-3)` passes through the transparent right endpoint `(1,1)` and reflects below the apex at `(4/7,−2/7)`. The reflected direction `(9/5,13/5)` returns at height `5/2` and hits the outside face of the right mirror. It then escapes. Exact rational tracing checks the contacts and the clear final leg. The outgoing leg from the left mirror is upward and points toward the right support, so the height rule explains why that return still fails to use the lower gap.

The Lean results are `ObtuseLowerGapMap.gap_transfer`, `ObtuseLowerGapMap.necessary_source_margin`, and `ObtuseLowerGapFan.trapped_fan`. This orders one family of returns. The open step is to control the subsequent horizontal and inside-right reflections over all launch angles.
