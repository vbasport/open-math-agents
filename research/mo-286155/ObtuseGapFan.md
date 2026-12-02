# What the gaps beside the nearer mirror force

Put the apex at the origin and write the left and right mirror supports as `x = p y` and `x = q y`, with `p < 0 < q`. The horizontal mirrors sit at heights `H < K`. The source `S = (x,y)` lies between the tilted supports and below both horizontal mirrors, with `0 < y < H`.

The earlier corner reduction gives three required contacts on each side of a hypothetical trap. The nearest horizontal mirror must sit strictly between the two near corners. That leaves a gap at each end. The new result gives an interval of required contacts for the launch directions through each gap, including the launch exactly through the transparent end of the near mirror.

## The left gap

Aim at `(p L,L)` for a height `H ≤ L < K`. If this ray misses the reflecting interior at height `H`, there are two ways it can still escape.

- If the left tilted mirror misses `(p L,L)`, the ray leaves the wedge sideways. Even if it hits the far horizontal mirror, the earlier drift argument guarantees escape.
- If the left tilted mirror reflects at `(p L,L)`, the outgoing ray climbs between the two tilted supports. Its only possible next hit is at height `K`. A gap on the far horizontal mirror at that landing point gives an escape after one reflection.

So a hypothetical trap must cover both contacts for every launch through the gap. This argument also applies if the ray passes through a segment endpoint, which is transparent in the problem's model.

## How far the required contacts extend

Let `e` be the left endpoint coordinate of the nearer mirror, `d = x − p y`, and `m = e − p H`. A launch aimed at `(p L,L)` crosses height `H` at

    p H + (L − H) d / (L − y).

An earlier necessary contact forces this crossing to be strictly inside the near mirror when `L = K`. Consequently `0 < m < d`. The ray through the near left endpoint aims at the inclined line at height

    L* = (d H − m y) / (d − m),   with H < L* < K.

Every `L` in `[H,L*]` goes through the gap or the transparent endpoint. The left tilted mirror must cover the corresponding interval from `(p H,H)` through `(p L*,L*)` in its reflecting interior. The far horizontal mirror must cover all their reflected landings in its reflecting interior as well.

The tilted reflection changes the horizontal velocity by the same amount for all these launches. With `J = 2 d / (1 + p²)`, the far landing coordinate is

    p K + (K − L) d / (L − y − p J).

It strictly decreases as `L` increases. The transparent-endpoint shot therefore pushes the required coverage on the far horizontal mirror farther left than the old near-corner shot. Reversing the horizontal coordinate gives the corresponding interval on the right.

## Exact three-reflection example

In the existing example with source `(-6,2)`, left slope `p = -4`, `H = 4`, `K = 10`, and near left endpoint `(-15,4)`, the endpoint formula gives `L* = 6`. The ray goes through `(-15,4)`, reflects at `(-24,6)`, and lands at `(-806/21,10)`. Both required reflecting contacts are present. This is the previously certified launch `(-9,2)`, and it escapes after a third reflection. The example shows why coverage of both gap intervals only rules out early escape for these launches. A full solution still has to control later returns.

An exact rational slope check also gives an interval of three-reflection escapes in this example. Writing the launch direction as `(-1,u)`, the left gap covers `1/5 ≤ u ≤ 2/9`. Unfolding the itinerary left–far–left and testing the possible fourth hits gives escape throughout `2072/9665 ≤ u ≤ 2/9`. At the lower boundary, the possible fourth contact is at `(-39,10)`, the transparent left endpoint of the far mirror. To reproduce the interval calculation, take the roots of the endpoint determinants, flight-time denominators, and pairwise flight-time differences in the four unfolded arrangements along that itinerary. The only interior cut on `[1/5,2/9]` is `2072/9665`. Test each cut and a midpoint between consecutive cuts, using the strict hit conditions.

The Lean proof uses the existing `Hit` and `Escapes` definitions. See `ObtuseGapFan.forced`, `ObtuseGapFan.forced_through_endpoint`, and `ObtuseGapFan.forced_through_right_endpoint`. The slope interval for the example was checked separately with rational arithmetic. Its endpoint launch `(-9,2)` is also checked by `python3 ObtuseBounceCertificate.py`.
