# A downward escape through a lateral mirror endpoint

Consider two horizontal mirror supports above a source and two other supports
`x = p y` and `x = q y`. Let the source be `S = (ub,b)`, where
`b > 0` and `p < u < q`. Assume that there is one segment on each
lateral support, that both lateral segments span height `b` in their
relative interiors, and that the segment on the left support contains the
apex `(0,0)` in its relative interior. For disjoint closed segments, the
right segment's lower endpoint has height `ℓ` strictly between zero and
`b`. The left segment's minimum height `L` is strictly negative.

Launch in direction `(−r,−1)`, where

    r = (bu − qℓ)/(b − ℓ).

The ray travels through the lower endpoint of the right segment at time
`b−ℓ`. This endpoint is transparent in the model. Since `r < u < q`,
the ray intersects that supporting line only once. It misses the horizontal
supports on this downward leg.

If the ray meets the left segment, the positive flight time to the left
support is `b(u−p)/(r−p)`, which implies `p < r`. At the meeting,
the height is `b(r−u)/(r−p) < 0`. Reflection in the tangent `(p,1)`
gives an outgoing vertical velocity

    (p² − 1 − 2pr)/(1+p²).

Thus `p² − 1 − 2pr ≤ 0` suffices for escape after at most one reflection.
The outgoing ray stays strictly below the right segment and the two
horizontal supports. It leaves the left support transversely.

For example, take `p = −2`, `q = 1`, `u = 0`, `b = 1`, `ℓ = 1/2`,
and extend the left segment across heights `−1` and `1`. The launch
`(1,−1)` goes through `(1/2,1/2)`, reflects at `(2,−1)`, and
continues in direction `(7/5,−1/5)`. The launch directly toward the
apex would reflect upward there. This calculation illustrates the extra
scope of the endpoint criterion.

There is also an exact test for a downward launch escaping directly.
The left segment obstructs the initial ray precisely for slopes

    r > (bu − pL)/(b − L).

The right segment obstructs it precisely for slopes

    r < (bu − qℓ)/(b − ℓ).

These strict inequalities follow by evaluating each supporting-line
intersection height and requiring it to lie above the lower endpoint.
The upper endpoints lie above the source. Thus a direct downward escape
exists exactly when the right threshold is at most the left threshold.
Equality gives a ray through both transparent lower endpoints.

Finally, a normal-incidence launch retraces its incoming path after
reflection and passes back through the source. A normal launch that escapes
after a single bounce therefore certifies that the opposite launch from
the source escapes directly.

The one-bounce endpoint criterion is verified in Lean as
`ObtuseEndpointEscape.endpoint_escape`. The formal theorem also permits
multiple left segments, multiple horizontal segments at any height ≥ b,
and either ordering of the lower and upper endpoints on a right segment.
The exact downward visibility test and normal-incidence observation above
are written arguments. The separate Lean module `ObtuseTwoGlue.lean`
verifies how hit times transfer through a mirror image.
