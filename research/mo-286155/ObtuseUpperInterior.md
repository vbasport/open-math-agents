# Where the required inside reflections can occur

Use the normalized obtuse four-mirror arrangement with left support `x = p y`, right support `x = q y`, and horizontal levels `0 < H < K`. The source is below the near level and inside the wedge. In a hypothetical trap the near mirror lies to the right of the left support, the right tilted mirror lies above the apex, and the ray stays in the closed right half-plane of the left support.

## Inside reflections stay below the far level

An ascending ray reflected toward the widening wedge at either tilted support at or above height `K` escapes. A horizontal reflection at or below its departure level is unavailable. In an obtuse wedge it can hit at most one further tilted mirror in this phase, and that reflection raises its vertical velocity. If there are no more hits, the ray escapes.

Consider a trapped first-hit trajectory that starts below `K`. A flight from the lower levels to a contact at or above `K` has nonnegative vertical velocity. Its reflection on the left support would send it upward into the wedge. An inside reflection on the right support would do the same. Both would give the escape above. A contact strictly above `K` must therefore be on the outer face of the right mirror. That reflection points away from the right support, so another high tilted contact cannot follow directly. This argument propagates through the full exact first-hit itinerary.

In particular, every reflecting contact on the left tilted mirror and every inside hit on the right tilted mirror is strictly below `K`. Points in an unreflected part of a trapped flight strictly above `K` lie on or to the right of the right support. The equality case at `K` matters for the reflecting contacts because an upward departure at that height can only meet a horizontal support in a grazing direction or at a time already past.

## The remaining high exterior branch

For a shallow right support with `0 < q ≤ 1`, an exterior contact at or above `K` also gives escape if the incoming horizontal and vertical components are both nonnegative. The reflected vertical component has the sign of `(1 − q²) vᵧ + 2q vₓ`, so the ray leaves the support upward or horizontally into the exterior. There are no further hits along that departure.

A high exterior hit can still occur for a leftward incoming ray. For example, take `p = −2`, `q = 3/4`, `H = 2`, `K = 4`, tilted ranges of heights `[-2,7]` and `[1,7]`, and horizontal ranges `[-3,1]` and `[-7,5/2]`. From the intermediate state `(5,3)` with velocity `(-1,1)`, the first hit is on the outside of the right mirror at `(24/7,32/7)`. Its outgoing velocity is `(31/25,-17/25)`. Exact rational tracing confirms the contact and clear final leg.

If the right tilted segment extends above `K` in a hypothetical trap, it contains the right far corner in its reflecting interior. An earlier forced reflection from the near left corner lands on the far mirror strictly left of the right support. Disjointness and connectedness of the far segment then force the entire far mirror to stay strictly left of `q K`. A high exterior path cannot use the far mirror on the right in this case.

## Consequence across launch angles

If every launch is trapped, every open arc contains a nonrepeating infinite ray that keeps hitting the right mirror from the inside. All the designated inside hits lie in the open interval between the right segment’s lower endpoint and the far level `K`. This includes arcs that pass across a vertical launch direction, since either slope chart can supply a smaller open interval.

The main Lean results are `ObtuseUpperInterior.trapped_contact_bounds`, `shallow_high_contact_escapes`, `every_arc_recurs_below_far` and `high_right_implies_far_inside`. The unresolved step is proving that the remaining region cannot sustain the required inside recurrence across all launch angles, or constructing an arrangement that does so.
