# Where a hypothetical four-mirror trap can reflect

Write the two tilted supports as `x = p y` and `x = q y`, where `p < 0 < q` and `1 + pq ≤ 0`. The source is between the tilted supports and below the horizontal levels `H < K). The left mirror contains the apex in its reflecting interior. Let `L` and `U` be the lower and upper endpoint heights of the right tilted mirror, and put `B = min(K,U)`.

If every launch direction were trapped, every flight point would satisfy

    p y ≤ x,      y ≤ K,      p K < x < q B.

In particular, a ray stays in the triangle bounded by the left support, the far horizontal level and the vertical line `x = q B`. It never reaches the vertical edge or either far corner. The left support and the far horizontal level may contain reflecting contacts.

## Why the horizontal bound holds

The earlier height result gives `y ≤ K` along each leg and `y < K` at any tilted reflection. A ray travelling to the right must eventually stop or turn left because its reflections lie on bounded, disjoint mirrors. The only reflection that can stop its rightward motion is an inside hit on the right tilted mirror. Every such hit has `x = q y < q B`. Hence a rightward flight cannot reach `x = q B`. Flights that move left or vertically cannot get there from an origin strictly to the left of that boundary.

The same argument applied to motion to the left uses the fact that horizontal mirrors preserve the horizontal velocity. The leftward motion must stop at a tilted contact. A left tilted contact has `x = p y > p K` by the strict height bound. A right tilted contact has positive `x`. This gives the strict bound at the left far corner.

A crossing of the right support at height `y ≥ U` is therefore impossible. A transverse flight crossing the right support without reflecting must pass through its lower gap, which includes its transparent lower endpoint at height `L`. This applies even if the right mirror ends below the far level.

## Each right exterior visit has one reflection

Both horizontal mirrors reflect trapped rays only inside the right support. During a visit to the right exterior, the only possible mirrors are the two tilted ones. Each reflection there increases the horizontal velocity. A ray enters the exterior at `x ≤ q L`. To hit the outside face of the right mirror it would have to reach `x > q L`, so by then its horizontal velocity would be positive. It would keep moving right as long as it stayed outside. It could no longer return through the lower opening, and the bounded mirrors could not sustain its rightward motion indefinitely. This excludes every outside reflection on the right mirror.

On crossing outward through the lower gap, the next contact must therefore be on the left mirror below the apex. That reflection sends the ray upward. Its next flight crosses back through the lower gap and reaches one of the horizontal mirrors. This leaves a single two-flight geometry for visits to the right exterior.

## Trimming the far mirror

At height `K` all paths that reflect lie strictly between the two far corners. Clip the far mirror by intersecting it with the closed interval from `(pK,K)` to `(qK,K)`. A forced contact from the near-corner shot lies inside this interval and inside the original segment, so the intersection has positive length. The clipped closed segment is still disjoint from all the other mirrors. Reflection in the same horizontal line gives the same outgoing velocity. Every original first hit in a hypothetical trap is still a first hit after clipping. Lean uses this to preserve the entire indexed trajectory for every nonzero launch direction.

For an exact example of an exterior far reflection, take `p = −2`, `q = 1`, `H = 2`, `K = 3`, and source `(9/7,3/2)`. The tilted segments have height ranges `[-2,4]` and `[4/3,5/2]`. Give the near and far horizontal segments ranges `[-2,9/5]` and `[2,5]`. Launching with velocity `(-1/5,-7/5)` hits the left mirror at `(1,-1/2)` and the far mirror at `(9/2,3)`, then escapes. Clipping the far segment to `[2,3]` removes the exterior bounce, leaving a single reflection before escape. Exact rational arithmetic checks both paths.

The Lean results are `ObtuseTrapRegion.trap_region`, `ObtuseTrapRegion.unreflected_right_crossing_uses_lower_gap`, `ObtuseExteriorClosure.right_hits_are_inside`, `ObtuseExteriorClosure.single_bounce_excursion` and `ObtuseFarClip.far_clip_preserves_trap`. Whether the resulting return patterns can trap every launch direction remains open.
