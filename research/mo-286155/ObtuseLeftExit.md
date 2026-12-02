# Escape through the left tilted support

Normalize the obtuse wedge using left support `x = p y`, right support `x = q y`, and horizontal levels `0 < H < K`, with `p < 0 < q` and `1 + p q ≤ 0`. The near mirror is strictly to the right of the left near corner. The right tilted segment lies above the apex. These restrictions apply to a hypothetical trap with the apex on the left reflecting segment, by the earlier corner and disjointness results.

## Leaving on the left gives an escape

Measure a ray’s signed distance from the left support by `x − p y`. Suppose it starts on or to the left of that support and moves toward smaller values. It stays to the left on this flight. The near mirror lies on the other side, and the right tilted mirror is to the right at every height where it can reflect. The only possible hit is on the far horizontal mirror.

If the ray reaches the far mirror from below, it is already moving left faster than the inclined support. Reflection preserves that horizontal speed, and the earlier left-drift theorem gives escape. Thus a trapped outward ray would have to hit the far mirror from above and rise on its left side.

Now the ray must physically hit the left tilted segment above `K`. If it crosses that support through a gap, it enters the widening wedge while rising above both horizontal mirrors. It can then escape after at most one tilted reflection. A physical reflection on the left sends it outward again. A hypothetical trapped trajectory would therefore have to alternate indefinitely between the far horizontal mirror and the left tilted mirror above `K`.

Both supporting lines pass through `(p K,K)`. At either reflection the dot product of the position relative to that corner with the velocity is preserved. Each straight flight increases the dot product by the flight time times the squared speed. The disjoint closed segments give a positive minimum flight time between reflections at fixed speed. The reflecting points are bounded, so the dot product cannot keep increasing indefinitely. This rules out the alternating trajectory and proves escape at every height for the initial outward ray.

In one exact example, take `p = −2`, `q = 1`, `H = 2`, and `K = 4`. The left segment spans heights `[-2,7]`, the right segment spans `[1,7]`, the near segment spans `[-3,3/2]`, and the far segment spans `[-20,-9]`. From `(-10,5)` in direction `(-3/10,-1)`, the ray reflects at `(-103/10,4)`, `(-182/17,91/17)`, and `(-259/18,4)`. Its final direction `(-49/50,9/25)` leaves it clear. This example illustrates why the far-from-above branch needs the repeated-reflection argument.

## Consequence for switching reflection patterns

A trapped trajectory starting to the right of the left support must stay in that closed half-plane. If any flight crossed out, the crossing and the remainder of the physical trajectory would give the escape just proved. In particular, the left tilted mirror cannot be used from its outer face in a trap.

All reflections on the left therefore preserve or increase horizontal velocity. The horizontal mirrors preserve it, and a reflection on the right from the exterior also preserves or increases it. An inside hit on the right tilted mirror is the only event that can decrease horizontal velocity. A trapped ray moving left and right arbitrarily late must have infinitely many such inside hits. Combined with the angular selection result, every open launch arc contains an escape or an infinite nonrepeating ray that hits the inside of the right tilted mirror arbitrarily late.

The Lean results are `ObtuseLeftExit.outward_escapes`, `trapped_stays_right`, and `escapes_or_right_inside_hits`. The theorem `every_arc_recurs_on_right` derives the mirror placement restrictions from the original four-mirror hypotheses and the assumption that every launch is trapped. It identifies the actual right mirror as the one that has to keep reflecting these trajectories from the inside. Whether an arrangement can sustain that recurrence throughout the launch angles remains open.
