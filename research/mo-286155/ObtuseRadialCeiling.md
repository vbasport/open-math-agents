# A height bound for trapped rays at every obtuse angle

Normalize the supports of the tilted mirrors to `x = p y` and `x = q y`, with `p < 0 < q` and `1 + pq ≤ 0`. The horizontal mirrors are at heights `0 < H < K`. The point source lies between the tilted supports, above the apex and below the near mirror. The left tilted mirror reflects at the apex.

If all launch directions were trapped, every ray would stay at or below height `K`. Every reflection on a tilted mirror would occur strictly below `K`. The result applies to all slope pairs in the normalized obtuse case.

## Why a high excursion escapes

Earlier results exclude high reflections on the left mirror and inside reflections on the right mirror. If the right segment ends at or below `K`, its reflecting interior is already below `K`. If it extends above `K), the placement forced by a hypothetical trap puts both horizontal mirrors strictly to the left of the right support at their respective levels.

Consider a first right reflection at or above `K`. It arrives from outside the right support. The preceding reflection was on the left mirror below the apex. The flight into that lower reflection began at positive height at or inside the right support. The two-leg velocity comparison in [ObtuseShallowCeiling.md](ObtuseShallowCeiling.md) implies that the upward ray heading into the high right reflection also has a nonnegative horizontal component. Both coordinates of the high contact are positive, so the ray's velocity has a nonnegative dot product with its position measured from the apex.

A reflection on either tilted support preserves that dot product because the supporting line passes through the apex. The dot product increases along each straight flight by the elapsed flight time times the squared speed. The distance from the apex therefore increases after the first high contact.

From a right exterior reflection the ray moves farther outside the right support, where it can hit neither horizontal mirror. A further hit can only be on the left mirror below the apex. From there the reflected ray moves into the right half-plane of the left support. If it crosses the right support, the crossing must have positive height because the ray is already to the right of the left support. Its distance from the apex is greater than the distance of the first high contact. Since the crossing is on the same right support, it is strictly higher than `K`.

The ray is rising during this crossing, so it cannot reach either horizontal mirror afterward on that flight. A subsequent reflection on the right mirror only restarts the same argument at a higher point. The earlier finite-tilted-phase theorem rules out an infinite sequence of tilted reflections. With neither horizontal mirror available, the ray escapes.

## Exact example with repeated high reflections

Take `p = −10`, `q = 10`, `H = 203/100`, `K = 205/100`, and source `(1030401/51500,201/100)`. Give the tilted segments height ranges `[-4,5]` and `[401/200,5]`. At their respective levels, give the near and far horizontal segments horizontal ranges `[-1,20]` and `[-2,20]`.

The launch `(-1/505,-103/101)` reflects alternately on the left and right tilted mirrors six times. Its right contacts are all exterior, at heights `102/49`, `1040502/401249`, and `10614160902/2445324049`, approximately 2.082, 2.593 and 4.341. The ray descends after each right reflection. An exact rational check verifies all six first hits and the clear final leg. This example lies outside both slope inequalities used for the earlier immediate-escape argument.

The Lean results are `ObtuseRadialCeiling.high_radial_escapes` and `ObtuseRadialCeiling.trap_confined`. A further corollary, `ObtuseRadialCeiling.every_arc_recurs_confined`, combines the height bound with the earlier angular selection result. In a hypothetical trap, every open arc of launch directions contains a nonrepeating trajectory that stays at or below `K` and reflects off the inside of the right mirror arbitrarily late. The unresolved step is showing whether an arrangement can sustain those returns across the full set of launch angles.
