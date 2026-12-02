# Exact returns between horizontal mirrors

Consider the remaining normalized obtuse case of MO-286155. The tilted mirrors lie on `x = p y` and `x = q y`, and the two horizontal mirrors lie at heights `H < K`. Call the tilted mirrors left and right.

In an arrangement that traps every launch, the next horizontal reflection from any horizontal departure inside the wedge has one of five intervening patterns. It can have no tilt, one left tilt, one right tilt, left then right, or right then left. The downward phase bound gives at most two tilts. An upward departure reaches the next horizontal mirror with at most one tilt. Two successive hits on the same tilted segment are impossible because its supporting line cannot be met transversely twice on one flight. Lean records the patterns with the actual first-hit relation.

## The next horizontal state

Write `J = z.y v.x − z.x v.y` for the angular moment of the starting position and direction about the apex. Let `w` be the velocity after the intervening tilts and before the next horizontal reflection. Let `s` be `1` for an even number of tilts and `−1` for an odd number. If the next horizontal mirror is at height `d`, then

    contact x     = (d w.x − s J)/w.y
    outgoing v   = (w.x, −w.y)
    outgoing J   = 2 d w.x − s J.

Every straight flight preserves the moment and every tilt reverses it. At the horizontal reflection the position stays fixed and the vertical velocity reverses. The incoming vertical velocity is nonzero by transversality, so the contact coordinate is defined. At fixed incoming velocity and fixed tilt word this is an affine return in the starting horizontal coordinate.

## A bound on repeated returns from one tilted support

Suppose the ray has unit speed, leaves each horizontal mirror downward, and in each phase reflects exactly once on the same inclined support `x = k y` before its next horizontal reflection. Let `X` and `B > 0` be the horizontal component and downward speed at the start of a phase. Write `X′` and `B′ > 0` for those components at the next departure. The reflection law gives

    B + B′ = k(X − X′)
    (1 + k²) B′ = 2k X + (k² − 1) B.

Unit speed gives `1 ≤ |X| + B` and `|X| ≤ 1`. The second equation therefore yields `2|k| ≤ (1 + k² + 2|k|)(B+B′)`. The first equation makes the right side telescope over consecutive phases. For either sign of `k`, there can be at most `(1 + |k|)²` such phases. They may use either horizontal mirror at each step.

## Exact checks

Use `p = −2`, `q = 1`, `H = 2`, `K = 3`, tilted height ranges `[-2,4]` and `[1,5/2]`, and horizontal ranges `[-1,9/5]` and `[-4,2]`. Exact rational tracing found all five tilt patterns and checked their contact and outgoing moment against the formulas.

| Departure | Velocity | Intervening tilts | Next horizontal contact |
| --- | --- | --- | --- |
| `(−37/10,3)` | `(11/4,−1)` | None | `(−19/20,2)` |
| `(−43/50,2)` | `(−3,−1)` | Left | `(−493/150,3)` |
| `(−43/50,2)` | `(19/10,−1)` | Right | `(47/95,2)` |
| `(−43/50,2)` | `(3/20,−1)` | Left, right | `(152/89,2)` |
| `(24/25,2)` | `(1/20,−1)` | Right, left | `(−298/77,3)` |

The Lean results are `ObtuseCapReturnMap.every_cap_return` and `ObtuseSingleTiltBound.same_tilt_physical_bound`. The remaining problem is to control switches among the five patterns across the full set of launch angles.
