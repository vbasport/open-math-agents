# Returns to the far mirror on the same side

Use coordinates in which the tilted supports are `x = p y` and `x = q y`, with `p < 0 < q` and `1 + p q ≤ 0`. The horizontal mirrors have heights `H < K`. In a possible trap, the nearer mirror lies strictly between the tilted supports.

Suppose a ray has just bounced off the far horizontal mirror. Write its position as `(p K + d, K)` and its direction as `(X, −B)`, with `d > 0`, `B > 0`, and the position inside the wedge. When `X + q B ≤ 0`, the ray cannot approach the right support. Its distance in the horizontal coordinate from the left support decreases at rate

    U = −(X + p B) > 0.

It reaches the left support at height `M = K − d B / U`. If `M > H`, the only possible next reflection is at that point. A missing left reflection gives a clear ray. The ray crosses height `H` to the left of the entire near mirror, and the right support remains out of reach.

After a reflection at height `M`, the ray moves upward with vertical speed

    V = −B − 2 p U / (1 + p²).

It leaves the left support and continues away from the right one. Its only possible next hit is on the far horizontal mirror at horizontal coordinate `p K + d B / V`. Thus a trap must cover both points in their reflecting interiors. An endpoint at either point gives the same escape as a gap there. Lean verifies this using the original first-hit rules and carries the condition of being trapped to the new reflected ray.

## What changes on each return

The vertical speed satisfies `V ≥ B`, so the next far hit is at a smaller or equal distance from the left corner. The product of this distance and the vertical speed stays exactly `d B`.

Each left reflection also increases the horizontal velocity by at least `c B`, where `c = 2(q − p)/(1 + p²) > 0`. For consecutive returns obeying the same direction condition, the vertical speeds stay at least their initial value `B₀`. If the direction after `N` such steps still satisfies the condition, then

    N ≤ (−X₀ − q B₀) / (c B₀).

This bounds the time spent in this branch. A ray can exit the branch and keep reflecting elsewhere.

## Applying the calculation to the gap launches

A launch through the left gap aimed at `(p L,L)` must first hit that tilted mirror and then the far horizontal mirror in a possible trap. At the first far bounce the product `d B` equals `(K − L)(x − p y)`, where `(x,y)` is the source. Both `X` and `B` there are affine in `L`. The two conditions for this return, `X + q B ≤ 0` and `(K − L)(x − p y) < (K − H) U`, are therefore affine tests on the launch parameter `L`.

The direction test on a left gap launch requires `−p > q`. By reflecting the coordinates, the corresponding test on a right gap launch requires `q > −p`. Thus only the tilted side with larger absolute slope can enter this branch immediately from its gap. Within the eligible left gap interval, the next far landing moves strictly left as `L` increases. The highest eligible aim therefore gives the far mirror's strongest leftward coverage requirement whenever that aim is included.

For the known three-reflection example, take `p = -4`, `q = 3`, `H = 4`, `K = 10`, and source `(-6,2)`. Both tests hold across the left gap fan `4 ≤ L ≤ 6`. The predicted second crossing of the far horizontal support is

    −40 + 578(10 − L)/(799 L − 1118).

The far mirror begins at `x = -39`. The crossing lies at or to the left of that transparent endpoint exactly when `L ≥ 6898/1377`. This recovers the previously computed interval of three-reflection escapes directly from the return formula. For `L = 6` the crossing is `−40 + 578/919`, strictly beyond the mirror.

The formal results are `ObtuseFarReturn.forced`, `ObtuseFarReturn.offset_nonincreasing`, `ObtuseFarReturn.branch_bound`, `ObtuseFarReturn.forced_after_gap`, `ObtuseFarReturn.same_side_requires_larger_slope`, and `ObtuseFarReturn.second_landing_decreases`. The remaining case still requires control of rays that switch branches and continue through other parts of the arrangement.
