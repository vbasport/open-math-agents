# Horizontal reversals in infinite mirror trajectories

Consider the original finite-segment reflection rules, with two horizontal supports and two inclined supports `x = p y` and `x = q y`, where `p` and `q` are nonzero. The supports are distinct and the closed mirror segments are disjoint.

## One horizontal direction cannot persist

Suppose an infinite ray keeps moving right. Its contact coordinates increase and remain bounded by the rightmost mirror point. Reflection preserves the total speed, and disjointness supplies a minimum distance between consecutive hits. Thus the time between hits stays bounded away from zero. The horizontal velocity must tend to zero. Otherwise the ray would continue making horizontal jumps of a fixed positive size.

At fixed nonzero speed, a tilted reflection cannot have an arbitrarily small horizontal component both before and after the hit. For an inclined support `x = k y`, the reflection adds a horizontal change `J` with

    J(1 + k²) = 2(k vᵧ − vₓ).

If both horizontal components are small, so is `J`, and the displayed equation bounds the vertical component as well. That contradicts the fixed nonzero speed. Lean uses an explicit positive threshold for each slope. Consequently the supposed ray could hit only horizontal mirrors from some point onward. Those reflections preserve its strictly positive horizontal speed, contradicting convergence to zero.

The same argument applies to motion indefinitely to the left. Every infinite trajectory therefore either becomes vertical at arbitrarily late stages or has arbitrarily late segments travelling in each horizontal direction. In particular, a ray whose horizontal component never vanishes must reverse its horizontal motion infinitely many times.

## Where a rightward phase can end

In the normalized obtuse case, assume the right mirror lies above the apex. Start an infinite ray moving right from positive `x`, on or to the right of the left tilted support. Until its first stop or reversal, every contact still has positive `x`. Any reflection on the left support preserves or increases the rightward speed, as does a reflection from the outer side of the right support. The horizontal mirrors preserve the horizontal speed. The first stop or reversal must therefore be an actual first hit on the right tilted mirror from the inside of its supporting line.

This excludes indefinite progress to the right even when the ray crosses gaps and alternates between the wedge and its exterior.

## Consequence for the full set of launch angles

In either launch chart `(1,u)` or `(-1,u)`, each finite reflection word has at most one exceptional parameter `u` at which the resulting velocity is vertical. Applying the inverse orthogonal map for the word to a vertical vector determines that possible value. There are only finitely many mirror words at each fixed length. Lean uses nested intervals to pick a launch outside the lists of these exceptional values and outside the earlier lists of candidates for eventually repeating mirror sequences.

Every open arc of launch directions contains an interval from one of these charts. It therefore contains an escaping ray or an infinite ray that never becomes vertical, moves left and right arbitrarily late, and has a mirror itinerary that never settles into a repeating block. If a configuration traps every direction, it must support such trajectories throughout its launch angles. Whether the remaining four-mirror geometry can sustain all these trajectories is still open.

The main Lean results are `MirrorHorizontalTurns.cannot_keep_sign`, `late_signs`, `first_right_turn_at_inside`, and `escapes_or_aperiodic_turns`.
