# How a trapped ray must switch tilted mirrors

This note concerns the normalized remaining four-mirror case of MO-286155. The left and right mirrors lie on `x = p y` and `x = q y`, with `p < 0 < q). The horizontal mirrors lie at heights `H < K`.

## Both tilted mirrors must recur in every launch arc

Assume the arrangement traps every launch. A left tilted hit approaches from the right half-plane of its support. A right tilted hit approaches from the inside of its support, by the exclusion of right exterior reflections. For either support `x = k y`, an incoming velocity `v` therefore satisfies

    k (v.x − k v.y) > 0.

The tilted reflection increases the vertical component. It increases the horizontal component at the left mirror and decreases it at the right mirror. Horizontal reflections keep that component fixed.

The earlier angular selection theorem gives a nonrepeating ray in every open launch arc that never becomes vertical and travels both left and right arbitrarily late. If that ray stopped hitting the left mirror, its horizontal component could only decrease. If it stopped hitting the right mirror, its horizontal component could only increase. Lean combines these facts to show that the chosen ray visits both tilted mirrors arbitrarily late.

## A run on a single tilted support

Between two successive inclined hits on the same support, the intervening horizontal mirrors keep the horizontal component fixed. The tilted reflection changed the sign of the separation rate from that support. To reach the same support again with the incidence sign above, the horizontal reflections must reverse the vertical component. This takes an odd number of horizontal hits. The first tilted departure is upward and the next tilted arrival is downward.

After the first return in a run, the next tilted directions follow the same velocity rule as a single horizontal bounce after every tilt. The previous one-tilt bound now applies even when that horizontal word is longer. At unit speed, a streak on `x = k y` contains at most `2 + (1 + |k|)²` tilted hits, including the first.

## Contact heights within the run

Let `y₁` and `y₂` be consecutive contact heights on one inclined support. Let `X` be the horizontal velocity after the first tilt, and `T > 0` the elapsed time to the second hit. The constant horizontal velocity through the intervening horizontal reflections gives

    k² (y₂ − y₁) = T k X.

At each inward tilt the quantity `k X` strictly decreases. After a weak decrease in contact height, the next contact on that same support is strictly lower. Thus the heights in a same-support run can rise and then fall, with a possible tie at the top.

## Exact checks

Take `p = −8`, `q = 1`, `H = 2`, and `K = 3`. The left and right tilted segments have height ranges `[-2,4]` and `[1,5/2]`. The near and far horizontal mirrors span `[-15,9/5]` and `[-23,2]` in horizontal position.

- Starting from `(−19,3)` with velocity `(3/2,−1)`, the first left hit has height `29/13`. Seven alternating horizontal reflections bring the ray to another left hit at height `−59/31`.
- Starting from `(−45/2,3)` with velocity `(−1/2,−1)`, three consecutive left visits have heights `48/17`, `1102/389`, and `212976/75217`. These heights rise and then fall, with one far reflection between each pair.

Exact rational first-hit tracing checks both prefixes. The Lean results are `ObtuseTiltSwitches.every_arc_visits_both`, `indexed_same_support_run_bound`, and `same_support_no_valley`. The conditions still allow repeated switches between the two tilted mirrors. An escape proof must handle those switches over the full set of launch directions.
