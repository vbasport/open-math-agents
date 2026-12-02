# The next approach to the right mirror

In the obtuse four-mirror geometry, write the right tilted support as `x = q y`, with `q > 0`. Suppose a ray crosses a gap in that support at height `h`, travelling up and right with velocity `(Y,V)`, where `0 < Y < q V`. The re-entry result gives a straight flight to the next horizontal mirror if this part of the trajectory is trapped. Let its height be `c > h`.

The horizontal reflection reverses the vertical component. On the resulting straight descent, the right support is crossed at height

    d = h + 2Y(c − h)/(q V + Y).

In particular `h < d < c`. If the right mirror has lower endpoint at height `ℓ`, the crossing is above that endpoint exactly when

    (2c − h − ℓ)Y > q V(ℓ − h).

To be a first reflection, the point `(q d,d)` must lie in the reflecting interior of the right tilted segment. If the ray fell from the far mirror and reaches the near horizontal level before the right crossing, it must also clear the near mirror. Lean checks that these tests suffice. At all earlier times the ray is above `d > 0` and to the right of the apex, so the left tilted mirror cannot intervene.

If `h = ℓ`, the near mirror is the one that reflects the ascent, and the right segment reaches the near height, the point `(q d,d)` automatically lies strictly inside the right segment. For `0 < q ≤ 1`, this reflection sends the ray leftward. Its horizontal velocity afterward is

    ((q² − 1)Y − 2q V)/(1 + q²) < 0.

## A second direct return is higher

Suppose the descending ray misses the right mirror, reflects on the left support below the apex, and rises again directly to the right support with velocity `(Y′,V′)`. In this branch `Y′ > Y` and `0 < V′ < V`, since the reflection increases horizontal velocity and preserves total speed. The next straight crossing is at

    h′ = (q V + Y)d/(q V′ − Y′).

Lean verifies that height using the actual reflected velocity at the below-apex hit. The calculation gives

    h′ > h + 2Y h/(q V).

The increment is bounded below by the corresponding value from the first crossing in any chain of these direct rightward returns. If the crossing heights stay below a fixed upper height `L`, the number of repetitions is at most `(L − h₀)/(2Y₀ h₀/(q V₀))`. This includes chains using either horizontal mirror as long as each return is direct. The earlier nonrightward bound covers the other simple repeated branch. A trapped ray can still switch patterns through intervening reflections.

## Exact comparison with the seven-reflection example

After the fifth reflection in the earlier example, the ray crosses the right support while rising at height `595283/257820`, about `2.31`. It reflects at the near height `4`. The downward crossing is then at `7659931/2459979`, about `3.11`, still below the right mirror’s lower endpoint at `7/2`. After the seventh reflection, the formula puts the next direct right crossing at `99579103/6839570`, about `14.56`, above both horizontal levels and the right mirror. Exact first-hit tracing verifies that the ray escapes after that seventh reflection.

The main Lean results are `ObtuseRightApproach.first_on_right`, `lower_endpoint_then_near_reverses`, `direct_reentry_geometry`, and `direct_positive_chain_bound`.
