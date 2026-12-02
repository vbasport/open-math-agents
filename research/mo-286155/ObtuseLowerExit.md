# Escape through the gap below the nearer mirror

Place the apex at the origin with tilted supports `x = p y` and `x = q y`, where `p < 0 < q`. The horizontal mirrors are at heights `H < K`. The left tilted mirror reaches below the apex to height `λ < 0`. The right tilted mirror starts at height `ℓ`, with `0 < ℓ < H`.

Suppose a descending ray clears the near mirror inside the wedge at `(Z,H)`, with velocity `(X,−B)` and `B > 0`. On its straight continuation to height `h`, the signed horizontal distance from the support `x = a y`, multiplied by `B`, is

    M(a,h) = (Z − a H) B + (H − h)(X + a B).

Assume `M(0,0) > 0` and `M(q,ℓ) ≤ 0`. The ray is to the right of the apex at height zero, but remains to the left of the right support until the bottom of the right mirror. At equality it passes through the transparent right endpoint. The only remaining potential hit is on the left support below the apex.

There are three certified ways to escape from this state.

- If `M(p,λ) ≥ 0`, the ray misses the left mirror too. Equality includes passing through its transparent endpoint.
- If it reflects below the apex in direction `(Y,V)` with `V ≤ 0`, it keeps all potentially obstructing mirrors above it and leaves the left support transversely.
- If it reflects upward with `Y > q V`, the ray outruns the right support. The earlier drift theorem guarantees escape even if the ray has further reflections.

A trapped ray in this branch therefore needs a genuine reflection below the apex with `V > 0` and `Y ≤ q V`. Lean checks all three alternatives using the original finite-segment hit and escape definitions. The signed margins can be calculated from the state at the far horizontal mirror. After the near gap, they have exactly the same values. For launches from a gap fan, all these tests are affine inequalities in the original aim height once the positive speeds are cleared.

There is also a restriction on which gap fan can enter this branch immediately. For a tilted support with absolute slope at least one, the descending leg from its first far reflection would cross that same support before reaching the near level. An obtuse wedge has at most one support with absolute slope below one. Thus at most one initial gap fan can take this route through the near level on its first descent.

## Exact three-reflection example

Use `p = −3/2`, `q = 3/4`, `H = 4`, `K = 5`, and source `(-11/8,7/2)`. The left and right inclined segment heights are `[-3,7]` and `[69/20,7]`. The near horizontal segment covers `[-5,5/2]`, and the far horizontal segment covers `[-29/4,7/2]`. The four closed segments are disjoint.

Aim at `(3,4)` on the right tilted mirror. The ray reflects there and at `(2455/868,5)` on the far mirror. It clears the right end of the near mirror at `x = 1153/434`, then misses the lower right endpoint. It reflects below the apex at `(2565/1451,−1710/1451)`. Its final velocity is `(9671/2600,766/325)`, so it is moving upward and outruns the right support by `203/104`. Exact rational first-hit tracing gives those three reflections and no fourth hit.

The escape criterion applies to a full interval in this arrangement. Aim at `(3L/4,L)` for `4 ≤ L ≤ 50819/12650`. After the first tilt the velocity is `(3L/4 − 749/200, L + 17/50)`. Substituting it in the gap, endpoint, and outward-direction tests gives affine comparisons, verified at both interval endpoints with exact rational arithmetic. At the upper aim height the ray passes exactly through the transparent lower endpoint of the right tilted mirror before the third reflection.

The Lean results are `ObtuseLowerExit.clear_if_left_margin`, `escape_if_nonascending`, `escape_if_outward`, `trapped_constraints` and `escape_from_far`. The first-descent restriction is `ObtuseFarDescent.steep_gap_descent_outside`. The right gap is linked to its far state by `ObtuseGapFan.escape_of_right_return`.
