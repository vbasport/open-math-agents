# Which horizontal hits can sustain a trapped ray?

Choose coordinates with the tip of the triangle at the origin. The two tilted supports pass through the origin, and the horizontal mirrors have heights (0<H<K). Increasing height means moving away from the tip.

**Any trapped ray must hit a horizontal mirror from the tip side arbitrarily many times.** At a fixed nonzero speed, a single finite bound applies to the number of other reflections before each such hit. This holds even if the ray repeatedly crosses between the regions formed by the tilted supports.

The proof tracks the radial projection (J=zcdot v), where (z) is the position relative to the tip and (v) the velocity. It changes in three ways.

- During a straight flight of duration (t), (J) increases by (t|v|^2).
- At a tilted mirror, (J) is preserved. The point of contact lies along the supporting line through the tip, and reflection preserves the velocity component along that line.
- At a horizontal mirror at height (h), the change is (-2h v_y), with (v_y) measured just before the hit. An arrival from above that mirror in these coordinates has (v_y<0), so the reflection increases (J). An arrival from the tip side has (v_y>0) and can decrease it.

A ray cannot hit the same mirror on two successive contacts because it leaves the supporting line transversely. The disjoint closed mirrors have a positive minimum distance, which gives a positive minimum flight time at fixed speed. Once a ray starts reflecting, its radial projection must therefore gain a fixed positive amount per successive flight unless it hits a horizontal mirror from the tip side. All reflecting points are bounded, so that gain cannot continue indefinitely.

The earlier corner result places the near horizontal mirror strictly between the tilted supports in any possible trap. If a ray approaches that near mirror from the far side, it reflects into the widening wedge. The next horizontal contact, if there is one, must be on the far mirror from the tip side, after at most one tilted reflection. Otherwise the ray escapes.

The formal statements are `MirrorSeparation.finite`, `ObtuseReturnPressure.uniform_approach`, `ObtuseFourReturns.trapped_approaches`, and `ObtuseWedgePhase.from_near_if_trapped`. The proof uses actual first hits on the reflecting interiors of the finite segments.

To close the four-mirror case by this route, one must find a launch direction for which the tip-side horizontal returns eventually cease. A ray that hits a distant horizontal mirror several times can still escape.
