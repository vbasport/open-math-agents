# Six points that a four-mirror trap must cover

Put the tip of the obtuse triangle at the origin and the two horizontal mirrors at heights (H<K), both positive. The tilted mirrors lie on (x=py) and (x=qy), with (p<0<q) and (1+pq<0). The source ((x,y)) is between those lines with (0<y<H).

The two tilted lines meet the horizontal supports at four corners. On **each** side of the triangle, a possible trap must meet the following three conditions.

1. **The tilted mirror covers its near corner.** A ray aimed at that corner can escape if the corner is transparent or reflects on the horizontal. After passing the corner, the ray travels out sideways faster than the tilted line. A horizontal reflection preserves its sideways speed. If it meets the opposite tilted line below the tip, that reflection increases its sideways speed. There is a minimum vertical gap between consecutive hits, so the ray eventually passes all the finite mirrors.
2. **The near horizontal mirror covers the crossing on the way to the far corner.** A gap lets the ray reach the far corner. An inclined reflection there sends it into the widening space past both horizontal mirrors. A horizontal reflection or a transparent far corner lets it escape by moving out sideways.
3. **The far horizontal mirror covers the path reflected at the near corner.** The obtuse angle makes this reflected ray travel between the two inclined lines with increasing height. Its only possible next contact is at the far horizontal level.

All six contacts must lie in reflecting interiors. The two horizontal mirrors must each cover an interval between their two required points. Disjointness also forces the entire near horizontal mirror to sit strictly between the two near corners.

The far-corner aim extends to a continuous range of launch directions on either side. Write (k=p) or (k=q). For any (L>K), aim at ((kL,L)). If the ray misses both horizontal mirrors, it escapes after at most one reflection. A trap would therefore require the shadows of the two horizontal mirrors to cover that whole range. For a given (L), check the following crossing coordinates.

- At height (H), the coordinate is (x+(H-y)(kL-x)/(L-y)).
- At height (K), the coordinate is (x+(K-y)(kL-x)/(L-y)).

Both coordinates depend linearly on the launch slope ((kL-x)/(L-y)). A crossing at a mirror endpoint is transparent.

The existing example with a three-reflection minimum meets these six contact conditions. Its two near corners are ((-16,4)) and ((12,4)). The near mirror covers the crossings at (x=-29/2) and (x=3). The far mirror covers the reflected crossings at (x=-898/25) and (x=510/23). An escaping ray still exists, so the remaining proof must account for later reflections.

The main Lean results are `ObtuseCornerDrift.escape`, `ObtuseCornerReduction.necessary`, `ObtuseCornerReduction.near_inside`, and `ObtuseCornerEscape.beyond_far`. They use the transparent-endpoint and transverse-hit definitions of MO-286155.
