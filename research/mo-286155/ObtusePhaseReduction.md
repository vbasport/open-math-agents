# What can happen between horizontal reflections?

This result concerns the remaining four-mirror case of MO-286155. Set the tip of the obtuse triangle at the origin and put the horizontal mirrors at positive heights. Write the tilted supports as (x=py) and (x=qy), with (p<0<q). The widening wedge is the region (y>0), (py<x<qy). Reflecting the drawing left to right lets us assume the left mirror reflects at the tip.

## How many tilted reflections can occur?

A launch from inside the widening wedge with nonnegative vertical velocity either escapes or hits a horizontal mirror. It can reflect from at most one tilted mirror first. A launch toward the tip has a separate bound if its first contact is on a tilted mirror at positive height. In that case, at most two tilted reflections occur before escape or a horizontal hit. Both statements apply even when a ray passes through a transparent endpoint.

For a velocity (v), the separation rate from the line (x=ky) is (f_k(v)=v_x-kv_y). A left reflection from inside the wedge flips the sign of (f_p). Its change in (f_q) has the sign of (1+pq), which is nonpositive for an obtuse or right angle. The corresponding right reflection flips (f_q) and increases or preserves (f_p). If a ray reflects off both inclined sides while inside the wedge, the resulting velocity points into the widening wedge. Its distances from both inclined lines keep increasing.

A ray already at or beyond both horizontal levels, strictly between the inclined supports and moving into the widening wedge, always escapes. In particular, a reflection off the farther horizontal mirror from its far side gives escape if the contact is strictly between the tilted supports.

## A bound for every launch angle

Even a ray that passes to the other side of the tip must escape or return to a horizontal mirror after finitely many tilted reflections. At a fixed nonzero speed, one finite bound works for every launch position and angle in the given arrangement.

The two sideways launches show that in a putative trap both tilted mirrors must cross the source's height. The right mirror therefore lies strictly above the tip. Otherwise its closed segment would contain the tip and intersect the left mirror. Consecutive tilted hits must be on different tilted supports. Since the right mirror is separated from the tip, crossing between the actual mirrors takes a positive minimum time.

During a flight of duration (t), the radial quantity (zcdot v) increases by (t|v|^2), where (z) is position relative to the tip. Reflection at a tilted mirror preserves this quantity because the mirror's supporting line passes through the tip. The finite mirror lengths bound (zcdot v) at all contacts. There can therefore be only finitely many tilted reflections in a row.

A trapped ray would have to hit horizontal mirrors arbitrarily many times. A horizontal reflection at height (h) changes (zcdot v) by (-2hv_y). Those changes are the remaining part of the dynamics to control.

Lean checks the one- and two-reflection bounds, the uniform bound for tilted-only phases, and the necessary condition of arbitrarily many horizontal reflections.
