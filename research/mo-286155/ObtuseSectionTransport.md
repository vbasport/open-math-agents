# How launch directions determine crossing heights

The separator for the remaining four-mirror case is the vertical line
through the right mirror’s lower endpoint. In a hypothetical trap, every
open range of launch directions contains a ray that crosses this line
in both directions arbitrarily late. A finite sequence of reflections
before a crossing gives an exact height formula.

Write \(o\) for the launch point and \(v\) for the launch velocity.
Unfold the reflection sequence by reflecting copies of the plane, and
write \(A\) for the linear part of that transformation. Its determinant
\(\sigma\) is \(1\) for even parity and \(-1\) for odd parity. If the
section is \(x=c\), let \(b\) be the unfolded image of \((c,0)\).
For the final horizontal velocity \(X\ne0\), the crossing height \(y\)
satisfies

\[
  y = \frac{J(o,v)-J(b,v)}{\sigma X},
  \qquad J(z,v)=z_yv_x-z_xv_y .
\]

In the unfolded plane the flight is straight, so its angular moment
\(J\) stays constant. The crossing point differs from \(b\) by the
image under \(A\) of the vertical displacement \((0,y)\). This image
contributes \(\sigma Xy\) to the angular moment.

For two rays launched from the same point with velocities \((h,u)\)
and \((h,v)\), let \(y_u,y_v\) be their heights on the same section
after the same reflection sequence. Let \(X_v\) be the second ray’s
final horizontal velocity and \(T_u\) the first ray’s unfolded flight
time to the section. The exact relation is

\[
  \sigma X_v(y_v-y_u)=T_u h(v-u).
\]

When \(h>0\) and both crossings are rightward, crossing heights strictly
increase with launch slope for an even sequence and strictly decrease
for an odd sequence. There is also a version for launches from
different heights on the same vertical line. With the same launch
velocity, the absolute height separation multiplied by the absolute
horizontal speed is preserved along a shared sequence.

The word also fixes the direction of every transverse crossing from
the same source. The vector \(N=A(1,0)\) is the unfolded section’s
rightward unit normal. The signed distance \(g=N\cdot(b-o)\) satisfies
\(T X=g\), where \(T\) is the unfolded flight time. Since \(T>0\),
the sign of \(g\) determines the direction of the crossing.

For any launch chart with fixed nonzero horizontal component \(h\),
there is a quantitative consequence. If crossing heights obey
\(|y|\le M\), then

\[
  |X| \ge
  \frac{|h|\,|g|}{1+|b_x-o_x|+|(A(0,1))_x|M}.
\]

Thus a transverse crossing cannot approach zero horizontal speed
while keeping the same reflection word and a bounded crossing height.
Arbitrarily slow transverse crossings in a bounded region therefore
require unbounded reflection depth.

For example, reflect once off the horizontal segment at \(y=2\) with
open horizontal range \((0,4)\). Launch from the origin with velocity
\((1,u)\) for \(u=1\) or \(u=2\) and evaluate the crossing at \(x=3\).
The unfolded point is \(b=(3,4)\), \(\sigma=-1\), and the height is
\(4-3u\). The two heights are \(1\) and \(-2\), in decreasing order.

Exact rational tracing also checked 697 crossings and 618 pairs on
shared reflection words in the four-mirror example from
[ObtuseLowerGapFan.md](ObtuseLowerGapFan.md). The trace tested both
horizontal signs and slopes spaced by \(1/20\) from \(-4\) to \(4\).

The Lean results are in
[ObtuseCrossingRecurrenceProof.lean](ObtuseCrossingRecurrenceProof.lean).
The next step is to use the ordered heights across changes of
reflection sequence, including angles whose flight passes through
an endpoint.
