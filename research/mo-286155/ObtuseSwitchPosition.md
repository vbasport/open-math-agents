# A gap between the two tilted mirrors’ contact points

Assume the obtuse configuration with one horizontal parallel pair traps every
upward launch from the source. Use horizontal position $x$ and height $y$,
with tilted supports $P$ along $x=py$ and $Q$ along $x=qy$, where $p<0<q$.
Let $L>0$ be the height of the lower endpoint of the right segment and set
$c=qL$.

Every contact with $P$ has $x≤p^2c/(1+p^2)$. Every contact with $Q$
has $x>c$. The horizontal distance between the left contact bound and
the vertical line $x=c$ is $c/(1+p^2)>0$.

A left contact at or above the tilted supports’ intersection has $x≤0$.
For one below the intersection, the ray must cross the right support on
the way out and on the way back. Both crossings use the gap below the
right segment, at heights between $0$ and $L$, so their horizontal
coordinates are at most $c$.

Reflection at $P$ preserves the velocity component along $(p,1)$.
When that component is nonnegative, project the incoming flight from the
outward crossing to the left contact $(x_P,y_P)$ onto $(p,1)$. When
it is negative, project the outgoing flight from the left contact to
the inward crossing onto the same vector. In either case the crossing
coordinates give $p(x_P-c)≥-y_P$. Multiplying by $-p>0$ and using
$x_P=py_P$ gives $(1+p^2)x_P≤p^2c$. Every contact with $Q$ lies
in the segment’s reflecting interior and therefore strictly above $L$.

Horizontal reflections preserve horizontal velocity. Between successive
tilted contacts on opposite supports, horizontal velocity is positive
from $P$ to $Q$ and negative from $Q$ to $P$. The earlier recurrence
theorem gives a nonperiodic ray in every open launch arc which visits both
tilted mirrors arbitrarily late. This ray must cross $x=c$ in both
directions arbitrarily late.

The source lies strictly to the right of $x=c$ by the necessary
lower-gap condition. Every reflection on the separator is horizontal,
since both tilted contact sets lie strictly away from it. If a ray
could travel on the separator with zero horizontal velocity, the
preceding flight and reflection would have had the same horizontal
coordinate and velocity. Repeating this argument would put the source
on the separator. Thus every encounter is a transverse crossing,
including a crossing that occurs at a horizontal reflection.

A crossing is counted on the leg that reaches it, so a reflection on
the separator counts once. Between two consecutive crossings the ray
stays on the side it just entered. It must therefore cross in the
opposite direction at the next encounter.

## Every launch must keep crossing

Suppose an infinite trajectory eventually hit only the parallel mirrors.
Horizontal reflections preserve its horizontal velocity. The earlier
weak sign bounds say that an infinite trajectory must later have
horizontal velocities both at or below zero and at or above zero.
The constant velocity along this tail must therefore be zero.

The tail stays at the same horizontal coordinate and has to meet the
near horizontal mirror. That mirror lies strictly between the tilted
supports at height $H$. At that horizontal coordinate, a contact on
either tilted mirror must be below $H$. The source is below $H$ as well.
So whether the tail starts at the source or at the last tilted contact,
it begins below the near horizontal mirror. Its vertical flight must
hit that near mirror before it could hit the far one. The reflection
sends it downward, where a second horizontal contact is impossible.

Consequently every infinite ray from the source hits tilted mirrors
arbitrarily late. If it stopped visiting the right tilted mirror, its
horizontal velocity would be nondecreasing and would strictly increase
at every later left visit. A late nonnegative velocity followed by that
increase would make every subsequent velocity positive, contradicting
the late nonpositive bound. The same argument with reversed signs
excludes a last visit to the left mirror.

Every such trajectory therefore crosses the separator arbitrarily late
in both directions. This includes launch directions that produce a
vertical leg or pass through a transparent endpoint.

The Lean results are in
[ObtuseCrossingRecurrenceProof.lean](ObtuseCrossingRecurrenceProof.lean).
The remaining question is whether all upward launches can remain
trapped while exhibiting this recurrence.
