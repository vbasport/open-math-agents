# MO-286155 Lean proof bundle

## The complete finite-direction reduction step

`MirrorExactFiniteReduction.lean` checks `finite_direction_step` against
the exact `H1` definition proposed in Left to Solve PR #249747. Lean
proves escape for arbitrary finite disjoint mirror segments with finite
direction orbits, under both tip conventions. This includes disjoint
segments on the same supporting line. The infinite-direction step `H2`
remains open. The bundle checks locally against the copied
reduction definitions and does not represent an official checker result.

The proof chooses coordinates aligned with any one mirror and preserves
ray paths and their direction-orbit finiteness under that change of frame.
Compactness of pairs of closed segments gives a positive distance between
disjoint mirrors even when their supporting lines coincide. A generic
heading avoids exact closed trajectories because unfolding such a loop
twice gives a nonzero translation in the launch direction. These two
facts remove the restrictions of the earlier finite-orientation theorem.

## Reduction to an infinite boundary orbit

`MirrorInfiniteEscapeReduction.lean` proves that if a source has no ray
escaping under both tip conventions, every open interval of slopes
contains a generic line with an infinite boundary orbit in one of the
two unfolded directions. A boundary collision can be approached within
its chart by both wall-reaching and wall-avoiding trajectories. The
infinite orbit uses only the original mirrors, and the same collision
position and heading never recur together. Its starting station can
differ from the original source.

If both directions from a boundary station eventually hit a tip, the
unfolding gives a forbidden tip-to-tip connection. Thus one direction
runs forever with only interior hits. Showing that such boundary orbits
are absent in both directions over any one open interval would force
escape for the entire layout. The finite case already rules them out
by proving that the wall-access boundary is finite.

## Angular families at a fixed collision chart

`MirrorInfiniteWordAngles.lean` bounds angular separation for two
initial positions sharing a long physical word. The elapsed unfolded
flight grows with bounce count because the disjoint segments have
positive separation. The images of the terminal collision points stay
within a fixed distance of one another. Therefore an infinite itinerary
fixes the velocity up to collinearity even when the starting points
are different.

`MirrorBoundaryItineraryCounts.lean` combines that fact with the countable
list of unfolding maps. If there are only countably many full boundary
itineraries in one open slope interval, a generic line avoids all their
slopes and one of its two launches escapes. A trapped source would
require uncountably many boundary itineraries in every open interval.

`MirrorDenseBoundaryChart.lean` applies the Baire property of the real
line to the exact layout. If the source is trapped, there is one initial
mirror and one linear unfolding map for which generic boundary slopes
form a nonmeagre set and are dense in some subinterval. The generic
slopes exclude every listed tip connection, tangency, and periodic loop.
`ObtuseDenseTiltChart.lean` places that initial collision on either
designated tilt in the closed-wedge case. To finish this case by this
criterion, it suffices to rule out such a slope family on every chart of
one of the two tilted mirrors in some open angular interval.

## Exact departures from a chosen tilted mirror

`MirrorCollisionSurvivorLimits.lean` keeps one coherent word at increasing
depth when the launch position and direction approach a limit on a fixed
mirror. Disjointness makes limiting contact times strictly ordered.
Continuity preserves the condition that no earlier interior contact
was passed. A limiting reflection may occur at a tip, and a limiting
flight may pass a tip.

`MirrorBoundaryChartLimits.lean` uses compactness of the entire closed
starting segment to turn a generic angle in the closure of a chart's
boundary slopes into a limiting departure. Generic unfolded lines rule
out two ordered tip encounters, so an infinite limiting word follows
the transparent or the reflecting convention throughout. The limiting
point can be at a tip of the starting segment.

`trapped_source_forces_exact_tilt_departures` in `ObtuseDenseTiltChart.lean`
combines this with the dense-chart result. A hypothetical trapped source
in the closed wedge forces an interval and a fixed unfolding map on
either designated tilt. For each slope in that interval outside the
countable exceptional lists, some exact departure from the closed tilt
is trapped under at least one convention. Excluding such an interval
remains necessary to finish the proof by this approach.

## Returns to a horizontal mirror at non-grazing angles

For a hypothetical trapped source, `ObtuseSteepCapCharts.lean` selects
one of the horizontal mirrors and one unfolding map. On a whole interval
of generic slopes, some exact trapped ray departs from that mirror with
downward speed uniformly bounded away from zero in the chosen unfolded
scale. The departure point may vary with slope.

In the two-level geometry, a finite list of reflection words suffices
to reach a further steep horizontal departure from any trapped ray.
This applies under the reflecting and the transparent tip conventions.
The proof uses the radial work bound on a sequence of transverse
contacts and preserves the respective first-hit rules.

With downward speed normalized to one, a word gives a fractional-linear
change of slope and a change of angular moment that is affine in the
incoming moment at each fixed slope. The outgoing slopes and moments
lie in a fixed compact rectangle. To finish using this return map, one
still needs to exclude infinite compositions that trap rays at every
generic slope in an interval.

## Finite-depth angular tests on the two horizontal mirrors

`MirrorBoundaryChartLimits.lean` projects the ordinary finite reflection
paths from a whole starting segment onto the angular axis. The closures
of these projections decrease with depth. If a generic slope survives
every finite depth in those closures, compactness supplies a single
limiting launch position and an exact ray that is trapped under at
least one tip rule. Thus if every point on the segment escapes under
both rules at one generic angle, there is a finite depth and an angular
neighborhood in which ordinary trajectories cannot reach that depth.

`ObtuseReturnBranchDomain.lean` gives strict endpoint projection guards
for the ordinary first-hit relation. The reflecting-tip version keeps
non-strict endpoint inequalities. Both versions use the same finite
affine sign partition at each reflection depth, including equality
walls where tips are treated differently.

`ObtuseFiniteAngularSurvival.lean` shows that each finite-horizon slope
projection is a finite union of intervals in normalized downward
coordinates. The theorem uses convex interpolation within each affine
sign cell. The same module relates the normalized angles to any
unfolding chart with strictly downward departures.

`escape_of_finite_gaps_on_physical_caps` in `ObtuseSteepCapCharts.lean`
states the resulting escape criterion using just the two physical
horizontal mirrors. In every open interval of downward slopes on
either mirror, it is enough to find a slope outside the closure of
some finite-depth survival projection. The witnessing depth may
depend on the interval. The outstanding task is to establish these
finite gaps for every allowed layout in the remaining case.

## Counting unfolded terminal segments to find an angular gap

`ObtuseCapAngularBudget.lean` bounds the slope width of all ordinary
depth-`d` paths from one horizontal segment that end on the same
unfolded mirror segment. The bound is `C/d` on a bounded slope interval.
It permits different starting points and different reflection words.
In the unfolding, disjointness forces the straight flight to grow with
depth, while the starting and terminal segments bound the range of
positions at either end.

A finite catalogue of `N` unfolded terminal segments therefore leaves
an open angular gap if `C*N/d` is less than the interval width and the
catalogue covers every surviving depth-`d` path from that interval.
The proof takes the closure of the survival projection, so a witness
cannot be produced by a missing isolated endpoint.

The reflecting-tip obstruction theorem applies this to the full
source problem in the normalized layout. If all source directions
were trapped, one fixed cap and open slope band would need enough
distinct unfolded terminal segments to meet the linear lower bound
at every positive depth. This gives a quantitative condition on the
remaining angular family. Bounding the actual number of terminal
copies tightly enough in arbitrary layouts remains open.

## Exact angular projections from terminal endpoints

`ObtuseCapTerminalProjection.lean` replaces the uniform width estimate
with a layout-specific interval for each unfolded terminal segment.
A positive lower bound on the total unfolded flight clips the terminal
segment in the vertical coordinate. Two affine inequalities also
discard terminal points that cannot be reached from any position on
the start mirror in the chosen slope band.

The surviving segment gives four endpoint ratios using the two start
endpoints and the two clipped terminal endpoints. On the open slope
band, those extrema give exactly the directions compatible with this
straight-flight geometry. A real depth-`d` prefix gives a point in
one such interval. A rational example verifies the explicit interval
`[3/4, 3]` for a terminal segment that crosses the launch level.

A complete finite catalogue of terminal segments therefore covers the
closure of the depth projection by the calculated intervals. If their
combined width is smaller than the slope band, Lean produces an open
angular gap. The terminal projection only tests the unfolded endpoint
geometry. Physical compatibility with earlier hits can further prune
the catalogue. A proof that yields a gap for arbitrary layouts
remains open.

## One launch position for an entire reflection word

`ObtuseJointLaunchProjection.lean` converts each selected unfolded
prefix into an interval of allowed horizontal launch positions. The
endpoints are affine in the launch slope after fixing their order in
the slope cell. Checking that order at both slope boundaries suffices.

A common launch position exists exactly when every lower position
bound is at most every upper position bound. Eliminating the position
this way produces one angular interval on the specified slope cell.
Every physical word obeys the interval computed from its chosen
prefixes. If every word in a complete finite catalogue is excluded at
a slope, the closed interval cover gives an open gap at that slope.

In the first checked example, separate endpoint tests accept the
entire band from minus one tenth to one tenth for both segments.
The shared position forces the slope to be at least three fifths.
A second example uses the near-closed rational four-mirror layout
from `CapSliceDiagnostics.lean`. On the same slope band, Lean excludes
a downward ray from the entire near horizontal mirror reflecting
first at the left tilt and then at the right tilt. Its joint interval
has lower endpoint `311/112` and upper endpoint `1/10`, so it is empty.
The universal escape theorem still needs enough exclusions to exhaust
a finite catalogue in the required bands for arbitrary layouts.

## An angular gap on the far mirror of arbitrary layouts

`ObtuseFarCapEastGap.lean` proves that all sufficiently eastward
downward launches from the entire far horizontal segment escape
after at most one reflection. It applies in the normalized wedge
when the horizontal segments lie within the indicated obtuse wedge.

A sufficiently large eastward slope puts any possible first hit
on the right tilt arbitrarily close to the far level. If the far
segment ends short of the tilted support, the upward rebound
passes its east endpoint. If the far segment reaches the support,
disjointness keeps the right tilt a positive distance from that
corner and the launch clears directly. The reflecting-tip escape
and exclusion of every ordinary two-reflection prefix both check.

In the near-closed rational example, the two-reflection survival
projection is disjoint from all normalized slopes above `300000`,
even after taking its closure. This supplies an open angular gap
for the entire far starting segment. Gaps in arbitrary interior
slope intervals on both horizontal mirrors remain to be proved.

## A finite list for each return to a horizontal mirror

`ObtuseTiltOnlyTermination.lean` proves a bound for an alternating run
of reflections on the two tilted supports. Each pair applies the same
rotation to the velocity. The incident component at successive visits
to one tilt keeps the same sign until the run ends, and a nonidentity
rotation cannot sustain that sign for arbitrarily many iterates. The
length bound depends on the two support slopes alone. It holds when a
ray goes below the apex and under either tip convention.

`ObtuseHorizontalReturnAlphabet.lean` packages the result as a finite
list of possible first-return words. Each word consists of alternating
tilted hits, possibly none, followed by a hit on one horizontal mirror.
A ray that fails to escape must follow one of these words and reach a
moving state on a horizontal mirror that still fails to escape under
the same rule. When |(1 + pq)/(q - p)| is at most 1, the proof gives at
most five tilted hits and 22 candidate words. Repeated returns may
select different words. The remaining step is to control the infinite
sequences allowed by the position and angle conditions of the returns.

## Dense launch slopes must lose any fixed endpoint margin

`MirrorUniformTipClearance.lean` proves a result for a whole physical
horizontal segment. At a dense set of downward slopes, and for each
positive margin, there is one finite depth beyond which no collision
prefix from the segment can maintain that margin. The same depth
works for all initial positions and both tip rules.

The margin measures the distance in transverse coordinates from the
unfolded line to the images of the mirror endpoints under all prefixes
of the trajectory. A finite word with a fixed positive margin is
preserved under limits of launches from a fixed segment. This uses
disjointness of the segments and only transversality of the targets
themselves. At a generic slope, a ray with uniform margin retains its
itinerary when its initial position slides by less than half that
margin. Compactness reduces the variable starting point to finitely
many samples. For each sample the closed sets of distinct words at
the same depth are disjoint. An interval of surviving slopes with
uniform margin would then share arbitrarily long words, which forces
their headings to be collinear.

A nearby endpoint image may lie beyond the current flight segment.
These estimates leave open rays whose margins tend to zero, including
whether such rays can cover the angular intervals forced by a
hypothetical all-direction trap.

## Physical tips along finite flights

`MirrorFlightEndpointClearance.lean` bounds the distance from nearly
grazing flights to an endpoint of the actual receiving mirror.
The bound uses segment separation to rule out a grazing approach
that would place the departure point next to the receiving segment.

The same module finds a first tip contact on an intermediate ray
when the receiving mirror changes across two nearby parallel
departures. It also bounds the distance from that tip to the original
finite flight. The combination proves that any infinite transverse
ray whose finite flights stay uniformly away from physical endpoints
has a parallel strip with exactly the same reflection labels.

For an infinite orbit whose departure is approached by rays escaping
forward at the same heading, `forward_boundary_orbit_approaches_physical_tips`
therefore proves arbitrarily small distances to physical endpoints
at arbitrarily late flights. The conclusion is valid when the
nearby rays escape under either tip convention. The existing
wall-access boundary may receive its escaping approximations in
the reverse direction. The one-sided forward hypothesis must be
established separately before applying this theorem to an
infinite wall-boundary orbit.

## From wall-access boundaries to physical endpoints

`MirrorBoundaryPhysicalTips.lean` selects a time orientation at a
wall-access boundary in which nearby parallel rays escape forward.
The previous wall-reaching approximation is allowed to be either
before or after that station in the enclosing square. The transfer
then supplies wall-free approximations and forward-escaping
approximations in the physical mirror scene.

Under the original no-common-escape hypothesis, every nonempty
interval of generic unfolded slopes contains a station with one of
two behaviors. If the forward boundary ray first encounters a tip
after finitely many reflections, at least one continuation remains
trapped under its tip rule. The generic heading prevents either
continuation from reaching a second tip in finite time. Otherwise the
regular boundary ray has an infinite physical orbit that passes
arbitrarily close to actual endpoints on finite flights, arbitrarily
late. This uses the physical tip estimates and the forward-escape
hypothesis proved for the selected orientation.

The two mechanisms still need to be excluded together in an angular
interval for the remaining obtuse four-mirror case.

## Generic boundary trajectories approach physical tips repeatedly

`MirrorPhysicalClearanceLimits.lean` proves that a finite reflection
word whose finite flights stay uniformly away from physical endpoints
has a closed launch region. The grazing estimate forces the limiting
collision to remain transverse. A fixed positive clearance also
excludes an earlier tip as a new first contact in the limit.

`MirrorEventuallyClearDirections.lean` uses this to prove that from a
fixed point, including any physical tip, the angles with infinite
trajectories eventually staying uniformly away from all physical
endpoints form a meagre set. For each finite prefix, the departure
after that prefix is represented by a countable family of continuous
launch charts. Each chart agrees with the physical departure when
its clock denominator is sufficiently far from zero. The closed
regions for distinct words of the same length are disjoint, and one
common infinite word forces collinear launch headings.

`MirrorGenericPhysicalTipRecurrence.lean` applies this result to
every physical endpoint and every transported heading. With a
hypothetical all-direction trap, a residual set of unfolded slopes has
a nonrepeating infinite trajectory that passes arbitrarily close to
physical tips on actual finite flights arbitrarily late. Thus the
finite first-tip branch also gives recurrent physical approaches at
the generic slopes used by the reduction. The geometric task is now
to rule out these recurrent trajectories on an angular interval in
the remaining obtuse layout.

## Two-sided limits through physical tips

`MirrorPhysicalTipLimits.lean` centers arbitrarily late flights near
an endpoint and takes a limit of their full collision windows. A
limiting flight connects distinct mirrors in positive time. The
recorded reflections preserve the original speed and there is no
earlier transverse interior collision in any leg. The central flight
contains a physical endpoint. The limit can graze a support or pass
through a tip. The collision windows can also approach a periodic path.

The points of any such two-sided path survive every finite round of
source-independent tangential clipping. If the remaining segments
admit no chord through a physical endpoint, the module proves escape
under both tip conventions. A vertical shuttle through a shared
horizontal coordinate of the two bases survives every round inside
the widening wedge. When that coordinate belongs to a tip, it defeats
the chord criterion. The next proof step needs to retain information
about which limiting paths can be approached by nonrepeating angular
trajectories on an interval.

Fixed-length windows of mirror labels survive the limit whenever
they satisfy a condition at all sufficiently late positions. Thus a
bounded gap between visits to the tilted mirror covering the apex
forces that mirror into every corresponding limiting window. Those
recorded visits remain transverse. A grazing tilted reflection would
have to connect the apex on the other tilted mirror with the far
corner on the same support. The other tilted mirror cannot cover the
apex if the receiving mirror already does. For the right tilt, the
same grazing pattern also requires the trajectory to exceed the far
corner's horizontal coordinate, either before or after the contact.
These conclusions apply with the stated clearance and window bounds.
It remains to control those bounds for the angular witnesses and
rule out tip limits with actual tilted reflections.

## Source launches and the closed obtuse region

The angular recurrence argument also applies directly at the original
source. Outside a meagre set of slopes, its launch either escapes
under both rules or has a regular nonrepeating trajectory approaching
physical tips arbitrarily late. The source is fixed throughout that
trajectory. Closed region constraints and fixed-width mirror label
constraints can now be transferred jointly into the two-sided limit.

`MirrorConfinedObtuseTipLimits.lean` combines that transfer with the
existing confinement theorem for generic obtuse sources. The entire
sequence of recorded collision positions lies in the closed region.
Both tilted mirrors have transverse recorded contacts, and the far
horizontal mirror cannot record a reflection at either intersection
with a tilted support. A horizontal reflection at such a corner
would force vertical motion. At the left corner the preceding point
would coincide with the corner on a distinct mirror. At the right
corner the ensuing reflection from the left tilt would move past the
region's right boundary.

## When the far mirror misses part of the near span

`ObtuseParallelRunSpan.lean` estimates the first and last far hits of
a steep run. Each near endpoint can exceed the far projection by at
most the horizontal displacement of one flight. An actual positive
shortfall therefore sets a minimum drift for a long completed run.
Confinement bounds the total horizontal displacement and hence the
number of reflections. The indexed theorem extends this bound to all
horizontal blocks of a confined nonrepeating trace, using inward
incidence at a tilted entry and a source below the near mirror.

The normalized confined tip limit now retains a tilted contact in
every fixed-length window when the far mirror has this shortfall.
Since tilted contacts are transverse there, this rules out a limiting
vertical shuttle in that case. When the far projection covers the
whole near segment, the argument leaves the shuttle possible. Tip
limits containing tilted contacts also remain to be excluded. The
normalized application uses the stated genericity hypothesis on the
source.

## Backward tests at the entrances to long runs

`ObtuseParallelRunEntrance.lean` localizes long runs starting at a
tilted reflection. Their departure position approaches one of the
points `(e,e/k)` on the tilted segment, where `e` is a near endpoint's
horizontal coordinate and `k` is the tilt coefficient. The point is
below the near mirror and the horizontal-to-vertical speed ratio tends
to zero. There are at most four candidates across the two tilts.

Tracing a candidate backwards reverses the vertical departure and
reflects it across the tilted support. The resulting direction is
`(-2*k/(1+k*k), (k*k-1)/(1+k*k))`. The mirror points available for a
preceding collision lie in a closed confinement region. If this exact
backward ray misses the other segments within the region, all nearby
entrances miss them too. This contradicts a genuine preceding
collision and gives a uniform bound on those runs. The fixed-prefix
bounds handle starts at the source or just after its first hit.

The confined tip limit retains a tilted contact in every fixed-length
window if the far span has a shortfall or if the backward tests pass
for both tilts. The backward test applies even with full far span.
If a backward candidate reaches an allowed mirror point, its earlier
reflections still need analysis. The remaining tip paths that visit
tilts also need to be ruled out.

## Limits at exact entrances

`ObtuseParallelEntryLimit.lean` splits a recurrent nonrepeating ray
with the stated confinement and inward incidence into two cases.
When horizontal blocks have bounded lengths, the tip limit contains a
tilted contact in every fixed-length window. When horizontal blocks
have unbounded lengths, the ray has a two-sided limit centered at an
exact vertical entrance on one tilted mirror. The first limiting
flight passes through a near-mirror endpoint, and the subsequent
recorded flights stay between the two parallel mirrors. The earlier
recorded flights extend arbitrarily far into the past.

The limiting flights can be reversed and rescaled. As a result, an
exact backward launch at one of the vertical entry candidates would
have to support an infinite limiting trace inside the confinement
region. A finite backward escape with interior hits and clearance
from all earlier mirror points within that region rules out its
candidate. The limit relations still allow grazing and skipped
endpoint contacts in general, so such a finite test needs to account
for both. The finite backward tests have not been proved to succeed
for all layouts, and the case with tilted visits remains open.

## Backward intersections and the first tilted contact

`ObtuseBackwardEntryGeometry.lean` gives exact coordinates for the
first backward probe's intersections with the other three supports.
The original tilted support cannot receive a positive-time contact.
Each of the other supports can be checked at one point unless the
probe is collinear with the opposite tilt. A collinear probe from the
left apex has no confined infinite limiting continuation. A grazing
reflection on the right tilt would require the far right corner,
where a confined limiting reflection is impossible.

When the left tilt coefficient has magnitude at most one, the
backward probe is horizontal or descending. A nonnegative entrance
coordinate misses the right mirror if that mirror is above the apex.
More generally the formula for the right intersection height gives
a test against its lower endpoint. For a shallow left entrance at
the right end of the near segment, the first two backward reflections
of a confined trace must be right tilt then far mirror. Both positions
are given explicitly, so missing either segment excludes the entry.

The exact probe has nonzero horizontal speed. Its horizontal-only
prefix therefore has a finite bound in the confinement region. This
bounds the search as far as the first backward tilted contact. Paths
that continue past that contact and the other recurring tip limits
still need to be excluded for universal escape.

## Backward returns between the right tilt and far mirror

`ObtuseBackwardThirdReflection.lean` follows the shallow left probe
aligned with the right endpoint of the near mirror. After its right
tilt and far reflections, it must return to the right tilt at a
higher, explicitly determined height. A crossing above the right
mirror's upper tip would put a later left-tilt hit beyond the
confinement region. A crossing strictly inside the right segment
cannot be skipped by a limiting flight.

As long as subsequent right reflections point east, the backward
trace alternates between the far mirror and the right tilt. Each such
round trip reduces the horizontal speed by at least a fixed positive
amount determined by the initial vertical speed. Thus there is a
bounded first right reflection sending the ray vertically or westward.
The theorem records this reflection and all prior labels. The outgoing
westward or vertical leg is the next part of this probe to analyze.

`ObtuseBackwardWestwardTurn.lean` resolves the vertical possibility.
In a confined infinite trace it forces one more return from the far
mirror to the same point on the right tilt, with a strictly westward
and upward heading on departure. A conserved quantity about the corner
of the right tilt and far mirror determines the height from the
heading. The round trip count and the entrance parameters therefore
give the exact first strictly westward state. From that state, any
next contact must pass either a test against the left tilt or one of
two explicit tests against the horizontal segments. If
`p * (q*q - 1) + 2*q ≤ 0`, the westward heading is too shallow to
reach the left support before the far level. In that range, a confined
infinite trace forces a horizontal contact from one of the bounded
number of calculated westward states. This excludes the anchored entry
when all those states miss both horizontal segments. The angles outside
that range and the continuations after a successful contact remain open.

## Westward returns and the exit from the right/far sequence

In `ObtuseBackwardFarDescent.lean`, a westward descent from the far
mirror is checked at its exact intersections with the left tilt, the
right tilt, and the near mirror. A right-tilt return requires the ray
to cross the right support strictly above the apex.

Every completed westward round trip returns lower on the right tilt,
heads farther west, and loses a fixed minimum amount of vertical
speed. It preserves the same moment used by the eastward phase. The
anchored shallow-left trace therefore has a bounded final right
departure with an explicit position and heading, including if it
points horizontally or downward. A confined continuation must reach
the left tilt or the near mirror within the next two reflections.
The remaining work for this entrance begins at those contacts.

## Reentry after a left-tilt contact

`ObtuseBackwardLeftReentry.lean` proves that an inward flight directly
from the right tilt can reach the left tilt only above the apex. A
westward descent from the far mirror that reaches the left tilt at
or below the apex must cross the right support at or below the lower
right endpoint. Otherwise the flight would skip a transverse hit on
the reflecting interior.

A subsequent confined leg from such a low left hit must rise and
reenter the right support by the far level. Applying this to the
reflection formula gives the necessary threshold
`K * (q * (1 - p*p) - 2*p) ≤ (-p) * (1 + q*q) * y` for the height `y`
of the prior right departure. If even the top of the right tilt lies
below that threshold, either the known exit hits the near mirror or
it hits the left tilt strictly above the apex, with or without a last
far reflection. This leaves the continuations from those contacts.

## Westward motion after a near-mirror contact

`ObtuseBackwardWestwardLeft.lean` rules out an infinite confined
westward trace avoiding the left tilt, even when near and far bounces
are interspersed with visits to the right tilt. The horizontal mirrors
preserve the westward velocity. Each right reflection increases its
magnitude. A non-upward right departure has too little vertical speed
relative to its westward speed to hit the right tilt again without
first visiting the left tilt. An upward right departure instead loses
a fixed amount of vertical speed. Infinitely many right visits are
therefore impossible, as is a tail of pure horizontal-mirror bounces.

The first left hit is strictly west of the starting position. In
particular, starting westward at the near mirror forces a return
higher than the left entrance aligned with the near mirror's right
endpoint. Combined with the low-right height condition, this proves
that the anchored shallow-left trace returns to the left tilt above
the apex, including when the right/far sequence exits through the
near mirror. The subsequent left departure still requires analysis.

## A trace whose horizontal heading stays on one side

`ObtuseBackwardHorizontalSign.lean` uses the separation of closed
mirrors and conservation of speed to put a positive lower bound on
every flight time. If the horizontal positions are bounded and
monotone, the horizontal speed must become arbitrarily small. At
either tilt a reflection has a positive lower bound on the sum of
the squared incoming and outgoing horizontal speeds, so there can
be no more tilted hits once the horizontal speed gets sufficiently
small. The two horizontal mirrors preserve that speed, which then
has to be exactly zero.

For a shallow left tilt, a westward limiting trace with no eastward
departure can first enter this vertical tail only by flying directly
from the right tilt to the left tilt below the near level and
reflecting upward. If the bottom of the right mirror is too high for
that crossing, the trace must turn east. Writing `h` for the bottom
height, the sufficient condition for the eastward turn is
`(-p) * (1 + p*p) * H ≤ (q * (1 - p*p) - 2*p) * h`.

## Following the eastward phase to the right tilt

`ObtuseBackwardEastwardRight.lean` bounds the time in reflection
steps before an eastward trace must reach the right tilt. The left
tilt can only increase the eastward speed, the horizontal mirrors
preserve it, and separation gives a lower bound on every flight
duration. The available horizontal span bounds the number of steps.

After an upward inward eastward departure from the right tilt, the
next tilted hit is a higher right visit, even when the ray uses the
near and far mirrors on the way back. A competing left hit would
have skipped the interior of the right mirror. The next right
reception is descending and updates the heading by the same rotation
as a right/far round trip. Repeated returns must produce a vertical
or westward heading within a bounded number of right visits.

`ObtuseBackwardRightIncidence.lean` connects the entry and return
parts for the shallow-left, steep-right regime. An outward eastward
departure at the right tilt cannot support two more confined legs.
Thus every eastward arrival that continues in confinement reflects
inward and upward there. The first later departure with no eastward
component is likewise upward and occurs on the right tilt. This
reduces the eastward phase to a bounded sequence with a specific
terminal mirror, while leaving subsequent vertical or westward
continuations to be analyzed.

## Permanent vertical tails and repeated tilted contacts

`ObtuseBackwardVerticalTail.lean` identifies the entrance to any
permanent vertical tail of a nonvertical launch. The entrance is
an upward departure from a tilt strictly below the near mirror.
The same vertical column contains a point of both horizontal
segments. It is entered from the westward heading at the left
tilt or the eastward heading at the right tilt.

For a shallow left tilt, two geometric tests exclude the possible
entrances. The left test puts the backward crossing below the
bottom of the right segment, and the right test puts the entire
near span west of that segment. In this range, both horizontal
directions recur arbitrarily late in every confined trace that
starts nonvertical.

At a putatively trapped generic source this also instantiates
the backward-entrance clearance condition in the existing tip
limit theorem. The resulting two-sided limit stays in confinement,
has a uniform bound on consecutive horizontal-only contacts,
and visits each tilt arbitrarily late. The remaining task is to
exclude such recurrent limits or use them to obtain an escaping
launch.

## Uniform windows for both horizontal signs and both tilts

`ObtuseBackwardSignWindows.lean` turns the bounded gaps between
tilted contacts into bounded gaps between horizontal signs. In a
one-way block, the two flights adjacent to a tilted reflection use
a positive minimum horizontal displacement, by the tilt's speed
gap and the mirrors' separation. The available horizontal span
therefore bounds the number of such blocks. Rescaling to unit
speed makes the bound independent of the speed used to trace the
path.

An eastward heading cannot begin at the right tilt or on a
horizontal mirror in the shallow-left confined case. The right
tilt is the only mirror that can end an eastward heading. Two
successive sign windows thus force visits to both specified tilts.
The generic-source trap theorem combines this with the vertical
entrance exclusions, giving a two-sided tip limit with a uniform
window for each tilt individually. That bounds the lengths of all
mirror words between its successive visits to either tilt.

## Repeated return words in limiting traces

`ObtuseBackwardLimitingRepetition.lean` unfolds a finite sequence
of limiting legs, including legs that may skip a tip. The elapsed
flight time and velocity satisfy the same equations as an ordinary
reflection word. If a limiting itinerary eventually repeats and
retains a transverse return section, its doubled word closes the
section state and unfolds to a positive translation along the ray.
Transporting that translation through the initial word puts the
launch slope in the existing countable translation list. Every
open interval therefore contains a slope for which such periodic
limiting itineraries are impossible.

A same-heading return also maps the hit position affinely, with
slope `1` for an even word and `-1` for an odd word. For successive
copies of an even word, the copy count times the absolute drift
cannot exceed one mirror length in normalized coordinates. At a
slope outside the translation list this drift is nonzero. The
remaining possibility consists of genuinely changing return words
or headings, which these repeated-word tests do not exclude.

## Source headings and aperiodic tip limits

When the supporting reflections generate finitely many
orientations, the set of recorded headings that unfold to a fixed
source direction is closed. `ObtuseBackwardAperiodicLimits.lean`
preserves that whole set while recentring at late tip approaches.
This joins the translation-slope test to the source: an eventually
periodic limiting itinerary would align a translated word with the
original launch slope, after transporting it through both prefixes.

The source slope can be chosen in any open interval to avoid the
translation list and the vertex exceptions simultaneously. A
confined tip limit for that slope has no eventually periodic
forward itinerary. Every heading is transverse to every supporting
line and there is only one physical tip passage, since two such
passages would unfold into a forbidden directed connection between
endpoint copies. The generic obtuse source theorem retains the
confinement region and the existing conditional tilt-window bound.
The conclusion uses finite unfolding orientations and leaves open
whether a single-tip aperiodic limit can stay confined.

## Both branches of an exact first tip

`ObtuseBackwardConfinedTipBranches.lean` gives two infinite forward
traces from the first endpoint event of an actual source launch in a
hypothetical generic obtuse trap. One passes the tip, the other reflects.
Both stay in the same confinement region. The pass trace inherits the
ordinary confinement bounds by shifting the flight at the tip. The
reflected trace inherits the closed bounds by attaching its finite
prefixes to the source launch.

At a near horizontal tip east of the apex, the shallow left tilt cannot
receive the descending branch. That branch must reach the right tilt
above its lower endpoint. The ascending branch must reach the right
tilt or the far horizontal. The two landing constraints give an explicit
escape test when a direct source launch can reach the near tip while
heading east.

`ObtuseBackwardPairedLimits.lean` takes exact first-tip launches of
growing depth with slopes tending to a chosen source slope. A
subsequence fixes the endpoint label and converges to a nonzero
incoming heading. Reversing the known approach gives confined finite
prefixes of growing length. The confined-flight compactness theorem in
`MirrorPhysicalTipLimits.lean` gives a common infinite approach and
both forward continuations at the same tip, without restricting the
number of unfolding orientations.

When the source slope avoids endpoint-connection and translation
exceptions, both branches are transverse, visit no further endpoint,
and have no eventually periodic itinerary. Every open slope interval
contains such a slope under the finite-orientation and generic-trap
hypotheses.

`ObtuseBackwardTipExclusions.lean` rules out both far horizontal tips,
both left tilt tips, and the upper right tip as the site of the three
confined paths. At the upper left tip, the approach and pass-through
would both have to be tangent to the confinement boundary. The upward
tangent can only reach the far corner, which sends it outside.
Only the lower right tip and the two near horizontal tips remain.
The lower right approach must descend with slope ratio between the
left-tip normal and the right support. Its reversal must be able to
reach one of the two horizontal mirrors within that slope range.
At either near tip, a horizontal approach with right tilt slope
at least one forces a specific far-mirror landing point. If the far
mirror or the confinement region ends west of that point, the limiting
approach at that near tip must be transverse.

`ObtuseBackwardLowerRightReturn.lean` follows the reversal of the
common approach at the lower right tip. A first hit on the near
horizontal mirror forces an exact interior return to the right tilt.
For a sufficiently steep right tilt its next hit must be horizontal,
with explicit one-sided bounds on the near landing and two-sided
bounds on the far landing. If the first hit is on the far mirror
instead, the right tilt must extend above an explicit return-height
floor. When both routes fail, the limiting three paths must meet
at a near horizontal tip.

`ObtuseBackwardLowerRightSlope.lean` tests both continuations
from the lower-right tip at the same signed ratio. The downward
branch must reach the finite left segment below the apex. Its
next hit can return to the right segment only when the arrival
is normal to the left support. The reverse branch must land
within the full span of a horizontal mirror. A near landing
uses the exact right-rebound test, and a far landing requires
room for its exact return height. These conditions are linear
in the ratio. When no finite sample passes, the remaining
shared tip must be on the near mirror, even if the earlier
uniform height cutoff fails. The rational tall-right example
has incompatible left and far landing ranges and misses the
near cap. The combined escape theorem checks this lower-right
sample list and both full near-tip lists, with a separate
geometric test for the exactly horizontal branch.
The right mirror's positive lower height, its coverage of
the near level, and the near segment's placement between the
tilted supports follow from a hypothetical trap. They are
conclusions used in the certificate proof.

`ObtuseBackwardNearTipAngles.lean` writes the near tip's three
departures as tests on one signed slope. The tests use the parts of
the tilted mirrors inside the confinement region and enforce inward
reentry after a hit below the apex. For a horizontal approach, the
eastward branch goes from the near mirror to the right tilt, then
to the far mirror. The next return requires a specific minimum
right-mirror height. If that height is unavailable and the lower-right
routes fail, a trap requires a transverse near-tip slope.

The first-hit angle tests alone admit arbitrarily large ratios when
both clipped tilted mirrors extend on both sides of the near level.
`ObtuseBackwardNearHorizontalWindow.lean` excludes an explicit
window of those nearly horizontal headings when the right tilt is
too short. Its positive margin uses the distance to the right
mirror's endpoints, the near mirror's east clearance, and the
deficit in the return height after the far reflection.
The remaining near-tip tests are restricted to a bounded slope
interval. When the near, right, far route is forced, its return
height gives a guard inside that interval. The two products in
the guard share the positive rate of crossing the right supporting
line. Cancelling that factor leaves a linear inequality in the
launch components.
When the lower-right cutoffs hold and both bounded near-tip tests
are empty, Lean proves escape under the original reflecting-tip
definitions.

`obtuse_escape_of_near_tip_return_floors` proves escape for a
parameterized family of layouts. When the left and far mirrors
cannot receive the eastward branch, it must meet the right
mirror. Two inequalities at the lowest point of that mirror
force an upward reflection and require a return above its
upper tip. Applying these inequalities at both near tips
eliminates all candidate angles for generic sources in the
interior triangle. In this family both horizontal segments lie
west of the right mirror's lowest point. The theorem
`obtuse_escape_of_caps_west_of_right_low` uses the horizontal
probe to prove escape under that condition for every interior
source, including the double-tip source rays.

The far mirror can also receive the eastward branch first.
When its reflected ray crosses the near level east of the
near segment and the shallow left tilt cannot return it upward
from below the apex, its next confined contact must be on the
right mirror. The exact return-height bounds are linear in the
launch components. They now constrain the far-first alternative
in every bounded near-tip test. The next upward leg must have
an available receiver even when it turns west. The test checks
its two horizontal projections and whether it can reach the
left support by the far level. The left alternative now
requires the crossing to land on the finite segment. In the
obtuse case its upward reflection must project onto one of
the two horizontal segments. Cancelling the left-side
crossing rate keeps both projections linear. These receiver
checks also apply when the near-tip departure hits the right
mirror directly. If the right reflection is still eastward
and starts beyond the near segment, the next hit must be on
the far mirror. The test requires room
for that landing and for the following right-support crossing.
Both checks are linear because the difference between the two
reflected components in the right-support direction is a
multiple of the incoming crossing rate.

An upward departure that hits the left mirror first has to
reach the far cap next in an obtuse layout. Its exact projection
is another linear guard. At the tall-right example's near tips,
that guard excludes the westward ascending branch, while the
direct right-rebound guard excludes the eastward descending
branch. The full certificate therefore excludes all three tips
in this layout. The horizontal direction is eliminated by the
far mirror's western endpoint. The elementary eastward
probe also certifies escape for every interior source in
this test layout.

`ObtuseBackwardNearTipSamples.lean` encodes the angle tests by
linear sign conditions. Roots, the
interval endpoints, and their pairwise midpoints give a finite
complete sample list for the bounded tests. An event value can
also be removed by an independent geometric certificate without
changing the sample list. The full-angle version places the
outer samples beyond all roots, so the two unbounded cells
also have representatives. It covers every finite ratio without
a geometric bound. The horizontal heading has a separate test
for the far landing and right return. Thus the escape criterion
can use a missed far landing in place of a short right mirror.
The return guard includes endpoint
contact when the left and far mirrors both fail their first-hit
tests. A reverse ray must use the same vertical sign for its
first hit and its return. In the rational example the
interior-only test kept a slope aimed at the lower-right endpoint.
Lean verifies that the continuation overshoots the right mirror
and that the strengthened test eliminates the whole slope
interval at both near tips. Applying the resulting escape
criterion proves that every source in this rational layout's
open triangle has a reflecting-tip escape if it avoids the
double-tip source rays.
The second rational example keeps the first far landing but
requires a return above the right mirror. The refined angle
test excludes that candidate. A third rational example makes
the first right return and the second far landing fit, and
then fails on the second right return.
A fourth rational example turns west and has no available
receiver above its first right return.
A fifth example has a left-support crossing above a short
left segment. Extending that segment makes the hit possible,
and the new test still excludes the ray because its next
flight misses both horizontal segments.
A direct-right example turns west and misses all of its
available receivers.

## The reflected continuation at the lower-right tip

`ObtuseBackwardReflectedSlope.lean` proves that a confined reflected
continuation reaches a horizontal mirror directly or after one left
reflection. Its component along the left support stays positive across
the left reflection. The ray therefore crosses to the side of the
normal through the lower-right tip that contains no point of the right
segment. Each allowed horizontal landing gives affine inequalities in
the normalized launch ratio.

`ObtuseReflectedLandingBounds.lean` bounds the horizontal projections
over that whole ratio interval. For a direct flight the landing moves
west as the ratio increases. After a left reflection it moves east.
The respective extreme projections occur at the left-normal ratio and
in the limit at the right-tangent ratio. Four endpoint comparisons
can therefore exclude the lower-right confined triple for an entire
family of layouts without replaying individual rays.

`ObtuseBackwardReflectedSamples.lean` adds the reflected continuation
to the existing lower-right sample test. Rejection at every sample
forces a putative trap to give a near-tip triple. Combining this with
the existing near-tip checks proves escape under the original
reflecting-tip definitions whenever the combined tests are empty.
A rational example with shortened horizontal segments still satisfies
the previous two-branch test at ratio one. The new test rejects every
lower-right ratio in that example. The original example with wider
horizontal segments still satisfies all three short-flight tests at
ratio one, so longer reflected routes remain to be considered.

## After the first horizontal reflection

`ObtuseReflectedCapContinuation.lean` derives affine conditions for
the next receiver after the reflected lower-right ray reaches a
horizontal mirror. A right-mirror receiver requires both a positive
crossing rate and a heading back across the left normal through the
lower-right tip. A direct first horizontal landing preserves the
positive side of that normal through any further horizontal bounces.
A confined run of that type must meet the left mirror before the
right. Each flight between the horizontal mirrors has a westward
displacement bounded below by the mirror separation divided by the
magnitude of the left slope. The bounded horizontal span gives a
finite upper bound on the number of these flights.

`ObtuseReflectedContinuationSamples.lean` checks the next-receiver
inequalities with the same finite angular samples. It proves escape
under the original reflecting-tip definition when these continued
tests and the near-tip tests all reject their samples. For one
parameterized family, a short left segment and bounds on the
horizontal spans rule out every lower-right ratio. A rational example
in that family admits ratio one under all three first-cap tests.
Longer itineraries and the remaining near-tip cases still require
proof for arbitrary layouts.

## Entire horizontal runs and left returns

`ObtuseReflectedCapRun.lean` computes the alternating height and
vertical sign and the exact horizontal moment throughout a bounded
run between the horizontal segments. This recovers the first left
contact and its next horizontal landing. The exit inequalities
still apply to limiting legs with glancing contacts. For any fixed
run length every test is affine in the launch ratio.

`ObtuseReflectedCapRunSamples.lean` uses the geometry's flight bound
to enumerate those run lengths within the usual finite angle test.
It keeps the first-cap and next-receiver conditions attached to the
same route. A rational example with a shortened far mirror passes
the one-step continuation test at ratio one, then fails the run
test because no horizontal segment receives its left rebound.
The example's chosen flight bound is verified separately.

`ObtuseHorizontalLeftReturns.lean` proves that after an upward left
reflection, any return to the left with only horizontal contacts
in between must approach downward. This remains true if the first
left reflection is tangent. Consequently the velocities advance
the same rotation at each such return, independently of the number
of horizontal bounces. An infinite sequence of these upward left
departures is impossible. A route that switches to the right or
has a non-upward left departure still needs separate analysis.

## Non-upward departures and recurrence of the tilted mirrors

`ObtuseEastwardLeftDepartures.lean` handles horizontal and downward
departures from the left mirror. For a confined continuation, the
direction is eastward and the horizontal reflections preserve the
nonnegative rate across the left support. The ray must meet the
right mirror after a bounded number of horizontal flights. It reaches
the right mirror from the west and reflects inward and upward.
The proof retains grazing contacts permitted by the limiting paths.

`ObtuseTiltRecurrence.lean` combines this flight bound with the
left-return rotation. A confined tail that omits either tilted mirror
must eventually alternate vertically between the horizontal segments.
Thus every nonrepeating confined limiting trace visits both tilted
mirrors arbitrarily late. The right-to-left version follows by
reflecting the coordinates and using the bounds on the horizontal
segments.

`ObtuseVerticalTailTipGate.lean` identifies the tip event that permits
the periodic alternative. If the initial direction is nonvertical,
entrance to a vertical tail requires an upward flight through an
endpoint of the near mirror before hitting the far mirror. Reflecting
at every first closed contact forbids this skip. A confined
nonvertical reflecting trace therefore visits both inclined segments
arbitrarily late, even if its states can repeat.

`ObtuseUniformLeftRotation.lean` bounds the consecutive upward
returns after the first reflection brings the direction ratio into
a range determined by the tilt. `ObtuseTiltVisitBounds.lean`
uses that estimate to give a bound, depending only on the two
slopes, on consecutive visits to either inclined segment before
the next visit to the other. This applies to confined limiting
traces and allows any number of horizontal contacts between the
counted visits. Combining this with the near-tip obstruction
enumerates all the inclined contacts of a confined nonvertical
first-contact trace and proves that a switch occurs within the
same uniform budget from every contact. A final escape argument
must still handle itineraries that switch sides indefinitely.

`ObtuseRepeatedAngularBlocks.lean` compresses each run on the
horizontal mirrors to its parity and proves that this preserves the
direction change of the physical word. Any repeated compressed word
that makes a nonidentity rotation at each inward return has a cutoff
depending only on that rotation. An unending repetition with inward
returns must restore the direction after every two blocks.

For strictly obtuse slopes with `p < q` and `p + q > 0`, both
equal-parity types of left-right-left return rotate in the same
sense. The normalized tangential component strictly advances while
the inward component remains positive. This gives one finite bound
for a run that mixes even-even and odd-odd horizontal counts in any
order. The argument applies to exact first contacts, including tip
reflections. It leaves runs involving returns to the same tilt or
opposite parities between the two tilts to be analyzed.

`ObtuseOppositeParityHeadings.lean` handles trips whose two
legs have opposite horizontal parity. The two possible direction
updates are reflections. Composing distinct updates gives a
nonidentity rotation, and the inward half-plane bound cuts off
each alternating run of those updates. This gives a finite set of
reachable directions even when the odd leg changes from trip to
trip. A bounded-tilt catalogue includes every intermediate
collision in each trip. Combined with the equal-parity bound,
this forces any strictly alternating trajectory with infinitely
many sampled headings in the asymmetric obtuse geometry to
use both parity classes arbitrarily late.

With rational tilt slopes, horizontal levels, and launch velocity,
these finite headings give a common grid for the transverse
collision offsets, even when the starting position is real. An
infinite exact first-contact trace of opposite-parity trips then
repeats its full collision state. The proof uses a grid for the
actual trace and requires no finite global reflection group. The
general escape argument must still handle irrational arithmetic
and tails that mix the parity types or return to the same tilt.

`ObtuseAlternatingParityConstraint.lean` adds the physical
horizontal ordering of successive contacts. In a nonacute
wedge, an east-to-west reflection at the right tilt cannot be
followed by a west-to-east reflection at the left tilt unless
the interposed horizontal reflections flip the vertical
component. The reversed argument handles the eastbound leg.
Thus, after the first trip, strictly alternating and horizontally
separated contacts have odd parity on both legs. For asymmetric
slopes their orientation is a nonidentity rotation, so the run
has a uniform cutoff. For symmetric slopes each such trip
restores the heading.

If right contacts are strictly above the apex, an infinite exact
trace with asymmetric slopes must make arbitrarily late
same-tilt returns, or must visit the left segment below the apex
arbitrarily late. These are conclusions about all exact traces
under the stated hypotheses, including those with reflecting
tip contacts. They leave the combined same-tilt and below-apex
possibilities open.

`ObtuseExteriorParityGate.lean` covers the angular range
`3*(1+p*q)^2 <= (p-q)^2` within the nonacute wedge. A direct
reflection on the right segment after a below-apex left contact
cannot continue for two further hits. The next hit, if it
occurs, is on the left, where the exact two-leg equation makes
the outgoing ray stay outside the right support. Both actual
horizontal contacts are assumed to lie inside that support.
Consequently every right reflection of an infinite trace
starting inside that support reflects inward.

When the right segment covers all heights from its lower tip
to the confinement ceiling, tracking the first exterior
excursion improves the angular gate to
`(1+p*q)^2 <= (p-q)^2`, which covers obtuse angles through
135 degrees. The first outward right reflection would follow
a crossing of its support below the tip and then one left
reflection. The conserved tangential component at the left
reflection puts an upper bound on the depth of that left
contact. A return from the right mirror to the left mirror
requires a strictly larger depth throughout this angular range.

The exact round-trip equations also give a depth test for
wider wedges. Write L for the minimum height of the right
contacts and M for the greatest permitted depth of left contacts
below the apex. If an exterior right reflection continues, the
two below-apex left contacts and the reentry margin imply both
`2*L <= muQ*M` and `muP*L < (muP*muQ-1)*M`, where `muP`
and `muQ` are the reflection coefficients `reentryFactor q p`
and `reentryFactor p q`. Either violated inequality forces
inward right reflections. For example, the depth gate applies
to slopes -4 and 5 with L=1 and M=13/10, beyond the angular
test above. The horizontal separation conclusion then uses
the same argument as in the angular range.

If the right segment covers the levels from its positive lower
tip to the confinement ceiling, the two flights adjacent to
each below-apex left contact cross the right support below the
tip. The left reflection preserves the tangential component,
which puts the left contact strictly west of the lower right
tip. Thus, with unequal slope magnitudes and the stated source
and confinement conditions, the trace must make same-tilt
returns arbitrarily late. The result leaves those returns to
be analyzed and does not depend on a finite unfolding group.

`ObtuseUniformTiltIncidence.lean` derives positive insets for
both horizontal mirrors at actual confined contacts. At the
far cap, the incoming and outgoing horizontal velocities
agree. A contact too close to either extreme would force one
of its neighbors to be too close to a disjoint mirror. The
near cap has a positive inset from the endpoint inequalities.

An inward right reflection forbids three consecutive tilted
contacts. Every sufficiently late tilted hit therefore has
a horizontal neighbor. Flight length is uniformly bounded, so
the cap inset gives a uniform positive bound on the signed
normal component relative to Euclidean speed. This holds
through 135 degrees under the right-support coverage and
confinement hypotheses, including exact tip contacts. A
same-tilt return changes horizontal velocity by twice that
signed normal component divided by one plus the square of the
slope. The uniform incidence bound controls grazing at these
returns. It leaves open whether nongrazing returns can cover
every launch direction.

`ObtuseUniformFarIncidence.lean` extends the uniform incidence
bound to the far horizontal mirror. A near-cap successor
requires a full vertical crossing. A tilted successor gives
a uniform upward kick and must still leave room for a further
flight between disjoint segments below the ceiling. Either
case yields a uniform lower bound on the far reflection's
downward speed relative to the ray's Euclidean speed.

`ObtuseNearTangencyRemoval.lean` handles exact horizontal
grazing at the near mirror in a limiting trace. Such a contact
lies between the two different tilted mirrors at the near
height. The reflection leaves the direction unchanged, so
the adjacent flights merge and have no earlier transverse
interior hit. If the near mirror is the only location of
tangency, the construction removes all grazing contacts
from the infinite limiting trace. The merged legs use the
limiting definition and may still pass through transverse
tips before their recorded contacts.

`ObtuseConfinedTipSkips.lean` restricts these skipped contacts
to the two near tips and the lower right tip in the confined
region. A skipped right contact joins a cap and a left
contact below the wedge apex if the caps are on the inner
side of the right support. An infinite confined limit with
transverse recorded contacts either has a tail of exact
reflecting-tip first contacts or keeps skipping one of the
three allowed tips arbitrarily late.

The same module proves that a two-sided limit with only one
tip passage obeys the original reflecting-tip rule on both
sides of that passage. If the passage is at a recorded
collision, the rule holds on the whole path. The aperiodic
continuations from the paired-limit construction also
obey the original rule after they leave the common tip.

`ObtuseLimitingExteriorGate.lean` carries the inward
reflection restriction into aperiodic limiting traces
through a 135-degree support angle. A crossing of the
right support can occur at the lower tip itself. After
such a crossing, a return from below the apex to the
right mirror would require a deeper left contact than
conservation of the tangential component allows. An
outward passage from the lower right tip must therefore
hit the left mirror and then a horizontal mirror. The
aperiodic branches that avoid later tips also satisfy
the restriction when the right mirror ends below the
far horizontal mirror, with all recorded right contacts
strictly inward.

`ObtuseLimitingWestSeparation.lean` removes the later
tip-avoidance assumption from the upper-right obstruction.
A passage through the upper right tip inside the extreme
east boundary is vertical. The lower side of such a passage
leads to a left reflection whose eastward rebound violates
confinement. The argument also applies in reverse. For the
135-degree range and either an inner launch or a launch from
the lower right tip, the right reflections are strictly inward
and every recorded left contact stays at least
`(q-p)*L/(1+p*p)` west of the lower right tip. This conclusion
holds even when the reflection orientations are infinite.
For asymmetric slopes, the uniform separation lets the
parity argument rule out eventual strict alternation of the
tilted contacts in an exact aperiodic continuation.

`ObtuseRadialExteriorGate.lean` extends the inward reflection
and separation results across the obtuse angle range. At an
outward right contact reached through the lower gap, the
radial moment about the apex is already positive. Subsequent
tilted hits preserve this moment at impact and flights
increase it, so the ray cannot return through the lower gap.
It would have to stay outside and alternate forever between
the two tilted mirrors, which the finite tilted-run bound
forbids. An outward passage through the lower right tip must
therefore hit the left mirror and then a horizontal mirror.

`ObtuseLimitingIncidence.lean` gives uniform incidence bounds
for both tilted mirrors and the far cap on confined limiting
traces across the obtuse angle range. These bounds allow skipped
tips and near-cap tangencies. The horizontal velocity increases
by a definite amount at each left reflection, decreases by a
definite amount at each right reflection, and is unchanged at
the horizontal mirrors. On every finite block this bounds each
tilted hit count by a constant times one plus the opposite count.

`ObtuseLimitingTipStructure.lean` removes grazing near-cap
contacts from a general confined obtuse limit. The retained
path either obeys the original first-contact rule on a tail
or continues to skip one of the two near tips or the lower
right tip. A pair of lower-right skips around a left
reflection reverses the velocity. It returns to the same
horizontal contact or passes a near tip between cap levels.
A straight flight skipping both kinds of tip joins the far
mirror and a below-apex left contact. Its near endpoint
must be at least as far east as the projection along the
left normal from the lower right tip.

`MirrorSkippedTipDirections.lean` proves that two skips in
different legs force a directed connection between unfolded
endpoints. The exceptional normalized slopes are countable
even with unrestricted starting positions. Every slope
interval contains a direction for which all transported
limiting traces eventually obey the exact reflection rule
and their words do not become periodic. This selection is
made at the limiting heading. It does not identify which
limiting headings arise from shrinking source-angle
intervals in the infinite-orientation case.

`MirrorActualTipDirections.lean` excludes the lines through
unfolded endpoints in those exceptional directions. The
remaining source positions are dense in every open rectangle.
For each such source, an actual first tip determines a
finite word transporting its incoming direction from the
source. Any confined passing and reflecting continuations
are then exact, tip-free after departure, and aperiodic.
In the normalized obtuse trap these actual first tips occur
arbitrarily late in every open launch interval and lie at
one of the two near tips or at the lower right tip. In the
downward chart for the lower right tip, the normal bound
is strict for these continuations because equality would
retrace the flight to the same tip.

## Coupled landing heights at the east near tip

`ObtuseExactPairHeightGap.lean` normalizes the speed of the exact
passing and reflecting branches while preserving their tip clearance
and itineraries. At the east end of the near mirror, if the launch
points east and starts east of every confining left contact, the
descending branch must hit the right mirror. The rising branch must
also reach that mirror either directly or after one far-mirror bounce.
The two interior landing heights satisfy strict coupled inequalities.
The separation after a far bounce is controlled by the distance
between the horizontal mirrors and the common launch slope. When the
confinement envelope rules out a direct rising contact, one can
eliminate the slope and obtain a necessary inequality on the layout
alone. Failure of that inequality rules out this paired continuation.
The other tip and direction cases remain open in general.

## Coupled routes from the lower-right tip

`ObtuseLowerRightPairSeparation.lean` considers the exact passing
and reflecting continuations when both initially descend (the
reflecting continuation may also begin horizontally). Their first
left-mirror hits have opposite signs in height. Both must then
reach horizontal mirrors, since their positive displacement along
the left tangent prevents a return to the right tilt on the next
flight. At any common height above the tip, the two rising lines
are ordered and the reflecting continuation lies farther west.
The exact difference gives a minimum width when they hit a common
horizontal segment. If their receivers differ, it specifies the
end of the near mirror the far-bound ray must pass. The combined
test uses original first contacts, accounts for the reflecting
tip, and applies the strict normal bound to the exact passing
trace. The other initial directions and subsequent confinement
are outside this reduction.

For an upward-reflected continuation,
`ObtuseLowerRightUpwardPair.lean` derives a single crossing height
for the initial reflected line and the passing branch's left
rebound. A left-mirror strike by the reflected branch occurs
strictly above that crossing. The ordering at the near-mirror
height therefore holds whether the reflected branch reaches that
height directly or after reflecting on the left. If the crossing
lies on the near level, both branches hit the same horizontal
mirror first. This equality occurs for at most two admissible
slopes in each layout. When a common segment receives the passing
rebound and the direct upward reflection, the absolute difference
of their landing coordinates gives a strict width test. The
arguments still leave the possibility of simultaneous long-term
confinement.

## Pressure conditions along an exact confined trace

`ObtuseWeightedTiltPressure.lean` adds a multiple of horizontal
momentum to vertical work. This transfers height pressure between
the tilts while leaving the contribution of the horizontal
mirrors unchanged. Every long block of a confined exact trace
must include an upward arrival at the far mirror or a tilt hit
below its corresponding threshold. The constants depend on the
layout and the chosen transfer, with no dependence on the ray's
speed or the block's depth.

Two transfers, using the lower bounds on the opposite tilt's
height, require both a low left hit and a low right hit in any
long block that omits the far mirror. If M is the effective lower
height of a confined left hit and L is the right mirror's bottom,
the same block requires `(-p)*M+q*L < (q-p)*H`. In the complementary
range the far-mirror hits have bounded gaps. The result uses the
strict inward incidence of the confined obtuse case and the
original reflecting-tip first-contact predicate. It constrains the
itineraries of both tip continuations across arbitrary depths.

`ObtuseTiltFlightBudget.lean` gives the unit-speed vertical-energy
bound for the incoming and outgoing flights of any tilted hit.
The separation needed for this estimate is only between a tilt
and the other mirrors. In particular it does not need a lower
bound on the gap between the horizontal mirrors.

`ObtuseTiltPressureBudget.lean` accumulates that work over an
arbitrary block. A hit at the far mirror follows either a tilt
or an arrival at the near mirror from above. This accounts for
the far pressure without counting arbitrarily many uncharged
horizontal hits. The resulting inequality bounds tilt visits
in terms of downward near visits and a uniform endpoint error.
If the stated tilt credit exceeds the maximum combined loss at
a tilt and a far hit, every sufficiently long block has a
downward arrival at the near mirror. This is a conditional
recurrence theorem for inward exact traces at unit speed.

## Short upper excursions and their long-run balance

`ObtuseNearAboveExcursions.lean` proves that an upward ray leaving
the near mirror can escape during its ascent or reaches the far
mirror directly or after one tilted hit. An inward tilted reflection
of a rising ray puts its heading strictly inside both supports.
Reversal gives the matching constraint on the preceding path.
Every sufficiently late near hit from above is bracketed by far
hits, with at most one inclined reflection on each side.

`ObtuseUpperRoundTripBalance.lean` uses the corresponding vertical
velocity changes to bound the two counts of tilt-bearing links.
The counts of tilted ascents and tilted descents cannot grow
independently when the kicks are bounded below. A confined
aperiodic itinerary made of consecutive short upper round trips
must have infinitely many tilted ascents and tilted descents.
This treats the stated upper-return pattern. It leaves open
chains that mix upper loops with excursions below the near level,
and the possibility of simultaneous confinement of the tip pair.

## Excursions between visits to the same horizontal level

`ObtuseSameLevelExcursions.lean` proves that increasing vertical
velocity along the tilted legs bounds every intermediate height by
the higher cap at the ends. A uniformly positive kick at a tilt
and uniformly positive flight lengths give a strict height margin
below that cap level. Combined with the exact confined-trace bounds,
every sufficiently long block without a far hit contains contacts
on both tilts a uniform distance below the near mirror. In
particular a right mirror lying entirely at or above the near
level forces far visits at bounded intervals.

The same module shows that a direct flight between the two tilted
mirrors keeps the left contact a uniform positive height above
the apex. A lower left contact has horizontal neighbors on both
sides and reverses vertical motion. This isolates below-apex
excursions as single left reflections without deciding whether
the full mixed histories can remain confined.

## Periodicity from angular separation of short returns

`ObtuseNarrowRotationReturns.lean` uses compactness of unit
headings to find two close headings in an infinite trace. If the
images under different return words are separated by an angular
margin larger than the admitted heading window allows, the two
close headings must make the same word choice. Equal orthogonal
actions preserve the distance, so the two sequences of choices
remain identical indefinitely. Consecutive exact return blocks
then give an eventually periodic full mirror itinerary, even
when the blocks have different lengths or reflection parities.

In the two-rotation case the same argument gives a nonempty
product relation between the rotations. No finite angular
orbit assumption is needed. The one-tilt corollary permits
horizontal double reflections as pauses and applies to original
reflecting-tip words. The remaining issue is establishing the
separation condition or another obstruction when the actual
return windows overlap, including words with the same linear
action.

## Coincident headings and horizontal receiver choice

`ObtuseShortReturnActions.lean` distinguishes the five short
tilt patterns in the strictly obtuse wedge. The determinant of
the linear action distinguishes the one-tilt patterns from the
zero- and two-tilt patterns. The sign of a matrix coefficient
distinguishes the remaining cases. The final horizontal receiver
has no effect on that linear action. At a separating heading,
equal outgoing headings therefore require equal tilted words.

`ObtuseCapReceiverMoments.lean` gives the exact position update
for a shared tilted word. For equal input moments and output
headings, changing the horizontal receiver changes the output
moment by twice the height difference times the horizontal speed.
With rational cap heights and finitely many rational horizontal
velocity components, the possible output moments lie in two
bounded lattice classes, even when a return reverses the moment
sign. The full ray state must revisit in this case.

The combined theorem separates distinct tilt patterns in a
narrow heading window, allows both horizontal receivers within a
single pattern, and obtains a repeated ray state for downward
short returns under the rationality hypotheses. It leaves the
overlap of different tilted patterns and general real-valued
position translations open.

## Periodic headings and approaches to the lower horizontal endpoints

`ObtuseCloseCapReceivers.lean` compares two reflecting-tip returns
with the same input heading and the same nonempty tilted word.
If one ends on the lower horizontal mirror and the other ends on
the higher one, their input moments must differ by a calculable
minimum. If both flights cross the lower height, their projected
crossings are separated by the clearance of the lower hit from
its endpoints. If the higher flight starts above the lower height,
the required difference follows from the distance along the final
tilted support. Disjointness bounds this second term at fixed
heading and nonzero incidence.

`ObtusePeriodicCapReceivers.lean` uses compactness to find two close
moments in the same periodic phase. The receiving mirror must agree
when the contacts have a uniform lower-endpoint margin. The shared
return preserves their moment difference, so their later choices
stay in step. Periodicity of the heading supplies the finite set of
rates needed for a uniform bound, without any rationality condition
on the coordinates. The resulting theorem says that if the complete
cap itinerary never becomes periodic after the tilted words and
headings become periodic, it has arbitrarily late contacts arbitrarily
close to an endpoint of the lower horizontal mirror. The remaining
problem is to exclude all-direction trapping through these endpoint
approaches or through the trajectories without periodic tilted words.

## Nonperiodic choices of tilted reflections

`ObtuseNarrowRotationReturns.lean` proves that any nonperiodic
sequence of orthogonal choices has arbitrarily late heading pairs
that are arbitrarily close and have different next choices. For a
finite alphabet, two different choices recur at one common limiting
unit heading. This argument uses compactness and exact preservation
of distances under a shared orthogonal action.

`ObtuseAperiodicCapObstructions.lean` applies this to actual short
reflecting-tip returns. A nonrepeating trace with downward departures
either approaches an endpoint of the lower horizontal mirror
arbitrarily late or has two different tilted words recurring at the
same limiting incoming heading. Both corresponding outgoing headings
lie in the closure of the trace headings. The words contain at least
one tilted hit since a single horizontal hit reverses the vertical
direction.

For a sufficiently narrow band of headings, the only possible
conflict at a shared limiting input compares one tilted hit with two.
The two words share a hit at the start or at the end. After removing
the shared reflections from the comparison, the dot product of the
outputs is precisely the dot product before and after the extra tilt.
A uniform minimum deflection at the tilted hits therefore rules out
the conflict in a sufficiently narrow band. The incidence-to-deflection
lemma uses the absolute slope-normal component from the confinement
estimates, so the condition does not require rational coordinates.
This forces lower horizontal endpoint approaches for the resulting
class of nonrepeating confined traces. The escape theorem still
requires control of the surviving endpoint approaches and traces
that range over wider heading sets.

## Recurrent heading sets and exact lower endpoint limits

`ObtuseAngularTailLimits.lean` allows any finite initial angular
excursion. A nonrepeating trace with short downward returns and a
fixed lower bound on deflection at its tilted hits has two possible
late behaviors. It approaches a lower horizontal endpoint arbitrarily
late, or it has two recurrent headings separated by a layout-dependent
positive angular gap. Both recurrent headings are realized by limits
of arbitrarily late visits. The angular spread conclusion applies
without an initial heading-window hypothesis.

A finite set of recurrent headings gives a finite set of exact
headings for a walk using finitely many orthogonal actions. The
nearest recurrent headings eventually follow the same transitions,
because the finitely many unequal candidate images have a positive
separation. The distance to the chosen recurrent state is preserved
from then on and tends to zero, so it vanishes on the whole tail.
When collision counts between section visits are bounded, a finite
set of section headings also gives finitely many full-trace headings.

`MirrorPhysicalTipLimits.lean` now preserves the time of the receiving
contact when the selected approaches are sampled at collisions.
`ObtuseLowerEndpointLimits.lean` applies this to indexed lower
horizontal contacts. The endpoint is the central receiving point
of a confined two-sided limit, including in the case of a grazing
limiting heading. A positive vertical incidence bound is preserved
and makes the central arrival a transverse contact.

For a vertex-free launch whose actual collision headings form a
finite set, every limiting heading is an actual trace heading and
unfolds back to the launch. The no-two-tip-passage argument then
makes every leg follow the exact reflecting-tip first-contact rule,
including the central endpoint reflection. These statements do not
yet rule out the resulting confined endpoint continuation or the
traces with two separated recurrent headings.

## Infinite recurrent heading sets at both tilted mirrors

`ObtuseRecurrentTiltHeadings.lean` transfers infinite angular
variation to both inclined mirrors. Between successive inclined
contacts a sequence of horizontal reflections acts on the heading
only through its parity. Combined with the bound on consecutive
visits to the same incline, this recovers any heading from a later
contact on either selected incline, using a uniformly bounded word.
There are only finitely many such maps.

The same finite recovery holds for recurrent headings by taking
a subsequence with a fixed recovery word and a convergent heading
at the selected mirror. Thus, finitely many recurrent departures
at either inclined mirror imply finitely many recurrent headings
throughout the trace and hence finitely many exact headings.
A unit-speed nonvertical confined first-contact trace with
infinitely many exact headings must instead have infinitely many
recurrent departure headings at each incline.

For each recurrent departure heading at a mirror, the proof also
takes a subsequential limit of its collision positions on that
closed segment. The limiting departure and the reverse of its
incoming ray both have confined continuations through the same
point. The conclusion uses limiting legs, which may skip a tip.
Whether both inclines can support these infinite sets of confined
limiting states in a single arrangement remains open.

## Two-sided limits and the reflecting-tip rule

`ObtuseRecurrentTiltWindows.lean` controls the contacts in any
fixed-length window on both sides of a central mirror hit.
Reflecting the backward continuation across the central mirror
gives the same unfolded line as the forward continuation, with
negative time. A pair of distinct tip passages anywhere in the
two windows then aligns the heading with a chord between unfolded
mirror endpoints. For a fixed window length there are only finitely
many such chord directions and finitely many unfolded tangent
directions.

After excluding those headings, all window flights are transverse,
and the entire window contains at most one distinct tip passage.
Each failure of the reflecting-tip first-contact rule needs a
skipped tip, so there can be at most one such leg across both
windows. An infinite recurrent heading set at either tilt supplies
infinitely many choices for every fixed window length.

If the recurrent heading set is uncountable, one may exclude the
countable union of exceptions for all window lengths at once.
Uncountably many headings then have both entire limiting paths
following the reflecting-tip rule with at most one exception
between them. The proof does not show uncountability in the
infinite-heading case, or that these limiting paths are impossible
in the full four-mirror configuration.

## Countable recurrent heading sets

`MirrorCountableHeadingLimits.lean` selects a finite-heading
limit even when the original trace has countably infinitely
many recurrent headings. Successively later shifts of the full
collision trace have a compact forward-invariant limit family.
Choose a minimal closed invariant subfamily. Every orbit in it
is dense in that subfamily, and a countable union of closed
heading fibers covers it. Baire's theorem gives one heading
whose fiber has nonempty interior. Compactness then bounds the
time until that heading is visited from any point of the
subfamily. A bounded sequence of inverse reflections recovers
every other heading, so the selected limit uses only finitely
many exact headings. It also revisits any prescribed finite
collision window near its initial window with bounded gaps.

The bounded-word recovery in `ObtuseRecurrentTiltHeadings.lean`
makes countability on either tilt equivalent to countability
of the recurrent headings of the entire trace under the
obtuse confinement hypotheses. If the selected finite-heading
limit stays uniformly clear of the physical tips, each recorded
contact is transverse. A tangent arrival would reach an endpoint
before landing. Each nearby parallel ray has the same first
contact in a uniform strip, even with mirrors parallel to its
heading. The recurring trace therefore repeats a physical
collision state. This construction selects a limiting trajectory.

## Leaving the itinerary of a periodic limiting ray

`MirrorPeriodicExitTip.lean` considers a confined nonperiodic ray
that follows arbitrarily long prefixes of a periodic reference,
with its entry heading converging to the reference heading.
After the first different receiver, take a limit centered just
before a full doubled period preceding that difference. Along
the shared mirror word the angular distance to the reference
is preserved. The limit keeps the shared word and its different
next receiver.

The unfolded doubled word is a translation parallel to the
limiting heading. Its first and last points are on the same
support, so transversality forces them to coincide. Replaying
that closed block provides the reference continuation from
the divergence point. The two possible next receivers are
disjoint and reached at different times. The earlier contact
must be a physical tip, since the later leg passes through
it without a transverse interior hit. Both the reflection
and the passing path from that tip have confined limiting
continuations. With the upper right endpoint at or above the
ceiling, the tip is either an endpoint of the near horizontal
mirror or the lower endpoint of the right incline.

In the countable case the finite-heading limit retains
approximation by late finite windows of the original ray.
If it stays uniformly clear of physical tips, it repeats a
collision state and gives the periodic reference. At the
limiting change of receiver, an earlier transverse receiver
gives the periodic split, and an earlier tangent receiver
gives a physical tip on the old limiting flight. Thus the
countable case forces a periodic split, a specific grazed tip
on a limiting flight, or a limiting tail with arbitrarily
small tip clearance. Excluding all the resulting cases and
deriving an escaping launch remain open.

## Which tip branch retains the period

The periodic-departure construction now keeps the old flight
and an eventually periodic limiting continuation from the
divergence tip. If the original periodic receiver comes first,
the reflected branch keeps the period. If the new receiver
comes first, the passing branch keeps the period because it
continues to the original receiver. In both cases the other
branch is confined. The tip lies on the old flight between
its departure and its retained collision.

`ObtuseVerticalNearExit.lean` uses that flight to handle a
vertical periodic reference. Such a reference alternates the
two horizontal mirrors. Its vertical flight is strictly
inside the right support above the near mirror, so the
divergence cannot occur at the right tilt. In the case where
the upper right tip lies at or above the far mirror, the
existing skipped-tip classification then leaves only the
near endpoints.

For a shallow left tilt and a vertical pair at a near endpoint,
one branch travels straight down. Let `L` be the bottom height
of the right tilt, `p<0` the left support slope, and `q>0`
the right support slope. For an endpoint on or west of the
apex line, the left rebound reaches the right support at height
`(-e)*(1+p*p)/(-2*p+q*(1-p*p))`. It must be at least `L`.
For an endpoint east of the apex line, the straight-down path
must hit the right mirror directly, requiring `e >= q*L`.
Together these inequalities exclude a central band of vertical
pairs. If both near endpoints lie strictly inside that band,
the nonperiodic trace cannot shadow a vertical periodic reference
for arbitrarily long prefixes with convergent entry headings.
The other periodic reference directions and geometries remain open.

## The reversed periodic approach and lower-right slope tests

The periodic split now retains the approach to the tip. Reverse
the closed block used on the old itinerary, then prepend the
reverse of the portion of the old flight up to the tip. This
gives a confined reverse ray from the tip with an eventually
periodic limiting tail. The split therefore supplies the
passing, reflecting, and reverse rays at the same point.

The construction also retains a collision before the flight
skipping the tip. When the right mirror ends below the far
mirror, an upper-right skip within the confined region would
lie on the extreme vertical line. The preceding or following
left reflection then violates confinement. The split point
can therefore only be a near endpoint or the lower-right tip,
also when the right mirror is shorter than the far height.
The vertical cutoff theorem now applies on either side of
that height comparison.

`ObtusePeriodicTipGeometry.lean` applies the left-contact
separation estimate in the angle range through 135 degrees.
At a lower-right split, the passing and reverse rays provide
the two directions along the same line. Normalize the
downward one to `(-s,-1)`. Its first left landing has horizontal
gap `(q-p)*L*s/(s-p)` from the lower-right tip. Comparing
with the uniform separation bound gives `1/(-p) <= s < q`.
The existing exact landing tests for the downward and reverse
branches then apply at that slope. These constraints reduce
the lower-right geometry without deciding every slope or
excluding the remaining near-tip configurations.

## Orientation and landing tests for the lower-right periodic split

Within the same angle range, the passing ray at a lower-right
periodic split heads downward. An upward passing ray would
reflect away from the left support and outside the right one.
It also misses the near mirror and cannot land on the far mirror
within the closed confinement region. The sign calculation uses
the existing angle bound at the left-normal slope, followed by
monotonicity on the admissible interval.

The three continuations therefore satisfy the joint passing,
reverse, and reflected landing tests at a common slope. If
both horizontal mirrors fail the reflected landing bounds, the
periodic split must occur at a near endpoint. If the reflected
ray also descends or stays level and the passing slope is
strictly beyond the left-normal threshold, both forward rays
first reach the left mirror and then a horizontal mirror.
A common horizontal receiver must span the calculated separation,
with equality allowed for endpoint landings in a limiting trace.

## Near-tip slope tests for periodic splits

A periodic split at a near endpoint crosses its horizontal
support transversely. The split point also lies strictly to
the right of the left support. A skipped point on the left
support would force both ends of the flight to lie on that
support. The near mirror is at the skipped height, the right
mirror is above the apex, and the far corner cannot be a
recorded bounce. Both ends would then be on the left mirror,
which a single limiting flight cannot do.

The passing, reflecting, and reverse rays at a near split
therefore obey the signed near-tip tests for landing, return
height, and endpoints. When the two reflected landing bounds
hold, these near-tip conditions apply to every periodic split.
The conditions are necessary and leave the singular and
uncountable recurrent-heading cases outside this argument.

## Periodic grazing and the far mirror span

The limiting period now retains the reflections preceding and
following a grazed tip. A flight along either tilted support
cannot join two distinct receivers in the confinement region.
A flight along the far horizontal support would leave the
region above the far height on the left-reflected side.
Consequently a grazed tip on the old periodic flight must be a
near endpoint. The grazing flight joins the tilted supports
horizontally at the near height.

Read forward and backward from the horizontal flight, both
tilted mirrors send the ray to the far horizontal mirror.
The required horizontal coordinates are
`p*H+(p*p-1)/(2*p)*(K-H)` and `q*H+(q*q-1)/(2*q)*(K-H)`.
Their separation is
`(q-p)*(H+(1+1/(p*q))/2*(K-H))`, at least `(q-p)*H`
in the obtuse range. This rules out the periodic graze whenever
the far mirror is shorter than the required separation.

When the remaining finite-heading limit comes arbitrarily close
to tips, compactness gives a confined limit with an exact tip
encounter and preserves the finite set of available headings.
The encounter can occur strictly within a flight or at one of
its recorded collisions. With the short far mirror bound, the
countable case therefore reduces to a periodic split or this
exact encounter. The deductions do not rule out either case
in every layout.

## Transverse tip encounters in the countable case

Window recurrence repeats any sufficiently close tip approach
arbitrarily late in the selected finite-heading trace. Taking
limits of the shifted traces then preserves two preceding
collisions, the exact endpoint encounter, and the finite set
of available headings.

A transverse contact at the beginning or end of the selected
flight is a recorded reflection at the tip. A transverse
contact strictly within the flight is a skipped tip. The
confinement geometry restricts that skipped tip to either near
endpoint or the lower-right endpoint.

For a tangent contact on a recorded mirror, the oblique
grazing geometry excludes either tilt. A horizontal tangent
reflection preserves the heading and can be removed. After
that removal, the neighboring flights still certify a graze
strictly between two reflections. The same width bound excludes
this case and the case of an already unrecorded graze. Thus a
short far mirror leaves a periodic split, a recorded transverse
tip hit, or a transverse skip at one of the three specified
endpoints in the countable recurrent-heading case.

## Bypass windows at a recorded tip

The short far-mirror bound rules out tangent recorded arrivals
after the first two flights. A tangent arrival would meet a
physical endpoint along its flight. The exact tip classification
and the width bound exclude such a grazing encounter.

A family of confined bypass traces can retain a limiting
incoming ray, its prior collisions, and the requirement that
the next receiver differs from the marked mirror. If the
marked tip is the first closed contact, the limiting bypass
cannot stop earlier. Its actual receiving contact is
transverse, and disjointness prevents it from landing at the
same time. The limiting bypass therefore skips the marked tip
and locates it at a near or lower-right endpoint. At a recorded
contact that fails the first-contact test, there is already an
earlier skip at one of those endpoints.

For a generic source in the normalized obtuse triangle,
arbitrarily small open slope windows that reach the bypass side
of a forbidden first tip force an escaping launch. The bypass can
be certified by an impact coordinate outside the closed segment
on the marked mirror's supporting line. This criterion retains
three or more prior contacts in the finite source prefix and
bounds the range of launch slopes. The remaining issue is whether
an arbitrary recorded tip limit supplies such windows.

## Obtaining open bypass windows from source rays

A finite clear reflection word persists on nearby source slopes.
The terminal ray depends continuously on the slope because its
unfolded time is the intersection time with the last mirror in
the word. Therefore a sequence of clear-prefix samples whose
transverse impact coordinates lie outside the marked segment
supplies open bypass windows.

An actual first-tip aim also supplies a one-sided bypass
interval. The previous clear word survives on both sides.
Unfold that word and write the impact coordinate on the target
segment as the endpoint coordinate plus elapsed time times the
change in source slope, divided by the support-crossing rate.
The rate keeps its sign near the aim. One side of the aim
therefore misses the closed segment. This argument applies
separately to each actual first-tip aim, so the preceding words
can be arbitrarily long and need not agree.

In the short far-mirror regime, a forbidden first contact
approximated by those actual first-tip aims forces a source
escape. In a trap, that contact must instead have a positive
separation from actual first-tip incoming states on the marked
mirror at bounded source slopes. The existence of other
recorded tip limits is still open.

## Earlier tips that block a proposed bypass

A clear reflection word has an open domain of source slopes.
At an accumulation slope, retain the clear portion of the word
and consider its next receiver. In the unfolded chart the
arrival time is bounded by the receiver's endpoint coordinates.
The support-crossing rate cannot vanish in the limit. The
product of this rate and the arrival time is a fixed nonzero
numerator for the word. Any earlier interior hit would persist
at the approaching slopes. Consequently a word that fails at
the boundary has an actual first tip before the intended word
is complete.

For an attempted endpoint bypass, this gives either an open
slope window with the original clear word and the specified
mirror missed, or a first tip at an intermediate slope and a
smaller reflection depth. The proposed slope can be chosen
near the explicit unfolded endpoint aim. If the physical
near-tip error is smaller than the last flight time, the
aim's difference from the original slope is bounded by
`(1+|u|)*error/(travel-error)`, where travel is the total
unfolded time to the measured landing. The estimate uses
the preservation of squared distance under unfolding.

The alternative retains the earlier endpoint as a physical
first tip. A complete escape argument still has to resolve the
case in which these earlier tips obstruct the desired bypasses.

## Uniform crossing and terminal ray stability

For a fixed arrangement satisfying the short-far bound, confined
traces whose squared speeds lie in a fixed interval [1,E] share a
positive crossing-rate bound on arrivals after two previous legs.
If the bound failed, a sequence of shifted traces would have a
confined limit with a tangent third arrival. The no-tangency theorem
rules out that limit. Reflection keeps the magnitude of this rate,
and unfolding preserves it in the chart of a finite word.

Two launches that follow a common nonempty word have a quantitative
terminal-state estimate. The change in final arrival time is bounded
by the original elapsed time times the slope change, times the
horizontal component of the unfolded mirror tangent, divided by a
lower bound on the new crossing rate. The displacement of both the
terminal position and direction is measured in physical coordinates.

For a nearby endpoint, the angular error in the open-bypass or
earlier-first-tip alternative can be multiplied by the entire elapsed
time before the final flight and still be bounded by (1+|u|) times
the physical endpoint error plus arbitrary positive slack. This
controls the terminal comparison after long common words when a
crossing-rate bound applies.

When the attempted bypass is blocked, the offending first-tip ray
follows a strict prefix of the reference word. Its incoming ray can
be compared in physical coordinates with the reference ray at that
same earlier checkpoint. The checkpoint time is no greater than the
time of the full reference word. With a lower bound on the reference
crossing rate and sufficiently small slope change, this gives a
bound in terms of the original total time times the slope bracket.
The bound holds regardless of where the shorter prefix ends.

For bypass attempts converging to a launch slope outside every finite
endpoint-slope list, any sequence of earlier first-tip obstructions
has depth tending to infinity. Each fixed initial depth is protected
by an open interval around the reference slope because its endpoint
list is finite. The remaining global step is to use this control to
rule out repeated deflection to admissible earlier tips or turn one
of those deflections into a reflecting-tip escape from the source.

## Classifying paired limits of obstruction flights

The obstruction estimate also has a uniform bound in the product
metric. For bounded source slopes and mirror lengths, a positive
crossing-rate lower bound makes the position error at the earlier
checkpoint at most a fixed constant times the total reference
time times the slope error. The heading error is at most the
slope error. The constants do not depend on either word.

For a pair of bounded-speed confined trace families with vanishing
differences of origin and heading at the marked collision, a
compact subsequence gives a common incoming ray. The limiting
traces preserve the specified next receiving mirrors and the
exact landing of the family that strikes the obstructing tip.
The proof retains the two preceding collisions on both sides.

In the short-far layout, both next arrivals are transverse.
If the limiting arrival times coincide, disjointness forces
the same receiving mirror and the same reflected ray. If the
times differ, the later flight passes through the earlier contact.
The earlier contact therefore has to be one of the two near
tips or the lower-right tip. This conclusion applies when either
the reference family or the obstructed family arrives first.
It gives a restriction on the limiting obstructions, with the
global recurrence or escape argument still to be proved.

## Ordering two admissible contacts on an obstructed flight

A single incoming line through two distinct allowed tips must
join one of the near endpoints to the lower-right endpoint.
Its slope is therefore one of two explicitly determined values.
If the supporting reflections have finitely many orientations
and the reference launch is vertex-free, neither line can occur
as the limit of headings along that launch. Unfolding would
connect two physical endpoints at distinct times in its source
direction. Finiteness keeps the limiting heading in the same
reflection orbit.

A bounded-speed family of marked endpoint hits retains its
reflecting arrival and its passing continuation in the limit
when each sample has a confined passing branch. For actual first
endpoints under the generic trapping assumptions, the two
branches are available from the first-tip continuation theorem.
The joined flight passes the second tip without crossing an
interior mirror point before its next reflection. With two
allowed contacts, the resulting leg must run between the far
mirror and the left mirror below the apex. Downward travel
meets a near tip before the lower-right tip, and upward travel
meets the lower-right tip before a near tip.

These restrictions rule out two distinct admissible contacts
on the same limiting flight in the finite-orientation,
vertex-free case. They leave the single-tip obstruction case
and the recurrence of the connecting directions in general
infinite-orientation families to be resolved.

## Physical connector tests and consecutive skips

Write a near endpoint as (e,H), the lower-right tip as (qL,L),
and m = (e-qL)/(H-L). A two-tip flight between the far mirror
and the left mirror below the apex requires p<m<q. Its far
intersection is (qL+m(K-L),K). Its left intersection is (pY,Y)
with Y = (q-m)L/(p-m) < 0. Both intersections must lie on the
physical segments. This gives two explicit geometric tests for
the possible near endpoints. If both candidates reach the far
mirror, its width is at least (K-L)/(H-L) times the near width.

A reflection between two passages through the same point
forces the incoming and outgoing headings to be normal to its
mirror. Three consecutive passages therefore require distinct
parallel mirrors at the intervening reflections. The only
parallel pair in the normalized layout is the horizontal pair,
and the middle leg between them is strictly above the near
height before its arrival and after its departure. None of the
allowed tips can be passed on three consecutive legs. This
leaves returns separated by intervening reflections open.

## Bounded return gaps to a fixed tip

Unfold the finite word between two passages through the same
physical point. The return becomes a straight segment from that
point to a reflected copy. Its elapsed time is positive. For
unit speed, each word therefore determines at most one return
heading. A bound on the number of reflections gives finitely many
candidate headings even if the layout has infinitely many
unfolding orientations.

At marked passages with a transverse departure, the mirror label,
the fixed tip and the incoming heading determine the preceding
collision position. Infinitely many marked passages with a
bounded-length later return therefore repeat a collision state
and label. This works even if the marked passages are separated
by arbitrarily many other visits. Replaying the closed block
gives periodic passing and reverse approaches to the same tip.
If the marked reflected branches are also confined, this gives a
periodic tip split. In its absence the gaps between successive
marked visits to that tip tend to infinity.

The finite candidate set also contains limits of headings from
approximate bounded returns. Compactness retains a single word
along a subsequence and preserves its unfolded connection when
the two sampled points approach the tip. The elapsed time must
stay bounded above and away from zero. On a unit-speed limiting
trace with disjoint mirrors, one full intervening flight supplies
the lower bound, and enclosing the segments supplies an upper
bound on each flight. These results leave the unbounded-gap
case and the remaining periodic split tests open.

## Exact three-way continuations at actual first tips

At a fixed tip, the normalized slopes admitting a passing
branch, a reflected branch and a backward branch in a closed
region form a compact set on each bounded closed interval.
Outside a countable explicit set of slopes, every such triple
has no later endpoint contact and no eventually periodic
itinerary. The statement does not require finite unfolding
orientations. An uncountable family of confined triples thus
contains uncountably many triples whose witness trajectories
obey both physical first-contact rules.

At an actual first endpoint, the backward ray follows the
reverse of the clear route to the source. Its last clear flight
is joined at the off-mirror source to the first flight of the
opposite launch. If that launch is ordinarily trapped, the
backward ray has an infinite ordinary trajectory. For a regular
first-tip source its exact backward trajectory is also
aperiodic and has no later endpoint contact.

With the obtuse trapping assumptions, this supplies first-tip
hits of arbitrarily large depth in each launch interval with
three exact aperiodic paths in the same obtuse confinement
region. The exact backward trajectory agrees with the reversed
incoming prefix through its last recorded collision before the
source. After crossing the source it agrees with the opposite
launch, which is confined by the same trapping assumption.

The existing lower-right route cutoffs now apply to these exact
backward paths. Under the cutoffs, each launch interval contains
arbitrarily late actual near-tip hits with exact confined
triples. One of the two near endpoints accounts for such hits
densely on a subinterval, simultaneously at every finite
reflection-depth cutoff. Excluding those three-way trajectories
or the remaining parameter cases is still required for escape.

## Distinct incoming headings at the selected near tip

Every open rectangle contains a source outside both the exceptional
first-tip lines and the proper quadratic curves from tip returns.
For sources outside the return curves, reaching the same first tip
with the same directed heading forces the same launch slope. Under
the route cutoffs, the dense near-tip family therefore gives sequences
of strictly increasing launch slopes approaching any right boundary
of a subinterval of the selected interval. The arrivals reach the
same tip at growing depths, have pairwise distinct incoming headings,
and retain their three exact aperiodic continuations. This gives an
infinite incoming-heading set at that tip. The size of the set of
heading limits is still undetermined by this argument.

## Confined limits of distinct arrivals at a fixed tip

The incoming velocity of an actual first-tip ray has the same squared
speed as the source launch. A bounded interval of launch slopes therefore
gives a convergent subsequence of incoming velocities, with nonzero limit.
In a closed confinement region, all three limiting continuations remain
confined. In every subinterval with dense arbitrarily deep first-tip triples,
the launch slopes can converge to its upper endpoint while the incoming
velocities converge at the fixed tip. The sample paths keep their distinct
incoming headings and all three exact aperiodic continuations. The limiting
paths satisfy the closed-flight confinement conditions, which permit later
endpoint contacts or grazing. Confinement alone leaves the exact limiting
itineraries and the escape conclusion open.

## A common incoming direction when the limit headings are countable

`MirrorCountableHeadingLimits.lean` records joint limits of launch slopes
and incoming unit headings at a fixed tip. To be a joint limit, the pair
must be approximable by actual first arrivals at every reflection-depth
cutoff. Normalizing by the launch speed removes redundant changes in
velocity magnitude. The joint limit relation is closed, and every heading
in it has all three confined continuations in the closed-flight model.

Inside a launch interval with dense late first-tip triples, this relation
covers each smaller closed subinterval. If the limiting headings there
are countable, the Baire category theorem gives one heading that is a
joint limit at every point of some open launch interval. Equivalently,
arbitrarily deep first-tip triples approximate that same heading together
with any launch slope in the interval, to any positive tolerance. This
common-heading constraint applies only to the countable case. Whether
the mirror geometry permits such a common heading remains open.

## Exact trajectories when the limit headings are uncountable

`MirrorCountableHeadingLimits.lean` also shows that only countably many
unit headings can prevent the three confined limit branches from being
transverse, clear of later tip contacts, and aperiodic. The exceptional
set includes vertical headings and both directed unit representatives of
each slope excluded by unfolded endpoint connections, mirror tangencies,
or periodic translation words. In any uncountable projection of the joint
limit relation at a fixed tip, uncountably many headings therefore admit
all three exact aperiodic continuations. The countable case instead
forces a common incoming direction over an open launch interval. To
obtain escape, the geometry still has to rule out both possibilities
under the trapping assumption.

## Far-mirror extent required by rising near-tip paths

`ObtuseNearAboveExcursions.lean` gives a quantitative bound on the
eastward displacement of a rising branch from a near tip. The branch
reaches the far mirror directly or after one reflection on the right
tilt. If the tilt has slope at least one, a lower bound on horizontal
displacement per unit rise is preserved by this reflection whenever
that bound is at most `(q*q-1)/(2*q)`. An exact branch needs strictly
more far extent than the displacement bound because its landing is
in the interior of the far segment.

When the far mirror's east endpoint is at or west of the near tip,
every exact triple at the tip must arrive upward and westward. A
downward arrival would produce an upward eastward or vertical
continuation, which needs a far landing outside the reflecting interior.
The joint limit relation inherits the westward bound. A separate
horizontal route to the far mirror excludes horizontal limiting
headings as well, so all such limits still point strictly upward.

## Excluding the east near tip using the bottom of the right mirror

`ObtuseNearDirectRightPair.lean` traces the backward branch of the
remaining upward-westward arrivals at the east near tip. With a
shallow left mirror and a tip at or east of the apex line, the branch
must first hit the right tilt strictly above its bottom. If `u` is its
horizontal speed divided by its downward speed, `L` is the bottom of
the right tilt, `g = q*H-e`, and `h = K-H`, this gives
`q*L-e < (H-L)*u`. The short east extent of the far mirror also gives
`(2*q*g+h*(q*q-1))*u < 2*g+2*q*h`. For `q*u > 1` the latter follows
from the exact far landing after the right reflection. For `q*u <= 1`
it is automatic.

When these bounds are incompatible, no exact triple is possible at the
east near tip. The cutoff is equivalently an upper bound on `H-L`, so it
can be checked directly from the segment geometry. Together with the
existing lower-right route cutoffs, a regular hypothetical trap then
forces arbitrarily deep exact first arrivals at the west near tip in
every open launch interval. This leaves the west tip in this layout
range and other layout ranges to analyze.

## Escape when all three tip routes are excluded

For the west near tip under the short far-mirror condition, an exact
arrival also points upward and westward. Its backward branch must land
above the bottom `L` of the right tilt when `p*L` lies west of the tip.
A first hit on the shallow left tilt would leave the branch too low
to reach the right mirror. If `u` is the normalized horizontal speed
and `w` the west tip abscissa, the backward branch needs
`q*L-w < (H-L)*u`.

The upward branch hits the far mirror either directly or after the
left tilt. The direct route requires `(K-H)*u <= w-p*K`. In the
left-reflected route, unfolding the landing and using the far east
extent gives `((1-p*p)*(K-H)+2*p*(w-p*H))*u <= -2*p*(K-H)+2*(w-p*H)`.
If the coefficient in the second bound is positive and both bounds
conflict with the backward branch's strict lower bound, the west
near tip is excluded. Combining the west, east, and lower-right
cutoffs proves `reflecting_escape_under_three_tip_route_cutoffs`,
an escape under the original reflecting-tip rule for every regular
source in this range of layouts. This proof does not assume finite
reflected directions. The other layouts and exceptional sources
remain outside this theorem.

The four segments in `threeTipCutoffMirrors` show that the range is
nonempty. Lean checks the geometry and cutoffs for these endpoints.

| Mirror | Start | End |
| --- | --- | --- |
| Left tilt | (1/10, -1/5) | (-3/4, 3/2) |
| Right tilt | (27/10, 9/10) | (21/5, 7/5) |
| Near horizontal | (-1/10, 1) | (2, 1) |
| Far horizontal | (-9/10, 2) | (-1/10, 2) |

`three_tip_cutoff_example_escapes` applies the proof at every regular
source in this example's exterior triangle, and a second theorem
verifies that such sources and escaping launches exist.

For the concrete layout, `three_tip_cutoff_example_escapes_from_every_source`
also proves escape at every interior source directly. When `x <= 5/2`,
launch `(1/2,-1)`. The ray stays on the inside of the left support and
crosses the right support below the segment. When `x > 5/2`, launch
`(-3,-1)`. The ray hits the left tilt and then the near mirror in their
interiors, then crosses the right support below the segment. The
direct clearance argument is available separately as
`downward_escape_below_right_mirror`.

This example has an infinite direction orbit under reflection words.
The reflection sequence near, left sends a velocity `(x,y)` to
`((-3*x+4*y)/5,(-4*x-3*y)/5)`. Starting from `(1,0)`, the first coordinate
at step `k` has denominator `5^k` in lowest terms. The numerator modulo
five alternates between two nonzero residues, so the directions are
pairwise different.

## All-source escape for the parallel-descent cutoff family

The example's two routes extend to a family of layouts in
`reflecting_escape_under_parallel_descent_cutoffs`. Write `L` for the
height of the bottom of the right mirror and `r` for the ratio of
horizontal to vertical velocity after the left mirror reflects the
downward launch parallel to the right support.

For a source with `x <= p*H+(q-p)*L`, the launch parallel to the left
support crosses the right support below the right segment. For a source
farther east, the launch parallel to the right support reaches the left
support between heights zero and `H-L`. If the crossing lies outside
the left segment, the ray escapes directly. Otherwise it reflects and
reaches the near mirror between abscissas `p*(H-L)+r*L` and `r*H`.
When the near segment covers that range, `r >= -p`, and
`2*r*H <= (q+r)*L`, the outgoing ray from the near reflection clears
both tilts and both caps.

These inequalities give an escape at every interior source under the
reflecting-tip rule. The far horizontal segment can have any horizontal
span, and the proof uses the actual directions and hit times of the two
routes. When `L >= H`, every interior source already escapes along the
launch parallel to the left support.

## Far-endpoint clearance in place of near coverage

`reflecting_escape_under_far_descent_cutoffs` keeps the right-bottom
clearance for a ray reflected at the near mirror and replaces the
near-mirror coverage condition by a bound on the far east endpoint
`F`: `F+r*K < (q+r)*L`. When the left rebound passes the near mirror
and reaches the far mirror, this bound prevents every subsequent
downward ray of ratio `r` from hitting the right segment. The ray also
stays inside the left support. Any near reflection starts another
upward flight inside the wedge, and each return to the far mirror
advances east by `2*r*(K-H)`. The far segment has a finite east
endpoint, so this run must end in escape.

The result applies to all interior sources and imposes no near-mirror
span or alignment condition. The checked `farDescentMirrors` example
uses the same two tilted mirrors as `threeTipCutoffMirrors`, a near
segment from `(17/10,1)` to `(19/10,1)`, and a far segment from
`(3/2,6/5)` to `(11/5,6/5)`. Its near segment is east of the rising
landing range. Lean verifies disjointness and an escaping launch for
every interior source.

## Horizontal westward escape for shallow left tilts

When `p < 0` and `3*p*p <= 1`, a horizontal westward ray reflects from
the left tilt with upward velocity ratio `r = (1-p*p)/(-2*p)`. In an
obtuse wedge this ratio satisfies `-p <= r <= q`. The ray escapes
directly if it misses the left segment. Otherwise the near and far
clearance argument applies to the rebound with this smaller ratio.
If both right-bottom clearance inequalities hold at this `r`, the
single direction `(-1,0)` escapes from every interior source.

The horizontal probe's upward ratio is strictly smaller than the
right-parallel probe's. The checked `horizontalWestMirrors` example
has disjoint mirrors and far east endpoint `8/5` at height `2`. Its
far endpoint fails the right-parallel clearance inequality, while
Lean verifies a horizontal westward escape for every interior source.

## Aiming the left reflection over a wider slope range

The same clearance proof also works with an aimed launch. Choose an
upward rebound ratio `r` and launch with the reflection of `(r,1)`
in the left support. Reflection is an involution, so a hit on the
left segment produces `(r,1)`. The launch is nonrising when `r` is
at least the horizontal-west rebound ratio. When `r` is at most the
right-parallel rebound ratio, the launch stays inside the right
support until it meets or misses the left segment. A miss escapes
directly, while a hit starts the upward route with the chosen ratio.

`minimal_aimed_left_escape_under_far_extent` chooses the larger of
`-p` and the horizontal-west rebound ratio. The `-p` bound keeps every
subsequent downward ray inside the left support. This gives a single
escaping launch direction for every interior source when the chosen
ratio is within the right-parallel bound and satisfies the near and
far clearance inequalities, even for some left tilts too steep for
the horizontal-west criterion.

The checked `aimedLeftMirrors` example has `p = -4/5`, `q = 3/2`,
`H = 1`, and `K = 2`. It fails the horizontal shallow-tilt criterion
and the earlier right-parallel far-endpoint bound. Lean verifies
disjointness and proves that launch `(-236/205,-23/41)` escapes from
every interior source in this layout.

## Escape after a right-tilt reflection

For some layouts an aimed ray can hit the right tilt and still escape.
Write `r` for the upward ratio after the first left reflection. A
subsequent downward ray with that ratio reflects from the right tilt
with upward ratio `s = ((q*q-1)*r-2*q)/(2*q*r+q*q-1)`. Under the angle
conditions of `aimed_left_escape_via_right_rebound`, this reflected
direction stays inside both tilted supports. At height `Y` its crossing
is at least `q*L+s*(Y-L)`, where `L` is the bottom of the right tilt.
If the east endpoints of both horizontal segments lie strictly west of
their corresponding bounds, this right reflection clears both of them.

The aimed launch escapes from every interior source within these
cutoffs. It can miss the left mirror, leave after a finite run between
the caps, or take the right-tilt exit. The cap-run proof uses the same
positive eastward displacement on each far-to-far round trip. For
`rightExitExampleMirrors`, Lean checks disjointness, verifies that both
of the earlier below-right clearance tests fail at the chosen ratio,
and proves all-source escape anyway. At source `(0,9/100)` the exact
certificate checks an escape with three interior reflections.

## Escape after the right and far mirrors both reflect

`aimed_left_escape_via_right_and_far_rebounds` permits the right
reflection to reach the far mirror. Let `s` be its upward ratio,
`L` and `T` the bottom and top of the right segment, and `K` the far
height. A hit on the right mirror at height `z` sends the ray to the
far support at `q*z+s*(K-z)`. On the way back down, the ray crosses
the right support at height `((q-s)*z+2*s*K)/(q+s)`. This height is
smallest at `z = L` because `s < q`. If that minimum exceeds `T`,
the return misses the right segment. When `s >= -p`, it also stays
inside the left support. The eastward drift on the far round trip
preserves the near-mirror clearance.

The checked `farReturnExampleMirrors` layout has `p = -2/5`, `q = 4`,
`H = 1`, and `K = 5/2`. Its far endpoint exceeds the earlier bound
that required the right reflection to clear both horizontal mirrors.
Lean checks disjointness and escape from every interior source with
the fixed launch `(-227/116,-14/29)`. A rational certificate verifies
four interior reflections before escape from `(19/5,99/100)`.

## Several returns to the right mirror

`right_far_round_trip_cutoffs` checks a finite number of right–far
round trips. Starting with the bottom of the right segment as the
first lower bound, it updates the upward ratio after each right
reflection and updates the minimum height of the next right-support
crossing. For an upward ratio `s` and current lower bound `L`, that
next bound is `((q-s)*L+2*s*K)/(q+s)`. The near mirror must be clear
on each round trip and the updated slope must preserve clearance from
the left tilt. When the final lower bound exceeds the right segment's
top, the ray escapes. The far segment may also be missed at any step,
which gives an earlier escape.

`aimed_left_escape_via_bounded_right_far_run` applies this finite test
to a single launch direction at every interior source. A disjoint
example with `p = -1/5`, `q = 8`, `H = 1`, and `K = 2` passes the
two-round test even though its first lower bound is below the right
top. Lean verifies all-source escape in that layout, and a rational
certificate verifies a six-reflection escape from `(77/10,99/100)`.

## Eastward exit after a sequence of right–far returns

`right_far_round_trip_test` uses the same height and slope recurrence
with a choice of terminal test. In the eastward exit version, the
last reflection can still occur on the right segment. Its crossings
of the horizontal supports must lie east of both segments, so it
escapes without needing another downward continuation.

Each right reflection in the continuing slope range `0 < r <= q`
lowers the slope ratio by at least `2*q/(3*q*q-1)`. As long as the
outgoing slope ratio must be at least `-p`, this gives a finite bound
on the number of continuing rounds, independent of the exit test.

The checked `farThenEastExampleMirrors` layout extends the right
and far segments of `farReturnExampleMirrors`. It fails the tests
that require a right crossing above the segment for every possible
number of rounds. It passes the eastward terminal test after one
far return, and Lean proves escape from every interior source with
the same fixed direction. At `(19/5,99/100)` the exact certificate
checks five interior reflections before escape.

## Paired tip continuations from local finite heading sets

`ObtuseLocalHeadingBudgets.lean` transfers finiteness of the actual
collision headings to clear prefixes. Finite recurrent headings at
bounded-gap section visits also suffice. Outside the countable set
of launch slopes that fail to distinguish two linear actions, a
finite physical heading set bounds the orientations of clear prefixes
by one finite list of mirror words. Each list-length bound describes
a closed set of launch slopes because a clear finite prefix persists
under small slope changes. If the finite-heading launches in an
interval form a nonmeagre set, one list works on a whole open
subinterval.

`ObtuseLocalPairedBranches.lean` samples actual first-tip launches in
that subinterval. A subsequence keeps the endpoint and the prefix
orientation fixed while the launch slope converges. The reflected
branch, the branch passing through the tip, and their common approach
retain confinement. The limiting heading unfolds exactly to the
chosen source slope even if the supporting reflections generate
infinitely many orientations. A vertex-free and translation-avoiding
slope makes both outgoing branches exact and aperiodic. For the
obtuse geometry the selected tip lies on the lower horizontal mirror
or is the lower endpoint of the right tilted mirror.

If the permitted pairs can be excluded in a trapped interval,
infinitely many clear reflection headings are necessary on a residual
set of its launch directions. The argument does not yet exclude all
such pairs or all traces with infinitely many recurrent headings.

## Geometry of the eastward pair at the rightmost lower endpoint

`ObtuseNearDirectRightPair.lean` compares the passing and reflected
continuations from the rightmost lower horizontal endpoint.
For a shallow left tilt and a steep right tilt in the obtuse
normalization, the eastward downward branch of a confined pair
first meets the right tilt. The upward branch first meets either
the right tilt or the far horizontal mirror.

When both branches meet the right tilt directly, their next
contacts must be on the far mirror. The landings lie on opposite
sides of `eastLanding q H K`, a fixed coordinate independent of
the endpoint and the arrival angle. The proof unfolds the two
rebound lines to the same reflected image of the endpoint and
also gives a lower bound on the required far width. When the
right tilt is short enough for the existing near-horizontal
exclusion, the width bound becomes independent of the angle.

When the upward branch meets the far mirror first, its return
misses the lower segment and reaches the right tilt. With `L`
and `Z` the lowest and highest heights of the right tilt, and
`e` the horizontal coordinate of the lower endpoint, both hits
require `2*(K-H)*(q*L-e) <= (q*H-e)*(Z-L)`. The proof eliminates
the common launch slope from the two right-tilt landing equations.
Together the two route tests exclude eastward transverse pairs
from the rightmost lower endpoint whenever both layout checks fail.
Other endpoint and direction cases still require proof.

## Geometry of the westward pair at the leftmost lower endpoint

The same unfolding calculation in `ObtuseNearDirectRightPair.lean`
applies when both paths first hit the left tilt and then land on
the far mirror. The landings straddle `eastLanding p H K`, the
landing coordinate for a horizontal westward probe after reflection
at the left support. Their separation requires
`(K-H)*(1+p*p)^2 <= 2*p*p*u*width` for headings `(-u,1)` and
`(-u,-1)`, where `width` is the span of the far mirror.

For a leftmost lower endpoint at or west of the apex's vertical
line, and with `-p*u > 1`, both routes are covered by
`westward_near_tip_pair_requires_far_coverage_or_left_span`.
The downward path first hits the left tilt above the apex.
If the upward path also hits the left tilt first, the downward
rebound clears the near mirror to the west, and both must reach
the far mirror. If the upward path first hits the far mirror,
it misses the near mirror on descent and hits the left tilt.
Writing `L` and `Z` for the bottom and top heights of the left
mirror, the two left landings then require
`2*(K-H)*(e-p*L) <= (e-p*H)*(Z-L)`. This layout test follows
by eliminating the shared slope from the two landing equations.

These conditions exclude this paired departure when both layout
tests fail. Westward angles with `-p*u <= 1`, endpoints farther
east, and general nonrepeating angular families still need a
separate argument.

## Exact finite checks for angular gaps

`ObtuseBackwardCandidateExample.lean` supplies a surviving
lower-right test candidate in a layout where the two horizontal
probes escape only after three and eight reflections. The
candidate at ratio one satisfies the finite angle inequalities.
Its pass-through, reverse, and reflected continuations escape
after 25, 12, and 23 reflections respectively. The rational
checker rejects skipped endpoints and supporting-line
coincidences during replay. Its terminal flight misses every
closed segment, so any proposed limiting path must follow the
same finite trace and cannot continue beyond it. Closedness
of the confined direction set gives an open interval about
ratio one in which the reverse branch is excluded. This
argument gives existence without a numerical radius.
`RationalRegularInterval.lean` also assigns a common failing
inequality to every forbidden contact throughout a rational
interval. It checks the selected hits for endpoint clearance
and all unfolded mirrors for transversality. The resulting
certificate excludes every real ratio in the closed interval
`[19/20, 1049/1000]`. The same twelve-reflection reverse
word escapes throughout that interval.

`ObtuseBackwardNormalizedBranches.lean` retains all three confined
paths in the lower-right alternative and puts them at unit vertical
speed. The near-tip alternative has a horizontal pair or three rays
drawn from two vertical charts. This states what an angle exclusion
must establish under the hypotheses of the existing tip reduction.
A single escaping continuation rules out a given triple.

`MirrorConfinedPrefixBounds.lean` proves a uniform finite test on a
compact slope set, for continuous branch directions with energy
bounded above and away from zero in the chosen normalization. If
arbitrarily long simultaneous prefixes exist somewhere in the set,
a subsequence converges to one angle with every branch confined
forever. Thus when all triples are excluded, a finite prefix depth
suffices for that compact slope set. The required depth can depend on
the layout and the chosen angle set. The prefix recurrence uses every
first contact that can occur under the limiting-leg definition.

`RationalEscapeCover.lean` checks a chain of overlapping closed
interval certificates and allows the escaping continuation to change
between intervals. For the rational example, the certificates in
`ObtuseBackwardCandidateCover.lean` rule out lower-right confinement
over `[2/5, 23/50)` and `[19/40, 33/10)`. The reverse ray escapes
without a reflection for ratios above `23/10` and below `33/10`.
The lower-right angle interval between the two covered pieces still
needs a certificate, and the near-tip alternatives and arbitrary
layouts remain outside this example-specific result.

`RationalTipChoiceExclusions.lean` handles an event slope omitted
by the regular interval checks. Its pass-through branch reaches a tip
after six interior reflections. When the limiting path skips the tip,
there are no further contacts. When it reflects at the tip, the next
flight is clear. The bounded rational checker enumerates all allowed
first contacts up to the first transverse interior hit. Its soundness
proof rules out a confined prefix under the original definitions.

`ObtuseAngularEventCuts.lean` gives the event slopes for the finite
survival problem. In segment coordinates, an affine guard has either a
vertical sign change or a cut that is affine in the slope. Between event
angles the cut order is constant. Any starting position in one slice
can be replaced by a cut or a midpoint of two cuts in the other slice,
while preserving every sign and keeping the point on the segment.

The resulting certificate checks a single angle for a whole open cell.
At that angle, each candidate word needs only finitely many positions.
A prefix catalogue can omit any child whose local samples all fail,
so the event calculation uses only the listed reachable prefixes.
`RationalTransparentTrace.lean` proves that exact rational replay
accepts precisely the words following ordinary first hits on disjoint
segments. The rational reference-tree theorem connects these Boolean
checks to exclusion from the closed finite-depth survival projection.
In `CapSliceDiagnostics.lean`, ten exact rational slopes were tested
on each horizontal mirror of one near-closed layout. At each tested
slope an initial position realizes a physical word of length 28.
These tests leave every sampled slope in the depth-28 survival
projection. The requirement of dense angular gaps for every allowed
layout still needs a proof.

For the normalized four-mirror layout with all segments in the closed
wedge, `ObtuseBoundaryCrossings.lean` shows that an infinite boundary
orbit must revisit both inclined mirrors and cross the vertical axis
through the apex in both directions arbitrarily late. The square's
vertical walls rule out a vertical physical heading for the chosen
unfolded direction. A horizontal-only tail would then drift without
bound, and the inward tilt reflection law bounds a run confined to
one inclined mirror. These constraints still allow a trajectory that
crosses indefinitely.

`ObtuseTiltBudgetBounceBound.lean` bounds the number of bounces in
any span of such a boundary orbit that omits either inclined mirror.
There is a uniform bound on the inclined hits within the span. Once
its entry velocity is fixed, the inclined-hit bound gives a finite
list of possible velocities independent of the horizontal-hit count.
Horizontal drift then bounds each cap-only run. The bounce bound
may vary with the entry velocity, so it does not bound the length of
the whole infinite orbit.

`ObtuseCapEndpointAlignment.lean` gives a direction-independent cap-run
bound after inward tilted hits when neither near-mirror endpoint is
vertically aligned with any point of either tilted segment. Otherwise,
the long-run estimate in `ObtuseReflectingHorizontalAlignment.lean`
requires an upward departure below the near mirror and an inverse-length
bound on horizontal distance to a near endpoint. This identifies a
geometric obstruction to a uniform bounce bound across all angles.

`ObtuseAxisReturnMap.lean` gives the exact return law for a physical
route with endpoints on the vertical axis. Its word determines the
exit velocity and the signed moment at the exit. Therefore the entry
state and the word determine an axis return uniquely when the exit
velocity is nonvertical. For two routes sharing a word, the difference
in entry slopes contributes to the exit-height difference in proportion
to the second ray's positive travel time. This gives a quantitative
bound on the angular width of a shared long return word. Each of these
results concerns a shared word. The question of infinitely many
successive words remains open.

## Limits of escapes with a fixed bounce budget

`MirrorBoundedEscapeLimits.lean` checks what happens when the mirror
angles, endpoints, source, and launch angle vary continuously. At a
trapped limiting launch, an escape with at most B reflections can
accumulate only at one of finitely many slopes. The list includes aims
at unfolded endpoints and directions parallel to unfolded copies of
mirrors, using words of length at most B. Away from the list, the first
B+1 physical reflections persist under perturbation, so no shorter
escape can appear under either tip convention.

The exclusion is uniform on a compact interval after removing arbitrarily
small neighborhoods of those critical slopes. This controls escapes
with a fixed bounce budget. It still allows escape depths to grow
without bound along a family approaching a trapped layout.

## Escape is stable when mirror angles vary

`MirrorAnglePerturbation.lean` proves that a vertex-free escape from a
finite-orientation configuration persists in a continuous family of
configurations. The endpoints can vary in both coordinates, so the
supporting lines and their angles may change. The same launch direction
works nearby, and the proof preserves the finite reflection word.

At each first hit the contact time stays positive and the hit position
stays in the interior of the target. Each competing contact stays
behind the origin, outside its segment, or later than the target.
The mirror just left is handled separately because its contact time
stays exactly zero. The unobstructed final flight persists as well.
The argument gives escape under both tip conventions.

The fixed-frame construction applies to arbitrary finite disjoint mirror
families, including mirrors with the same supporting line. The local
validity theorem in `MirrorLayoutValidity.lean` preserves disjointness
and keeps the source clear of every segment.

## Dense escape with a parallel pair preserved

`MirrorRationalAngles.lean` proves finiteness for mirrors whose angles
are rational multiples of pi. With a common denominator, each word of
reflections has an orientation in one finite angular grid, with two
possible signs for the determinant.

`MirrorRationalAngleDensity.lean` proves that every valid layout in a
family with fixed starts and lengths and shared angle parameters is in
the closure of the interior of valid layouts admitting a simultaneous
escape under both tip conventions. The openness comes from persistence
of a transverse escape. Density comes from rational angle approximation.

`MirrorParallelAngleLayout.lean` represents an arbitrary layout with
a designated parallel pair in such a family. The designated mirrors
use the same angle, with a whole pi offset for opposite directed
tangents. The resulting theorem `parallel_pair_escape_approximation`
gives arbitrarily close escaping layouts with the pair preserved.
A possible exceptional layout with infinite direction orbits still
requires a proof at its exact angles.

## Escape for a finite set of reflected orientations

For a finite family of pairwise disjoint mirror segments with distinct
supporting lines, suppose one support is horizontal and the reflection
words generate only finitely many linear orientations. From every source
off the mirrors, there is a nonzero ray that escapes under both the
reflecting-tip and the transparent-tip conventions.

Enclose the mirrors and source in a square. Its sides preserve the
finiteness assumption. Choose a heading that avoids vertex-to-vertex
connections and periodic mirror itineraries in the unfolded arena. In
any one collision chart, all regular trajectories agree on whether they
reach the square boundary. The two directions through a free point
assign the same behavior whenever both first contacts lie in mirror
interiors. At least one is interior, because two tip contacts would
make a vertex-to-vertex connection. Local stability makes the resulting
behavior constant along clear line segments and hence throughout the
polygonally connected free space. Near the square boundary one can
reach that boundary, so one of the two directions through the fixed
source also reaches it. The resulting escape avoids tips, making the
same ray valid under both conventions.

Lean verifies `escape_both_of_finite_enclosing_orientations` and
`escape_both_of_finite_orientations_with_horizontal_support` in
`MirrorFiniteEscape.lean`. The axiom audit includes both declarations.
The enclosing-square argument also underlies the unrestricted finite-direction result above.

The companion theorem `finite_orientations_of_one_finite_direction_orbit`
shows that a finite algebraic orbit of any nonzero direction suffices
for finiteness of the linear reflection maps. A reflected vector and
the determinant sign determine the orthogonal map. In the complementary
case, all nonzero directions have infinite algebraic orbits. Whether
some physical launch escapes in that case remains open.

## Heading growth and exact-angle returns

With two horizontal mirrors and two tilted mirrors, the heading count
through depth B has a quadratic upper bound. If the tilt rotations
satisfy U^M = V^r with M positive, `related_rotations_linear_direction_list`
reduces this to 2 M (2 (B + |r| B) + 1). The reduction uses the remainder
of the first rotation exponent modulo M and adds its quotient times r
to the second exponent.

The rotation exponents count tilted hits with alternating signs. If
there is no integer relation between the rotations, an even-length
physical reflection word returning to its initial heading must balance
the odd- and even-position hits on each tilt. This result is verified
in `even_same_heading_word_has_balanced_tilt_hits`.

In any open interval of launch slopes, one can pick a vertex-free,
period-free slope that distinguishes all distinct unfolding orientations.
Along its physical path, a nonempty same-heading block has even length.
With independent tilt rotations it also has balanced tilt counts, and
the two collision positions differ. The proof in
`MirrorGenericHeadingReturns.lean` uses ordinary hits recovered from
closed contacts using vertex avoidance. Infinitely many returns to the
same heading at different positions remain possible under these results.

## No interior wall-access boundary in a generic heading

In any open slope interval one can choose a line that is vertex-free
in both directions and excludes eventually repeating itineraries for
all physical headings in its reflection orbit. The extra excluded
slopes come from unfolding the existing periodic direction list and
the vertical physical direction by all finite reflection words.

An interior wall-access boundary station cannot follow regular
collisions forever. That would give a periodic sequence of exact
boundary stations. All of those stations are on original mirrors,
and one period would give a repeating itinerary in the original
layout, contrary to the generic choice of heading. Thus the forward
and the backward boundary paths must each reach a tip in finite time.
In a common unfolding, those two tips lie on opposite sides of the
starting station on the same directed line. Their positive-time
connection contradicts the vertex-free direction condition.

Consequently, all regular orbits starting in any one collision chart
agree on whether they visit a wall. Between two stations with opposite
behavior, the supremum of one class and density of regular collision
states would otherwise give an interior boundary station.

## Finite wall access region and its collision boundary

For a fixed heading and its opposite with vertex-free unfolding,
regular two-sided orbits with a wall visit have wall visits
arbitrarily far back. Reversing a collision station negates the
unfolded heading and gives another regular orbit. The finite wall
return bound can therefore also be used in the backward direction.

The interval images of all wall first-return bands give a finite
list of open collision intervals. On a regular two-sided orbit,
being in this union is equivalent to having a wall visit. For the
forward implication, pull the station back along its band to the wall.
For the reverse implication, start at the last wall visit at or before
the specified collision. The wall first-return itinerary then puts
the specified collision in one of the listed interval images.

The boundary between wall-visiting and wall-avoiding regular
trajectories is contained in the finite list of endpoints of these
bands. A regular forward or backward collision carries a boundary
station to another boundary station. Hence a boundary trajectory
which stays regular forever must eventually repeat an exact
collision station. Its collisions all lie on original mirrors,
since a square-wall station cannot lie on this boundary.

These results identify the finite boundary of the wall access region.
They do not yet prove that the region contains a source trajectory.

## Finite first-return bands for the enclosing walls

The physical first-contact rule maps an open collision interval with
no forward first-hit tip onto an open interval of the same transverse
width. This holds on all stations with an interior first hit, including
stations which might later reach a tip. The receiving mirror is constant
on the interval, and the transverse coordinate has slope minus one.
A projected chart contains the entire open mirror interval as soon as
one of its stations enters the square in the chart heading.

For each forward cut, follow the unique regular predecessors until
the first wall station, if it exists. This gives finitely many cuts in
the wall section. An open wall interval avoiding these cuts keeps its
width until its next wall visit. If an image contained a forward cut
before that visit, pulling the cut back through the intermediate bands
would give a cut in the starting interval. If the interval never
returned, infinitely many images of this fixed width would be disjoint
in finitely many bounded charts. A finite-grid argument rules this out.

Thus the wall section is covered off finitely many exceptional stations
by finitely many bands on each of which the first-return itinerary is
constant. Any infinite regular trajectory starting on a wall avoids
those exceptions, since they lead to a forward tip cut without a regular
successor. Lean obtains a bound uniform over the first positive return
times of all such wall trajectories.

The result controls trajectories that reach a wall. It remains to prove
that a trajectory through the fixed source belongs to that part of the
arena dynamics.

## Recurrence or accumulation at an actual backward tip

An infinite sequence in finitely many bounded transverse charts has
two points arbitrarily close in the same chart. Lean proves this by
partitioning the transverse coordinates into a finite grid. When an
entire neighborhood can be pulled back at its original width, a close
pair of later orbit points forces the center to return to its original
neighborhood.

For the physical collision section, a chart records a mirror and an
outgoing heading. The coordinate is the determinant of that heading
and the collision position. Two trajectories with the same departure
heading and receiving mirror preserve the absolute difference of
these coordinates. When two reverse departures are separated by no
backward first-hit tip parameter, their backward first mirror is the
same. This follows from local stability of interior collisions and
constancy of a locally constant label on a real interval.

The candidate list is filtered to interior departures whose reversed
ray actually first contacts a tip. With finite unfolding orientations
there are finitely many such cuts, and a regular two-sided trajectory
contains none of them. Every regular collision orbit consequently
either returns arbitrarily close to its initial station in the same
chart, or approaches one fixed backward first-hit tip cut arbitrarily
closely at arbitrarily late times.

This dynamical alternative does not yet show that a particular source
orbit visits an enclosing wall. The escape question remains open.

## Connected slit complements and unfolded sheets

A finite family of disjoint mirror segments with distinct supporting
lines, strictly inside a square, leaves a polygonally connected open
complement. A thin rectangular collar about each mirror lies inside
the square and contains no other mirror. A chord that meets a slit is
split before its first and after its last contact with that slit.
The replacement polygonal walk goes around a tip within the collar.
The argument handles both a single crossing and a chord collinear with
the slit.

Any regular point of a mirror is accessible transversely by a final
leg from the complement. The two banks of the unfolded seam use
coordinates differing by a constant translation along the slit.
Combining the planar walks and the regular seam crossings connects
any two reflection-word sheets. At a seam the path approaches on one
physical bank and retraces on that bank in the reflected sheet.

This verifies the geometric connectivity and translation compatibility
needed for a compact unfolding when the orientation group is finite.
The topological quotient and the dynamical wall-visit argument remain
separate formal steps.

## Separation of near-tip visits at bounded collision depth

Fix a vertex-free unfolded heading and a bound on the number of
collisions between two tip visits. When the linear orientation family
is finite, the relative displacement of the two unfolded tip images
has only finitely many possibilities. The affine displacement of the
incoming itinerary cancels when taking the difference. The incoming
itinerary can therefore be arbitrarily long. The nonzero transverse
projections have a positive minimum. A zero transverse projection
forces the two unfolded tip images to coincide, by vertex avoidance.

For an actual first-contact flight with this heading, near-tip errors
at both ends bound the transverse projection of the corresponding tip
displacement. When the errors are small enough the tip images coincide,
and then the unfolded longitudinal displacement, hence the elapsed
time, is small. In the original disjoint layout with distinct support
lines, the first leg between successive mirrors has a uniform positive
time lower bound. Combining the two bounds shows that, for each fixed
collision budget, sufficiently close near-tip visits must be separated
by more than that many collisions. This bound applies uniformly along
the source trajectory.

The result permits increasingly close tip visits separated by
increasingly long words. It does not establish a visit to the enclosing
wall or settle the finite-orientation escape case.

## The two-sided collision orbit through the fixed source

For any open slope interval with the source inside the auxiliary square
and off every original segment, Lean chooses a line through the source
whose opposite directions are both vertex-free in the unfolding. The
choice can also avoid any supplied sequence of finite slope lists.

The two half-rays have regular first contacts and subsequent regular
arena trajectories. Reversing one half joins them across the source.
Lean verifies that the joined leg is a single first-contact flight.
Each half of the leg is clear by the corresponding original first-hit
condition, and the source itself lies off the mirrors. The resulting
orbit is indexed by the integers in the reversible collision section
and has the same unfolded heading at all stations.

Lean proves that a wall appears in this orbit if and only if one of
the two opposite source launches escapes in the original reflecting-tip
model. An escaping word must agree with the regular arena trajectory up
to its first square-wall contact. When the original supporting lines
are distinct, the pair can also avoid every eventually repeating
original mirror itinerary by excluding the existing periodic slope
lists.

The remaining question is whether one of these or other source launch
orbits visits a wall for every arrangement in the target case.

## Two-sided regular orbits for arbitrary mirror angles

Fix an unfolded direction and consider stations whose heading unfolds
to it after some finite reflection word. For each word-length bound,
there are finitely many physical headings to test. In each heading
chart the forward and backward tip alignments give a finite list of
candidates for a missing regular collision. Lean filters that list to
stations that really lack a regular predecessor or successor.

The union of these finite lists and their forward and backward
propagations is countable. The remaining station set is invariant
under regular first-contact transitions, and Lean constructs a
bijection on it using the physical successor as the forward map. Every
already regular two-sided orbit lies in this domain. This uses no
finiteness of the orientation group.

For any transverse entering chart and any open interval within that
chart, Lean exhibits a station outside the excluded lists by the
nested-interval avoidance theorem. Iterating the constructed bijection
and its inverse gives an orbit indexed by the integers. Each transition
uses the same first-hit rule as the original reflecting-tip problem.

An orbit given by this theorem may stay inside a subset of the charts.
It remains to show that some ray from the fixed source reaches an
enclosing wall, which would certify escape in the original problem.

## A two-sided collision section with finite exceptions

Each station records a mirror label and an outgoing ray with origin
in the segment interior. A transition follows the first transverse
contact if that contact lies in the receiving segment interior. The
same physical first-contact rule therefore underlies both the new
section and the existing reflecting-tip escape definition.

The regular collision relation has at most one successor and one
predecessor. Lean proves that the inverse uses the first-hit rule
applied to the negated velocity reflected in the current mirror.
In the enclosing square, that reversed ray also enters the arena.
Both directions have an interior first contact away from a finite
list of tip alignments. A list entry is the unique departure
parameter whose supporting line in the launch heading contains a
specified tip. The list can include harmless alignments behind the
station or past an earlier regular contact.

A transition preserves the orbit of the heading under reflection.
Thus when the unfolding orientations are finite, Lean gives one
finite catalogue of all candidate exceptional stations and verifies
that every entering station outside it has a unique successor and
predecessor, in the same family of headings. Combined with the
previous affine charts, this gives a reversible collision relation
that acts by translations on its regular pieces.

These local dynamics alone allow an orbit to stay within a subset
of the charts. The remaining proof must show the orbit from the
source reaches an enclosing wall. No full escape proof or trapping
arrangement is claimed.

## First-contact intervals for a fixed heading

For a fixed heading and a point moving along a departure mirror,
both the flight time to each supporting line and the receiving
segment parameter are affine in the departure parameter. Lean
proves the resulting positive-time, segment-bound, and clock-order
tests agree with the original first-contact predicate. The roots
of these tests cut each departure chart into finitely many open
intervals with a constant next-mirror label or no contact. The
catalogue of charts is finite whenever the linear orientations are
finite.

Within each hitting interval the map preserves differences in the
unfolded transverse coordinate. Lean verifies that reversing an
interior collision branch returns to its departure mirror, and
that the label is locally stable at any interior departure and
interior first hit, including at redundant roots. These statements
also apply to the reflecting walls of the enclosing square. An
interior hit in this arena has a unique first-contact label.

The result constructs the local pieces of a collision return map.
The remaining step for finite orientations is to prove an orbit
from the source visits an enclosing wall. The general statement
for four mirrors with arbitrary support angles remains open.

## Vertex-free directions and interior arena reflections

For any finite mirror set and specified source, Lean constructs a
direction in every open slope interval with three properties.
The source ray misses every unfolded endpoint, the direction is
transverse to every unfolded mirror copy, and it admits no
positive flight between any two unfolded endpoint images.
For each word-length budget the excluded slopes form a finite
list. Avoiding the sequence of lists gives the direction.

The endpoint-connection condition also excludes a physical
tip-to-tip trajectory when its initial orientation is transported
by any earlier word. Unfold the subsequent flight and apply the
earlier frame. Its two ends become unfolded endpoint images on
a single positive flight in the chosen direction.

Inside the enclosing square, every interior collision leaves a
ray that enters the square again. At a wall the reflected normal
coordinate retraces its incoming values locally, and the
tangential coordinate stays in the open wall segment. Every
entering nonzero ray has a subsequent wall contact somewhere
ahead if intermediate mirrors are ignored. Combined with
endpoint avoidance, this supplies an infinite bounded billiard
orbit with interior reflections. A wall hit in this orbit
certifies escape in the original problem.

For a chosen unfolded heading, use the determinant of that
heading and the linearly unfolded position as the transverse
coordinate at a collision. Passing to the next orientation
adds a constant determined by the next mirror and the current
orientation. Each mirror's transverse coordinate is injective
in the generic direction. This supplies the coordinates for a
collision return map built from interval translations.

The remaining formal step for the rational-angle argument is
to prove the wall visit, for example by constructing the
translation surface and formalizing the minimality argument.
The full arbitrary-angle problem remains open.

## An enclosing square reduces escape to a bounded billiard

Lean proves that every finite mirror arrangement and source lie
strictly inside a sufficiently large square. Add the four square
sides as extra mirrors. The old reflection words coincide in the
two systems up to the first square hit. A ray that reaches a side
after such a word escapes the original system. In the other
direction, every original escaping ray reaches a square side.
A square corner may give two first contacts at the same time.

Lean also proves that adding the square preserves finiteness of
the linear unfolding orientations when there is an original
horizontal mirror. The new vertical reflection is the negative
of a horizontal reflection, so at most twice as many orientations
are needed. A common preserved lattice gives finitely many
orientations by bounding the images of two lattice generators.
Changing horizontal heights preserves the linear parts. In
particular, the triangular tilt angles give finitely many
orientations for all horizontal heights.

### Mathematical argument for the rational-angle case

The following argument uses the classical minimality theorem
for directional flows on compact translation surfaces. The
compactification and minimality steps remain outside the Lean
formalization.

Enclose the mirrors and source in the square supplied by the
formal reduction. Remove the mirror segments from the interior
of the square and take the metric completion. Each slit has two
banks. Its interior can be crossed from one bank to the other
by going around an endpoint in the region. The square with
finitely many disjoint interior slits has connected interior.

If the support directions are rational multiples of pi relative
to the horizontal, the linear reflections of the slits and
square sides generate a finite group. Take a copy of the
completed slit square for every element of that group. Use that
element as the linear part of the charts on the copy. For each
boundary edge and each copy, glue the edge to the corresponding
edge in the copy obtained by multiplying by its linear
reflection. Pair each slit bank with the same labeled bank in
the other copy. On the edge the two linear charts differ by a
constant translation, and the reflection puts their interiors
on opposite sides. These identifications give a compact
translation surface with finitely many vertices, including any
regular vertices we keep marked. The adjacency graph of the
copies is the graph of the generators of the finite reflection
group, so the surface is connected.

Choose a direction with no saddle connection, no geodesic from
the specified source lift to a vertex, and no parallelism with
a square edge. The excluded directions are countable. For the
source-to-vertex condition, each relative homotopy class has a
fixed holonomy vector and hence determines at most one
direction. The directional ray from the lift is therefore
defined for all forward time and is dense by the classical
minimality theorem. An interior point of a square seam has an
open strip on its approaching side whose forward trajectories
cross the seam. A dense ray enters that strip and crosses the
seam in finite time. Folding back yields a first square contact,
and the formal square reduction gives escape in the original
layout. The chosen ray avoids every mirror tip.

The standard minimality result is described in Howard Masur and
Serge Tabachnikov, Rational billiards and flat structures,
Handbook of Dynamical Systems, volume 1A, 2002. The mathematical
argument covers rational support angles with arbitrary offsets
and endpoints under the original disjointness and source
hypotheses. The arbitrary-angle case remains open here.

## Exactly which strictly obtuse supports preserve a lattice

In a basis of a full-rank lattice, every lattice-preserving linear
reflection has integer entries. The trace of a product of two
reflections is therefore an integer. For a tilted support with
equation x=j*y and a horizontal support, this trace is
2(j^2-1)/(1+j^2). The nonzero finite tilt allows only the three
squares 1/3, 1, and 3.

The strict obtuse inequality 1+p*q<0 leaves the square pair (3,3)
and the two mixed pairs (3,1) and (1,3). In each mixed pair the
product of the two tilted reflections has trace p*q, strictly
between -2 and -1. The mixed pairs are excluded by integrality.
Thus p=-q and q^2=3. Both tilted supports make a 30 degree angle
with the horizontal supports.

The affine offsets from the horizontal reflections are (0,2H)
and (0,2K). Two nonzero collinear vectors in the same full-rank
lattice have integer coefficients along a common length. An
explicit triangular lattice with that length gives the converse.
The characterization concerns supporting lines and leaves segment
endpoints and the source free.

At triangular angles, algebraic mirror words also produce vertical
translations through six times each horizontal height, and every
integer combination of those shifts. Without a common height unit,
a pigeonhole argument gives nonzero vertical shifts of arbitrarily
small size. These are identities for compositions of the supporting
reflections. Actual reflection itineraries still have to pass the
first-contact and tip constraints. The general escape result remains
open.

## Simultaneous branch contacts preserve the relative unfolding

For fixed mirrors, one can choose a source in every open rectangle
so that its rays never pass through an unfolded tip and then
through an intersection of two nonparallel unfolded supports. This
condition holds together with double-tip avoidance by excluding
countably many lines, using the existing source avoidance theorem.

At a simultaneous contact after a first tip, the two copies meet
at a point further along the same unfolded source line. Crossing
avoidance forces their supports to be parallel and hence to share
the line through the contact. The same unfolded reflection applies
to both branches, so the relative affine map stays fixed. The next
joint event changes that map by a left or right physical reflection
when just one branch hits, with the side determined by the order
of the two contact clocks.

Equal first contact times give a more restrictive test because the
only difference before either contact is the tip reflection itself.
For a horizontal tip, neither the other horizontal support nor either
tilted support can match a receiving support after reflection across
the tip. For a tilted tip, the only remaining possibility is the
other tilted support at a right angle. Thus first contact times
differ in a strictly obtuse layout, and any tie in the obtuse-or-right
family must occur at a tilted tip in the right-angle case.

Excluding the remaining infinite joint sequences is still needed
for the general escape theorem.

## Clear tip branches occupy different gaps of a directed line

A clear route from a given state can arrive at only one first
transverse tip. If the same physical state could be reached from
two different transverse-tip departures, the two reversed routes
would reach two first transverse tips. The first-contact rule and
disjoint mirror segments force those routes and departure states
to agree. The launch states after reflection and passage at a
transverse tip are distinct. Their physical states therefore
cannot coincide, even when sampled at different elapsed times.

A directed physical line crosses each mirror transversely at
most once. Distinct clear tip trajectories on the line have
different backward flight boundaries. Otherwise they would share
the same directed state at that boundary. The forward boundary
of the furthest sample supplies one extra, distinct mirror.
With n mirrors, at most n-1 distinct clear tip departures can
occupy that directed line. Two such departures in particular
require three actual transverse mirror crossings on the line.

If two unfolded copies have the same linear part and their
origins differ by a translation along the incident tip ray, their
folded samples lie on the same directed physical line. The
three-crossing test then applies directly to the pair, even when
its samples have different clocks. These tests give additional
necessary conditions on an all-direction trap. The general
exclusion remains open.

## Simultaneous tip branches use distinct unfolded copies

A clear route is determined by its starting state and elapsed
time, even when the final point is a tip. Reversal keeps that
elapsed time. If both clear branches occupy the same physical
point with the same velocity at any common time, advance each
briefly within its current flight and reverse both routes.
Uniqueness forces the original launch states to agree. At a
transverse tip the reflected velocity differs from the velocity
of the straight-through branch, so this agreement is impossible.

The earlier same-time result identifies the branches' unfolded
points. If their affine maps were equal, injectivity would give
equal physical points, and their common unfolded velocity would
give equal physical velocities. Their unfolded affine maps are
therefore distinct at every simultaneous sample.

For supporting reflections that preserve a lattice, compose the
reflected branch's unfolding, including the initial tip reflection,
with the inverse unfolding of the straight-through branch. This
relative map sends lattice points to lattice points. Its origin
moves by at most 8R in either coordinate, using the box of radius R
and the earlier 4R bound on relative translations. The images of
the origin and of two independent lattice generators determine
the map and range over finite sets. Lean supplies a finite list
covering the possible relative maps, with the identity removed.

The nonidentity condition applies to arbitrary disjoint layouts.
The finite-list conclusion uses lattice preservation. The
general escape theorem remains open.

## The two tip continuations must stay synchronized

At any exact first-tip event of a generic trap, each forward
continuation stays clear to every depth, at its original fixed
incident direction. The backward trajectory retraces the launch
through all of its earlier contacts and reaches the actual source.

The two forward rays have their own sequences of reflections and
flight times. At any common time after the tip, unfold the ray that
passes straight through using its own word. Unfold the reflected
ray using its own word with the initial tip reflection included.
The two points are exactly the same point on the original unfolded
line. The approach word supplies the common frame and clock offset.

If the physical mirrors lie inside the coordinate box of radius R,
the translations of the two unfolded copies differ by at most 4R
in each coordinate. This remains true at times when the two rays
have both made more than any prescribed number of reflections.
The paired constraint is stronger than imposing the longitudinal
and transverse window tests on each word independently.

For lattice-preserving supports, the incident heading at an actual
first tip of a generic trap cannot be a lattice direction. Such a
direction would force escape or eventual periodicity on the
straight-through branch, which must stay clear from the transverse
tip forever.

The paired constraints hold at arbitrarily late first tips under
the trap assumption. Ruling out those pairs for general layouts
remains open.

## Every contiguous reflection window passes two translation tests

Use a launch velocity (1,u) with 0 <= u <= 1. Fix a positive
separation delta between distinct closed mirror segments and a box
of radius R containing the mirrors in the physical coordinates.
Take any nonempty part of the path that starts immediately after a
reflection. If the part contains m reflections, its contribution to
the full unfolding has eastward component X >= m delta / 6 - 4R,
and transverse component bounded by |Y - u X| <= 8R.

The ray unfolds along one straight line. Separation bounds the
elapsed time from below, and the endpoints of the window each
contribute only a bounded correction from the physical box.
Consequently every window of a fixed sufficiently large size must
contain a horizontal contact whose transformed offset points east.
Also, two windows with positive eastward shifts can only occur
in the same word if the intervals for their translation slopes
overlap. The widths of these intervals shrink as their eastward
shifts grow.

For a proposed return to the original source, the launch slope
comes from the full unfolded tip. Lean proves that the previous
clear-path and launch-sector tests can be supplemented with these
window tests for every contiguous part of that word. Excluding all
sufficiently long words that pass all these tests would prove
escape for a generic source. That exclusion for general layouts
and the remaining exceptional sources are still open.

## Long return words must translate the unfolding east

For an exact source return in the earlier launch sector, reverse the
route and normalize its source velocity to (1,u), with 0<u<1. Let
delta be a positive lower bound on the distance between distinct
closed mirror segments. The elapsed time, and thus the eastward
distance from the source to the unfolded tip, is at least
(length - 1) delta / 6. Subtracting the fixed source and tip offsets
shows that the eastward translation of the full affine unfolding
also grows at least linearly with length. All sufficiently long
words whose unfolded isometries have a fixed point in a bounded
region are thereby excluded.

The same translation is a sum of the affine offsets from individual
mirror contacts. The preceding reflections transform each offset
before it contributes to this sum. The two tilted supports pass
through the apex and contribute zero. A horizontal contact contributes
eastward precisely when the preceding reflections send the upward unit
vector eastward. Its contribution is bounded above by twice the height
of the upper horizontal support.

A hypothetical trap at a generic source must therefore produce
arbitrarily long candidate words with a positive linear supply of
east-shifting horizontal contacts. A bound on their frequency below
the verified threshold would exclude those words. The required
frequency bound for general layouts and the escape theorem remain open.

## The backward trajectory must return to the source

For a generic source, a trap would force arbitrarily late first-tip
arrivals at one allowed tip. The backward trajectory is the actual
reverse of the approach. It reaches the exact source with its heading
opposite to a launch of slope strictly between zero and one. The
straight-through and reflected branches also stay clear to the
specified depth.

Reflect the source through the mirrors in the backward word to
unfold the backward trajectory. The vector from that unfolded source
to the tip gives the incident direction up to positive scaling. The
forward word gives an independent test. Unfold the tip through
that word and check that the displacement from the source to the
unfolded tip lies strictly in the original launch sector. Lean proves
that excluding all sufficiently long candidate words at every
allowed tip by these tests and the clear-depth condition would prove
escape. The set of candidate words is still infinite.

For any fixed source in the rational example, every sufficiently
small positive tilt interval contains a direction with all three
branches clear to any designated finite depth and with no tip-free
backward route to that source of any length. Each finite word admits
at most one returning tilt, and one can avoid the resulting sequence
of finite sets inside any open interval.

The candidate word exclusion for arbitrary layouts, and the remaining
sources outside the genericity hypothesis, remain open.

## Every finite clear depth occurs in the same escaping layout

The near-vertical example admits a clear prefix of every prescribed
length on each of its three branches, for an incident direction
chosen close enough to vertical. Use a horizontal velocity e>0 and
vertical velocity 1. If 20(n+1)e ≤ 1/100, all three branches have
at least n reflections before any transverse endpoint contact.

A rational replay checks whole boxes of launch positions and slopes.
In unfolded coordinates the denominator and segment membership
numerators are affine. When comparing two contact times, the mixed
term in starting position and slope cancels. The resulting affine
inequalities are verified at the box corners. Each verified
reflection is a first contact under the closed-segment rule and
lands strictly inside the selected segment.

The straight-through branch repeatedly uses the far and near caps,
moving right by 2e per two reflections. The reflected branch
repeats an eight-contact word ending on the near cap, moving right
by (86/5)e. The reversed branch reaches the far cap after its first
eight contacts and then repeats an eight-contact word that moves
left by (96/5)e. Keeping the cumulative shifts inside the verified
boxes gives the finite-depth claim.

The source (0,197/100) still has an immediate horizontal escape.
Thus the absence of a uniform clear depth cutoff at one tip is
compatible with escape. Any argument that rules out a trap from
this criterion in the full class needs additional information,
such as how the backward path connects to the given source.

## Clear paths from a first tip

The three-path condition can require more than interior reflections.
Every earlier flight of the incoming prefix is free of transverse tip
contacts, and time reversal preserves that clearance. For a generic
hypothetical trap, both outgoing branches also avoid later tips.
The transparent branch cannot skip a second tip in addition to the
original passage. The reflected branch stays clear by the generic
no-second-tip result for a reflected prefix.

Thus a hypothetical trap forces arbitrarily deep triples of clear
prefixes at one of the two near mirror tips or the lower right tip.
An infinite clear trajectory that starts transversely at a tip cannot
become periodic. First reflection is reversible for states that
start transversely on a segment. Any return to a previous state must
therefore propagate backward to the starting tip, which cannot be an
interior reflection.

The earlier vertical cycle is ruled out at depth two. The upward
branch hits the far mirror, then returns to the original tip. The
example also has a nearby rational incident direction
(1/1000000,1) for which all three branches have 96 clear reflections.
Lean checks these paths with an exact rational replay that rejects
earlier endpoint contacts. Neither this finite replay nor the
clear-path condition settles escape for the unrestricted problem.

## Three long paths from one fixed tip

A first tip hit in a generic hypothetical trap gives three routes
starting at that tip. One retraces the incident flight, one continues
straight, and one reflects. Time reversal preserves every interior
contact of the incoming word. The other two routes have arbitrarily
many interior contacts by the trapping and tip-agreement arguments.

If first tips occur arbitrarily late, one tip and one compact chart
contain a sequence of directions for which all three routes have
increasingly many contacts. At one limiting direction each route has
a coherent infinite transverse itinerary on the original mirrors.
These limits can pass or reflect at later tips. The incident
direction in the limit can be tangent to the middle support.

In the normalized obtuse four-mirror case, the candidate tip is one of
the two tips on the nearer horizontal mirror or the lower tip on the
right tilted mirror. It suffices to show that none of the three tips
admits such a common limit. It also suffices to give, at each tip, a
finite depth at which no nonzero direction supports that many actual
interior reflections in all three branches. This is a source-independent
finite-depth exclusion once the mirror layout is fixed, with the
stated source genericity needed to use the exclusion theorem.
The exclusions cannot hold in every permitted layout as stated.
An exact rational example has a near tip at (1,2) where all three
transparent-tip paths enter the same eight-reflection cycle.
Nevertheless every horizontal launch from the open height band
(39/20,2) clears all four mirrors. In particular the source
(0,197/100) lies in the obtuse source region and escapes.
The cycle passes the initial near tip on subsequent flights, so
requiring the three branches to avoid further transverse tips
could give a sharper condition.

## Periodic directions from the supporting lines

For disjoint segments on distinct supporting lines, an indefinitely
repeating itinerary reaches an exact cycle. After doubling the
repeated word, its unfolding preserves orientation. A nontrivial
rotation would leave a fixed center and make the radial projection
increase by a uniformly positive amount at each copy, contrary to
bounded contact positions and conserved speed. Thus the unfolding is
a translation. Bounded transverse position makes the translation
parallel to the velocity, and transversality to the final mirror
then forces the same contact point at every copy.

Bringing this translation back through the initial reflection word
gives a positive multiple of the launch velocity. Finite word lists
give explicit candidate slopes for periodic motion. The lists depend
only on the supporting lines, even when the source and all segment
endpoints vary. Every open interval therefore contains a direction
that has no repeating eventual word for any such placement and
source. Such rays can either escape or remain trapped aperiodically.

For a lattice-preserving layout, every repeating direction can be
rescaled to a lattice vector. Combined with the earlier finite
reflection test, this characterizes periodicity among trapped rays
in this special class. The unrestricted escape question remains open.

## Finite reflection tests for lattice launches

If every supporting-line reflection preserves the same two-dimensional
lattice, a launch with lattice velocity has a finite reflection budget
before it must escape or repeat an exact state. The launch point can
have arbitrary real coordinates. For disjoint mirrors, the existence
of a legal word of the budgeted length is equivalent to trapping that
launch. One bound works for all source positions at the fixed velocity.

Reflections preserve speed, so there are finitely many reachable
lattice velocities. For a flight from p with velocity v, the determinant
det(v,p) measures the transverse offset of the ray line and is constant
along the flight. At reflection it changes sign and gains an integer
multiple of the determinant of the lattice basis. Subtracting the
signed launch value leaves a bounded lattice quantity, with finitely
many possibilities. A contact is uniquely determined by the mirror,
the outgoing velocity and this transverse offset. Repeating these
data gives exactly the same ray, including at a reflecting tip.

The theorem applies to the symmetric 120-degree wedge with tilted
supports through the apex and horizontal mirror heights at integer
multiples of a common positive spacing. It exhibits no escaping
direction by itself. The unrestricted exterior obtuse case remains
open.

## A finite reflection budget from steep horizontal returns

Small endpoint changes on fixed supporting lines preserve a common
positive separation bound and a common box around all mirror
segments. Let the separation bound be g, the box bound be R, and
the maximum horizontal mirror height be K. A steep upward contact
has incoming vertical component greater than g/(16K) times the
launch's coordinate speed.

For a finite trace of N reflections, let C count these steep upward
contacts after the first reflection. Lean checks

    (N - 1) g ≤ 32 R + 16 K C

when N is positive. The bound also holds with natural subtraction
when N is zero. It uses the radial projection gained during each
flight and the projection lost at each horizontal contact. The
chosen contacts may pass tips as in the limiting trajectories from
the earlier proofs.

A common bound on steep upward contacts in arbitrarily close
escaping layouts therefore suffices for the original generic layout
to have an escape under both tip rules. Conversely, if that original
layout traps every direction, all sufficiently close escapes must
use more than any prescribed number of steep upward contacts.
The result is specialized to the four-mirror geometry in the
standard order of the two tilted and two horizontal supports.

Finding a launch that controls the steep return count in every
four-mirror arrangement remains open.

## Transfer of bounded-depth escape at a generic layout

Hold the source and supporting lines fixed. If escaping words with a
common length bound occur in arbitrarily small endpoint perturbations,
a subsequence in a bounded launch chart has one limiting mixed escape
word. With no ordered pair of transverse tip images aligned at the
source, that word must obey a physical tip rule. When every chosen
reflection is interior, the word is a transparent-tip escape. When a
chosen reflection is at a tip, the source condition excludes passing
another transverse tip at any other flight time, including on the
final flight. The word then escapes with reflecting tips.

Positive speed rescaling and interchange of axes cover all launch
directions by four compact charts. If the generic original layout
is a trap, a single endpoint tolerance for each reflection budget
excludes all reflecting-tip escapes within that budget, in every
direction. Conversely, a common bound on escaping words in
arbitrarily small endpoint perturbations gives an escape under both
tip conventions in the original layout.

The remaining four-mirror question still requires an escaping ray or
a counterexample. The transfer does not provide a reflection bound
for escaping perturbations or cover original layouts with two
aligned transverse tip images.

## Infinite limits of nearby long paths

Arbitrarily long reflection words near a fixed layout and slope
supply a finitely branching tree. Starting at its root, at least one
child still has arbitrarily long extensions. Repeating the choice
gives a single word whose every finite prefix is realized arbitrarily
nearby. Each prefix has a chronological limit on the original
layout, and the time for each shared prefix agrees. Disjoint mirrors
on distinct supporting lines give unbounded collision times.

If the source excludes two aligned transverse tip images at
different positive times, this limiting trajectory follows one
physical tip convention throughout. If there is a tip reflection
anywhere, earlier-tip passages are impossible, so every reflection
obeys the reflecting-tip rule. If every chosen contact is interior,
the entire trajectory obeys the transparent-tip rule. Conversely a
ray trapped by either convention yields arbitrarily long nearby
interior prefixes. Away from all unfolded tips, an infinite limit
is trapped under both rules.

This classifies the unbounded-depth limit. It leaves open whether
the original four-mirror configuration has an escaping direction.

## Limits of escapes while endpoints move

The supporting lines and launch source stay fixed. An escaping word
realized arbitrarily close to the original endpoints and launch slope
has a limiting trajectory on the original layout. Contact times
converge and remain strictly ordered. Each chosen contact remains
transverse. The limiting trajectory can pass a tip, and all its open
flight intervals remain free of interior contacts.

With a fixed reflection budget only finitely many words are possible.
An escaping sequence can therefore converge only to an actual escape
under both tip rules or to one of the finitely many unfolded tip
slopes for that budget. In a compact chart interval trapped in the
original layout, all nearby bounded-depth escapes lie in arbitrarily
small neighborhoods of that finite list. This holds under either
tip convention. For reflecting-tip words, a second, smaller extension
makes the tip reflections interior without changing the word.

The result constrains a hypothetical trap's nearby escapes. Sequences
whose reflection counts grow without bound remain an open part of
the four-mirror argument.

## Tip-rule agreement at any fixed source

The preceding endpoint perturbation argument applied to sources off
all unfolded supporting lines. The refined argument only excludes
pairs of transverse endpoint images. It allows the source to lie on
other unfolded lines, since a flight along those lines has no
transverse contact.

The first new lemma certifies that each physical tip contact appears
in the transverse subset. With pairs absent, a reflecting itinerary
can reflect at at most one tip, and a transparent escape can pass at
most one tip, including on its last flight. Either itinerary can be
perturbed on the side that preserves its sole tip decision. Each
launch chart therefore has the same closure of escaping directions
under the two conventions.

Within any endpoint tolerance, a valid layout with distinct
supporting lines can be perturbed to satisfy these conclusions.
The source and supporting lines stay fixed. This leaves the
existence of an escaping ray in every original layout unresolved.

## Avoiding two tip contacts by moving endpoints

Hold the source and supporting lines fixed. Unfolding any finite
sequence of reflections maps each endpoint to a point moving along
a line. Two such points can occur at successive distances on a ray
only when their position vectors relative to the source are collinear.
If the two points come from different endpoints, the collinearity
condition is linear in the last endpoint parameter to be chosen.
If they come from the same endpoint, it is quadratic. An identically
zero quadratic cannot give two distinct positive distances on a
single transverse ray, since the two unfolded tangents have the same
length. This leaves finite root lists for each reflection depth.

The parameter-selection theorem chooses each endpoint inside its own
open interval and avoids the forbidden alignments at all depths.
If the source lies off every unfolded supporting line, the resulting
valid layout has an escape under the reflecting-tip rule exactly
when it has an escape under the transparent-tip rule. Every open
rectangle contains a source satisfying the hypothesis. Arbitrarily
small strict extensions can also preserve whether a fixed ray
reaches a chosen finite number of reflections.

The theorem compares the two rules for nearby layouts. The existence
of escape in every original four-mirror layout remains open.

## Moving endpoints along the same supporting lines

Sliding the two endpoints of a mirror along its line leaves its
transverse intersection and reflection law unchanged. For a fixed
finite trajectory, each potential blocker meets a support at most
once per flight. This gives a positive endpoint margin at all the
crossings needed to preserve the word and its final clear flight.

A clear interior escape is stable under small independent changes
of the segment extents. A small outward change turns the contacts
of a reflecting-tip escape into interior reflections. A small
inward change preserves an escape with transparent tips, and its
modified path is valid under both rules. At any fixed launch and
reflection budget, a small outward change preserves whether the
ray reaches that budget. The margin can depend on the budget.

At the exact upper cutoff angle in the four-mirror benchmark,
shortening every segment slightly produces a 26-reflection escape.
Lengthening every segment slightly produces an 806-reflection
escape. Each modified layout has disjoint segments on the same
four original supporting lines, the source stays fixed outside
the segments, and each count holds under both rules for tips.
The general four-mirror case remains open.

## Exact cutoff angles in the benchmark

The rational replay now certifies the reflecting-tip trajectory
at the angle itself. It uses the exact values of the affine
first-contact tests and verifies that the final ray is clear.

At the lower cutoff, the exact launch escapes after 84 reflections
with reflecting tips and 38 with transparent tips. At the upper
cutoff, those counts are 806 and 26. The first transverse tip is
reached just after 38 and 26 reflections, respectively. The
806-reflection trajectory rules out any shorter reflecting-tip
escape from that launch, because first contacts are unique.

Lean verifies escape throughout the corresponding closed launch
window within 806 reflections under reflecting tips and within 38
under transparent tips. Across this closed window, only the two
cutoffs and the earlier split between the short and long itineraries
ever reach a transverse mirror tip. The result concerns this
four-mirror benchmark. The general case remains open.

## Direct rational replay of a single side

At a rational launch slope, a nonzero value of an affine test fixes
its sign nearby. A zero value is resolved by the derivative and
the chosen side. This gives a direct rational replay that follows
one mirror at a time. A path that stops before its reflection
budget certifies a clear final flight on a whole one-sided
neighborhood. Reaching the budget agrees with membership in the
exact survivor frontier for that side. The proof checks these
claims against the original physical first-contact definitions.

On the outside of the four-mirror benchmark's earlier window,
the left side of its lower bound takes 84 reflections. The right
side of its upper bound takes 806. Both local open intervals
escape under either tip convention and every direction in each
interval follows the same word. The long path is verified in
batches, each checking the exact rational unfolding frame before
passing it to the next batch. These certificates concern slopes
on the named sides. The general four-mirror case remains open.

## The limiting trajectory at an exceptional angle

Take a side that supplies compatible interior reflection words to
every finite depth. For each fixed word, Lean takes the limit of
its unfolded hit times. Each limiting contact remains transverse
and lies on the closed segment. Its time is strictly after the
preceding hit. An earlier interior contact would persist for
nearby rays, so the limiting path cannot skip one. A transverse
tip can be reflected from or passed, depending on the side that
supplied the limit.

The finite limiting words agree at all shared depths and define
one sequence of collision times. In the four-mirror geometry with
distinct supports, a uniform positive mirror separation and the
preserved ray speed give a positive time gap after the first
collision. The times therefore run to infinity.

There is an exact connection with the reflecting-tip rule. If the
central angle escapes while one side survives to every depth,
the side's limiting trajectory and the central physical trajectory
share a prefix. At the first departure the physical ray reflects
from a transverse tip while the limiting trajectory passes it
and contacts a later mirror. This is a necessary restriction on
long-lived limiting rays. The general four-mirror case remains
open.

## Left and right limits of the launch directions

For a fixed reflection budget, finitely many affine tests determine
all physical first-hit words. Near a chosen slope, each punctured
side therefore has a constant word of that length whenever its rays
survive that long. The chosen slope itself can behave differently.

Lean proves that a slope in the intersection of the closed survivor
sets either survives at the exact slope or has a single side that
survives every finite budget. On that side the words are compatible
as the depth increases. At each fixed depth a whole one-sided
neighborhood follows the same word, and in the four-mirror case
those hits all lie in the interiors of the segments. The size of
the neighborhood can decrease with the depth.

If the center survives without either side surviving, the center
must reflect from at least two tips before a depth that excludes all
sufficiently close noncentral slopes. Conversely, if both sides
survive but the center escapes, its escape path must include at
least two tip reflections.

For a rational scene, the exact interval frontier determines each
side separately. To test approach from the right, make each lower
bound inclusive and each upper bound strict. To test from the left,
reverse those choices. Singletons enter neither side. Lean verifies
the test at each finite depth and the characterization by the full
sequence of frontiers. The general four-mirror case remains open.

## Two escape itineraries and the one tip direction

In the four-mirror benchmark, for launches with direction (4,u),
the wider interval splits at u = 179153726/367821375. The rays
strictly above the split in the window follow the 26-reflection
word. Those from the lower end of the window up to and including
the split follow a 38-reflection word if tips reflect. Lean checks
the exact intervals for each word using the physical first-hit
rules and a clear final flight.

The first-tip search certifies exactly one transverse tip direction
through depth 39 in this window. Its normalized direction is
(1,89576863/735642750), which is the split. The new rational replay
uses strict segment bounds and certifies escape in 26 reflections
when this tip is transparent. When it reflects, the same launch
follows the 38-reflection word. The other directions use the same
word under both conventions. Therefore 38 reflections suffice
throughout the window under either convention. The general
four-mirror case remains open.

## Launch directions that survive arbitrarily many reflections

At each finite depth, keep the slopes whose physical rays take at least
that many reflections. Close each of these sets, then intersect all
the closed sets. On a bounded closed interval with surviving slopes
at arbitrarily large depths, at least one slope belongs to this
intersection. A slope in the intersection either traps a ray or aims
at a tip of an unfolded mirror. At slopes that avoid all unfolded tips,
membership is equivalent to trapping. If the intersection contains an
interval, it contains a trapped ray with a nonrepeating itinerary.
A compact interval disjoint from the intersection has one finite
depth by which every direction in it has escaped.

For rational scenes Lean verifies an exact interval algorithm to compute
each closed finite-depth set. It also verifies a restricted search that
starts with a specified launch window. In the four-mirror benchmark,
every direction (4,u) with

    236733116/509966859 < u < 355467738/708665467

escapes within 44 reflections with reflecting tips. This wider window
includes the interval with one fixed 26-reflection itinerary. The proof
certifies that the restricted depth-45 frontier is empty. The general
four-mirror case remains open.

## The outgoing cutoffs in launch coordinates

For a fixed reflection word, both components of the outgoing
velocity are affine in the launch coordinate u in direction (h,u).
The normalized downward slope is their ratio, using the downward
speed as the positive denominator. Multiplying an outgoing affine
test by that denominator gives another affine test in u. Therefore
the seven-cut next-contact result also holds directly in launch
coordinates for rays that complete the same word and leave the far
mirror inside the wedge. The order of the outgoing slopes need
not agree with the order of the launch slopes.

A separate Lean theorem shows that when every launch direction in
an open interval realizes a fixed closed reflection word, all of
its hits are interior throughout that interval. The proof uses
the nearby directions of the same word to cover a neighborhood
of each landing point. An endpoint cannot be covered on both
sides. This connects exact interval computations using reflecting
tips to the original open-segment rule without discarding any
interior directions.

For the 26-reflection example, the launch direction (4,u) gives
outgoing normalized slope (60+8*u)/(32-15*u). The geometric terminal
cell pulls back to the open interval

    179153726/367821375 < u < 355467738/708665467

on the downward chart. The rational interval checker independently
returns exactly this interval for the same word followed by a clear
flight. Every launch inside it follows the 26 reflections and
escapes under both tip conventions. The general four-mirror
question remains open.

## Seven slope cuts for the next contact after a far rebound

Start a downward flight from a point strictly between the tilted
supports on the far level. If the near mirror lies strictly inside
the wedge at its own level, a contact there is always first.
When the ray misses the near mirror and would meet both tilted
mirrors, the sign of the projected horizontal coordinate at the
apex level gives the order of the two contacts. If the projection
is exactly at the apex, disjointness precludes simultaneous contact.

The tilted contact test clips each segment at the far level and
checks the signs of the ray's projected gap at the two resulting
endpoints. The closed inequalities include reflecting tips. For a
family with affine outgoing slope and far position, the first
contact is therefore constant between the zeros of seven affine
forms: two endpoint forms for each of the three mirrors below the
far level, plus the apex projection. Constant forms need no cuts.
A tilted segment can cross the far level or lie above it.

The virtual-source formula makes the far position affine in the
outgoing normalized slope for rays that have completed any fixed
physical reflection word. This makes the seven-cut rule applicable
to actual first contacts, with the ray's original speed.

For the 26-reflection example, Lean computes the exact virtual
source and certifies that every reachable ray following that word
has a clear final flight when its outgoing slope lies in the open
interval (40661786/15714495, 78483858/30009133). The boundary rays
reach the lower tip of the left tilt and the left tip of the near
mirror, respectively. The slope 128/49 of the known escape is
strictly inside this interval. The general four-mirror problem
remains open.

## Clearance down to the mirror endpoints

When a ray descends from the far mirror, its signed distance from
a tilted support varies affinely along the flight. It clears that
tilted segment if it lies strictly on the same side of the support
at the far level and at the height of the segment's lowest endpoint.
The endpoint may lie below the apex. Lean uses this test to continue
the corner-run proof on either tilt starting from an arbitrary
certified interior prefix.

A descending ray that misses the near mirror and passes both
endpoint tests is clear of all four mirrors. In a hypothetical trap,
a near-mirror miss reached from an interior prefix inside the wedge
therefore requires at least one of the two endpoint inequalities
to fail. This condition depends on the reachable ray and the actual
lower endpoints of the layout.

The previous 26-reflection example has a right tilt extending down
to -1/20. Lean now also proves escape by composing the geometric
right-tilt run, horizontal bridge, and left-tilt run. For its final
descent, the horizontal coordinates projected at the lower ends
of the left and right mirrors are respectively -120118140/69572993
and -2057164/7099285. Their supports have coordinates -2 and -1/5
there, so the final flight clears both. Its near-level coordinate
-30141284/9938999 is less than the near mirror's endpoint at -3.
The proof uses these exact projections independently of the
rational trajectory checker and verifies escape under both tip
conventions. The general four-mirror problem remains open.

## From the near mirror to the opposite tilted mirror

A near-mirror reflection can interrupt the run between a tilted
mirror and the far mirror. If the resulting upward direction lies
between the tilted support directions, the ray has only the far
mirror available on that leg. Without an open escape interval, the
far contact must be interior. The ray's signed horizontal drift per
flight is (K-H)*vx/vy and its direction returns to the original
descending direction after a near/far pair.

For an entire block, the first and last predicted near landings
suffice. The intervening near contacts lie between them in the same
segment. The wedge inequality is preserved and Lean forces each
predicted far contact in the reflecting interior.

The left tilt can then intercept the descending ray above the near
level. When that left contact is interior and the reflected ray
rises toward the wedge, Lean checks the next far landing using the
signed angular moment about the left corner. This connects the two
tilted/far sequences through the horizontal block.

The rational example starts at (0, 1/2), with tilted supports
x = plus or minus 4 times y and horizontal levels one and two.
It makes six right/far pairs, two near/far pairs, and five left/far
pairs. The two near coordinates during the horizontal block are
217992524/62360479 and -150689540/62360479. The first left contact
is at height 175928159/108445737, between the near and far levels.

The independent rational first-contact checker verifies all 26
interior reflections, the clear final flight, and persistence of the
same reflection word on an open interval under both tip conventions.
The general four-mirror case remains open.

## Continuing a corner run after the ray turns left

The return formulas now certify consecutive physical reflections
even when the direction has a negative horizontal component.
On a descending flight, the line stays to the right of the opposite
support down to the apex level if it lies strictly to the right at
both ends of that height interval. The proof interpolates the two
signed distances. The opposite tilt has no segment below the apex
under the stated hypothesis. A direct projection test excludes the
near mirror, leaving only the right tilt as a possible contact.
When the reflected direction then rises within the wedge from above
the near level, the far mirror is the only possible next contact.

The guarded run theorem iterates these tests without requiring that
the ray stay in the first quadrant. A separate final-leg theorem
allows the last tilted reflection to be below the near level and
point downward. The last descent still has to clear the near mirror.

In the rational example with supports x = plus or minus 4 times y,
the source is (0, 1/2), and the horizontal mirrors are at levels 1
and 2. The corner shot uses six tilt-far pairs followed by one more
tilted reflection. Two complete pairs begin with the horizontal
component already negative. Before the last reflection the ray
crosses level 1 at x = 217992524/62360479, beyond the near mirror's
end at 3. After the last reflection its line crosses the opposite
support below that mirror's lower endpoint.

Lean independently checks the exact thirteen-reflection physical
word and the clear final flight using the rational first-contact
checker. The geometric proof also certifies an open escape interval
under both endpoint conventions. Other exits from the guarded
sequence and the general four-mirror escape question remain open.

## Successive tilted and far mirror contacts

Aim from the source toward the right near corner of the two tilted
supports and the near horizontal level. Assume the right coefficient
q exceeds one and the left tilted mirror does not contain the apex
in its reflecting interior. If there is no open interval of escaping
directions, Lean forces the initial two reflections and every
successive predicted pair of interior reflections between the right
tilted mirror and the far mirror for as long as the incoming
horizontal components at the far mirror stay nonnegative.

The opposite mirror cannot interrupt this part of the trajectory.
In a hypothetical trap it contains its own near corner, so a segment
extending below the apex would have to contain the apex in its
interior. The near horizontal segment is also out of reach because
the descending ray crosses its level beyond the right support. On
the upward flight the two tilted supports and the near mirror clear
the ray. Lean then proves the forced contacts are interior by
perturbing the launch direction. Each successive far contact moves
strictly farther outward. The earlier bound on the number of returns
in this phase applies to the same sequence.

If the apex is on the right mirror, disjointness gives the condition
on the opposite mirror. Any missing predicted contact in the run
then certifies an open escape interval under both tip conventions.
The checked rational layout uses p = -4, q = 4, near and far levels
one and two, and the source (0, 1/2). All of the first five predicted
contacts are in their mirror interiors. The sixth would reach the
far level at x = 289220/38609, beyond the far mirror's endpoint
at 37/5, so the escape interval follows.

The proof covers the phase with nonnegative horizontal components.
The general exterior obtuse problem remains open.

## A bound on successive returns in the first quadrant

When a ray alternates between the horizontal mirror and a tilted
mirror on the line x = q times y with q > 1, each pair of reflections
rotates the velocity by the same angle. The squared speed stays
constant. While the incoming directions at the horizontal mirror
have nonnegative coordinates, the vertical component minus the
horizontal component grows by at least a fixed positive amount.
The audited Lean theorem
`ObtuseCornerQuadrant.physical_corner_quadrant_bound` proves that the
number N of these return steps satisfies

    N * (q - 1) <= 2 * (1 + q*q).

The bound depends only on the slope. It applies to the physical first
contacts, including reflecting tips. Two further theorems compute the
tilted contact height and the next horizontal landing from the signed
moment about the intersection of the supporting lines. These formulas
apply when those hits occur. The bound does not address paths after the
velocity leaves the first quadrant or paths interrupted by another
mirror. The general four-mirror escape question remains open.

## The fourth corner contact extends the required far span

For the steeper tilt with squared coefficient at least three,
`ObtuseFourthCornerContact.right_corner_four_bounce_prefix`
checks the exact first four physical reflections of the near-corner
ray in the absence of an open escape interval. The bounce order is
the steeper tilt, the far mirror, the steeper tilt again, and then the
far mirror again. All four contacts are interior. After the third
bounce, the ray moves upward strictly between both tilted supports.
It therefore has only the far mirror available. If its contact were
a tip, nearby rays on the other side would escape.

The fourth contact is strictly farther outward than the second.
`ObtuseFourthCornerContact.fourth_landing_lower_bound` bounds its
right-side position from below by

    q*K - (K-H)*(1+q*q)^2/(4*q*(q*q-1))

where q is the positive right-tilt coefficient in x = q times y,
and H and K are the near and far levels. The inequality is independent
of the source within the exterior obtuse triangle. The exact contact
test works on either side by reflecting the layout.

The checked example has tilted coefficients -2 and 2, source (0,1/2),
and horizontal levels 1 and 2. It satisfies all six earlier corner
requirements and both third-contact requirements. The fourth contacts
would occur at x = plus or minus 362/103. The far mirror only extends
to plus or minus 7/2, so the fourth-contact test verifies an open
escape interval under both tip conventions.

The general four-mirror escape question remains open.

## The steeper tilted mirror must receive its third contact

`ObtuseCornerFallback.common_escape_if_larger_tilt_third_contact_misses`
upgrades the earlier two-miss test. For the steeper of the two tilted
supports, if the prescribed third contact misses the interior of its
mirror, the original layout has an open interval of escapes. When the
absolute tilt coefficients agree, the condition applies to either mirror.

The first two hits of the corner ray are interior. After the far
horizontal reflection, the ray is moving past the near mirror and
toward its original tilted support. If it misses, the only other
possible contact is on the opposite tilt below the apex. For incoming
velocity (A, -B), with A and B positive, the vertical component after
that opposite reflection has the sign of (p squared minus one) B
plus 2 p A, where p is the negative slope of the opposite support.
The reflection law makes this quantity strictly negative when the
original tilt is steeper. The ray then leaves all mirror supports.
This escape survives from nearby launches even if the final left
contact is a reflecting tip. Consequently every sufficiently nearby
ray must hit the original tilt if no escape fan exists. Unfolding that
family rules out a tip at the prescribed third contact itself.

The third-contact height is above

    H + (K - H) * 2 * (s*s - 1) / (3*s*s - 1)

where H and K are the nearer and farther horizontal levels and s is
the absolute coefficient of the steeper tilt. This bound is independent
of the source inside the exterior obtuse triangle. The required
fraction of the horizontal gap approaches two-thirds for large s.
`ObtuseCornerFallback.common_escape_if_larger_tilt_is_short` certifies
a common escape interval from this bound alone.

The verified asymmetric example uses tilt coefficients -1 and 2.
All six earlier corner contacts are interior. The less steep left
mirror reaches its third contact at height 5/3. The steeper right
mirror ends at height 3/2, below its required height 37/21, and the
new test proves an escape interval under both tip conventions.

The general four-mirror escape question remains open.

## Interior corner contacts and a third-contact test

The normalized exterior obtuse layout still has four disjoint mirrors,
two of which are horizontal. We track the rays aimed at the two points
where the nearer horizontal support meets the tilted supports. From
each such corner the first rebound runs upward between the tilted
supports. In the absence of any open escape interval, both rays must
meet the far horizontal mirror strictly inside its segment, even with
reflecting tips. This follows from the persistence of the first
interior reflection and the fact that the far mirror is the only
possible next contact. A one-sided perturbation would escape if that
unique landing were a tip.

`ObtuseThirdCornerContact.interior_corner_contacts_of_no_fan`
proves the full six-point interior condition without a generic-source
assumption. It includes the two tilted near corners, the two direct
projections of the far corners onto the nearer horizontal mirror,
and the two far landings after a near-corner reflection.

For either steep tilt, the ray reflected again at the far mirror
moves downward and outward toward the same tilted support. The
computed return height is strictly between the two horizontal levels.
If the opposite mirror does not contain the apex, the ray's next
contact must reflect strictly inside its own tilted mirror at that
height. The near horizontal mirror is too far inward to intercept it,
and contact with the opposite tilt would occur at negative height,
forcing that mirror to contain the apex. Both disjoint tilted mirrors
cannot do this.

`ObtuseThirdCornerContact.common_escape_if_both_third_contacts_miss`
therefore gives an open escape interval if both tilts are steep
and both designated third-contact points miss the reflecting interiors.
The checked example has source (0, 1/2), tilted slopes -2 and 2 in
the coordinate x = slope times y, and horizontal levels 1 and 2.
It meets all six earlier interior requirements. The two third
contacts are at height 37/21, above the tilted segments' upper
height 3/2. Lean checks disjointness and an open escape interval
under both endpoint conventions.

The general four-mirror escape question remains open.

## Angular coverage required from one omitted mirror

`ObtuseOmittedMirrorProjection.exterior_trap_requires_projection_cover`
gives a quantitative condition on an exterior obtuse trap. Fix a mirror
and consider an open interval of launches that escape after deleting it.
A trapped launch must hit the deleted mirror before the corresponding
reduced escape would occur. The complete list of possible first visits
contains one word for a tilted mirror and four words for a horizontal
mirror. For a horizontal mirror there is a direct visit and one visit
after reflection from each of the three other mirrors.

For each word the proof unfolds the portion of the mirror that can still
receive early contacts. It clips the reflected image to the forward
half-plane and the tested slope interval. Its projected width is computed
from the endpoint slopes. The resulting windows can overestimate the
physical interception set because a listed visit may be blocked by
another mirror. Any gap in their union therefore certifies a whole open
interval of physical escapes in the original scene. A sum of projected
widths smaller than the reduced escape interval also certifies an escape
under both tip conventions.

`ObtuseOmittedMirrorProjection.escape_of_short_specular_band` makes
this a minimum-span test. A finite specular clipping round can bound
the early contacts in a candidate band. For each unfolded copy the
width is bounded by the band span times the copy's absolute affine
determinant divided by the square of a lower bound on the positive
endpoint forward coordinates. Adding these estimates gives an
explicit inequality that the band must satisfy for a trap to remain
possible.

The general four-mirror escape question remains open.

## Actual contact intervals required for an exterior obtuse trap

`ObtuseContactIntervals.exterior_trap_requires_contact_intervals`
proves that a hypothetical trap with the normalized exterior obtuse
supports must realize an open subsegment on each of its four mirrors.
Every point in the selected subsegment is reached by a physical ray
from the source that continues infinitely. On each tilted mirror the
hits occur at the first reflection. On each horizontal mirror the hits
occur within the first two reflections.

Deleting a tilted mirror gives an interval of direct escapes in the
reduced scene. Deleting a horizontal mirror gives an interval of
escapes with at most one reflection. An infinite ray in the full scene
must visit the omitted mirror by the time the corresponding reduced
escape occurs. There is a launch in the reduced escape interval that
avoids every unfolded tip. Its finite itinerary persists on an open
angle interval. Unfolding the last reflection expresses the launch
direction through a prescribed nearby point as a ratio of affine
functions of the point's position. The denominator stays nonzero.
All sufficiently close interior mirror points can therefore be
reached by rays that follow the same prefix.

`ObtuseContactIntervals.infinite_contact_survives_specular_clipping`
shows that the subsegments also survive all finite specular clipping
rounds. The result applies even when the candidate sets are larger
than the actual reachable sets.

A separate general criterion,
`ObtuseThreeSupportEscape.escape_if_countable_contacts_on_one_mirror`,
constructs an escape under both tip conventions when the possible
contacts on one mirror along infinite trajectories can be listed in
a sequence. It avoids every listed point by avoiding the launch
slopes of its unfolded images. This extends the singleton criterion
and does not require a generic source.

The general four-mirror escape question remains open.

## Escape when repeated clipping collapses one mirror

For the exterior obtuse configuration with a horizontal pair,
`ObtuseThreeSupportEscape.escape_if_any_specular_survivor_collapses`
proves an escape when the surviving contact set on any mirror is
empty or a singleton. The surviving set consists of points that pass
every finite specular clipping round. Each round keeps every bounce
of an infinite physical ray. In particular, a finite round bounding
one set by at most one point suffices for the new criterion.

A ray that reaches a fixed point after a specified reflection word
must aim at the point's reflected image in the unfolded plane.
There are finitely many words of each bounded length. Every open
slope interval therefore contains a launch that avoids all those
alignments and all unfolded tips. This reasoning covers both
horizontal signs and uses the existing exact first-contact rule.

Removing a tilted mirror leaves two horizontal supports and at
most one tilted support. A horizontal ray can choose the sign away
from the tilt. Removing a horizontal mirror leaves a triangle.
A ray aimed at the base vertex on the steeper side escapes directly
or reflects there once and then escapes. A reflection at a tip is
included. Either route gives an open interval of escape directions
in the reduced layout. If one of the chosen generic directions
were trapped in the full layout, its infinite trace would avoid
the removed mirror and contradict that reduced escape.

The criterion applies to both tip conventions and uses the original
mirror supports, the original source, and the exact physical
contact and escape definitions. It shows that a hypothetical trap
in this class must retain at least two distinct candidate contact
points on every mirror. The general escape question remains open.

## Exact first-tip counts for rational layouts

The search computes all launch directions whose first reflecting
tip is reached before a finite reflection horizon. It uses rational
arithmetic and supports any finite family of rational segment
mirrors and a rational source. It covers the entire launch circle
with four affine slope charts. Direction vectors are normalized to
maximum absolute coordinate one, and directions on chart boundaries
are counted once.

The search unfolds each reachable reflection prefix and keeps only
the intervals where the chosen mirror is reached first. At a tip,
the search records the slope and removes it before continuing the
remaining intervals. This includes exact tip contacts and excludes
endpoint alignments that are blocked or lie behind the ray. The
theorem `RationalCircleTipSearch.first_tip_directions_iff` says the
computed list represents exactly the real first-tip directions.

`RationalCircleTipSearch.short_escape_if_few_circle_tips` connects
the computed count to the previous bound from the longest mirror
and the minimum gap. A count below the bound certifies a physical
escape before the same horizon.

The worked layout has supports x = -(15/2)y and x = 16y, horizontal
levels 1 and 2, and source (1127/2500, 23/25). The following are the
first-tip counts over the full launch circle.

| Reflection horizon | First-tip directions |
| ---: | ---: |
| 1 | 3 |
| 4 | 12 |
| 8 | 44 |
| 12 | 97 |

The kernel checks the first two counts in `FirstTipBenchmark`.
All four are reproducible by evaluating the verified algorithm in
the same module. The general four-mirror escape question remains
open.

## A finite-depth escape test from first-tip directions

Fix disjoint segment mirrors and a source outside the mirrors.
If every ray in a slope interval survives a given number of
reflections, the interval must contain enough directions that reach
a reflecting tip for the first time before that depth. The required
number grows at least linearly with the depth. The proof counts
physical first contacts, including tip events at exceptional sources.
It applies to any finite collection of segments.

For launch directions (1,u) on a slope interval inside [-M,M],
let S bound the length of the longest segment and let delta be a
positive lower bound on the Manhattan distance between distinct
segments. Set A = 2(1+M)^2 S/delta. If at most C distinct first-tip
directions occur before depth k in an interval of width W, then
W(k-1) > (C+1)A guarantees a ray escaping with fewer than k
reflections. The certificate accepts any list containing those
directions. Extra entries merely weaken the inequality.

An interval without a first tip or a short escape has the same
finite itinerary at every slope. Unfolding converts that itinerary
into straight flight. At a common final mirror, the landing points
are separated by at most the length of that segment. The distance
between mirrors sets a minimum flight length. Together these bound
how wide the interval can be. The proof partitions the launch interval
into disjoint windows and counts a distinct first-tip direction in
each window unless an escaping ray already exists.

`MirrorCircleTipBudget.circle_tip_count_or_escape` extends the count
to four disjoint sectors of the launch circle. With each sector's
slope in [-R,R], where 0 < R < 1, a reflection horizon k and an
integer m with mA < 2R(k-1) give either an escape before k or at
least 4m distinct first-tip directions. Here M = R. The output
normalizes each velocity to maximum absolute coordinate one.

`MirrorGeometricWordWidth.escape_of_sublinear_first_tip_count`
also gives escape if, along a sequence of horizons, the number of
actual first-tip directions grows sublinearly in the horizon.
This provides a new sufficient condition for escape. Whether one
of the conditions applies to every layout in the exterior obtuse
case remains open.

## Escaping layouts with arbitrarily long shortest escapes

For every integer N, Lean verifies a four-mirror configuration
that has an escaping ray and in which every escaping ray reflects
more than N times. The mirrors are disjoint, exactly two are parallel,
the source lies inside the exterior obtuse triangle, and tips reflect.
The theorem is `ObtuseWideRateExit.no_uniform_bound_on_shortest_escape`.

The mirrors form a widening wedge with two horizontal segments. At the
lower segment, a ray can alternate for a long time with the left mirror.
The horizontal velocity increases by a positive amount as long as the
ray stays in the required part of the recurrence. A continuity argument
chooses a width that places the last alternating reflection in the
narrow range needed for escape. Rational approximation preserves the
strict inequalities for every contact in that finite path.

The last two reflections are on opposite sides of the apex. After the
right mirror, the ray continues up and outside the wedge, beyond both
horizontal mirrors. The earlier lower-bound theorem then excludes
every sufficiently short escape in the same configuration.

This leaves open whether every layout in the exterior obtuse case has
an escaping ray.

## Lean verification of the 9,400-reflection escape

`ObtuseWide9400Escape.escape_after_9400` checks the full 9,400-reflection
route for the layout with widening factor 54871/165. The proof uses
the original reflecting-tip first-contact relation and checks a clear
final half-line. `escapeWord9400_length` counts the reflections, and
`unit_speed_escape_after_9400` gives the same word at unit speed.
The previously verified lower bound of 83 applies to all escaping
directions in this layout.

After the first two reflections, 4,698 consecutive pairs alternate
between the left and lower mirrors. The angular moment about the
intersection of their supports gives each contact position. A two-hit
lemma shows that the resulting legs have no earlier mirror contacts.
An exact rotation acts on the velocity at each pair.

Integer bounds on a fixed grid enclose that velocity for the whole
alternation. Each of the 147 blocks checks its starting and ending
enclosures, rounding outwards to retain rigorous bounds. Lean checks
the exact terminal velocity with binary powering and the final two
hits with the rational first-contact checker. The included Python
replay independently checks the same route. The general escape
question remains open.

## Earlier angle certificates

For a fixed four-mirror layout in this case, the corner bounds give a limit on how long a trapped ray can avoid two specified behaviors. In every sufficiently long block, the ray hits the lower horizontal mirror from above or hits both tilted mirrors from their interior sides.

The velocity after a given sequence of reflections is a linear transformation of the launch velocity. For a downward ray written `(u, -1)`, each arrival in the block can be tested by one affine function of `u`. A word without the required signs can be excluded from the trapped-ray candidates for that launch slope, before checking any of its landing positions.

At a fixed source, the first-contact tests are also affine in `u`. Their zeros, together with the zeros of the signed arrival tests, cut the slope line into intervals. A representative with no qualified physical word certifies escape across its interval. `open_escape_interval_of_no_qualified_word` states this certificate. The contact guards still include transverse exact hits at reflecting tips.

The theorem `escape_from_pruned_steep_landing_cover` applies the same test before a steep horizontal return. To use the angular-width bound, the landing-window cover only needs to account for steep return words with the required signed arrivals earlier in their itinerary. If the combined angular width of those windows is smaller than the launch interval, Lean proves there is an escaping ray in the interval.

These are conditional certificates. The general escape problem still requires a width bound or another argument that succeeds for every eligible layout.

## Earliest qualifying steep returns

`ObtuseFirstSteepReturn.lean` assigns each downward launch the shortest
eligible word in the bounded return search. Eligibility requires a
physical reflecting-tip path, the signed corner arrivals, a final
horizontal mirror, and a sufficiently downward departure. Two affine
sign tests impose the final speed bound, including at exact cut angles.

The selected word is constant on each open interval between the cuts.
For two slopes with the same selected word, their separation is bounded
by the width of the final mirror divided by the number of intervening
flights, up to the explicit chart and mirror-clearance factors. If a
pair in a cut-free interval exceeds that bound for every possible
return word, the entire interval has empty search results. An empty
result for the guaranteed return bounds certifies physical escape
under the reflecting-tip convention.

The Lean search is a finite specification over real-valued guards.
The new theorems establish the certificate and width bound. It remains
to prove that a sufficient exclusion occurs for every remaining layout.

## Search only prefixes of the traced path

`ObtuseReachableSteepReturn.lean` follows the physical first-contact
guards until the ray has no further contact or the reflection budget is
reached. For a budget of N reflections, at most N+1 prefixes are tested.
Disjoint mirror segments make the next physical mirror unique, so every
eligible word from the full search appears among these prefixes.

The cut forms are taken from the traced charts, the signed arrivals
along the trace, and the two final velocity tests per prefix. A sample
with an empty search proves escape throughout its cut-free interval
when the return bounds apply. A trace that runs out of first contacts
before the budget also certifies escape without the return bounds.
All of these results use the reflecting-tip contact relation.

The search is a Lean specification over real-number guards. The general
four-mirror case still requires an argument that supplies a certified
escaping direction for every remaining layout.

## Verified twenty-five-reflection example

The rational trace follows checked first contacts with exact rational
arithmetic. The bridge in `RationalContactTrace.lean` proves that a
verified escape word agrees with the physical downward trace whenever
the trace budget includes all its reflections. Lean's kernel checked
the concrete arithmetic in `ObtuseDeepTraceExample.lean`.

The supports are `x = -9y`, `x = 8y`, `y = 1`, and `y = 7`.
From the source `(686/125, 49/50)`, direction `(-69/10, -1)`
alternates between the left tilted mirror and the lower horizontal
mirror. After the thirteenth left-mirror hit and twelfth lower-mirror
hit, the ray misses every mirror. An open interval around the chosen
direction follows the same route under both tip conventions. The proof
permits any pairwise-disjoint segments fitting the extent ranges in the
file. In the concrete layout, every moving launch initially hits a
mirror interior.

The result covers this family of layouts. The general four-mirror case
remains open.

## Arbitrary upper height and span

The same first 25 reflections are certified for any real upper height
`K > 1`. The rational height check places the source and all 25
reflection points at or below height one. Each intervening straight
flight stays below the upper mirror, so its position and length cannot
change this prefix. The other three segments must still fit the stated
extent ranges.

The departure starts to the right of `x = 8y` and moves upward faster
to the right than that line. An upper mirror ending at or west of
`x = 8K` leaves the entire 25-reflection escape unchanged. An upper
mirror of unrestricted span may intercept the departure. After that
horizontal reflection, the ray stays to the right of the right tilt,
clears the lower mirror, and could meet the left support only below
`y = -16K`. When the left segment stops at or above that height, a
common open interval of launch directions escapes after 25 or 26
reflections, including if the original direction meets an upper tip.

The general four-mirror case remains open.

## Arbitrary lower extension of the left tilt

The left mirror can extend arbitrarily far below the apex. If the ray
reflects from the upper horizontal mirror and then reaches that left
extension, its second reflection sends it down below every other
mirror. The last two possible hits can be interior contacts or tips.
The same central launch and an open interval around it escape under
both endpoint conventions, even when these two hits are both tips.
The original coverage and separation assumptions on the lower three
mirrors still apply.

`ObtuseUpperLeftDeparture.lean` proves the geometric continuation for
general positive tilt magnitudes k and q satisfying `k*k - 1 ≤ 2*k*q`.
The departing ray must point upward to the right of the right support
and move farther right than it per unit height. The lower horizontal
mirror stays west of the right support and the right tilt stays at
nonnegative height. Two affine determinants show that an open interval
following the checked lower itinerary retains the necessary departure
position and velocity.

## The limiting launch through the apex

`ObtuseDeepApexLimit.lean` checks the exact rational launch obtained
by unfolding the apex through the first 24 reflections. Its 25th
reflection occurs at the apex, and the departure has the strict upward
and rightward velocity inequalities. On one side of this launch,
the last reflection moves below the apex and the ray escapes. The
variation is proved with two affine determinants on the unfolded chart.

For the supports `x=-9y`, `x=8y`, `y=1`, and `y=K` with `K>1`,
the fixed source remains `(686/125,49/50)`. The segments must be
pairwise disjoint. The left mirror covers heights from `-1/50` to
`4/5`. The right mirror lies at nonnegative heights, so there is no
fixed positive cutoff at its lower endpoint. The lower horizontal mirror
covers `[-7,-27/10]` and ends on or before `x=8` on the right.
The upper mirror has unrestricted span. An open interval of launches
with the checked 25-reflection prefix escapes under both tip conventions.

The general four-mirror case remains open.

## Arbitrary spans of both horizontal mirrors

The eastward continuation now allows the lower horizontal mirror to
extend past the right tilted support. Once the ray is between the
horizontal mirrors, each complete crossing moves it right by
`(K-H)*U/V`, where `U>0` is the horizontal speed and `V>0` the
vertical speed in absolute value. The upper and lower mirrors have
finite right endpoints, so there can be only finitely many such
crossings. A downward departure that later reaches the left tilted
mirror reflects down below all the other segments. The same argument
includes reflecting tips and mirrors with transparent tips.

The exact 25-reflection prefix was checked again with unrestricted
possible extents at the lower horizontal support. The revised theorem
in `ObtuseDeepApexLimit.lean` allows any upper height `K>1` and any
finite spans at both horizontal levels, subject to disjointness and
coverage of `[-7,-27/10]` by the lower mirror. The left mirror still
covers heights `[-1/50,4/5]`, and the right mirror stays at
nonnegative heights. The supports and source remain fixed as above.

## Arbitrary left endpoints with the right mirror above the apex

The source and support lines are the same as in the preceding result.
When the right mirror lies at nonnegative heights and the lower
horizontal mirror covers `[-7,-27/10]`, every disjoint choice of left
mirror has a common open escape interval. A missing positive-height
point of the left support below the source gives a direct escape.
If no such point is missing, the left mirror covers heights from
zero to four fifths. Extend it below the apex to apply the deep
itinerary, then retract that extension. A removed contact occurs
while the ray is descending below every other mirror, and the ray
then escapes. Launch slopes avoiding the unfolded tips give a
common open interval for the original mirrors.

The exact apex certificate also now allows arbitrary right mirror
endpoints when the left mirror already covers `[-1/50,4/5]` in
height. The post-apex continuation avoids the right support even
when the right segment extends below height zero. Both horizontal
spans and the upper mirror height remain unrestricted apart from
the lower mirror's required coverage and the condition `K>1`.

## Arbitrary endpoints of both tilted mirrors

The theorem `common_interval_with_lower_coverage` in
`ObtuseDeepShortLeft.lean` needs only pairwise disjoint segments on the
supports `x=-9y`, `x=8y`, `y=1`, `y=K`, where `K>1`, and coverage
of the lower horizontal interval `[-7,-27/10]`. The source is
`(686/125,49/50)`. The two tilted mirrors and the upper mirror have no
extent restrictions beyond their supports and disjointness.

A downward aim through a missing positive-height point on the left
support either escapes immediately or reaches the right mirror below
the apex. The source slope bound `(q*q-1)*y <= 2*q*x` ensures that this
right reflection points down and west, away from every mirror. A regular
slope in the missing-point interval then gives escapes under both tip
conventions. In the remaining case the left mirror covers the apex, so
disjointness places the right segment on one side of it. If the right
segment is above the apex the checked alternating route applies with
the left-extension argument. If it is below the apex, a direct
downward-right ray escapes.

The general four-mirror problem is open.

## Nearby source positions

For each fixed arrangement covered by the preceding theorem, Lean proves that
a two-dimensional neighborhood of the source remains inside the triangle and
off all four mirrors. One direction, chosen for that arrangement, escapes
from every source in the neighborhood under both tip conventions.

The proof picks a slope in the escape interval that avoids all later
unfolded endpoint alignments. Its finite path then has interior reflections
and a clear last leg. These conditions survive small source changes with the
mirrors and direction fixed. The radius can depend on the arrangement.

## Varying source and launch angle together

The theorem `clear_escape_persists_jointly` in `MirrorJointClearEscape.lean`
tracks one clear finite escape while the launch position and direction
change independently. It assumes the sample direction is transverse to
the mirror supports in the unfolded frame at each prefix of its reflection
sequence. On a common interval of escaping directions, a sample can be
chosen to avoid all unfolded endpoint directions and parallel directions.

Each unfolded mirror crossing has a time and a segment parameter. Their
ratios vary continuously where the direction is transverse. At each
reflection the target crossing remains inside the segment and later than
the previous hit. The competing crossings either remain outside the
flight's time window or miss their segments. The final flight remains
clear. The proof uses the existing hit and escape definitions.

For the supports `x=-9y`, `x=8y`, `y=1`, and `y=K` with `K>1`, the
lower horizontal coverage condition still suffices. For each arrangement
there is a neighborhood of the reference source and a common angle
interval whose launches all escape using one reflection sequence. The
neighborhood, interval, and sequence can depend on the arrangement. The
concrete example keeps its exact 25-reflection sequence across such a
product of source positions and directions. Both tip conventions give the
same escape.

## An explicit source and launch box

In `ObtuseDeepNumericBox.lean`, Lean checks all choices within
`1/5000` of the two source coordinates `(686/125,49/50)` and within
`1/5000` of the vertical launch component `-1`. The horizontal launch
component is fixed at `-69/10`. The supports are `x=-9y`, `x=8y`,
`y=1`, and `y=K` for any `K>1`. The left mirror covers the heights
`[-1/50,4/5]`, the right mirror stays at or above `y=1/100`, and the
lower horizontal mirror covers the horizontal span `[-7,-27/10]`.
The upper mirror can have any span. The lower mirror can extend in
either direction from the required span.

For every launch in the box, the first 25 reflections alternate
between the left tilt and lower horizontal mirror. Rational error
bounds track the contact time and location at each step. They show
that the target contact is interior and no competitor can be hit
first. All 25 reflection points are at or below height one. The
outgoing leg meets the existing eastward escape criterion under both
tip conventions, allowing further reflections where necessary.

## A lower gap can make the ray escape sooner

For the same launch box and tilted-mirror assumptions, the lower
horizontal mirror can have arbitrary endpoints if the upper mirror
misses the relevant projections. For each lower landing at horizontal
coordinate `X` in `[-7,-27/10]` that is outside the reflecting interior
of the lower mirror, require the upper mirror to avoid the closed
interval from `X-3(K-1)` through `X+3(K-1)`. A sufficient special case is
that the upper mirror lies strictly outside the interval from
`-7-3(K-1)` through `-27/10+3(K-1)`.

At every planned lower reflection the ray is rising inside the widening
wedge, and its horizontal drift per unit of height has magnitude less
than three. When the lower mirror reflects the ray, the certificate
continues. When it misses, the tilted mirrors remain out of reach and
the upper mirror misses the projected crossing. The skipped-tip case
is included, so each convention independently gives escape.

The general case where an omitted lower landing can redirect a ray to
the upper mirror remains open.

## Two closely spaced horizontal mirrors

For the existing box around source `(5.488,0.98)` and direction
`(-6.9,-1)`, suppose the upper mirror is at most one millionth of
a unit above the lower mirror. The left tilt still covers heights
`[-1/50,4/5]` and the right tilt starts at or above height `1/100`.
The upper horizontal span is unrestricted. Require both endpoints
of the lower mirror to lie outside each interval in
`roundedCrossingBands`. The list is in `ObtuseDeepNumericBox.lean`.

A ray that misses the lower mirror on ascent can reflect from the
upper mirror. Its crossing on descent is horizontally displaced by
twice the cap height difference times the ray's horizontal speed
divided by its upward speed. The endpoint guard keeps both crossings
on the same side of each lower endpoint, so the ray also misses the
lower mirror on descent. The numeric certificate encloses both cap
choices at every step. The ray either escapes through a gap in both
caps or continues to the next tilted reflection, eventually reaching
the proved eastward escape. This holds under both tip conventions.

The concrete disjoint example has lower span `[-6.3,-4.2]`, upper span
`[-8,-2]`, and separation `1/1000000`. Its 25-reflection word contains
13 left-tilt reflections, four lower horizontal reflections, and eight
upper horizontal reflections. The verified final flight misses all
mirrors. The argument leaves open the configuration in which the
upper reflection sends the ray onto the lower mirror after it was
missed on ascent.

## Free horizontal spans and free left extent

For the same supports and cap separation at most one millionth of
the lower height, consider each coordinate of the source within
`1/200000` of `(5.488,0.98)`. Lean now proves an open interval of
escaping directions for arbitrary endpoints on the left mirror and
both horizontal mirrors, subject to pairwise disjointness. The
right mirror still starts at or above height `1/100`.

With the original left coverage, we test three angle intervals
centered at vertical components `-1.0002`, `-1`, and `-0.9998`, with
horizontal component `-6.9`. Each trial uses vertical tolerance
`1/1000000`. Its crossing bands enclose both lower crossings around
any possible upper reflection. The kernel checks that the bands of
different trials are disjoint even when the crossings occur at
different reflection numbers. Each lower endpoint can therefore
rule out at most one trial. At least one trial works for every source
in the stated smaller source box, and for any upper span.

If the left mirror misses a point at a positive height no greater than
`4/5`, the direct gap argument gives an escape interval. Otherwise an
auxiliary extension below height zero supplies the needed coverage.
Removing that extension preserves a reflecting-tip escape. A direction
avoiding unfolded endpoints then gives a common open interval for
both tip conventions. In this final result the escape interval may
depend on the source position.

The right cutoff, support slopes, source box and cap separation
remain restrictions. The general four-mirror question is open.

## A second route through the apex

For the supports `x=-9y`, `x=8y`, `y=1`, and `y=K` with any
`K>1`, the reference source `(686/125,49/50)` has a common
escape interval if the lower mirror covers `[-41/5,-19/4]`.
Subject to pairwise disjointness, the endpoints of the left,
right and upper mirrors are unrestricted. In particular there
is no prescribed minimum height for the right segment.

The exact aim alternates between the left tilt and the lower
mirror for thirteen rounds, then reflects at the apex. This
27th reflection sends the ray down and right. It moves away
from the left support, remains east of the right support, and
stays below the horizontal levels. Lean verifies the prescribed
interior first contacts, the altitude bound, and the clear last
flight. The open interval of nearby directions keeps the same
word when the left mirror covers the needed heights.

A gap on the left support can yield a shorter escape. When
the left mirror covers the positive heights needed by the exact
route, it can be extended slightly below the apex and then
retracted using the earlier escape-transfer theorem. Disjointness
places the right mirror entirely above or entirely below the
apex in this part of the proof. The below-apex case also has a
direct escape.

The new western coverage span and the earlier span
`[-7,-27/10]` each suffice. For every layout in either family,
Lean proves that a neighborhood of the reference source and
an interval of launch directions share a clear escape word.
Both neighborhoods may depend on the arrangement. The
general four-mirror problem remains open.

## Aiming when either horizontal mirror can reflect the ray

Each time a ray reflects off a tilted or horizontal mirror, reflecting
the room across that mirror makes the ray continue along a straight
line in the reflected copy. Applying this construction to a proposed
sequence of lower and upper hits gives a copy of the point where the
tilted supports meet. Aiming at that copy gives a candidate escape ray.

`ObtuseMixedCapAim.lean` proves a formula for this aim and bounds how
far it can move when lower reflections switch to the upper mirror.
For the reference source and tilted supports, with levels 1 and K at
most one millionth apart, the change in normalized launch slope is at
most 15 times the level separation after twelve horizontal turns and
105 times the separation after thirteen. If the proposed sequence
occurs at its computed aim and the left mirror covers the apex, the
proper final reflection sends the ray out. These lemmas allow either
choice of horizontal mirror at every turn.

The theorem `verified_mixed_cap_escape` checks a family that takes five
lower reflections, two upper reflections, and five more lower
reflections before its last hit on the left mirror. The upper level
is 1 plus one millionth. The lower mirror starts at or to the right
of -6.89 and covers the interval [-6.81, -2.8]. The upper mirror
covers [-6.91, -6.9] and the left mirror covers heights [-0.01, 0.8].
The right mirror may start arbitrarily close to the apex at
nonnegative height. The exact first contacts agree with the computed
aim and the ray escapes under the reflecting-tip convention.

The general problem still needs an argument that finds a realized
escape sequence or another escaping launch for every remaining
arrangement.

## Varying the upper height and three mirror spans

`ObtuseMixedCapBand.lean` proves escape for the reference source
`(686/125, 49/50)` and supports `x=-9y` and `x=8y`, with horizontal
levels 1 and K and any real height separation in `(0, 1/1000000]`.
The lower mirror starts at or to the right of -6.89 and covers
[-6.81, -2.8]. The upper mirror may have any span. If an intended
upper contact falls outside that mirror, the ray can instead escape
on that flight.

The ray starts along a line aimed at the unfolded copy of the apex.
That copy depends affinely on the upper height. The polynomial
checker verifies the first contacts across the entire height range
and reaches a last downward flight to the apex. Until that hit, the
ray is strictly to the left of the right support. After reflection it
is rising and fast enough to stay to the right of the right support.
The continuation proof allows additional horizontal reflections.
The apex can be a reflecting tip.

If the left mirror leaves any positive gap through height 0.8, an
earlier aiming argument gives an escape. Otherwise it covers the
whole required span from the apex to height 0.8. Combining the
cases proves `escape_with_arbitrary_other_spans` for any pairwise
disjoint layout with the stated lower-mirror coverage. The other
three segments have unrestricted endpoints on their supports.

The theorem `escapes_on_mixed_cap_band` also gives a common interval
of directions `(-1,-s)` for all heights in the band when the left
mirror spans heights -0.01 through 0.8 and the right mirror starts
at or above 0.001. In that case every s in [0.143939, 0.143942]
escapes under the reflecting-tip convention.

The overall conjecture still requires handling other mirror
locations, heights, support angles, and sources.

## Choosing an escape route from the lower left endpoint

`ObtuseMixedLeftEndpoints.lean` gives a separate constructive
certificate when the upper level is at most one millionth above the
lower one and the lower right endpoint is at or to the right of -2.8.
The lower left endpoint can be anywhere. The other three segments
have arbitrary spans.

Six ranges cover the whole line of possible left endpoints. The
checker assigns each range a sequence of twelve or thirteen
horizontal reflections, choosing the upper mirror where the ray
misses the lower one. Their unfolded apex targets depend on the
upper height. Lean verifies the first-contact guards over the
continuous parameter range, including directions that escape early
if an optional upper contact is absent.

After the final left reflection at the apex, the shorter route
climbs to the right of the right support. The longer route
descends to the right and misses all four mirrors. A separate
case escapes through a gap in the left tilted mirror when it
does not cover the heights needed by the selected itinerary.

## All four mirror spans at the reference source

`ObtuseReferenceAllSpans.lean` proves reflecting-tip escape for all
pairwise disjoint segments with supports `x=-9y`, `x=8y`, `y=1`,
and `y=K`, from `(686/125,49/50)), provided
`1 < K ≤ 1 + 10/3077`. Each of the four segments can have arbitrary
endpoints on its support.

The rays aimed just below the two upper corners provide a geometric
test. If the lower mirror misses one of the projected corner
crossings, one of these rays escapes. Thus a trapping layout would
need its lower mirror to cover both projections strictly. For the
given height bound, those projections bracket the interval
[-7, -2.7]. The verified 25-reflection argument already supplies an
escape whenever the lower mirror covers that interval. This rules
out trapping for the entire stated family.

The result fixes the source location and both tilt angles. It
leaves the general four-mirror problem open.

## A rectangle of source positions with all four spans free

`ObtuseSourceRectangleAllSpans.lean` lets the source vary over the
entire rectangle `5.3 ≤ x ≤ 5.7`, `0.95 ≤ y ≤ 0.99`. The tilted
supports are `x=-9y` and `x=8y`, with horizontal mirrors at 1 and K.
For every point of the rectangle, all four segments have arbitrary
endpoints on their supports, subject to pairwise disjointness.

The theorem `escape_for_rectangle_at_close_heights` gives a
source-dependent height bound. It allows any `K>1` satisfying
`(K-1)*(x+9*y-2) ≤ 2*(1-y)`. The uniform corollary permits
`1<K≤1+2/1261` throughout the rectangle. At the reference point
the source-dependent bound gives the earlier value `1+10/3077`.

If the lower mirror misses the necessary corner projections,
a launch near an upper corner escapes. Otherwise that mirror
covers [-7, -2.7]. A gap in the positive part of the left mirror
also gives an escape. In the remaining case, aim at the fixed
unfolded copy of the apex from the chosen source point.
Interpolation of four rational descriptions verifies a physical
25-reflection escape across the rectangle. The final hit may be
at a reflecting tip. After it the ray travels upward and outward
past the right tilted support. The full problem with freely
varying tilt angles and height separations remains open.

## Varying the right tilt

`escape_for_rectangle_with_right_tilt` lets the right support
move from `x=8y` to `x=q*y` throughout the same source rectangle.
It applies whenever `q≤8` and the source is strictly inside that
support, expressed as `x<q*y`. It retains the source-dependent
height inequality from the fixed-tilt result and permits
arbitrary pairwise disjoint mirror spans.

The outgoing direction at the apex moves rightward faster than
the right support for all these tilts. Before the apex, the
alternating flights lie between endpoints whose positions
keep the ray west of the right support. The straight-flight
geometry in `ObtuseAlternatingApexOrder.lean` verifies that
none of these flights hits the right mirror first. This allows
the same rational contact certificate to serve every allowed
right tilt.

The uniform theorem `escape_for_rectangle_with_uniform_tilt_and_height`
covers the whole source rectangle, every `6.1≤q≤8`, and every
`1<K≤1+2/1261` at once. The left support is still `x=-9y`.
`escape_for_rectangle_at_physical_scale` applies the same theorem
at any positive lower height H, with source coordinates divided
by H and upper height at most `(1+2/1261)*H`.
The general four-mirror problem remains open.

## Varying both tilted supports

`ObtuseBothTiltBands.lean` proves escape with the left support
`x=-k*y` and the right support `x=q*y`, for the source rectangle
`5.486≤x≤5.49`, `0.978≤y≤0.982` and any pairwise disjoint mirror
segments on the stated supports. Each theorem allows every
`8.95≤k≤9.003`. The horizontal levels are normalized to 1 and K.

- `escape_for_both_tilts_at_close_heights` allows `6.1≤q≤8` and
  `1<K≤1+1/375`.
- `escape_for_wider_right_tilts` allows `6.1≤q≤11` and
  `1<K≤1+1/1100`.

The arithmetic checker subdivides the left-tilt interval and
proves contact and departure inequalities on each subinterval.
A ray either escapes through a gap or reaches the apex by
alternating between the left and lower mirrors. The first theorem
uses twelve horizontal reflections before the final apex hit.
The second uses thirteen horizontal reflections and a descending
departure. The outside-the-wedge argument supplies an escape
direction under the reflecting-tip convention, with no specified
span on any of the mirrors.

These are subfamilies of the general four-mirror problem.

## A wider source rectangle with both tilts varying

`OrientedApexCorners.lean` proves that the oriented contact and
departure inequalities can be checked at the four corners of
a source rectangle. Their coefficients may depend on the left
tilt, and the inequalities are affine in the source when that
tilt is fixed. The interval certificate carries separate
enclosures for the four corners until the end of the itinerary.

In `ObtuseBothTiltBands.lean`,
`escape_for_both_tilts_in_wide_source_box_uniform` covers every
source with `5.3≤x≤5.7` and `0.95≤y≤0.99`. It applies to
`x=-k*y` with `8.95≤k≤9.003`, `x=q*y` with `6.1≤q≤10.7`,
and horizontal levels 1 and K with `1<K≤1+1/2000`.
All four mirror endpoints are arbitrary on their supports,
subject to pairwise disjointness.

The source-dependent theorem
`escape_for_both_tilts_in_wide_source_box` permits any positive
horizontal gap satisfying
`(K-1)*(x+k*y-(k-41/5)) < (k-41/5)*(1-y)`.
The checked itinerary uses thirteen horizontal reflections
before the last hit at the apex. The corner-projection bounds
supply the required lower-mirror coverage.
The theorem handles a missing apex separately through a gap in
the left mirror.

The remaining general four-mirror problem allows sources,
tilts, and separations outside these regions.

## Wider left tilt from paired rotations

`escape_in_wider_left_tilt_band` in `ObtusePivotTiltBand.lean`
covers the full left-tilt interval `8.95≤k≤9.5`, with right tilt
`6.1≤q≤10.7`, source rectangle `[5.3,5.7] × [0.95,0.99]`,
and horizontal levels 1 and K with `1<K≤1+1/2000`. The mirrors
can be any pairwise disjoint segments on the given supports.

The lower horizontal line and left tilted line meet at `(-k,1)`.
Two reflections about those lines compose to a rotation about that
intersection. Recomputing the origin and target from this fixed
point at every pair avoids carrying forward the interval coordinate
uncertainty from earlier pairs. Lean checks the itinerary at the four
source corners on slope intervals obtained by at most six subdivisions.
The exact arithmetic is checked by the Lean kernel. The geometry proof
then builds an escaping ray under the reflecting-tip convention,
using the gap alternative when the left mirror misses the apex.

The general four-mirror case remains open.

## Selecting the number of reflection pairs

`escape_in_adaptive_left_tilt_band` in `ObtuseAdaptivePivotBand.lean`
covers every `10.9≤k≤14.9`. The right tilt, source rectangle,
horizontal gap, disjointness, and reflecting-tip convention are as
in the preceding theorem. The earlier interval `8.95≤k≤9.5`
is also covered. This proof leaves the interval between these two
ranges and arrangements outside their hypotheses open.

As the left support moves, the rotation from a pair of reflections
gets smaller. The proof chooses between sixteen and twenty-one pairs
on six adjacent slope intervals. A lower landing bound that depends
on the left tilt stays within the portion of the lower mirror forced
by the far-corner projection. It allows the same geometric argument
to use the six arithmetic certificates. The resulting theorem
permits arbitrary segment lengths subject to pairwise disjointness.

## A continuous unbounded range of left tilts

`escape_above_left_tilt_threshold` in `ObtusePivotBridge.lean`
covers every `k≥10.9` for tilted supports `x=-k*y` and `x=q*y`.
The other hypotheses are the source rectangle
`[5.3,5.7] × [0.95,0.99]`, right tilt `6.1≤q≤10.7`, and
horizontal levels `1<K≤1+1/2000`. All four disjoint segment
extents are arbitrary. The proof uses the reflecting-tip relation.

The earlier finite theorem covers `10.9≤k≤14.9`. Fourteen
certificates with 22 through 35 reflection pairs extend that
coverage to `24.28`. For `k≥24`, the rotation argument chooses
the pair count analytically, with no upper bound on k. The unfolded
chord stays outside the radius set by the far-left projection. An
area identity gives upper bounds on the first two landings, and
convexity and the final crossing bound handle the intermediate
ones. The final reflection moves right fast enough to escape.

The theorem `escape_for_unbounded_left_tilts_with_source_margin`
also permits `x∈[1,5.7]` and `q∈[1,10.7]` for `k≥24` if
`x<q*y≤2*x`. The smaller interval `8.95≤k≤9.5` retains its
earlier proof. The general four-mirror case remains open.

## A gap bound relative to the source height

`escape_for_large_left_tilts_at_relative_gap_scaled` in
`ObtuseHalfTurnScaled.lean` applies when the intersection of the two
tilted supports is at the origin. Write `H>0` and `K>H` for the
horizontal levels and let the tilted supports be `x=-k*y` and `x=q*y`.
The theorem allows

- `k≥100` and `1≤q≤10.7`
- `H≤x≤5.7H` and `0.71H≤y<H`
- `x<q*y` and `(q*q-1)*y≤2*q*x`
- `K-H≤(H-y)/14`

The segment extents are arbitrary, subject to pairwise disjointness.
A normalized version and its left-right reflection are in
`ObtuseHalfTurnEscape.lean`. For example, at `H=1` and source
`(3,0.71)`, Lean checks the hypotheses for `k=100`, `q=6`, and
`K=1.02`.

The proof separates the margin for the first reflection from the
clearance of the unfolded chord. The new chord radius is
`3*k/40-19/48` in normalized coordinates. It permits the far-left
projection associated with a gap up to one fourteenth of the
source's vertical distance below the lower horizontal mirror.

## All source heights with a height-dependent gap

`escape_for_large_left_tilts_with_height_adaptive_phase_scaled` in
`ObtuseHeightAdaptivePhaseScaled.lean` allows every source height
`0<y<H`, where `H>0` is the lower horizontal level. The upper level
`K>H` satisfies `K-H≤(y/H)*(H-y)/14`. With the tilted supports
`X=-k*Y` and `X=q*Y`, the remaining bounds are `k≥100`,
`1≤q≤10.7`, `0≤x≤5.7H`, `x<q*y`, and
`(q*q-1)*y≤2*q*x`. The conclusion applies to all pairwise
disjoint mirror extents and includes reflecting endpoints.

At normalized height `H=1`, the proof chooses an endpoint height
for the orbit equal to the larger of 4 and the smaller of
`k*y/5` and `9*k/50`. A low source allows a smaller height target
and stays within the first-reflection margin. The chord clearance
then supplies the required horizontal mirror coverage. When the
source is very low, its horizontal coordinate is bounded by
`q*y`, which provides the first-reflection margin directly.

Lean also checks the concrete instance `H=2`, `K=2.003`,
`k=100`, `q=6`, and source `(0.2,0.05)`, for arbitrary
pairwise disjoint mirror extents on those supports. The general
four-mirror case remains open.

## Larger opposing tilts and arbitrary upper height for low sources

The new results allow `k≥100` and `1≤q≤k/4` for the left and
right supports `X=-k*Y` and `X=q*Y`. The proof chooses the
smaller of `k/8` and `11*k/(10*q)` as the orbit height target.
This keeps the final vertical component small enough to escape.
If this target is `a`, the normalized clearance radius is
`(25/57)*a-2/5`, written `radiusForTilts k q` in Lean.

With the lower level normalized to 1, the relative-gap theorem in
`ObtuseOpposingTilts.lean` allows `K-1≤(1-y)/(22*q)`,
`0≤x≤5.7`, and `0<y<1`. The source satisfies `x<q*y`.
Either the right mirror misses the apex in its relative interior, or
the source satisfies `(q*q-1)*y≤2*q*x`.

The arbitrary-upper-height theorem in `ObtuseOpposingTiltsScaled.lean`
applies at any lower level `H>0` when `0≤x`, `0<y`,
and `x+k*y≤H*radiusForTilts k q`. The same right-side and
apex placement conditions apply. There is no upper limit on K.
For instance, Lean checks `H=2`, `k=100`, `q=20`, and source
`(0.3,0.02)` for every `K>2` and arbitrary pairwise disjoint
mirror extents on these supports. The general four-mirror case
remains open.

## Equal tilted support magnitudes

The new theorem in `ObtuseBalancedTilts.lean` allows
`k≥100` and `1≤q≤k` for supports `X=-k*Y` and `X=q*Y`.
The source satisfies `0≤x≤(13/25)*k*y`, `x<q*y`, and
either the opposing mirror misses the apex in its relative interior
or `(q*q-1)*y≤2*q*x`. The construction selects an unfolded orbit
height between `27/20` and 4. Both signs of the vertical velocity
at the last reflection are bounded, so the departure works even
when the two tilt magnitudes are equal.

With lower level `H=1`, the relative-gap theorem allows
`K-1≤(1-y)/(10*k)`, with `0<y<1` and `x≤5.7`. The theorem
`escape_for_balanced_tilts_at_any_upper_height_scaled` in
`ObtuseBalancedTiltsScaled.lean` instead allows every `K>H>0`
when `x+k*y≤H/8` and the source and apex conditions above hold.
It applies to arbitrary pairwise disjoint mirror lengths, including
reflecting tips.

For example, Lean checks `k=q=100`, lower level 2, and source
`(0.051,0.001)` for every upper level greater than 2. The
general four-mirror case remains open.

## Comparable tilts and arbitrary apex placement

`escape_for_comparable_tilts_at_any_upper_height_scaled` in
`ObtuseBalancedApexPlacement.lean` assumes both tilt magnitudes are
at least 100 and the larger is at most 1.07 times the smaller.
For source `(x,y)`, it requires `y>0`,
`|x|≤(13/25)*min(k,q)*y`, and `|x|+max(k,q)*y≤H/8`.
The lower horizontal level is `H>0`. Any upper level `K>H`
is allowed.

Disjoint tilted mirrors cannot both contain the apex in their
relative interiors. The proof chooses the orientation according
to which one is missing the apex, and the rotation certificate
now permits the source on either side of the vertical axis.
The proof also covers a gap or a reflecting tip at the apex.

Lean checks an example with tilt magnitudes 100 and 105, source
`(-0.02,0.001)`, lower level 2, and every upper level above 2.
The example applies to all pairwise disjoint segment extents on
those supports. The general four-mirror case remains open.

## Choosing the orbit target from the tilt

`ObtuseTiltDependentPhase.lean` sets the unfolded orbit target to
`b(k)=29/20+6/k`. Both signs of the vertical departure are
bounded by this target. The normalized theorem applies when
`k,q≥40`, `q*b(k)<(3861/2000)*k`, and
`k*b(q)<(3861/2000)*q`. Either apex placement is allowed.

The scaled theorems use the simple sufficient condition that the
larger tilt is at most `6/5` times the smaller. In both cases
the source `(x,y)` satisfies `y>0` and
`|x|≤(9/20)*min(k,q)*y`. With lower level `H>0`, they cover

- every `K>H` if `|x|+max(k,q)*y≤H/5`
- every `0<y<H` if `|x|≤H` and
  `(K-H)*(6*max(k,q))≤H-y`

All segment lengths are arbitrary subject to pairwise
disjointness, and tips reflect. Lean checks an example with tilt
magnitudes 40 and 48, source `(-0.04,0.005)`, and lower level 2
for every upper level above 2. At lower level 2 and upper level
2.0006, the same tilts also admit a source at `(-1.8,1.8)`.
That source lies outside the earlier strip `|x|≤H/16`.
Both examples are in `TiltDependentPhaseExamples.lean`.

The short gap lets us bound the projections of the source
through the two far corners directly. Those bounds certify that
the lower mirror covers the landings of the unfolded ray
whenever an open escape fan has yet to be found. The sharper
bound on the radius of the unfolded source orbit allows the
same construction across the wider strip.

The general four-mirror case remains open.

## Sources near either tilted side

`escape_for_comparable_tilts_in_wedge_scaled` in
`ObtuseTiltDependentPhase.lean` applies when the tilt magnitudes
are both at least 40 and their ratio is at most 6/5. The source
may be anywhere strictly between the tilted sides and below the
lower horizontal line. Either size condition suffices.

- `|x|+max(k,q)*y≤H/5`, with any upper level `K>H`
- `|x|≤H` and `(K-H)*(6*max(k,q))≤H-y`

Here the tilted lines are `X=-kY` and `X=qY`, the two horizontal
lines have heights `H>0` and `K`, and the source has positive
height `y`. Pairwise disjoint segment extents are arbitrary, and
tips reflect.

To reach the first mirror between its corner and the apex, the
proof estimates where the folded chord crosses the tilted line.
The sharper inverse rotation keeps the horizontal source
coordinate in the crossing calculation. That removes the earlier
extra clearance requirement between the source and each tilted
side. Both source regions give the same bound on where a line from
the source through a far corner meets the lower horizontal line.

For example, Lean checks `k=40`, `q=48`, `H=2` and source
`(0.15,0.005)` for every `K>2`. It also checks source
`(1.9,0.04)` at `K=2.0006`. The right tilted side is at
`x=1.92` at the latter source height. Both examples are in
`TiltDependentPhaseExamples.lean`.

The general four-mirror case remains open.

## Escape from the far corner projections

Draw a line from the source `(x,y)` through each intersection
of a tilted support with the upper horizontal support. Each
line crosses the lower horizontal line. The distances of these crossings
from the respective lower corner, measured horizontally toward
the source, are

- left distance `(x+k*y)*(K-H)/(K-y)`
- right distance `(q*y-x)*(K-H)/(K-y)`

`escape_with_small_corner_projections_scaled` proves escape if both
distances are strictly below `5*H/19`. The source must satisfy
`|x|≤H` and be strictly inside the triangle of height `H`.
Both tilt magnitudes must be at least 40, with the larger at most
`6/5` times the smaller. Mirror lengths and apex placement are
arbitrary subject to pairwise disjointness, and tips reflect.

`escape_with_small_left_corner_projection_scaled` uses the stricter
bound on the left only when the right mirror does not contain the
apex in its relative interior. It allows right distances strictly
below `(q+1/3)*H`. The construction chooses its clearance radius
between the incoming projection distance and the limit allowed by the
unfolded chord.

The examples use tilt magnitudes 40 and 48 and lower height 2.
From source `(0,1.8)`, Lean checks escape at upper height 2.00115
for arbitrary apex placement. The gap 0.00115 is about 66 percent
larger than the previous sufficient gap of `1/1440` for that source.
From source `(-1.8,0.05)`, Lean checks escape at every upper height
above 2 when the right mirror does not contain the apex in its
relative interior.

The general four-mirror case remains open.

## Corner projections at smaller tilts

`escape_with_small_corner_projections_at_phase_scaled` retains the
same two projection bounds of `5*H/19` and applies to tilt magnitudes
`k,q≥24`. With `b(a)=29/20+6/a`, it requires
`q*b(k)<(3861/2000)*k` and its reflected counterpart
`k*b(q)<(3861/2000)*q`. A ratio at most `113/100` between the
larger and smaller tilt magnitudes is sufficient when both are at
least 24. The source must satisfy `|x|≤3*H/4` at that threshold.
It may be as far out as `|x|≤H` when both magnitudes are at least 28.

The departure condition also supplies the coefficient needed at
the first tilted crossing. The orbit radius is checked against the
actual allowed source strip. This preserves both orientations of
the same escape argument over a wider range of tilt magnitudes.

Two examples use lower height 2 and source height 1.8. Lean checks
tilt magnitudes 24 and 27 at source horizontal coordinate 1.4 and
upper height 2.0017. It also checks equal tilt magnitudes of 28 at
source horizontal coordinate 1.9 and upper height 2.0019. Both
permit any apex placement and arbitrary pairwise-disjoint segment
extents. Tips reflect.

The general four-mirror case remains open.

## Recurring transitions near one tip

`trapped_interval_has_residual_tip_transition` in
`ObtuseTrappedTipDensity.lean` applies to a source outside the
mirrors that avoids the unfolded rays for two exact tip hits.
It assumes pairwise disjoint segments with distinct supports.
If an open launch interval is fully trapped with reflecting tips,
the theorem gives a subinterval and a countable sequence of open
dense sets of launch slopes. Their intersection is dense in that
subinterval.

Every slope in that intersection avoids exact tips and has a
nonrepeating itinerary. Its reflections approach one fixed physical
tip arbitrarily late. The reflection immediately before each of
these approaches is on a fixed mirror, and the reflection
immediately after is on another fixed mirror. Those two mirrors
may coincide. The stages are obtained by taking a finite prefix
through an exact tip and its next reflection. Avoidance of two
exact tips gives an open interval where the whole prefix persists
with interior hits.

`trapped_interval_requires_bracketed_tip_transition` in
`ObtuseProjectionTrimming.lean` constrains this same recurring
transition. The tip must lie within the span of the two neighboring
segments when all three are projected onto the tangent of the
middle mirror. The tangential component of velocity is preserved at
the middle reflection, so the middle point lies between the
projected previous and next reflection points. This inequality
continues to hold at the limiting tip.

`escape_in_interval_of_excluded_tip_transitions` gives the
corresponding escape test. For each candidate tip and pair of
neighbors, it suffices to rule out sufficiently late visits with
that transition, or to show the tip lies outside their joint
tangential span. Four mirrors give at most 72 candidate choices.

The general four-mirror case remains open.

## The reflection law at a recurring tip

`trapped_interval_requires_limiting_tip_transition` in
`ObtuseTipTransitionLimit.lean` gives an exact geometric condition
on the same transition that recurs arbitrarily late in a trapped
interval. Reflect the following mirror across the supporting line of
the middle mirror. The recurrent tip must lie strictly between a
point of the preceding closed segment and a point of that reflected
following segment.

Each finite visit satisfies this straight-line relation at its
reflection point. The two neighboring points and the interpolation
weight have parameters in closed bounded intervals. A common
limit gives the straight-line relation at the tip. Disjointness
excludes the two extreme interpolation weights. Folding the
straight line proves `limiting_tip_reflects`, including a positive
scale on the reflected displacement. The theorem allows grazing
limits and expresses the local reflection equation.

`unfolded_endpoint_separator_excludes_transition` checks the four
neighboring endpoints. A linear functional whose value at the tip
exceeds its value at all four endpoints rules out the transition.
The example checks the tip `(0,0)` on a horizontal mirror with
neighbors at `x=-1` and `x=1`. Their projected horizontal span
contains the tip. After the right mirror is reflected, the functional
`(x,y) ↦ 2*x+y` puts all four endpoints strictly below the tip.

`escape_in_interval_of_no_limiting_tip_transition` proves escape
when each candidate transition has a depth cutoff or fails the new
reflection condition. The general four-mirror case remains open.

## Clear flights at a recurring tip

`trapped_interval_requires_visible_limiting_tip_transition` adds
a condition to the exact limiting reflection equation. Both open
flights of the limiting ray must avoid transverse hits in the
relative interiors of all mirrors. Exact endpoint crossings and
grazing alignments may occur in the limit.

`open_chord_hit_persists` proves that an interior transverse
crossing before the intended landing persists under small changes
to both ends of the flight. The positions in the two limiting
flights arise from the same convergent choice of segment parameters
and interpolation weight. A blocker in either limiting flight
would therefore block sufficiently close finite flights as well,
contradicting their first contacts.

To rule out a candidate transition, check whether a single mirror
blocks the open chords joining the tip to both endpoints of
either neighboring mirror. The blocker then intercepts every
such chord from the entire neighboring segment. This follows
from the strict signs of three affine orientation tests.
`shadowed_incoming_excludes_visible_transition` and
`shadowed_outgoing_excludes_visible_transition` give the two
forms of this certificate.

The exact example has a tip at `(0,0)` on a horizontal mirror, an
incoming vertical mirror at `x=-2` and an outgoing vertical mirror
at `x=2`, each spanning heights 2 through 3. The exact reflection
equation has a solution. A fourth mirror at `x=-1` spanning height
1/2 through 2 blocks the two incoming endpoint chords, proving that
none of the proposed incoming flights is clear.

`escape_in_interval_of_no_visible_limiting_tip_transition`
excludes a fully trapped interval if each candidate has either a
finite depth cutoff or no visible limiting transition. The
general four-mirror case remains open.

## Twenty-seven tip transitions in the obtuse layout

`ObtuseAllowedTipTransitions.lean` specializes the transition test
to four disjoint segments on the supporting lines `X=pY`,
`X=qY`, `Y=H`, and `Y=K`. Here `p<0<q`, `1+p*q≤0`,
and `H<K`. The source is strictly inside the exterior triangle,
avoids the unfolded double-tip directions, and the apex is in the
relative interior of the left mirror.

In a fully trapped layout of this type, the first exact transverse
tip in a launch with horizontal component one can occur only at
one of the two lower horizontal mirror tips or the lower tip of
the right tilted mirror. Each of the three tips has three possible
preceding mirrors and three possible following mirrors. The
candidate list has exactly 27 entries, with the two neighbors
allowed to be the same mirror. The Lean theorem
`candidate_transitions_length` verifies this count.

`obtuse_trap_requires_one_of_candidate_transitions` forces a single
entry of that list to occur at arbitrarily late first exact tip
hits in any given open launch-slope interval. The same mirrors
also occur around arbitrarily close approaches to the tip on a
tip-free, nonrepeating trajectory. The exact-tip witnesses give
a transverse reflection at the middle tip with both open flights
free of interior blockers. The exact witness gives a nonzero
normal component of velocity at the tip.

`escape_of_excluding_obtuse_candidate_transitions` proves escape
if each candidate either has a uniform bound on how late its first
exact tip hit can occur in the chosen interval, or cannot have a
transverse visible reflection. The general four-mirror case remains
open.

## Pruning transitions at the lower-right tip

`ObtuseRightTipCandidates.lean` gives the shorter list for the
same obtuse layout and generic-source hypotheses. An arbitrarily
late exact hit at the lower right tip must come from a horizontal
mirror. If `q*q≤1+2*q/(-p)`, its reflected ray travels downward
and the next mirror must be the left tilted segment. In that case
the left reflection is below the tip. The list contains 24 entries
in general and 20 under the displayed inequality. Lean checks
both counts, including the latter with `p=-2` and `q=6/5`.

Let `L` be the height of the right lower tip. If the preceding
horizontal reflection is at height `Y`, its horizontal coordinate
must be in the strict interval from `q*L+(Y-L)/(-p)` to `q*Y`.
If the right-tip reflection goes directly to a horizontal mirror,
the upper endpoint of the window is further reduced to
`q*L+(Y-L)*(q*q-1)/(2*q)`. The latter bound follows from the
positive vertical component required to reach the horizontal
mirrors. The left and right endpoints of a proposed predecessor
give simple tests for whether its span can intersect either
window.

`escape_of_excluding_pruned_candidates` combines these windows
with the preceding transverse reflection and visibility
certificates. Ruling out each remaining candidate proves escape.
The general four-mirror case remains open.

## Pruning transitions at the lower horizontal tips

`ObtuseNearTipCandidates.lean` treats both tips of the lower
horizontal mirror. A transverse horizontal reflection reverses
the vertical component and preserves the horizontal component.
The previous and next contacts must lie strictly on the same
side of the lower horizontal line. If one neighbor is the far
mirror, the other contact must be above the lower mirror.

Let `c=q*L` be the horizontal coordinate of the lower right tip,
and let `b=p*p*c/(1+p*p)`. In a trapped layout all closed-prefix
left reflections satisfy `x≤b`. Lean transfers this bound from
ordinary first-hit trajectories through the generic-source
approximation. A return through a lower horizontal tip from
the left mirror back to the left mirror therefore needs
`x_tip≤b`. A return from the right mirror back to the right
mirror needs `c<x_tip`. The earlier right reflection is in the
relative interior, and the following right contact has
`x≥c`. The constant horizontal rate gives the strict tip bound.

In a trap `0<c`, so `b<c` and each near tip can retain at most
one of its two same-tilt returns. The combined list has at most
22 entries, or 18 when the right-tip reflection must go down.
If both near tips lie in `b<x_tip≤c`, the respective counts are
20 and 16. The exact example verifies 16 entries with `p=-2`,
`q=1`, `L=1`, and near tip coordinates `9/10` and `19/20`.

`escape_of_excluding_refined_tip_candidates` allows the height
and arrival-window checks to be used alongside the transverse
visibility test on each retained candidate. The general
four-mirror case remains open.

## Testing both continuations at the same tip

`ObtusePairedTipContinuations.lean` gives a further necessary
condition for trapping every direction from a source off the
unfolded endpoint-pair rays. Take an exact first tip visit
after a sequence of interior reflections. The reflected ray
and the straight-through ray must each have a first transverse
hit in the interior of a mirror. In each case the flight is
clear of even transverse tip contacts before that hit.

The two continuations share the same incoming position and
direction. The straight-through ray cannot hit the preceding
mirror or the mirror it just passed. At a horizontal tip, the
reflected ray ends on the side from which it arrived and the
straight-through ray ends on the opposite side. In the
four-mirror layout any hit below the lower horizontal line
must be on a tilted mirror. A single mirror can receive both
continuations only if its two endpoints straddle that height
strictly.

`escape_of_excluding_paired_tip_candidates` lets these tests
rule out a retained candidate alongside the finite-depth and
transverse visibility tests. The general four-mirror case
remains open.

## Finite slope checks for a retained tip

`ObtusePairedTipSlopeCells.lean` checks the preceding flight in
reverse from the tip and checks each of the two outgoing
flights forward. All three first contacts must be transverse
and in mirror interiors. The same normalized incoming slope
sets the direction for all three flights.

The slopes where a flight points toward a mirror endpoint cut
the real line into intervals. In any one open interval the set
of possible contacts is constant. Disjoint mirrors cannot
exchange their order of contact there. Each exact cut is checked
individually, and each open interval has one representative
slope. The reverse arrival and straight-through continuation
share cuts because their directions are opposite.

A coordinate change makes the mirror issuing the tip
horizontal, so the same test applies at a tilted tip. The
issuing mirror contributes no cuts. In a four-mirror layout
there are at most twelve cuts and twenty-five representative
slopes for each of the two arrival sides. One list can be
reused across all choices of the three neighboring mirrors.

`escape_of_excluding_aligned_tip_samples` integrates the
finite tests with the previous candidate filters. Finishing
the proof still requires ruling out the retained candidates
across the full family of mirror placements.

## Checking both continuations beyond their first hits

In a hypothetical trap, each exact first tip arrival
has two outgoing paths with arbitrarily many first contacts.
On the straight-through branch, another early tip contact
would force the source onto an unfolded endpoint-pair ray.
On the reflected branch, escape from the next contact would
give an escape from the source under the reflecting-tip rule.

The finite sample test now follows both outgoing paths through
any requested finite depth. The known first receiving mirror
on each branch restricts the unfolded endpoint lists to words
beginning with that mirror. First-contact labels stay fixed
on each open slope interval, and the cut slopes are tested
separately. Lean checks the full angular partition for both
branches using the same incoming slope.

For four mirrors and fixed first receivers, one further
reflection on each branch needs at most fifty-seven sample
slopes on each side. In the disjoint example in
`ObtusePairedTipDepthExample.lean`, the ray with slope two
passes all three initial flight checks. For every slope in
that candidate, the straight-through branch escapes after
its first reflection from the far horizontal mirror.

`escape_of_excluding_aligned_tip_depth_samples` allows these
deeper tests in the finite candidate criterion. The general
four-mirror case remains open.

## Projecting far mirror rebounds

For a ray from `(E,H)` that reflects on the far horizontal
line `K`, reflect the target point across that line. The
straight line from the launch point to the reflected target
intersects the far line at horizontal coordinate

```text
((K-H)*target_x + (K-target_y)*E) / ((K-H)+(K-target_y)).
```

For a receiving segment strictly below the far line, the
projected endpoint coordinates give the exact closed
interval of far landings that cause a transverse contact.
If the projected endpoints coincide, any intersection is
collinear. The theorem uses the existing positive-time
closed contact definition, including mirror tips.

When all other segments lie at or below the lower line,
the upward branch from either lower tip must hit the far
mirror if it hits anything. If the far mirror lies to the
right of every projected interval from the rightmost lower
tip, no such branch has a second hit. Monotonicity in the
launch coordinate makes the same inequalities valid for the
other lower tip. A trap in this family must therefore have
an exact right-tip transition and a feasible horizontal
projection of its reflected path, directly or after the
left reflection.

`ObtuseFarReboundExample.lean` applies these results to the
disjoint four-mirror example used in the preceding check.
In that layout both lower tips are excluded. The remaining
right-tip arrival comes from the far mirror and its
post-reflection horizontal projections miss both horizontal
segments. Lean proves an escaping ray exists for every
source in the interior of the obtuse triangle satisfying
the endpoint-pair genericity condition. The general case
remains open.

## One arrival angle for all right-tip projections

For a shallow right tilt, a right-tip arrival in a hypothetical
trap comes from one horizontal mirror. Both outgoing paths then
use the left reflection before reaching a horizontal mirror.
There are two mirror choices for the predecessor and for each
return, giving eight combinations.

`ObtuseRightTipAngleIntervals.lean` computes an open interval
of arrival ratios for each combination. Direction coordinates
are affine in the normalized incoming ratio. A positive
vertical component and the two interior endpoint constraints
give strict affine inequalities for each projection. The
intersection is exact for the projections and a necessary test
for the physical first-hit paths.

In the enlarged example, the predecessor projection and the
right-tip reflection pass at ratio `5/6`. The straight-through
return rules out that ratio and all other simultaneous
possibilities. Lean verifies that all eight intervals are
empty.

Trimming the horizontal segments keeps the right-tip interval
test conservative. It also preserves the far-rebound
separation for this family. Lean therefore proves escape for
each generic interior source when the tilted segments are
fixed as in the example and the nondegenerate horizontal
segments are chosen inside the stated spans. The general
one-parallel-pair case remains open.

## Direct and left-reflected returns from the right tip

The straight-through branch uses the left mirror before its
next horizontal hit. The reflected branch has two choices
for that projection. It can go directly to a horizontal
mirror or reach it once unfolded across the left support.
Each choice has its own origin and affine velocity. Together
with the three horizontal mirror labels this gives sixteen
intervals for an arbitrary right tilt in the obtuse case.

For arrival ratio `rho`, the vertical component immediately
after reflection at the right tip is

```text
(q*q - 1 - 2*q*rho) / (1+q*q).
```

An admissible arrival has `rho > 1/(-p)`. The direct return
can occur only when `q*q > 1+2*q/(-p)`. At or below that
threshold, it suffices to check the eight intervals for the
route through the left mirror. This includes some right
slopes above one. The theorem for the full sixteen intervals
does not impose a right-tilt bound.

Lean checks an example with tilted supports `x=-2*y` and
`x=2*y`. The latter exceeds the quadratic threshold. All
sixteen right-tip intervals are empty, and the far-rebound
condition excludes both lower tips. The result gives an
escaping ray from every source inside that example's obtuse
triangle satisfying the unfolded endpoint-pair condition.
The general four-mirror case remains open.

## Lower-tip rebounds from tilted mirrors

For a first hit on any receiving mirror, reflect the launch tip
across that mirror's supporting line. The virtual tip, the first
contact, and every point along the outgoing flight are collinear.
If the four pairs formed by the two endpoints of the first-contact
range and the two endpoints of a possible second mirror have the
same strict orientation from the virtual tip, none of their pairs
of points can be collinear. A second mirror is also excluded if
it lies entirely across the first support from the launch tip.

A certificate for one vertical side of the lower horizontal line
rules out an exact lower-tip arrival with two continuing paths.
One outgoing path must head into the certified half-plane. The
first-contact range only needs to cover the part of each receiving
mirror on that side. A tilted mirror can therefore be restricted
to the heights it presents to that path. Shortening the left tilt
along its support preserves a valid certificate and leaves the
right-tip interval computations unchanged.

In the example, the left segment extends above the lower horizontal
mirror and an explicit upward ray reaches its reflecting interior
first. Lean verifies clearance after every possible upward first
hit from either lower tip. All sixteen right-tip route intervals
are empty. The result gives escape from every generic interior
source for the example and any shorter left segment on the same
support with the apex still in its reflecting interior. The general
four-mirror case remains open.

## Coupling both lower-tip paths at one angle

For a fixed choice of five receivers, the test uses the
backward arrival flight and the first two contacts on each of
the reflected and straight-through paths. Each first contact
is interior. The two later contacts may be reflecting tips.

The endpoint determinants and the positive-time conditions
are affine in the same normalized horizontal component of
direction. On each outgoing path the second mirror is unfolded
across the first. A further affine inequality orders the two
positive intersection times. Lean checks the equivalence
between the resulting seventeen constraints and the five
geometric contacts with the required order. Other mirrors can
occlude a geometrically feasible contact.

The cuts of the affine constraints give at most thirty-five
sample slopes per receiver choice and arrival side. Exact
cut slopes are included so that a reflecting endpoint is
tested. Failure of every candidate at the finite samples,
together with failure of all right-tip route intervals,
proves escape.

In the worked example, all three initial physical flights
occur at slope three quarters. The two outgoing paths each
have geometric continuations at other slopes. Once the initial
downward contact reaches the right mirror, the far rebound on
the upward path misses all four segments. Thus no angle passes
the coupled test for that transition.

For a tip on the vertical axis, if the upward path first
reflects at the far mirror and returns to the same tilt, its
landing height equals the downward path's landing height
times `(2*K-H)/H`. This gives a direct exclusion whenever
that tilted segment has too little height to contain both landings. The general case remains open.

## Checking which mirror the ray reaches first

The lower-tip test now uses physical first contacts. It asks
whether another mirror meets the backward ray before its
intended receiver. It makes the same check for each leg of
both outgoing paths. The second leg is unfolded across the
first mirror, so every potential blocker has a group of
affine tests for contact and strict time order. Reflecting
tips are included as possible blockers.

For four mirrors there are at most 211 sample slopes per
receiver choice and arrival side. The samples include the
exact roots, which allows contact at a tip. Lean verifies that
these samples preserve all the contact and blocker tests.
Excluding the lower-tip candidates at those samples and
excluding the right-tip route intervals suffices for escape
under the stated generic-source assumption.

In a worked scene, a shared slope meets all five geometric
contact conditions. Every slope with the proposed upper
interior hit reaches the lower horizontal mirror on its way
back, before it can reach the intended tilted receiver. Lean
checks both claims and disjointness of the four segments.

An escape proof for the full four-mirror case is still open.

## Exact tests for entire reflection sequences

Unfold the ray at each proposed bounce, so its direction stays
the same and the mirrors move instead. The next contact must
come after the previous bounce, with no competing mirror
between the two. At the end, a separate check tests whether
any mirror lies ahead. Lean verifies these conditions against
the physical first-contact and reflecting-tip rules, including
at directions that hit an endpoint.

For four mirrors, a fixed sequence of k bounces takes at most
48k+33 test slopes, including the final check for escape. Both
outgoing paths of a lower-tip candidate can be tested at the
same arrival angle. For two paths with d further bounces each,
the limit is 115+96d samples per pair of specified sequences
and arrival side. There can be many candidate sequences.

In the worked scene the upward slopes between 13/20 and 7/10
reach the upper mirror, bounce back to the lower horizontal
mirror and escape. This is the same scene in which the lower
mirror obstructs the proposed direct return to the right tilt.

The escape criterion also requires ruling out the right-tip
routes and assumes a generic source. The full four-mirror
case remains open.

## Discarding whole families of proposed paths

Each conjunctive group of affine tests describes an interval
of slopes. The checker keeps the strongest lower and upper
bounds, including whether each bound is strict. A feasible
path belongs to the required interval and lies outside every
blocker interval. The exact cut slopes are still sampled.

For four mirrors this gives at most 21+16k test slopes for
a specified word of k bounces with a final escape check.
For paired lower-tip paths with d more bounces on each side,
the bound is 53+32d per fixed pair and arrival side. At one
additional bounce per branch the bound falls from 211 to 85.

At each depth, the search extends only the pairs with a
common valid slope. Lean checks that the retained list
contains exactly the feasible pairs of that length. In the
worked configuration all three first flights occur, but no
pair survives both next contacts. This excludes every
longer pair with the same initial receivers.

If every lower-tip search dies and the right-tip route
intervals are empty, the generic-source escape criterion
applies. The full case still needs a proof that an escape
criterion applies to every layout.

## A restriction on every long inward path

Track vertical work, the product of the vertical velocity
and the height above the lower horizontal mirror. During a
flight it grows by the flight time times the squared vertical
speed. Each group of three later flights has a definite
total gain at unit speed. A tilted mirror turns a nearly
horizontal direction away from horizontal. Two successive
horizontal hits have to cross the gap between their levels.

At a bounce on the lower horizontal mirror the product is
zero. An inward tilted hit raises vertical velocity and
can reduce the product only below the lower mirror's level.
The upper mirror reduces it when struck from below. Since
both position and speed are bounded, long blocks require
either an upward hit on the upper mirror or an inward
tilted hit below the lower mirror. Lean gives a positive
speed or height margin and a layout-dependent bound on
the gap between such events.

The result applies to every unit-speed launch from a generic
source in a hypothetical trap. Both events also have exact
affine tests for a given unfolded prefix, including contacts
at reflecting tips. A proof that every allowed layout has
an escaping launch remains open.

## Certifying escape across a launch interval

For each layout the vertical work bound supplies a height
margin and a reflection budget. Every nonescaping ray must
have a qualifying hit inside each sufficiently long block.
It can reach the upper mirror from below, hit a tilt inward
below the lower support, or hit a tilt outward above it.
The tilt alternatives have a positive height margin.
Positive speed scaling preserves those events, so the
criterion applies to every moving launch from any source.

For a proposed reflection sequence, Lean checks the first
contacts and the terminal event using affine inequalities.
One finite family covers all possible qualifying contacts
in a selected reflection block. The interval test intersects
each member of this family with the proposed angle interval
and searches its compressed slope samples. If all of those
intersections are empty, every moving launch in the interval
escapes under the reflecting-tip rules.

The worked configuration leaves an interval of upward
launches uncovered after their first bounce on the upper
mirror, for any search depth. Their only subsequent bounce
is at the lower mirror. The general four-mirror case still
needs a proof that an uncovered launch exists in every
allowed layout.

## A geometric escape interval for short tilted mirrors

Suppose both tilted segments end at or below the lower
horizontal support. Negating the existence of an escape
fan forces both closed near corners to lie on their tilted
mirrors. The projected corner aims then force the lower
horizontal segment to lie strictly between those corners.

Aim through the gap on the side of the steeper tilt.
There is an interval of directions which cross the lower
level inside the wedge, beyond the horizontal segment.
Above that level only the upper mirror can reflect a ray.
If it does, the ray crosses the lower level again past the
steeper support. Its horizontal speed also keeps it clear
of the opposite support all the way past the apex.

This proves an open interval of escaping directions for
every interior source below the lower mirror in this case,
with no restriction on the upper mirror's span. The theorem
also covers endpoints at the lower horizontal height.
The full case still allows taller tilted segments.

## Testing both paths from the same lower tip

At a candidate first tip, the reflected and straight-through
paths of a hypothetical generic-source trap have arbitrarily
long reflecting-tip prefixes at one common arrival angle.
Both must therefore satisfy the vertical pressure cover.
Lean checks simultaneous feasibility of the backward
arrival and the two outgoing covers. The two reflection
blocks can start at different times. Excluding all such
shared angles and all right-tip routes certifies escape.

## Escape just below the upper tip of a taller mirror

A ray aimed slightly below the upper tip of the right tilted
mirror can pass to the right of the lower horizontal mirror,
even when the tip's exact projection hits the horizontal
endpoint. The tilted mirror reflects the ray upwards and to
the right. If the upper horizontal mirror reflects it again,
two strict horizontal clearance tests ensure that the descent
misses both tilted mirrors and the lower horizontal mirror.

Reflecting the source across the first tilted mirror makes
each clearance test affine in the initial slope. Their strict
signs therefore persist over an open interval of launches.
For a right tilt with horizontal rise at least its vertical
rise, a simple endpoint comparison ensures both signs.

Lean also checks a disjoint example with right tip at height
3, horizontal mirrors at heights 2 and 4, and the lower
mirror ending exactly at the projected coordinate 13/4. The
general four-mirror problem remains open.

## Escape below the right mirror after a lower mirror reflection

For rays launched upwards into the lower horizontal mirror,
reflect the source across that mirror to compute the
descending line. A ray that lies strictly between the
tilted supports at the height of the right mirror's lower
tip cannot meet either tilted support before it descends
below that height. The right mirror is then out of reach.
If there is a later reflection off the left mirror, an
explicit slope bound makes the resulting ray nonascending,
so it escapes.

The horizontal span, the two clearances at the tip height,
and the slope of the last possible rebound give five strict
inequalities. Their intersection is an explicit interval
of launch slopes. Lean verifies a disjoint example with
both tilted mirrors taller than the lower horizontal mirror
and both upper-tip projections strictly inside its span.
Every launch of the form `(u, 1)` with `0 < u < 9/25`
escapes in that example. The full four-mirror case is open.

## Escape with a left reflection above the right lower tip

A ray that reflects from the lower horizontal mirror can
meet the left tilted mirror while it is still above the
right mirror's lower tip. First reflect the source across
the horizontal mirror to obtain the descending line, then
reflect that virtual source across the left mirror. At the
right tip's height, both the incoming and outgoing lines
must be to the left of the right support. The outgoing
line must also descend. These tests certify a clear route
below the right mirror and are affine in the launch slope.

In the checked example the lower mirror covers both upper
tip projections. Every launch of the form `(u, 1)` with
`-11/39 < u < -1/50` first reflects from the lower horizontal
mirror, then reaches the left mirror strictly above the right
tip's lower height, and escapes. The full four-mirror case
is open.

## Exact clearance after a downward left reflection

Project the descending line to each endpoint height of the
right mirror. For a ray starting on the left of its support,
a hit occurs exactly when the starting height is above the
lower tip and the projected positions bracket the support
between the two endpoint heights. Equality at an endpoint
counts as a contact.

For the lower-horizontal then left-tilt reflection sequence,
reflection of the virtual source gives both projected
clearances as affine functions of launch slope. A third
affine test determines whether the second reflection already
starts at or below the right mirror's lower tip. Together
the three tests characterize a clear final ray for this
sequence when the last reflection is downwards.

The example has escape on the slope interval
`-3/5 < u < -1/2` for directions `(u, 1)`. These rays cross
the right support above the short right mirror. The boundary
ray at `u = -1/2` instead reaches the upper tip after its
first two reflections. The general four-mirror case is open.

## Required right mirror span for a whole open launch interval

When an open interval of slopes first reflects from the
lower horizontal mirror and then descends from the left
mirror, trapping the interval requires a third contact
on the right mirror for each slope. The virtual source
after the two reflections gives an exact formula for the
height separation of two third contacts.

The signed endpoint tests are affine in launch slope.
If they hold on the open interval, their weak inequalities
hold at its endpoints. The crossing rates at the endpoints
are then strictly positive, so the height separation formula
also applies there. This yields a necessary mirror span
without requiring the two boundary rays to follow the
same reflection sequence.

In the disjoint example the formalized open interval is
`-3/5 < u < -1/2`. Its limiting crossing heights differ
by `6/19`. The right mirror's vertical span is `1/5`,
so some launch within the open interval escapes. The
general four-mirror case remains open.

## Horizontal mirror span after a lower, left, and right sequence

For the downward lower-horizontal then left-tilt branch,
a trapped ray must next hit the right tilt. When the right
tilt lies strictly above the apex, this reflection turns
the ray upwards into the wedge. The two horizontal mirrors
are its only possible next contacts.

Reflecting the original source across all three supports
puts both horizontal landing windows in one slope chart.
Their widths in that chart equal their physical widths
divided by their vertical distances from the reflected
source. The sum must cover the full interval of outgoing
slopes. Lean checks the limiting slope separation with
only the interior branch itinerary specified.

The disjoint example has launch slopes between `-3/5` and
`-1/2`. Its right mirror spans all projected third-contact
heights. The horizontal spans still fall short of the
required combined slope width, so the interval contains
an escaping direction. The general four-mirror case is open.

## Exact horizontal window coverage after three reflections

A trapped interval following the lower, left, and right
reflection route forces the two horizontal windows to
cover every slope between the limiting outgoing rays.
The windows are closed, so the limitation applies at both
boundary slopes even when the physical itinerary changes
there. If each limiting slope is covered by a different
mirror, the two windows must meet.

The previous sum-of-widths test loses the placement of
the horizontal mirrors. In the disjoint example here,
their combined width satisfies that earlier condition,
and each limiting slope is covered by a different
mirror. The windows still leave a gap. Every launch with slope
`-246/433 < u < -409/762` escapes. The right mirror and the
first two reflections are shared with the previous
three-reflection example. The general four-mirror case
remains open.

## Exact clearance after the upper horizontal reflection

An upward ray arriving from inside the wedge reflects
downward from the upper horizontal mirror. Its remaining
line clears the layout exactly when it clears both tilted
mirrors at their endpoint heights and passes outside the
lower horizontal span. The tests can be evaluated from
the reflected virtual source, so they need no contact
times or division by the downward speed.

In the checked disjoint layout the upper mirror spans
the entire projected window of the preceding example.
The launch direction `(-11/20, 1)` reflects from the
lower horizontal mirror, the left tilt, the right tilt,
and the upper horizontal mirror. It then passes to the
right of the lower mirror and crosses the right support
above the right mirror. Lean also checks an open
neighborhood with the same four reflections under both
tip conventions. The general four-mirror case is open.

## Direction intervals after the upper reflection

Measure direction by horizontal displacement per unit of vertical drop.
From the reflected virtual source, each mirror below the bounce projects
to a closed interval of these slopes. A tilted mirror's projection uses
only the part at or below the bounce height. A tilted mirror wholly at
or above that height has an empty interval. The upper mirror itself is
at the starting height, and all future points are strictly lower.

For rays starting between the two tilted supports at the upper height,
Lean proves that a future transverse contact exists exactly when the
slope belongs to the union of the three intervals. A gap gives immediate
escape even with reflecting tips. Trapping every slope in an interval
requires covering that interval, so its width cannot exceed the sum
of the three widths.

In the previous disjoint example, every normalized descent direction
with slope from `38/41` to `107/99` starts in the interior of the upper
mirror and clears all four mirrors. The rightmost
end of any contact interval is `303/596`. This verifies the descent from
the upper level for that family. The general four-mirror case is open.

## Bringing descent gaps back to the original launch

Fix a finite sequence of first contacts and an interval of directions
from the source that follows it. Suppose those directions arrive
between the tilted supports and leave the upper height downward.
The reflected virtual source depends only on the sequence. The
outgoing slope is the horizontal component of the transformed
direction divided by its downward component.

For a launch direction written as `(h,u)` with fixed nonzero `h`,
the two limiting outgoing slopes differ in absolute value by
`abs(h) * (hi-lo) / (drop(lo) * drop(hi))`. Lean checks that every
intermediate outgoing slope is reached by an interior launch.
If every launch were trapped, the three closed contact intervals
would have to cover the entire image, including both limiting
slopes. A gap anywhere in that closed range forces an escaping
direction in the original open launch interval. An image wider
than the sum of the contact intervals also forces escape.

This test applies after any verified finite sequence of reflections.
A general argument producing a suitable sequence and gap for
every arrangement is still needed.

## Coverage between the two projected lower tips

Take a verified interval of launches whose rays leave the upper
mirror downward between the tilted supports. Project each tilted
mirror's lower tip to a slope from the common reflected source.
Slopes strictly between those two values clear both tilted mirrors.
On this part of the reachable interval, the lower horizontal mirror
alone can intercept the rays. Its actual segment must contain both
ends of the projection of the overlap at the lower height. If
either end lies outside the lower mirror, an interior launch escapes.

When the reflected source is between the two tilted supports and
the lower tips are strictly above the apex and below that source,
the slope toward the apex lies in this middle band. If the launch
branch reaches that slope, test the radial landing at the lower
height. Its horizontal coordinate is `H * A.x / A.y`. A miss
gives an escape from inside the original launch interval even if
the apex aim occurs at a limiting launch.

These criteria are conditional on the existence of the launch
branch and its reachable slopes. The general case is open.

## Aiming at the reflecting apex after an upper bounce

Consider an interval of original launches that share a finite
reflection sequence and finish with a downward ray between the tilted
supports at the upper height. When the slope toward the apex belongs
to the open interval of attainable descent slopes, an interior
launch realizes it. The lower horizontal mirror intercepts it before
the apex exactly when `-H*s` lies on the lower mirror, where `s`
is horizontal displacement per unit drop and `H` is the lower height.

If the incoming ray misses the lower mirror, its first contact is
the apex on the left mirror, including a reflecting tip. From that
point both tilted supports pass through the ray's origin and are
clear. The reflected direction is a positive multiple of
`((p*p-1)*s-2*p, 2*p*s+p*p-1)`, where `p` is the left support
parameter. A horizontal mirror intercepts the reflected ray only
if the vertical component is positive and the landing coordinate
is inside its closed span. These are exact tests for the contacts
considered here. If all three possible interceptions fail, an
original launch escapes. In particular, if the apex reflection
is downward or horizontal, the incoming lower mirror is the
only possible interception.

The criterion assumes the apex aim is reached within the image
of the finite launch branch. General reachability is open.

## An exact launch test for a prescribed apex route

Fix a finite reflection sequence up through an upper mirror
bounce. Reflect the apex back through those mirrors to get its
unfolded image. Any launch that follows the sequence and reaches
the apex must aim straight at that image. The canonical direction
uses the displacement from the source to the image, placing the
target at unfolded time one. A positive change of speed preserves
the reflecting-tip itinerary.

Apply the existing finite first-contact tests to that direction,
the prescribed sequence, and the final reflection on the tilted
mirror at the apex. A transverse contact on that support must be
at the specified target. Check that the remaining half-line is
clear. Lean proves that the tests pass exactly when some launch
follows the prescribed sequence, reflects at the apex, and escapes
immediately afterward. For a prefix of length n in the four-mirror
layout the test uses at most 24*(n+2)+16 affine conditions.

The concrete disjoint example reflects vertically downward from
the upper mirror, hits the apex at the tip of the left mirror, and
leaves both horizontal mirrors above it. Lean checks both the
geometry and acceptance of the proposed route. The general case
still requires establishing that some escape route exists.

## Bounding upper returns that aim at the apex

A downward ray leaves the upper mirror at height K, follows a
finite reflection sequence, and returns to the upper mirror.
If the final upper reflection heads toward the apex, unfold
that last reflection first. Its target is at (0, 2K).
Unfolding the preceding sequence gives a single image of this
point, which must lie strictly below the starting height K.

With one tilted reflection at support x = p*y, this requires
3*p*p > 1. With two tilted reflections at supports p and q, the
necessary inequality is

`(1+p*p)*(1+q*q) > 2*((1-p*p)*(1-q*q)+4*p*q)`.

It is symmetric in the two supports. In particular, symmetric
slopes of magnitude at least four exclude such a two-tilt route.

For a sequence made entirely of tilts, the unfolded target
stays at radius 2K from the apex. If mirror separation is
bounded below by delta in the sum-of-coordinate-distances metric,
and the starting upper point has horizontal coordinate x, the
number of intervening tilted contacts is at most
`2*(abs(x)+5*K)/delta`. This count is independent of launch speed.
The bound makes the tilt-only portion of this search finite
for each fixed disjoint layout and bounded upper mirror.
Routes with further horizontal contacts require other arguments.

## Finite escape search with a horizontal-reflection budget

Fix the layout, source, and maximum number of horizontal
reflections. A reflection in a tilted support through the apex
preserves the radius of the unfolded endpoint. Each horizontal
reflection increases the radius by at most twice the upper
horizontal height. Since the endpoint of a nonempty reflection
word lies on one of the segments, its initial radius is bounded.
Distinct disjoint mirrors have a uniform positive separation.
After the first reflection, every flight uses at least that
separation, up to the fixed comparison between the sum of
coordinate distances and Euclidean flight length. Together
these facts bound the length of the entire reflection word.

Lean proves that an escape within the budget exists exactly when
one of the bounded words passes the finite first-contact and
terminal-clearance tests at one of its sampled launch angles.
Two affine charts cover directions with a nonzero horizontal
component. Two constant charts cover the vertical directions.
A positive change of speed preserves the horizontal count and
the full reflecting-tip escape path.

The bound depends on the horizontal-reflection budget. A
uniform budget that suffices in every arrangement remains open.

## Executable escape checks for rational layouts

When the mirror endpoints and the source are rational, unfolded
mirror copies, contact tests, and comparisons between contact
times can be calculated with rational arithmetic. The cut angles
are rational too. The sampler tests the exact cuts and one
rational direction in each intervening interval, including the
two unbounded intervals. Testing the exact cuts includes
transverse contacts at reflecting tips.

For a given word, the checker returns a rational launch sample
if and only if some real launch parameter follows that word and
then escapes. The chosen sample also certifies an escape whenever
its direction is nonzero. The bounded search runs this checker in
all four launch charts and accepts words within the supplied
limits on total reflections and horizontal reflections. The
earlier length theorem supplies a sufficient total limit for
each fixed horizontal-reflection budget.

The test of an upper bounce followed by the left mirror's apex
tip reduces in Lean's kernel and returns the prescribed vertical
launch. The general case still requires proving that an escape
exists or finding a valid arrangement that traps all directions.

## Pruning infeasible reflection sequences

The rational search no longer builds the whole list of words.
It carries the first-contact constraints of each visited prefix.
If their finite samples show that no launch can follow a prefix,
the search skips all its descendants. It also skips prefixes that
already exceed the horizontal-reflection budget. Lean checks that
the pruned search agrees exactly with the exhaustive search.

The same search can start with a closed interval in a launch
chart. Lean checks that it still finds every eligible escape
in that interval, including its endpoints. The reproducible
example uses the known deep layout and launch directions
`(u,-1)` with `u` within `1/1000000000` of `-69/10`.
Exact rational evaluation reports false at a 24-reflection
limit and true at 25, with a horizontal budget of 25.
The example is an executable check, and the search equivalences
are the kernel-checked theorems.

The general four-mirror case is still open.

## Shortest escapes over all launch directions

The pruned search now returns a rational direction and the
reflection word it realizes. A separate executable check
validates the returned word and its terminal clearance. The same
search is monotone in the total reflection limit, so a binary
search finds its least successful limit. Lean checks the
correctness of both operations.

The survey identified a disjoint layout with tilted supports
`x = -(15/2)y` and `x = 16y`, horizontal levels 1 and 2, and
source `(1127/2500, 23/25)` inside the exterior obtuse triangle.
The executable exact search finds no escape at a ten-reflection
limit and finds one at eleven over the complete launch circle.
The explicit eleven-reflection witness is also independently
checked by Lean's kernel. The shorter-limit result is a
reproducible evaluation of the verified search procedure.
In Lean, evaluate `candidateEscapeAt 10` and `candidateEscapeAt 11`
from the module `ObtuseRationalCircleExample` with the namespace
`OMA.S_mo_286155.ObtuseRationalCircleExample` open.

For the previously studied deep layout, the full-circle search
found a rational escape witness with twenty-five reflections.
Lean independently checks the witness. The earlier minimum of
twenty-five over a narrow launch interval is a separate result.

The general four-mirror case is still open.

## Carrying exact launch intervals through reflections

The search carries a list of surviving rational slope intervals
through each reflection. It intersects the intervals with required
inequalities and removes intervals where a competing collision
would happen first. Open, closed, and singleton intervals preserve
the reflecting-tip rule. The search computes each unfolded mirror
copy once per reflection prefix. Lean proves that the resulting
search agrees with the previous exact search, both over the full
launch circle and within a specified range. An unrestricted minimum
reported by the algorithm is the minimum over all real launch
directions under the original reflecting-tip path and contact rules.

To reproduce the deep example, import `ObtuseRationalIntervalSearch`
and `ObtuseRationalCircleExample`, then open the namespaces below.

```lean
open OMA.S_mo_286155.ObtuseRationalIntervalSearch
open OMA.S_mo_286155.ObtuseRationalCircleExample
#eval intervalLeastEscape deepLayout deepSource 25 25
#eval intervalLeastEscape candidateLayout candidateSource 11 11
```

These evaluations return `some 25` and `some 11`. The total-reflection
bound also bounds the number of horizontal-mirror reflections, so
the horizontal budget omits no itinerary of the tested lengths.
Lean's kernel independently verifies the explicit escaping rays.
The minimum lengths come from evaluating the verified algorithm.
The general case remains open.

## Exact escape regions in each launch chart

Lean proves pointwise that the computed rational intervals
describe the reflecting-tip itinerary for every real slope.
With the terminal check enabled, these intervals describe exactly
the angles that escape by that word. For disjoint mirrors, a ray
fails to escape exactly when its slope belongs to a surviving
prefix interval at every finite depth.

The module `ObtuseRationalDeepEscapeBand` determines the complete
escape interval for the previously identified 25-reflection word.
Both endpoints are excluded. With launch direction `(-1,u)`, the
interval in `u` is approximately `(-0.1479108895,-0.1439120577)`,
which spans about 0.224 degrees. Lean's kernel checks both exact
rational bounds, and Lean proves that every slope in the interval
follows the stated word and clears every mirror. The shorter,
closed interval from `-73/500` to `-29/200` is also proved to escape.

The general case remains open.

## Exact finite-depth coverage of the launch circle

The search can now enumerate the union of surviving launch
intervals at a fixed reflection depth and subtract it from a
launch chart. Lean proves that the resulting regions are exactly
the real launch directions that escape in strictly fewer
reflections, assuming the mirrors are disjoint and the launch
direction is nonzero. The unfolded mirror positions are updated
by composition of rational affine maps. Lean proves that the
incremental update equals unfolding from the original layout.

The deep rational layout's geometry, disjointness, and source
position are checked in Lean. To reproduce the full-circle
calculation, import `ObtuseRationalIntervalSearch` and
`ObtuseRationalCircleExample`, then evaluate the following.

```lean
open OMA.S_mo_286155.ObtuseRationalIntervalSearch
open OMA.S_mo_286155.ObtuseRationalEscapeChecks
open OMA.S_mo_286155.ObtuseRationalCircleExample

#eval [(false,false),(false,true),(true,false),(true,true)].map fun (vertical,positive) =>
  [25,26,31].map fun depth =>
    (missingRegions deepLayout deepSource (launchChartQ vertical positive) depth).length
```

The exact execution returns `[[0,1,22],[0,0,0],[0,0,0],[0,0,0]]`.
There are no escaping slopes before 25 reflections in any chart.
At 25 reflections the left-facing chart contains the single
previously identified open band, and the other charts are empty.
Up to 30 reflections the left-facing result consists of 22 rational
intervals, spanning about 4.84 degrees in total. The kernel
separately checks the exact band for the
known 25-reflection itinerary.

The general four-mirror escape problem remains open.

## Widening the triangle increases the tested minimum

This family multiplies the tilted supports' horizontal slopes and
the source's horizontal coordinate by a factor s. The horizontal
mirror levels, the horizontal gaps, and the heights of the tilted
mirror endpoints stay fixed. Lean checks that for each rational
s at least one the four closed segments are disjoint, the horizontal
mirrors are parallel, and the source lies inside the obtuse triangle.

For s equal to two the whole-circle search rules out escape by
53 reflections. Lean's kernel validates a 54-reflection escaping
ray. The shortest escape therefore takes 54 reflections.
For s equal to three Lean's kernel validates an 82-reflection ray.
The exact search and the checked witness give a minimum of 82. The fixed-ray checker composes rational affine maps
along the word. Lean proves it agrees with the original checker.

To reproduce the finite searches, import `ObtuseRationalWideFamily`
and evaluate the following.

```lean
open OMA.S_mo_286155.ObtuseRationalWideFamily
open OMA.S_mo_286155.ObtuseRationalIntervalSearch
#eval intervalBoundedSearch doubleLayout (source 2) 53 53
#eval intervalBoundedSearch tripleLayout (source 3) 81 81
```

Both evaluations return `false`. The negative results come
from evaluating the verified procedure. At the original width, reducing the two horizontal mirror gaps
on each side from 1/100 to 1/3200 and the right mirror's bottom
height from 1/40 to 1/1280 leaves the computed minimum at 25.
The original source, tilted supports, and other heights are used.

The general escape problem and an unbounded lower bound for this
family remain open.

## Direction bounds for the widened family

At speed S, a reflecting-tip path with h tilted reflections
changes the horizontal velocity and the magnitude of the vertical
velocity each by at most hS/(4s), where s is the widening factor.
The horizontal mirrors contribute zero to both bounds.

The tube under the lower horizontal mirror and above the right
tilted mirror gives a lower bound on short escape. At unit speed,
a launch with vertical component v_y satisfying s|v_y| at least
2n has at least n reflections. The proof constructs a transverse
first hit at each step. Each flight stays inside a fixed horizontal
strip through the prescribed depth, using the vertical-speed
bound and the distances to the mirror tips.

For any escaping k-reflection word at unit speed, Lean proves
s|v_y| is strictly less than 2(k+1). If s is at least 4(k+1),
the horizontal component has its initial sign at every finite
state on the escape. This confines possible bounded-length
escapes as width grows to the nearly horizontal trajectories
that keep moving in one horizontal direction.

Whether those trajectories can escape in a uniformly bounded
number of bounces remains open. The general MO-286155 case
also remains open.

## The upper-right gap restricts short eastward escapes

In the widened family, the virtual upper-right corner is the
intersection of the right tilted support and the far horizontal
support. The absolute angular moment about this point equals the
ray's speed times the perpendicular distance from the point to
its line of travel. Lean proves that this quantity is preserved
by flights and by reflecting-tip hits on those two mirrors.

In the upper-right wedge, take a ray moving east whose vertical
speed is bounded by B along the remainder of its path. If its
absolute corner moment exceeds B/100, the next contact is either
the right tilt or the far mirror strictly before the gap, and the
same argument applies after reflection. An escape under these
conditions therefore requires corner moment at most B/100.

For a unit-speed eastward escape from the example source with
k reflections and widening factor s at least 4(k+1), the previous
direction bounds give B = 9(k+1)/(4s). Any state inside the
upper-right wedge thus has corner moment at most 9(k+1)/(400s).
The theorem applies at a reflection or at an intermediate point
in a clear flight. A departure from the right wall at height at
most 2 must have absolute transverse rate at most 9(k+1)/(2000s)
in the coordinate 8s times height minus horizontal position.

Whether a short trajectory can enter this wedge with the
required near-tangency remains open. So does the general
case of MO-286155.

## A lower bound for eastward escapes in the widened family

For widening factor s, Lean proves that a unit-speed eastward
or vertical launch escaping after k reflections must satisfy
s < 4(k+1). Thus any prescribed bounce budget can be ruled out
for this entire half of the launch circle by increasing s.

For a proposed short eastward escape, the established direction
bounds keep all its flights moving right. The lower cap and the
right tilted mirror constrain the ray until it reaches x = 8s,
the vertical line through the virtual lower-right corner. Before
this crossing, all hits are on those two mirrors and the ray's
height stays at most 51/50. At the crossing the ray is inside the
upper-right wedge, and its angular moment about the upper corner
has magnitude greater than one. The previously verified upper-gap
test gives an incompatible upper bound. The proof treats a
crossing during a flight and a crossing at a reflecting tip.

Westward launches and the general case of MO-286155 remain open.

## No uniform reflection cutoff for four mirrors

Lean proves that every unit-speed escaping launch in the widened
four-mirror family has reflection count k satisfying s < 4(k+1).
The eastward and reflected westward paths use one upper-corner
proof and one approach proof. In the westward case the approach
may also use the opposite inclined mirror. Its lowest point
has positive height, which keeps the subsequent approach away
from the near-tangency required by the far mirror's gap.

For any integer budget N, use widening factor 4(N+1). The proof
then rules out an escaping launch in N or fewer reflections,
over the entire launch circle. The theorem
`no_uniform_reflection_budget` certifies disjoint closed mirror
segments, exactly one parallel pair, and a source inside the
exterior obtuse triangle. Its paths use the reflecting-tip rule.

This establishes that a uniform finite reflection search cannot
settle the whole case. Whether every allowed layout has at least
one escaping launch remains open.

## Long escaping routes in the widened family

A rational tracer uses the exact reflecting intervals of the
four widened mirrors. Lean proves that a trace ending clear
gives a physical first-hit itinerary. It also proves that
rescaling a nonzero launch to unit speed preserves its word.

Lean's kernel verifies the following escaping routes. Their
lengths are upper bounds on the corresponding shortest routes.

| Widening factor | Verified escape length |
| ---: | ---: |
| 4 | 110 |
| 8 | 223 |
| 16 | 449 |
| 24 | 676 |
| 32 | 902 |
| 48 | 1,354 |

An independent integer replay in `check_wide_route.py` verifies
a route with 9,400 reflections at widening factor 54871/165.
Lean's all-direction lower bound gives at least 83 reflections
for any escaping route in that layout. Lean and the included exact Python program independently
check the 9,400-reflection certificate.

The replay directly checks the first pair and last two
reflections. Its middle alternates the left and lower mirrors.
It updates an integer velocity numerator and denominator by
an exact rotation for each pair. The angular moment about the
intersection of the two supports determines the left contact
height and the lower contact's horizontal position. The
checked inequalities place each pair in the corridor below
the lower cap and to the left of the right tilt.

The general escape question remains open. The theorem above gives escaping rays at arbitrarily large widening factors.

## Reproduce the checks

Use Lean 4.33.1 with compiled Mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474` available in `LEAN_PATH`.

```bash
set -e
mkdir -p _build
export LEAN_PATH="$PWD/_build${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r module; do
  lean --root="$PWD" -o "_build/$module.olean" "$module.lean"
done < build-order.txt
```

`Axioms.txt` contains 2224 clean theorem audits.
