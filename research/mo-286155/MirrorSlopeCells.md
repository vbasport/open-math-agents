# Testing an entire interval of launch directions

For a fixed source, write the launch direction as ((1,u)), where (u) is the slope. Fix a reflection budget (k). Lean verifies a finite list of slopes that divide this chart into open intervals and individual cut points. Within an open interval, every slope has the same possible first-hit words through depth (k) and the same answer to whether it escapes within (k) reflections. A cut itself is tested separately because mirror endpoints are transparent.

## How the test works

At each reflection, unfold the scene by reflecting a copy of the plane across the mirror. The original ray then continues in a straight line through the copies. In each copy the endpoint tests and ray–mirror denominator are affine functions of (u). A possible contact time is a constant divided by one of these affine denominators. Comparing two contact times introduces one more affine expression after multiplying by the denominators and tracking their signs.

The cut list includes every root of a nonconstant expression used in these tests, across all mirror words of length at most (k). On an open interval between cuts, every sign is fixed. The next hit is the earliest valid one after the preceding reflection. As the proof repeats this test along the word, it checks the actual first-hit dynamics.

This list can include extra cuts arising from unfolded copies the ray never reaches. It remains sufficient, and the earlier rational-arithmetic checker can skip many such branches by working only with reachable words.

## A worked example

In the existing four-mirror example whose shortest escape requires three reflections, use launch vector ((-1,u)), corresponding to the same slope chart after reversing the horizontal axis. Exact rational arithmetic enumerates the relevant global cuts through depth three. The interval
[
237/1075 < u < 2/9
]
has mirror word (A,D,A) followed by escape. The boundary slope (2/9) also follows that word and escapes. The next open interval on the other side, (2/9 < u < 128/563), begins with (C,A,D,A). The exact arithmetic example illustrates why testing a cut separately matters.

## What remains

Every escaping slope outside the depth-(k) cut list lies in an open interval of rays escaping within the same budget. In a hypothetical trap covering an entire interval, the cuts across all depths must be dense throughout that interval. Otherwise, two distinct directions in a gap could follow the same arbitrarily long word, which the earlier angular separation bound rules out. These are finite-depth tests and restrictions on a possible trap. The obtuse case still requires an argument that forces an escape or an explicit example trapping every direction.

Lean entry points are `MirrorSlopeCells.finite_slope_test`, `MirrorSlopeCells.finite_word_test`, `MirrorSlopeCells.stable_away_from_cuts`, and `MirrorSlopeCells.cuts_in_trapped_interval`.
