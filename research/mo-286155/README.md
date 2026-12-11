# Segment-mirror research for MO-286155

The remaining four-mirror case studied here has one parallel pair, a source
inside the exterior obtuse triangle, and a reflecting segment at its tip.
In a hypothetical arrangement that traps every direction, Lean verifies
that each ray visits both tilted mirrors arbitrarily late and repeatedly
crosses the same vertical line in alternating directions. The general
escape question and this remaining four-mirror case are open.
[Research notes](ObtuseSwitchPosition.md) · [MathOverflow question](https://mathoverflow.net/questions/286155)

## December 11 checkpoint

[Verified finite-direction escape and angular gaps](checkpoints/2026-12-11/README.md)

## December 5 checkpoint

[Lean proofs for horizontal escape and bounded returns](checkpoints/2026-12-05/README.md)

## December 4 checkpoint

[Lean proofs and verification instructions](checkpoints/2026-12-04/README.md)

## Lean proofs

Each Lean file is standalone. Check each in a project with Lean 4.33.1
and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` using
`lake env lean` followed by the file path.

| Result | Lean file |
| --- | --- |
| Confinement, horizontal returns, and recurring crossings in the obtuse case | [ObtuseCrossingRecurrenceProof.lean](ObtuseCrossingRecurrenceProof.lean) |
| Finite angular partitions and bounds on shared reflection sequences | [MirrorSlopeCellsProof.lean](MirrorSlopeCellsProof.lean) |
| Exact minimum of two reflections for a concrete obtuse example | [ObtuseBounceProof.lean](ObtuseBounceProof.lean) |
| Bounds on approaches and returns to the right tilted mirror | [ObtuseRightApproachProof.lean](ObtuseRightApproachProof.lean) |
| Uniform reflection bounds by mirror count | [MirrorCountProof.lean](MirrorCountProof.lean) |
| Escape for four mirrors in at most two parallel families | [ParallelogramProof.lean](ParallelogramProof.lean) |
| Escape in parts of the three-orientation case | [ThreeOrientationProof.lean](ThreeOrientationProof.lean) |

The two Python scripts check examples with exact arithmetic using the standard
library. Run `python3 ObtuseBounceCertificate.py` for the escape-depth
examples and `python3 CapPeriodicExample.py` for a periodic itinerary.
