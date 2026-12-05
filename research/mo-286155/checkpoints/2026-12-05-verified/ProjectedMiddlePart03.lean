import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (43753/8192) (1373/256) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (1373/256) (2761/512) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (2761/512) (22245/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (22245/4096) (22451/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (22451/4096) (11361/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (11361/2048) (2885/512) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (2885/512) (46921/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (46921/8192) (47623/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (47623/8192) (24135/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (24135/4096) (48865/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (48865/8192) (12353/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (12353/2048) (24957/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (24957/4096) (25187/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (25187/4096) (50795/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (50795/8192) (12795/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (12795/2048) (12883/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (12883/2048) (51853/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (51853/8192) (26073/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (26073/4096) (52413/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (52413/8192) (52657/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

theorem projectedMiddlePart03 : ProjectionCover rightMiddleBox 1 (43753/8192) (52657/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
