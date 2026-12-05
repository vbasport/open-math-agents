import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (124679/8192) (31291/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (31291/2048) (125691/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (125691/8192) (126263/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (126263/8192) (126885/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (126885/8192) (63753/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (63753/4096) (8007/512) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (8007/512) (128703/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (128703/8192) (505/32) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (505/32) (64921/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (64921/4096) (65195/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (65195/4096) (32731/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (32731/2048) (32861/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (32861/2048) (131951/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (131951/8192) (132445/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (132445/8192) (66463/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (66463/4096) (66697/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (66697/4096) (33467/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (33467/2048) (134379/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (134379/8192) (134931/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (134931/8192) (135527/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

theorem projectedMiddlePart11 : ProjectionCover rightMiddleBox 1 (124679/8192) (135527/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
