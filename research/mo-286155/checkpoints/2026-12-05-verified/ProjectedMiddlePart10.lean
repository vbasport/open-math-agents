import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (57089/4096) (114655/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (114655/8192) (115117/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (115117/8192) (28891/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (28891/2048) (29005/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (29005/2048) (58259/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (58259/4096) (117063/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (117063/8192) (117659/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (117659/8192) (118293/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (118293/8192) (59455/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (59455/4096) (119511/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (119511/8192) (3753/256) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (3753/256) (120665/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (120665/8192) (60609/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (60609/4096) (30439/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (30439/2048) (122279/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (122279/8192) (122787/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (122787/8192) (123281/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (123281/8192) (123761/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (123761/8192) (124227/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (124227/8192) (124679/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

theorem projectedMiddlePart10 : ProjectionCover rightMiddleBox 1 (57089/4096) (124679/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
