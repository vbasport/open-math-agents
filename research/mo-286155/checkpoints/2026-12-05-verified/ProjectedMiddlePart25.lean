import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (140149/4096) (35109/1024) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (35109/1024) (281439/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (281439/8192) (17625/512) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (17625/512) (282555/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (282555/8192) (8847/256) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (8847/256) (283647/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (283647/8192) (35523/1024) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (35523/1024) (71179/2048) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (71179/2048) (71313/2048) :=
  ProjectionCover.strip (pairs := 31) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (71313/2048) (142903/4096) :=
  ProjectionCover.strip (pairs := 31) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (142903/4096) (71595/2048) :=
  ProjectionCover.strip (pairs := 31) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (71595/2048) (35) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem projectedMiddlePart25 : ProjectionCover rightMiddleBox 1 (140149/4096) (35) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 (ProjectionCover.join leaf1 leaf2)) (ProjectionCover.join leaf3 (ProjectionCover.join leaf4 leaf5))) (ProjectionCover.join (ProjectionCover.join leaf6 (ProjectionCover.join leaf7 leaf8)) (ProjectionCover.join leaf9 (ProjectionCover.join leaf10 leaf11))))

end OMA.S_mo_286155.FixedApex
