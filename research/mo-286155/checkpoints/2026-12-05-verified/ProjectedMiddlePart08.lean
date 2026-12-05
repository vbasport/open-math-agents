import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (93017/8192) (23399/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (23399/2048) (47077/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (47077/4096) (23673/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (23673/2048) (47605/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (47605/4096) (23927/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (23927/2048) (96187/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (96187/8192) (12081/1024) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (12081/1024) (97091/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (97091/8192) (97517/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (97517/8192) (48963/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (48963/4096) (98381/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (98381/8192) (98887/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (98887/8192) (99451/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (99451/8192) (100079/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (100079/8192) (100717/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (100717/8192) (101335/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (101335/8192) (101933/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (101933/8192) (6407/512) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (6407/512) (3221/256) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (3221/256) (103613/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

theorem projectedMiddlePart08 : ProjectionCover rightMiddleBox 1 (93017/8192) (103613/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
