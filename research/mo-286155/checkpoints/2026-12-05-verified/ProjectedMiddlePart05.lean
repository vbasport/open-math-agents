import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (62043/8192) (62405/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (62405/8192) (31419/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (31419/4096) (31679/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (31679/4096) (31991/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (31991/4096) (64685/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (64685/8192) (8169/1024) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (8169/1024) (65983/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (65983/8192) (16645/2048) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (16645/2048) (67145/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (67145/8192) (67679/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (67679/8192) (68183/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (68183/8192) (34329/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (34329/4096) (34553/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (34553/4096) (8691/1024) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (8691/1024) (69925/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (69925/8192) (70299/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (70299/8192) (35325/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (35325/4096) (70995/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (70995/8192) (17849/2048) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (17849/2048) (8983/1024) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

theorem projectedMiddlePart05 : ProjectionCover rightMiddleBox 1 (62043/8192) (8983/1024) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
