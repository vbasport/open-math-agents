import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (223991/8192) (112291/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (112291/4096) (225185/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (225185/8192) (56445/2048) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (56445/2048) (3537/128) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (3537/128) (56737/2048) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (56737/2048) (3555/128) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (3555/128) (57021/2048) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (57021/2048) (228641/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (228641/8192) (114595/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (114595/4096) (57433/2048) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (57433/2048) (115133/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (115133/4096) (230793/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (230793/8192) (231313/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (231313/8192) (57959/2048) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (57959/2048) (116191/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (116191/4096) (232951/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (232951/8192) (233545/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (233545/8192) (117073/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (117073/4096) (58685/2048) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (58685/2048) (117663/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

theorem projectedMiddlePart20 : ProjectionCover rightMiddleBox 1 (223991/8192) (117663/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
