import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (134461/4096) (134761/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (134761/4096) (67529/2048) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (67529/2048) (270703/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (270703/8192) (67821/2048) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (67821/2048) (271859/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (271859/8192) (272427/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (272427/8192) (272989/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (272989/8192) (273545/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (273545/8192) (274095/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (274095/8192) (137319/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (137319/4096) (275175/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (275175/8192) (137853/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (137853/4096) (69059/2048) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (69059/2048) (276785/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (276785/8192) (277353/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (277353/8192) (138971/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (138971/4096) (69635/2048) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (69635/2048) (69783/2048) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (69783/2048) (139859/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (139859/4096) (140149/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

theorem projectedMiddlePart24 : ProjectionCover rightMiddleBox 1 (134461/4096) (140149/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
