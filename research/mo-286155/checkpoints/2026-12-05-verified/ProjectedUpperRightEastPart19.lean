import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (170685/8192) (171153/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (171153/8192) (171611/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (171611/8192) (172059/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (172059/8192) (86249/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (86249/4096) (1351/64) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (1351/64) (43337/2048) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (43337/2048) (173759/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (173759/8192) (87081/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (87081/4096) (43639/2048) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (43639/2048) (174941/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (174941/8192) (87659/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (87659/4096) (175687/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (175687/8192) (176047/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (176047/8192) (176399/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (176399/8192) (176759/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (176759/8192) (177141/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (177141/8192) (88773/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (88773/4096) (22247/1024) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (22247/1024) (178433/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (178433/8192) (89459/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart19 : ProjectionCover upperRightEastBox 1 (170685/8192) (89459/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
