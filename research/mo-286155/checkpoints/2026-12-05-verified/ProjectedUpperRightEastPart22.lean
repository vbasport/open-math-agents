import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (195695/8192) (98051/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (98051/4096) (196531/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (196531/8192) (24623/1024) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (24623/1024) (98731/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (98731/4096) (197947/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (197947/8192) (24803/1024) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (24803/1024) (49723/2048) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (49723/2048) (24919/1024) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (24919/1024) (49951/2048) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (49951/2048) (25031/1024) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (25031/1024) (50171/2048) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (50171/2048) (25139/1024) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (25139/1024) (50383/2048) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (50383/2048) (25243/1024) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (25243/1024) (202349/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (202349/8192) (101373/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (101373/4096) (1587/64) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (1587/64) (203519/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (203519/8192) (203895/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (203895/8192) (25533/1024) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart22 : ProjectionCover upperRightEastBox 1 (195695/8192) (25533/1024) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
