import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (45519/8192) (46035/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (46035/8192) (46503/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (46503/8192) (2933/512) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (2933/512) (23677/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (23677/4096) (47921/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (47921/8192) (48557/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (48557/8192) (49141/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (49141/8192) (12419/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (12419/2048) (25083/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (25083/4096) (25307/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (25307/4096) (3189/512) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (3189/512) (25699/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (25699/4096) (51739/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (51739/8192) (26025/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (26025/4096) (52333/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (52333/8192) (52615/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (52615/8192) (52973/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (52973/8192) (53429/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (53429/8192) (54011/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (54011/8192) (54577/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightWestPart03 : ProjectionCover upperRightWestBox 1 (45519/8192) (54577/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
