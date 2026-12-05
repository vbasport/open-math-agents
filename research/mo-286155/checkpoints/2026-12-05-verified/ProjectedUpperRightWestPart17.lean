import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (86529/4096) (86735/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (86735/4096) (173887/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (173887/8192) (87165/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (87165/4096) (174801/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (174801/8192) (175287/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (175287/8192) (43941/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (43941/2048) (176231/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (176231/8192) (176689/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (176689/8192) (177137/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (177137/8192) (22197/1024) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (22197/1024) (89003/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (89003/4096) (89231/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (89231/4096) (89473/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (89473/4096) (44857/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (44857/2048) (179901/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (179901/8192) (45091/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (45091/2048) (90409/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (90409/4096) (181263/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (181263/8192) (181699/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (181699/8192) (182127/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightWestPart17 : ProjectionCover upperRightWestBox 1 (86529/4096) (182127/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
