import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (1711/512) (27831/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (27831/8192) (7091/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (7091/2048) (14615/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (14615/4096) (29973/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (29973/8192) (1913/512) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (1913/512) (31149/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (31149/8192) (31609/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (31609/8192) (125/32) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (125/32) (32331/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (32331/8192) (32611/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (32611/8192) (2053/512) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (2053/512) (4131/1024) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (4131/1024) (33217/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (33217/8192) (33359/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (33359/8192) (33479/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (33479/8192) (16827/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (16827/4096) (33921/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (33921/8192) (34331/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (34331/8192) (17481/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (17481/4096) (35635/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightWestPart01 : ProjectionCover upperRightWestBox 1 (1711/512) (35635/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
