import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (54739/4096) (27495/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (27495/2048) (110481/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (110481/8192) (55483/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (55483/4096) (111435/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (111435/8192) (6993/512) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (6993/512) (56163/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (56163/4096) (112749/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (112749/8192) (28301/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (28301/2048) (56853/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (56853/4096) (28553/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (28553/2048) (57351/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (57351/4096) (115177/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (115177/8192) (28909/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (28909/2048) (116081/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (116081/8192) (116511/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (116511/8192) (116927/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (116927/8192) (117329/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (117329/8192) (58859/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (58859/4096) (118129/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (118129/8192) (118581/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightWestPart10 : ProjectionCover upperRightWestBox 1 (54739/4096) (118581/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
