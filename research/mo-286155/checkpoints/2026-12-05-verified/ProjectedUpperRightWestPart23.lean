import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (227317/8192) (227763/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (227763/8192) (114101/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (114101/4096) (114317/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (114317/4096) (229059/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (229059/8192) (114739/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (114739/4096) (229913/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (229913/8192) (7199/256) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (7199/256) (57711/2048) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (57711/2048) (231317/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (231317/8192) (231783/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (231783/8192) (116121/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (116121/4096) (116347/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (116347/4096) (233139/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (233139/8192) (116789/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (116789/4096) (234021/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (234021/8192) (58621/2048) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (58621/2048) (234961/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (234961/8192) (235431/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (235431/8192) (117947/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (117947/4096) (236351/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightWestPart23 : ProjectionCover upperRightWestBox 1 (227317/8192) (236351/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
