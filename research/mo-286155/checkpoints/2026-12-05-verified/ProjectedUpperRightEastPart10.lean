import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (98111/8192) (24629/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (24629/2048) (98905/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (98905/8192) (24823/2048) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (24823/2048) (3115/256) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (3115/256) (100053/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (100053/8192) (100411/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (100411/8192) (100755/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (100755/8192) (101085/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (101085/8192) (50701/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (50701/4096) (50853/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (50853/4096) (101997/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (101997/8192) (51145/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (51145/4096) (102617/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (102617/8192) (51491/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (51491/4096) (103389/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (103389/8192) (25961/2048) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (25961/2048) (3261/256) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (3261/256) (13109/1024) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (13109/1024) (52687/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (52687/4096) (52929/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart10 : ProjectionCover upperRightEastBox 1 (98111/8192) (52929/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
