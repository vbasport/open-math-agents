import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (154913/8192) (155329/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (155329/8192) (155775/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (155775/8192) (156253/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (156253/8192) (156743/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (156743/8192) (78611/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (78611/4096) (78845/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (78845/4096) (39537/2048) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (39537/2048) (158595/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (158595/8192) (19879/1024) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (19879/1024) (159463/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (159463/8192) (39981/2048) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (39981/2048) (80209/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (80209/4096) (80451/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (80451/4096) (5043/256) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (5043/256) (161839/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (161839/8192) (40573/2048) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (40573/2048) (162735/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (162735/8192) (5099/256) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (5099/256) (163591/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (163591/8192) (164005/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightWestPart15 : ProjectionCover upperRightWestBox 1 (154913/8192) (164005/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
