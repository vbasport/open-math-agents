import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (154253/8192) (154671/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (154671/8192) (155079/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (155079/8192) (155477/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (155477/8192) (155865/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (155865/8192) (156243/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (156243/8192) (39153/2048) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (39153/2048) (39243/2048) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (39243/2048) (157323/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (157323/8192) (157665/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (157665/8192) (39501/2048) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (39501/2048) (158367/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (158367/8192) (158755/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (158755/8192) (79585/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (79585/4096) (79807/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (79807/4096) (160089/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (160089/8192) (80293/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (80293/4096) (161073/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (161073/8192) (161549/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (161549/8192) (81007/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (81007/4096) (162469/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart17 : ProjectionCover upperRightEastBox 1 (154253/8192) (162469/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
