import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (106429/4096) (213237/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (213237/8192) (213609/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (213609/8192) (106993/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (106993/4096) (107191/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (107191/4096) (214797/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (214797/8192) (215233/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (215233/8192) (215691/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (215691/8192) (54043/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (54043/2048) (54163/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (54163/2048) (54281/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (54281/2048) (217589/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (217589/8192) (109023/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (109023/4096) (1707/64) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (1707/64) (218939/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (218939/8192) (109687/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (109687/4096) (109901/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (109901/4096) (220223/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (220223/8192) (220637/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (220637/8192) (55261/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (55261/2048) (221445/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart24 : ProjectionCover upperRightEastBox 1 (106429/4096) (221445/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
