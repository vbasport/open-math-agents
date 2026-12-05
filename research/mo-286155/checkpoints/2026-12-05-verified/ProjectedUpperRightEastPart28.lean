import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (247183/8192) (247615/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (247615/8192) (248041/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (248041/8192) (248461/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (248461/8192) (248875/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (248875/8192) (249283/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (249283/8192) (249685/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (249685/8192) (250081/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (250081/8192) (250471/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (250471/8192) (250855/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (250855/8192) (125623/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (125623/4096) (251653/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (251653/8192) (252077/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (252077/8192) (252519/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (252519/8192) (252979/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (252979/8192) (253459/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (253459/8192) (253933/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (253933/8192) (254401/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (254401/8192) (127431/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (127431/4096) (255317/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (255317/8192) (127883/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart28 : ProjectionCover upperRightEastBox 1 (247183/8192) (127883/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
