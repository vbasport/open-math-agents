import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (64747/4096) (32451/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (32451/2048) (130121/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (130121/8192) (65233/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (65233/4096) (130841/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (130841/8192) (8203/512) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (8203/512) (131691/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (131691/8192) (33043/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (33043/2048) (16585/1024) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (16585/1024) (66587/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (66587/4096) (133655/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (133655/8192) (134123/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (134123/8192) (67289/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (67289/4096) (33755/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (33755/2048) (67725/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (67725/4096) (33967/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (33967/2048) (68137/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (68137/4096) (136669/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (136669/8192) (137053/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (137053/8192) (68713/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (68713/4096) (34447/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart14 : ProjectionCover upperRightEastBox 1 (64747/4096) (34447/2048) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
