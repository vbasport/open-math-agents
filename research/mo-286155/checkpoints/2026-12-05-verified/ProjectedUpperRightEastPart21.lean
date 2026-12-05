import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (93617/4096) (187687/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (187687/8192) (94083/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (94083/4096) (188653/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (188653/8192) (189131/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (189131/8192) (5925/256) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (5925/256) (47515/2048) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (47515/2048) (11907/512) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (11907/512) (190955/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (190955/8192) (95695/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (95695/4096) (23977/1024) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (23977/1024) (96117/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (96117/4096) (48161/2048) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (48161/2048) (96523/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (96523/4096) (6045/256) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (6045/256) (193827/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (193827/8192) (97103/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (97103/4096) (97289/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (97289/4096) (194943/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (194943/8192) (195309/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (195309/8192) (195695/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart21 : ProjectionCover upperRightEastBox 1 (93617/4096) (195695/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
