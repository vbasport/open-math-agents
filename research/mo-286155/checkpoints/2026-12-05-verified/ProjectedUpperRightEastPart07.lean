import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (36913/4096) (74131/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (74131/8192) (37209/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (37209/4096) (74713/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (74713/8192) (75059/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (75059/8192) (9433/1024) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (9433/1024) (75939/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (75939/8192) (76497/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (76497/8192) (38519/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (38519/4096) (4847/512) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (4847/512) (9755/1024) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (9755/1024) (78503/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (78503/8192) (78943/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (78943/8192) (155/16) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (155/16) (79755/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (79755/8192) (40065/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (40065/4096) (40243/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (40243/4096) (80897/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (80897/8192) (81309/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (81309/8192) (20425/2048) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (20425/2048) (10259/1024) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightEastPart07 : ProjectionCover upperRightEastBox 1 (36913/4096) (10259/1024) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
