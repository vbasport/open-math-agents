import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (54577/8192) (27551/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (27551/4096) (55589/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (55589/8192) (56039/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (56039/8192) (7057/1024) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (7057/1024) (56909/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (56909/8192) (28739/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (28739/4096) (58067/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (58067/8192) (58617/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (58617/8192) (59129/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (59129/8192) (29803/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (29803/4096) (30025/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (30025/4096) (30231/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (30231/4096) (60845/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (60845/8192) (61201/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (61201/8192) (61531/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (61531/8192) (61887/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (61887/8192) (62321/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (62321/8192) (31425/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (31425/4096) (63427/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (63427/8192) (63969/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightWestPart04 : ProjectionCover upperRightWestBox 1 (54577/8192) (63969/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
