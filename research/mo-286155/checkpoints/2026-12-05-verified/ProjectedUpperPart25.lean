import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (16957/512) (135901/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (135901/4096) (136143/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (136143/4096) (68191/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (68191/2048) (68309/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (68309/2048) (136851/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (136851/4096) (274163/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (274163/8192) (137309/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (137309/4096) (275067/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (275067/8192) (137755/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (137755/4096) (539/16) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (539/16) (276443/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (276443/8192) (276935/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (276935/8192) (277421/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (277421/8192) (277901/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (277901/8192) (278375/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (278375/8192) (69711/2048) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (69711/2048) (279307/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (279307/8192) (69941/2048) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (69941/2048) (280237/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (280237/8192) (280727/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart25 : ProjectionCover rightUpperBox 1 (16957/512) (280727/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
