import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (31737/2048) (127435/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (127435/8192) (63983/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (63983/4096) (128503/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (128503/8192) (129025/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (129025/8192) (129533/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (129533/8192) (130027/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (130027/8192) (130507/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (130507/8192) (130975/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (130975/8192) (32871/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (32871/2048) (132029/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (132029/8192) (8285/512) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (8285/512) (133077/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (133077/8192) (33395/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (33395/2048) (67035/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (67035/4096) (67273/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (67273/4096) (67505/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (67505/4096) (135461/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (135461/8192) (135899/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (135899/8192) (136367/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (136367/8192) (136873/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

theorem projectedUpperPart10 : ProjectionCover rightUpperBox 1 (31737/2048) (136873/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
