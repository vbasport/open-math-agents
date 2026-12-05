import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (29183/1024) (116975/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (116975/4096) (117225/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (117225/4096) (117471/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (117471/4096) (235427/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (235427/8192) (235905/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (235905/8192) (29547/1024) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (29547/1024) (29605/1024) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (29605/1024) (118649/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (118649/4096) (237749/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (237749/8192) (238193/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (238193/8192) (119323/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (119323/4096) (239119/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (239119/8192) (239613/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (239613/8192) (240107/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (240107/8192) (120297/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (120297/4096) (120537/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (120537/4096) (241547/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (241547/8192) (121007/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (121007/4096) (121237/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (121237/4096) (121473/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart21 : ProjectionCover rightUpperBox 1 (29183/1024) (121473/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
