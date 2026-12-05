import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (223951/8192) (224429/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (224429/8192) (224929/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (224929/8192) (225427/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (225427/8192) (225917/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (225917/8192) (7075/256) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (7075/256) (226875/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (226875/8192) (227343/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (227343/8192) (56951/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (56951/2048) (114129/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (114129/4096) (228705/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (228705/8192) (114577/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (114577/4096) (229623/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (229623/8192) (115057/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (115057/4096) (230613/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (230613/8192) (231105/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (231105/8192) (231589/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (231589/8192) (116033/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (116033/4096) (29067/1024) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (29067/1024) (232999/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (232999/8192) (29183/1024) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart20 : ProjectionCover rightUpperBox 1 (223951/8192) (29183/1024) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
