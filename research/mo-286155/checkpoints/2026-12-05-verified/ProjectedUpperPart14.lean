import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (166333/8192) (166825/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (166825/8192) (167307/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (167307/8192) (167779/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (167779/8192) (42061/2048) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (42061/2048) (168739/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (168739/8192) (84631/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (84631/4096) (84887/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (84887/4096) (42569/2048) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (42569/2048) (170767/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (170767/8192) (10703/512) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (10703/512) (171719/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (171719/8192) (172181/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (172181/8192) (172633/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (172633/8192) (173075/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (173075/8192) (86767/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (86767/4096) (87011/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (87011/4096) (174541/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (174541/8192) (43763/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (43763/2048) (175553/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (175553/8192) (44011/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

theorem projectedUpperPart14 : ProjectionCover rightUpperBox 1 (166333/8192) (44011/2048) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
