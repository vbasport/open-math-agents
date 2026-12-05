import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (273345/8192) (136885/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (136885/4096) (137095/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (137095/4096) (274605/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (274605/8192) (275015/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (275015/8192) (275419/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (275419/8192) (275819/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (275819/8192) (138117/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (138117/4096) (34583/1024) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (34583/1024) (17319/512) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (17319/512) (277539/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (277539/8192) (277969/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (277969/8192) (278393/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (278393/8192) (69703/2048) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (69703/2048) (139613/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (139613/4096) (279635/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (279635/8192) (280039/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (280039/8192) (70111/2048) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (70111/2048) (8777/256) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (8777/256) (281299/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (281299/8192) (281741/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart32 : ProjectionCover rightMainBox 1 (273345/8192) (281741/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
