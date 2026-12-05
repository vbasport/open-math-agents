import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (117357/8192) (117709/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (117709/8192) (118095/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (118095/8192) (59259/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (59259/4096) (118961/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (118961/8192) (119391/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (119391/8192) (117/8) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (117/8) (120213/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (120213/8192) (60303/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (60303/4096) (120987/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (120987/8192) (30339/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (30339/2048) (60857/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (60857/4096) (122061/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (122061/8192) (122429/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (122429/8192) (122831/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (122831/8192) (61635/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (61635/4096) (30929/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (30929/2048) (62075/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (62075/4096) (124571/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (124571/8192) (31245/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (31245/2048) (125377/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart13 : ProjectionCover rightMainBox 1 (117357/8192) (125377/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
