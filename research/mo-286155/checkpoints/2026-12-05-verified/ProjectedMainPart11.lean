import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (101773/8192) (12769/1024) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (12769/1024) (102517/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (102517/8192) (102869/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (102869/8192) (12901/1024) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (12901/1024) (103541/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (103541/8192) (103911/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (103911/8192) (104323/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (104323/8192) (104781/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (104781/8192) (105227/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (105227/8192) (52829/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (52829/4096) (53037/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (53037/4096) (26619/2048) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (26619/2048) (106863/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (106863/8192) (107237/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (107237/8192) (53799/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (53799/4096) (53973/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (53973/4096) (108281/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (108281/8192) (108633/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (108633/8192) (54511/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (54511/4096) (109453/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart11 : ProjectionCover rightMainBox 1 (101773/8192) (109453/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
