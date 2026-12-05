import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (37327/2048) (9355/512) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (9355/512) (150043/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (150043/8192) (150431/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (150431/8192) (150847/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (150847/8192) (75647/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (75647/4096) (151735/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (151735/8192) (152165/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (152165/8192) (76293/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (76293/4096) (152997/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (152997/8192) (76699/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (76699/4096) (76895/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (76895/4096) (154173/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (154173/8192) (77273/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (77273/4096) (154915/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (154915/8192) (77655/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (77655/4096) (155733/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (155733/8192) (78087/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (78087/4096) (156605/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (156605/8192) (78513/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (78513/4096) (78719/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart17 : ProjectionCover rightMainBox 1 (37327/2048) (78719/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
