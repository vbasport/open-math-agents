import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (5683/256) (45561/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (45561/2048) (5707/256) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (5707/256) (5719/256) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (5719/256) (183415/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (183415/8192) (183845/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (183845/8192) (184281/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (184281/8192) (184709/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (184709/8192) (185129/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (185129/8192) (185541/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (185541/8192) (92973/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (92973/4096) (186343/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (186343/8192) (46683/2048) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (46683/2048) (93557/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (93557/4096) (187503/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (187503/8192) (93957/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (93957/4096) (188349/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (188349/8192) (188791/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (188791/8192) (189225/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (189225/8192) (189651/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (189651/8192) (95035/4096) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart21 : ProjectionCover rightMainBox 1 (5683/256) (95035/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
