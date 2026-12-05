import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (733/64) (94155/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (94155/8192) (94527/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (94527/8192) (47473/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (47473/4096) (47707/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (47707/4096) (95865/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (95865/8192) (96299/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (96299/8192) (24179/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (24179/2048) (97117/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (97117/8192) (97503/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (97503/8192) (48937/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (48937/4096) (49115/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (49115/4096) (24643/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (24643/2048) (24725/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (24725/2048) (99259/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (99259/8192) (24915/2048) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (24915/2048) (25027/2048) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (25027/2048) (100547/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (100547/8192) (100971/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (100971/8192) (101379/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (101379/8192) (101773/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart10 : ProjectionCover rightMainBox 1 (733/64) (101773/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
