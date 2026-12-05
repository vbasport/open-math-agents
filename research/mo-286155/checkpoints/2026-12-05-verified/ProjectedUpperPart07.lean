import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (96829/8192) (24329/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (24329/2048) (12223/1024) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (12223/1024) (98233/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (98233/8192) (98665/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (98665/8192) (99149/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (99149/8192) (99691/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (99691/8192) (50133/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (50133/4096) (100821/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (100821/8192) (25339/2048) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (25339/2048) (6367/512) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (6367/512) (51185/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (51185/4096) (102849/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (102849/8192) (51679/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (51679/4096) (103925/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (103925/8192) (104485/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (104485/8192) (52513/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (52513/4096) (105549/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (105549/8192) (106053/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (106053/8192) (26635/2048) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (26635/2048) (107009/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart07 : ProjectionCover rightUpperBox 1 (96829/8192) (107009/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
