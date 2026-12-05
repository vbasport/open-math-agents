import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (121473/4096) (243439/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (243439/8192) (121967/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (121967/4096) (122211/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (122211/4096) (244903/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (244903/8192) (122689/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (122689/4096) (122923/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (122923/4096) (246307/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (246307/8192) (123381/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (123381/4096) (123605/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (123605/4096) (247655/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (247655/8192) (248119/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (248119/8192) (124301/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (124301/4096) (124549/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (124549/4096) (62397/2048) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (62397/2048) (250071/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (250071/8192) (250547/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (250547/8192) (251017/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (251017/8192) (251481/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (251481/8192) (62985/2048) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (62985/2048) (126209/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart22 : ProjectionCover rightUpperBox 1 (121473/4096) (126209/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
