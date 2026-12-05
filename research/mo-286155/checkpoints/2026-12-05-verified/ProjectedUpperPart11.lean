import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (136873/8192) (68707/4096) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (68707/4096) (137941/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (137941/8192) (138455/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (138455/8192) (34739/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (34739/2048) (34861/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (34861/2048) (139919/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (139919/8192) (17549/1024) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (17549/1024) (140903/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (140903/8192) (141439/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (141439/8192) (70981/4096) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (70981/4096) (17809/1024) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (17809/1024) (142969/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (142969/8192) (71727/4096) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (71727/4096) (143927/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (143927/8192) (36097/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (36097/2048) (144837/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (144837/8192) (72637/4096) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (72637/4096) (72867/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (72867/4096) (146229/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (146229/8192) (73381/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

theorem projectedUpperPart11 : ProjectionCover rightUpperBox 1 (136873/8192) (73381/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
