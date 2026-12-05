import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (73381/4096) (147283/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (147283/8192) (9237/512) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (9237/512) (2317/128) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (2317/128) (148773/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (148773/8192) (74623/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (74623/4096) (18715/1024) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (18715/1024) (150229/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (150229/8192) (150759/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (150759/8192) (151277/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (151277/8192) (151783/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (151783/8192) (152277/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (152277/8192) (19095/1024) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (19095/1024) (153231/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (153231/8192) (153691/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (153691/8192) (38535/2048) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (38535/2048) (77289/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (77289/4096) (155047/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (155047/8192) (155549/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (155549/8192) (156077/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (156077/8192) (156593/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

theorem projectedUpperPart12 : ProjectionCover rightUpperBox 1 (73381/4096) (156593/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
