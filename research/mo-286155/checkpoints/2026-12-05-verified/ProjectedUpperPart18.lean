import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (204879/8192) (51335/2048) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (51335/2048) (51455/2048) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (51455/2048) (206325/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (206325/8192) (206827/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (206827/8192) (207321/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (207321/8192) (207807/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (207807/8192) (208285/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (208285/8192) (208755/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (208755/8192) (209217/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (209217/8192) (209671/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (209671/8192) (105059/4096) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (105059/4096) (210567/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (210567/8192) (211039/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (211039/8192) (105767/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (105767/4096) (212037/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (212037/8192) (53133/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (53133/2048) (213019/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (213019/8192) (106749/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (106749/4096) (106985/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (106985/4096) (107217/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

theorem projectedUpperPart18 : ProjectionCover rightUpperBox 1 (204879/8192) (107217/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
