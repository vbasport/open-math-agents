import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (31215/2048) (125427/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (125427/8192) (126043/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (126043/8192) (126713/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (126713/8192) (31843/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (31843/2048) (128015/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (128015/8192) (64321/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (64321/4096) (64627/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (64627/4096) (64925/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (64925/4096) (130431/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (130431/8192) (130997/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (130997/8192) (32887/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (32887/2048) (132085/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (132085/8192) (259/16) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (259/16) (133117/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (133117/8192) (261/16) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (261/16) (33547/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (33547/2048) (134789/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (134789/8192) (135439/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (135439/8192) (136097/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (136097/8192) (34185/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart09 : ProjectionCover rightTopBox 1 (31215/2048) (34185/2048) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
