import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (206787/8192) (25927/1024) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (25927/1024) (52009/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (52009/2048) (208647/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (208647/8192) (209249/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (209249/8192) (104921/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (104921/4096) (105213/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (105213/4096) (105501/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (105501/4096) (211569/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (211569/8192) (6629/256) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (6629/256) (106339/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (106339/4096) (53305/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (53305/2048) (213763/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (213763/8192) (53583/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (53583/2048) (13433/512) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (13433/512) (421/16) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (421/16) (216181/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (216181/8192) (216801/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (216801/8192) (54353/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (54353/2048) (218015/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (218015/8192) (109305/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart16 : ProjectionCover rightTopBox 1 (206787/8192) (109305/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
