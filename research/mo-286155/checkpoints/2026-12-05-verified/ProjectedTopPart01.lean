import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (13141/4096) (27065/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (27065/8192) (28159/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (28159/8192) (1819/512) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (1819/512) (29917/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (29917/8192) (15307/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (15307/4096) (31209/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (31209/8192) (7929/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (7929/2048) (4045/1024) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (4045/1024) (33231/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (33231/8192) (16995/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (16995/4096) (17325/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (17325/4096) (35223/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (35223/8192) (35825/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (35825/8192) (1147/256) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (1147/256) (9405/2048) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (9405/2048) (38445/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (38445/8192) (19593/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (19593/4096) (19925/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (19925/4096) (10111/2048) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (10111/2048) (20561/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

theorem projectedTopPart01 : ProjectionCover rightTopBox 1 (13141/4096) (20561/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
