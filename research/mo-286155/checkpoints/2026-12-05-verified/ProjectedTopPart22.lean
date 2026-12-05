import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (138469/4096) (34693/1024) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (34693/1024) (69541/2048) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (69541/2048) (139389/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (139389/4096) (139693/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (139693/4096) (279987/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (279987/8192) (140291/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (140291/4096) (140585/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (140585/4096) (35219/1024) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (35219/1024) (35291/1024) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (35291/1024) (141449/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (141449/4096) (283461/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (283461/8192) (142009/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (142009/4096) (284569/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (284569/8192) (142565/4096) :=
  ProjectionCover.strip (pairs := 31) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (142565/4096) (285711/8192) :=
  ProjectionCover.strip (pairs := 31) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (285711/8192) (35789/1024) :=
  ProjectionCover.strip (pairs := 31) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (35789/1024) (35) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart22 : ProjectionCover rightTopBox 1 (138469/4096) (35) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 leaf3)) (ProjectionCover.join (ProjectionCover.join leaf4 leaf5) (ProjectionCover.join leaf6 leaf7))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf8 leaf9) (ProjectionCover.join leaf10 leaf11)) (ProjectionCover.join (ProjectionCover.join leaf12 leaf13) (ProjectionCover.join leaf14 (ProjectionCover.join leaf15 leaf16)))))

end OMA.S_mo_286155.FixedApex
