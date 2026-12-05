import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (34185/2048) (137369/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (137369/8192) (137983/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (137983/8192) (138583/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (138583/8192) (139169/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (139169/8192) (139741/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (139741/8192) (140299/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (140299/8192) (35211/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (35211/2048) (141375/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (141375/8192) (141893/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (141893/8192) (35601/2048) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (35601/2048) (142953/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (142953/8192) (143543/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (143543/8192) (144177/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (144177/8192) (72417/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (72417/4096) (145477/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (145477/8192) (73053/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (73053/4096) (73361/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (73361/4096) (147325/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (147325/8192) (73957/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (73957/4096) (74245/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart10 : ProjectionCover rightTopBox 1 (34185/2048) (74245/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
