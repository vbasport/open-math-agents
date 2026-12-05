import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (109305/4096) (54799/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (54799/2048) (109887/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (109887/4096) (27543/1024) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (27543/1024) (220905/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (220905/8192) (110729/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (110729/4096) (222003/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (222003/8192) (222543/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (222543/8192) (223107/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (223107/8192) (223697/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (223697/8192) (112157/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (112157/4096) (112471/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (112471/4096) (112781/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (112781/4096) (113087/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (113087/4096) (113389/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (113389/4096) (113687/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (113687/4096) (113981/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (113981/4096) (114271/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (114271/4096) (114557/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (114557/4096) (114839/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (114839/4096) (115117/4096) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart17 : ProjectionCover rightTopBox 1 (109305/4096) (115117/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
