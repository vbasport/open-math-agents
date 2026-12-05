import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (63421/2048) (63569/2048) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (63569/2048) (254861/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (254861/8192) (255439/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (255439/8192) (128005/4096) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (128005/4096) (128287/4096) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (128287/4096) (257131/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (257131/8192) (257681/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (257681/8192) (258231/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (258231/8192) (258803/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (258803/8192) (259397/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (259397/8192) (130007/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (130007/4096) (130317/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (130317/4096) (261247/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (261247/8192) (130927/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (130927/4096) (131227/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (131227/4096) (263047/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (263047/8192) (263633/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (263633/8192) (66053/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (66053/2048) (264785/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (264785/8192) (265351/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart20 : ProjectionCover rightTopBox 1 (63421/2048) (265351/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
