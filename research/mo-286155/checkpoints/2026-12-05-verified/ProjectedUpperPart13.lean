import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (156593/8192) (78549/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (78549/4096) (157591/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (157591/8192) (158073/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (158073/8192) (9909/512) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (9909/512) (79507/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (79507/4096) (159517/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (159517/8192) (80021/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (80021/4096) (40139/2048) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (40139/2048) (161059/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (161059/8192) (161551/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (161551/8192) (10127/512) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (10127/512) (162503/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (162503/8192) (162963/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (162963/8192) (163413/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (163413/8192) (163853/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (163853/8192) (82155/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (82155/4096) (164797/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (164797/8192) (165317/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (165317/8192) (82915/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (82915/4096) (166333/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

theorem projectedUpperPart13 : ProjectionCover rightUpperBox 1 (156593/8192) (166333/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
