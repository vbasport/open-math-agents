import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (159969/8192) (160507/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (160507/8192) (161079/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (161079/8192) (161689/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (161689/8192) (162339/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (162339/8192) (162981/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (162981/8192) (163611/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (163611/8192) (164229/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (164229/8192) (164835/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (164835/8192) (82715/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (82715/4096) (166013/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (166013/8192) (166585/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (166585/8192) (167145/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (167145/8192) (83847/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (83847/4096) (168233/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (168233/8192) (168761/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (168761/8192) (84647/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (84647/4096) (42465/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (42465/2048) (170461/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (170461/8192) (171099/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (171099/8192) (42935/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart12 : ProjectionCover rightTopBox 1 (159969/8192) (42935/2048) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
