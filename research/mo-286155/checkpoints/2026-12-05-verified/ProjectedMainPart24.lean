import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (206459/8192) (206891/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (206891/8192) (103667/4096) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (103667/4096) (103885/4096) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (103885/4096) (104099/4096) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (104099/4096) (208619/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (208619/8192) (209033/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (209033/8192) (6545/256) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (6545/256) (209841/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (209841/8192) (210235/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (210235/8192) (105311/4096) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (105311/4096) (211025/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (211025/8192) (26431/1024) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (26431/1024) (105945/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (105945/4096) (212325/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (212325/8192) (212753/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (212753/8192) (106587/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (106587/4096) (53397/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (53397/2048) (213995/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (213995/8192) (214395/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (214395/8192) (214789/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart24 : ProjectionCover rightMainBox 1 (206459/8192) (214789/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
