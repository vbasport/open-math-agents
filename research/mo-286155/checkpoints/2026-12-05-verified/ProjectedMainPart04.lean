import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (24115/4096) (24389/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (24389/4096) (49283/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (49283/8192) (49747/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (49747/8192) (12543/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (12543/2048) (25281/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (25281/4096) (6365/1024) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (6365/1024) (51247/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (51247/8192) (25773/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (25773/4096) (12955/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (12955/2048) (26035/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (26035/4096) (52305/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (52305/8192) (26301/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (26301/4096) (52979/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (52979/8192) (53457/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (53457/8192) (6741/1024) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (6741/1024) (54365/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (54365/8192) (27385/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (27385/4096) (27573/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (27573/4096) (27747/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (27747/4096) (6977/1024) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart04 : ProjectionCover rightMainBox 1 (24115/4096) (6977/1024) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
