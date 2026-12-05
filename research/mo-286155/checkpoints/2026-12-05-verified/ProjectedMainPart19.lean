import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (82743/4096) (165917/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (165917/8192) (166339/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (166339/8192) (5211/256) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (5211/256) (41789/2048) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (41789/2048) (1309/64) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (1309/64) (167939/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (167939/8192) (84159/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (84159/4096) (84345/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (84345/4096) (169085/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (169085/8192) (84753/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (84753/4096) (169953/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (169953/8192) (21299/1024) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (21299/1024) (85411/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (85411/4096) (171243/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (171243/8192) (171655/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (171655/8192) (172059/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (172059/8192) (172455/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (172455/8192) (86421/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (86421/4096) (173221/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (173221/8192) (86801/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart19 : ProjectionCover rightMainBox 1 (82743/4096) (86801/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
