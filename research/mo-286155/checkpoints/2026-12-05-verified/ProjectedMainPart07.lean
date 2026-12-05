import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (70893/8192) (35595/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (35595/4096) (71539/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (71539/8192) (35975/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (35975/4096) (72409/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (72409/8192) (72845/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (72845/8192) (36629/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (36629/4096) (36825/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (36825/4096) (74021/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (74021/8192) (74373/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (74373/8192) (37353/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (37353/4096) (75021/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (75021/8192) (75319/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (75319/8192) (4729/512) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (4729/512) (38033/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (38033/4096) (76535/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (76535/8192) (4813/512) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (4813/512) (38729/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (38729/4096) (38943/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (38943/4096) (78293/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (78293/8192) (9835/1024) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart07 : ProjectionCover rightMainBox 1 (70893/8192) (9835/1024) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
