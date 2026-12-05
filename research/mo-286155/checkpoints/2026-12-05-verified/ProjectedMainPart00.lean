import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (1) (4915/4096) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (4915/4096) (5611/4096) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (5611/4096) (3009/2048) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (3009/2048) (1565/1024) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (1565/1024) (6471/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (6471/4096) (14459/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (14459/8192) (15727/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (15727/8192) (8301/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (8301/4096) (4325/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (4325/2048) (18727/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (18727/8192) (19845/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (19845/8192) (20719/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (20719/8192) (2675/1024) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (2675/1024) (21929/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (21929/8192) (5585/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (5585/2048) (11329/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (11329/4096) (2863/1024) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (2863/1024) (5795/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (5795/2048) (23693/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (23693/8192) (24589/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart00 : ProjectionCover rightMainBox 1 (1) (24589/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
