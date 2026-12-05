import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (9835/1024) (9881/1024) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (9881/1024) (39699/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (39699/4096) (39865/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (39865/4096) (80045/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (80045/8192) (40181/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (40181/4096) (80727/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (80727/8192) (20287/2048) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (20287/2048) (81607/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (81607/8192) (82045/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (82045/8192) (2577/256) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (2577/256) (5179/512) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (5179/512) (41623/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (41623/4096) (41805/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (41805/4096) (83957/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (83957/8192) (1317/128) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (1317/128) (84603/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (84603/8192) (84925/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (84925/8192) (85293/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (85293/8192) (85713/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (85713/8192) (10773/1024) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart08 : ProjectionCover rightMainBox 1 (9835/1024) (10773/1024) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
