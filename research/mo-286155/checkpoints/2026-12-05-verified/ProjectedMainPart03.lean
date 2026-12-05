import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (41117/8192) (10369/2048) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (10369/2048) (10449/2048) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (10449/2048) (42081/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (42081/8192) (21167/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (21167/4096) (10641/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (10641/2048) (21437/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (21437/4096) (10823/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (10823/2048) (2741/512) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (2741/512) (44371/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (44371/8192) (5605/1024) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (5605/1024) (45267/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (45267/8192) (45655/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (45655/8192) (46007/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (46007/8192) (23163/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (23163/4096) (46615/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (46615/8192) (46877/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (46877/8192) (23557/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (23557/4096) (1481/256) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (1481/256) (47755/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (47755/8192) (24115/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart03 : ProjectionCover rightMainBox 1 (41117/8192) (24115/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
