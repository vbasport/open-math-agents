import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (12725/4096) (12849/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (12849/4096) (25893/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (25893/8192) (26051/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (26051/8192) (6579/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (6579/2048) (6691/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (6691/2048) (27525/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (27525/8192) (28505/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (28505/8192) (29351/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (29351/8192) (30079/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (30079/8192) (30703/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (30703/8192) (7809/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (7809/2048) (31691/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (31691/8192) (32293/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (32293/8192) (32823/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (32823/8192) (33279/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (33279/8192) (16835/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (16835/4096) (34005/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (34005/8192) (8573/2048) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (8573/2048) (34537/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (34537/8192) (17373/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

theorem projectedMiddlePart01 : ProjectionCover rightMiddleBox 1 (12725/4096) (17373/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
