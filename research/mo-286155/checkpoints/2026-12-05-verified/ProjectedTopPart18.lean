import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (115117/4096) (230783/8192) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (230783/8192) (57831/2048) :=
  ProjectionCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (57831/2048) (57971/2048) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (57971/2048) (232469/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (232469/8192) (233079/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (233079/8192) (233707/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (233707/8192) (234327/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (234327/8192) (234939/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (234939/8192) (29443/1024) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (29443/1024) (236141/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (236141/8192) (118365/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (118365/4096) (927/32) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (927/32) (118943/4096) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (118943/4096) (238453/8192) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (238453/8192) (59753/2048) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (59753/2048) (59891/2048) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (59891/2048) (60027/2048) :=
  ProjectionCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (60027/2048) (240665/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (240665/8192) (241245/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (241245/8192) (241849/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart18 : ProjectionCover rightTopBox 1 (115117/4096) (241849/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
