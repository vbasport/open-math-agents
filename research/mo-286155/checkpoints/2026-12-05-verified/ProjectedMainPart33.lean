import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (281741/8192) (141089/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (141089/4096) (282609/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (282609/8192) (283035/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (283035/8192) (4429/128) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (4429/128) (8871/256) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (8871/256) (284283/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (284283/8192) (284689/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (284689/8192) (71273/2048) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (71273/2048) (142755/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (142755/4096) (285943/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (285943/8192) (17899/512) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (17899/512) (35) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart33 : ProjectionCover rightMainBox 1 (281741/8192) (35) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 (ProjectionCover.join leaf1 leaf2)) (ProjectionCover.join leaf3 (ProjectionCover.join leaf4 leaf5))) (ProjectionCover.join (ProjectionCover.join leaf6 (ProjectionCover.join leaf7 leaf8)) (ProjectionCover.join leaf9 (ProjectionCover.join leaf10 leaf11))))

end OMA.S_mo_286155.FixedApex
