import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (133279/8192) (133705/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (133705/8192) (16765/1024) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (16765/1024) (33631/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (33631/2048) (134917/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (134917/8192) (135299/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (135299/8192) (135671/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (135671/8192) (136033/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (136033/8192) (136401/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (136401/8192) (68399/4096) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (68399/4096) (34307/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (34307/2048) (137667/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (137667/8192) (138095/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (138095/8192) (8657/512) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (8657/512) (69459/4096) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (69459/4096) (69657/4096) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (69657/4096) (34925/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (34925/2048) (35019/2048) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (35019/2048) (70221/4096) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (70221/4096) (275/16) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (275/16) (70593/4096) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart15 : ProjectionCover rightMainBox 1 (133279/8192) (70593/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
