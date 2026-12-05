import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (64891/8192) (32699/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (32699/4096) (65953/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (65953/8192) (33309/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (33309/4096) (33623/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (33623/4096) (67839/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (67839/8192) (68399/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (68399/8192) (68927/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (68927/8192) (69425/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (69425/8192) (34947/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (34947/4096) (70335/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (70335/8192) (35375/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (35375/4096) (35613/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (35613/4096) (17947/2048) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (17947/2048) (18103/2048) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (18103/2048) (73005/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (73005/8192) (2299/256) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (2299/256) (37051/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (37051/4096) (4663/512) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (4663/512) (75121/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (75121/8192) (37861/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart04 : ProjectionCover rightUpperBox 1 (64891/8192) (37861/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
