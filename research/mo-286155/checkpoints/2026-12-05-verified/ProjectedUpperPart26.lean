import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (280727/8192) (140607/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (140607/4096) (8803/256) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (8803/256) (70543/2048) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (70543/2048) (141321/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (141321/4096) (141553/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (141553/4096) (283565/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (283565/8192) (142009/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (142009/4096) (142233/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (142233/4096) (142457/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (142457/4096) (142689/4096) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (142689/4096) (285859/8192) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (285859/8192) (71587/2048) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (71587/2048) (35) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart26 : ProjectionCover rightUpperBox 1 (280727/8192) (35) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 (ProjectionCover.join leaf1 leaf2)) (ProjectionCover.join leaf3 (ProjectionCover.join leaf4 leaf5))) (ProjectionCover.join (ProjectionCover.join leaf6 (ProjectionCover.join leaf7 leaf8)) (ProjectionCover.join (ProjectionCover.join leaf9 leaf10) (ProjectionCover.join leaf11 leaf12))))

end OMA.S_mo_286155.FixedApex
