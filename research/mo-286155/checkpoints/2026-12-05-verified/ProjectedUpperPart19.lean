import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (107217/4096) (107451/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (107451/4096) (215393/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (215393/8192) (215897/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (215897/8192) (216393/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (216393/8192) (216881/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (216881/8192) (217361/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (217361/8192) (108917/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (108917/4096) (218299/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (218299/8192) (54689/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (54689/2048) (109603/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (109603/4096) (219649/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (219649/8192) (220105/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (220105/8192) (110291/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (110291/4096) (110541/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (110541/4096) (221579/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (221579/8192) (55517/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (55517/2048) (111275/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (111275/4096) (13939/512) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (13939/512) (223491/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (223491/8192) (223951/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

theorem projectedUpperPart19 : ProjectionCover rightUpperBox 1 (107217/4096) (223951/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
