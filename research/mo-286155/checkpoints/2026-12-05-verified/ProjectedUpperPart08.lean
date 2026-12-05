import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (107009/8192) (53731/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (53731/4096) (107899/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (107899/8192) (27087/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (27087/2048) (108845/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (108845/8192) (109395/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (109395/8192) (109947/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (109947/8192) (110481/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (110481/8192) (55499/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (55499/4096) (55749/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (55749/4096) (111981/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (111981/8192) (112465/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (112465/8192) (112999/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (112999/8192) (113557/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (113557/8192) (57049/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (57049/4096) (57311/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (57311/4096) (115129/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (115129/8192) (28905/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (28905/2048) (116095/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (116095/8192) (116555/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (116555/8192) (14625/1024) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart08 : ProjectionCover rightUpperBox 1 (107009/8192) (14625/1024) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
