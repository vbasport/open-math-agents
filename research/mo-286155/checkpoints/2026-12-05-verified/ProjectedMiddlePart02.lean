import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (17373/4096) (34953/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (34953/8192) (2203/512) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (2203/512) (35671/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (35671/8192) (36279/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (36279/8192) (18579/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (18579/4096) (9493/2048) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (9493/2048) (38705/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (38705/8192) (9841/2048) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (9841/2048) (39955/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (39955/8192) (40483/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (40483/8192) (20499/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (20499/4096) (41459/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (41459/8192) (2617/512) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (2617/512) (42241/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (42241/8192) (42571/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (42571/8192) (42865/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (42865/8192) (43127/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (43127/8192) (1355/256) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (1355/256) (2723/512) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (2723/512) (43753/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

theorem projectedMiddlePart02 : ProjectionCover rightMiddleBox 1 (17373/4096) (43753/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
