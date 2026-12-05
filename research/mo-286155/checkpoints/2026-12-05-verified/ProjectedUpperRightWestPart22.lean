import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (109149/4096) (218739/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (218739/8192) (219173/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (219173/8192) (13725/512) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (13725/512) (55005/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (55005/2048) (220441/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (220441/8192) (110441/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (110441/4096) (221345/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (221345/8192) (110911/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (110911/4096) (55573/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (55573/2048) (111377/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (111377/4096) (223209/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (223209/8192) (223657/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (223657/8192) (112049/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (112049/4096) (56133/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (56133/2048) (224987/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (224987/8192) (225463/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (225463/8192) (225937/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (225937/8192) (56601/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (56601/2048) (14179/512) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (14179/512) (227317/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightWestPart22 : ProjectionCover upperRightWestBox 1 (109149/4096) (227317/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
