import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (48827/2048) (97887/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (97887/4096) (196241/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (196241/8192) (196733/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (196733/8192) (197243/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (197243/8192) (12359/512) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (12359/512) (198237/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (198237/8192) (198721/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (198721/8192) (199197/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (199197/8192) (12479/512) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (12479/512) (200123/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (200123/8192) (100287/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (100287/4096) (201017/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (201017/8192) (201471/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (201471/8192) (201949/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (201949/8192) (50613/2048) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (50613/2048) (101477/4096) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (101477/4096) (25431/1024) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (25431/1024) (203933/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (203933/8192) (102205/4096) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (102205/4096) (204879/8192) :=
  ProjectionCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

theorem projectedUpperPart17 : ProjectionCover rightUpperBox 1 (48827/2048) (204879/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
