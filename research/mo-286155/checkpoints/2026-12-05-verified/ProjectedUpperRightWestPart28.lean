import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (136211/4096) (136443/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (136443/4096) (4271/128) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (4271/128) (68449/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (68449/2048) (137121/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (137121/4096) (274683/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (274683/8192) (137559/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (137559/4096) (68887/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (68887/2048) (68993/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (68993/2048) (276407/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (276407/8192) (138429/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (138429/4096) (138663/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (138663/4096) (277795/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (277795/8192) (139129/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (139129/4096) (278715/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (278715/8192) (279167/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (279167/8192) (279613/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (279613/8192) (280053/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (280053/8192) (280497/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (280497/8192) (280957/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (280957/8192) (281429/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightWestPart28 : ProjectionCover upperRightWestBox 1 (136211/4096) (281429/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
