import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (127661/8192) (128115/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (128115/8192) (64305/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (64305/4096) (64551/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (64551/4096) (129581/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (129581/8192) (65023/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (65023/4096) (65249/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (65249/4096) (130937/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (130937/8192) (32841/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (32841/2048) (131815/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (131815/8192) (132305/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (132305/8192) (132803/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (132803/8192) (16661/1024) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (16661/1024) (1045/64) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (1045/64) (134219/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (134219/8192) (134665/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (134665/8192) (135099/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (135099/8192) (135521/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (135521/8192) (135931/8192) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (135931/8192) (68165/4096) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (68165/4096) (136745/8192) :=
  ProjectionCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightWestPart12 : ProjectionCover upperRightWestBox 1 (127661/8192) (136745/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
