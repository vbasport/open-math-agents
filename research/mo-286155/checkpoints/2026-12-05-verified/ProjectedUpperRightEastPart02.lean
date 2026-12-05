import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (33347/8192) (33449/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (33449/8192) (33535/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (33535/8192) (16831/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (16831/4096) (33855/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (33855/8192) (17075/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (17075/4096) (34603/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (34603/8192) (35207/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (35207/8192) (17865/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (17865/4096) (36183/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (36183/8192) (18287/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (18287/4096) (36911/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (36911/8192) (18601/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (18601/4096) (37525/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (37525/8192) (2375/512) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (2375/512) (19351/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (19351/4096) (39369/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (39369/8192) (39965/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (39965/8192) (2531/512) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (2531/512) (5121/1024) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (5121/1024) (41387/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart02 : ProjectionCover upperRightEastBox 1 (33347/8192) (41387/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
