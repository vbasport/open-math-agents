import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (6227/1024) (50295/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (50295/8192) (12683/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (12683/2048) (51131/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (51131/8192) (51495/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (51495/8192) (51827/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (51827/8192) (52129/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (52129/8192) (13101/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (13101/2048) (52685/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (52685/8192) (26521/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (26521/4096) (26749/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (26749/4096) (53957/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (53957/8192) (54379/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (54379/8192) (54767/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (54767/8192) (55123/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (55123/8192) (55449/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (55449/8192) (13937/2048) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (13937/2048) (28011/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (28011/4096) (14087/2048) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (14087/2048) (56757/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (56757/8192) (28635/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart04 : ProjectionCover upperRightEastBox 1 (6227/1024) (28635/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
