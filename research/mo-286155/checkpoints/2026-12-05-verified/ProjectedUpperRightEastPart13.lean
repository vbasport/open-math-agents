import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (121207/8192) (121581/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (121581/8192) (121991/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (121991/8192) (15305/1024) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (15305/1024) (30733/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (30733/2048) (123443/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (123443/8192) (123939/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (123939/8192) (31105/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (31105/2048) (124887/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (124887/8192) (31335/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (31335/2048) (125779/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (125779/8192) (126205/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (126205/8192) (63309/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (63309/4096) (127019/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (127019/8192) (127407/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (127407/8192) (127783/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (127783/8192) (128147/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (128147/8192) (32125/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (32125/2048) (64421/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (64421/4096) (129173/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (129173/8192) (64747/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart13 : ProjectionCover upperRightEastBox 1 (121207/8192) (64747/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
