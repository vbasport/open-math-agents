import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (7/4) (7429/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (7429/4096) (1009/512) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (1009/512) (8511/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (8511/4096) (8795/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (8795/4096) (2303/1024) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (2303/1024) (19531/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (19531/8192) (20389/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (20389/8192) (5263/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (5263/2048) (21563/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (21563/8192) (5489/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (5489/2048) (11129/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (11129/4096) (22489/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (22489/8192) (11333/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (11333/4096) (11401/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (11401/4096) (11453/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (11453/4096) (22985/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (22985/8192) (23093/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (23093/8192) (5825/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (5825/2048) (23699/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (23699/8192) (6119/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightEastPart00 : ProjectionCover upperRightEastBox 1 (7/4) (6119/2048) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
