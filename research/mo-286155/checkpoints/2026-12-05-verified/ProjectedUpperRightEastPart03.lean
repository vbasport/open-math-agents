import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (41387/8192) (41759/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (41759/8192) (42089/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (42089/8192) (42381/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (42381/8192) (42639/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (42639/8192) (42953/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (42953/8192) (43381/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (43381/8192) (10991/2048) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (10991/2048) (44489/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (44489/8192) (22481/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (22481/4096) (45387/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (45387/8192) (5721/1024) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (5721/1024) (23055/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (23055/4096) (2901/512) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (2901/512) (23345/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (23345/4096) (47031/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (47031/8192) (47487/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (47487/8192) (24049/4096) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (24049/4096) (48721/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (48721/8192) (49293/8192) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (49293/8192) (6227/1024) :=
  ProjectionCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart03 : ProjectionCover upperRightEastBox 1 (41387/8192) (6227/1024) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
