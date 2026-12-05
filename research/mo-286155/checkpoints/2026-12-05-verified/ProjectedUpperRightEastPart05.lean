import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (28635/4096) (57877/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (57877/8192) (58443/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (58443/8192) (29485/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (29485/4096) (59461/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (59461/8192) (29959/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (29959/4096) (30171/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (30171/4096) (949/128) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (949/128) (30551/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (30551/4096) (61441/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (61441/8192) (61775/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (61775/8192) (62183/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (62183/8192) (15663/2048) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (15663/2048) (31545/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (31545/4096) (63499/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (63499/8192) (7985/1024) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (7985/1024) (64235/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (64235/8192) (32283/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (32283/4096) (32437/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (32437/4096) (65161/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (65161/8192) (4091/512) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart05 : ProjectionCover upperRightEastBox 1 (28635/4096) (4091/512) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
