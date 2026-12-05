import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (4091/512) (65811/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (65811/8192) (1035/128) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (1035/128) (33379/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (33379/4096) (33667/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (33667/4096) (67877/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (67877/8192) (68389/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (68389/8192) (68871/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (68871/8192) (69325/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (69325/8192) (8719/1024) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (8719/1024) (70153/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (70153/8192) (35265/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (35265/4096) (17721/2048) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (17721/2048) (4451/512) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (4451/512) (71573/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (71573/8192) (71995/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (71995/8192) (36203/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (36203/4096) (72793/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (72793/8192) (36579/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (36579/4096) (36751/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (36751/4096) (36913/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightEastPart06 : ProjectionCover upperRightEastBox 1 (4091/512) (36913/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
