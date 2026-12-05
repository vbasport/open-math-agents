import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (44985/4096) (90633/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (90633/8192) (45669/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (45669/4096) (92019/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (92019/8192) (92675/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (92675/8192) (23327/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (23327/2048) (46959/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (46959/4096) (94505/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (94505/8192) (47535/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (47535/4096) (47807/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (47807/4096) (96137/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (96137/8192) (755/64) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (755/64) (97123/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (97123/8192) (97587/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (97587/8192) (12261/1024) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (12261/1024) (49323/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (49323/4096) (99269/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (99269/8192) (24991/2048) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (24991/2048) (100645/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (100645/8192) (12663/1024) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (12663/1024) (50971/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart06 : ProjectionCover rightTopBox 1 (44985/4096) (50971/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
