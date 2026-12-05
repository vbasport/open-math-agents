import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (16711/2048) (33721/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (33721/4096) (34003/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (34003/4096) (68615/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (68615/8192) (8649/1024) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (8649/1024) (34869/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (34869/4096) (35127/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (35127/4096) (70741/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (70741/8192) (35603/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (35603/4096) (71749/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (71749/8192) (72385/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (72385/8192) (36565/4096) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (36565/4096) (73851/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (73851/8192) (18635/2048) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (18635/2048) (75197/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (75197/8192) (75823/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (75823/8192) (76419/8192) :=
  ProjectionCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (76419/8192) (77023/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (77023/8192) (2425/256) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (2425/256) (39075/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (39075/4096) (39337/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

theorem projectedTopPart04 : ProjectionCover rightTopBox 1 (16711/2048) (39337/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
