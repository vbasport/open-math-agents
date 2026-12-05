import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (95035/4096) (190481/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (190481/8192) (47721/2048) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (47721/2048) (11955/512) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (11955/512) (47917/2048) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (47917/2048) (192049/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (192049/8192) (192449/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (192449/8192) (192871/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (192871/8192) (6041/256) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (6041/256) (96873/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (96873/4096) (48543/2048) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (48543/2048) (97295/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (97295/4096) (195001/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (195001/8192) (48851/2048) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (48851/2048) (24475/1024) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (24475/1024) (196189/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (196189/8192) (196571/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (196571/8192) (196969/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (196969/8192) (49347/2048) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (49347/2048) (98915/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (98915/4096) (198269/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart22 : ProjectionCover rightMainBox 1 (95035/4096) (198269/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
