import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (124049/4096) (248519/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (248519/8192) (124479/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (124479/4096) (249395/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (249395/8192) (124913/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (124913/4096) (62563/2048) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (62563/2048) (15667/512) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (15667/512) (125543/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (125543/4096) (125747/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (125747/4096) (251897/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (251897/8192) (126147/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (126147/4096) (252699/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (252699/8192) (253121/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (253121/8192) (31695/1024) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (31695/1024) (15875/512) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (15875/512) (127217/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (127217/4096) (127431/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (127431/4096) (255285/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (255285/8192) (127851/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (127851/4096) (256113/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (256113/8192) (256519/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart29 : ProjectionCover rightMainBox 1 (124049/4096) (256519/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
