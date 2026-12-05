import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (132467/4096) (265347/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (265347/8192) (265755/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (265755/8192) (133079/4096) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (133079/4096) (4165/128) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (4165/128) (133489/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (133489/4096) (66853/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (66853/2048) (66963/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (66963/2048) (134143/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (134143/4096) (268715/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (268715/8192) (134569/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (134569/4096) (67389/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (67389/2048) (269969/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (269969/8192) (33797/1024) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (33797/1024) (135389/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (135389/4096) (135591/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (135591/4096) (271601/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (271601/8192) (68009/2048) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (68009/2048) (136239/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (136239/4096) (136457/4096) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (136457/4096) (273345/8192) :=
  ProjectionCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart31 : ProjectionCover rightMainBox 1 (132467/4096) (273345/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
