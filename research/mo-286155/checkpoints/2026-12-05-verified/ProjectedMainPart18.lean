import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (78719/4096) (157841/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (157841/8192) (158235/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (158235/8192) (39655/2048) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (39655/2048) (39749/2048) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (39749/2048) (159363/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (159363/8192) (159751/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (159751/8192) (160165/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (160165/8192) (5019/256) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (5019/256) (20131/1024) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (20131/1024) (80739/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (80739/4096) (161899/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (161899/8192) (162311/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (162311/8192) (81357/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (81357/4096) (40777/2048) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (40777/2048) (163493/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (163493/8192) (81935/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (81935/4096) (82119/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (82119/4096) (164629/8192) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (164629/8192) (82523/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (82523/4096) (82743/4096) :=
  ProjectionCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart18 : ProjectionCover rightMainBox 1 (78719/4096) (82743/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
