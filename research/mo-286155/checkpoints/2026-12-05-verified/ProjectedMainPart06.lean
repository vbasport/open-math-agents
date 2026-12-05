import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (31763/4096) (15985/2048) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (15985/2048) (64329/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (64329/8192) (32347/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (32347/4096) (65037/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (65037/8192) (32679/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (32679/4096) (65659/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (65659/8192) (65941/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (65941/8192) (66249/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (66249/8192) (8327/1024) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (8327/1024) (67055/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (67055/8192) (67547/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (67547/8192) (17003/2048) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (17003/2048) (68451/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (68451/8192) (68865/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (68865/8192) (8657/1024) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (8657/1024) (8703/1024) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (8703/1024) (69971/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (69971/8192) (70297/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (70297/8192) (17651/2048) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (17651/2048) (70893/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart06 : ProjectionCover rightMainBox 1 (31763/4096) (70893/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
