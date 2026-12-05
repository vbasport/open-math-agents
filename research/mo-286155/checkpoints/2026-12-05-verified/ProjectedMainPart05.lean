import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (6977/1024) (56113/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (56113/8192) (14097/2048) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (14097/2048) (56697/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (56697/8192) (7135/1024) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (7135/1024) (28777/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (28777/4096) (58075/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (58075/8192) (29281/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (29281/4096) (59017/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (59017/8192) (59441/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (59441/8192) (59837/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (59837/8192) (30103/4096) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (30103/4096) (60549/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (60549/8192) (15217/2048) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (15217/2048) (61165/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (61165/8192) (61441/8192) :=
  ProjectionCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (61441/8192) (965/128) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (965/128) (62147/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (62147/8192) (7827/1024) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (7827/1024) (63085/8192) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (63085/8192) (31763/4096) :=
  ProjectionCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart05 : ProjectionCover rightMainBox 1 (6977/1024) (31763/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
