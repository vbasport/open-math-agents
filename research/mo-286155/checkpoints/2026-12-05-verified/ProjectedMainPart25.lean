import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (214789/8192) (26897/1024) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (26897/1024) (107789/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (107789/4096) (3375/128) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (3375/128) (108221/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (108221/4096) (216881/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (216881/8192) (217313/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (217313/8192) (108869/4096) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (108869/4096) (54539/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (54539/2048) (27321/1024) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (27321/1024) (218973/8192) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (218973/8192) (54843/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (54843/2048) (54941/2048) :=
  ProjectionCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (54941/2048) (220157/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (220157/8192) (27571/1024) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (27571/1024) (220999/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (220999/8192) (221437/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (221437/8192) (55467/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (55467/2048) (55573/2048) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (55573/2048) (111355/4096) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (111355/4096) (223121/8192) :=
  ProjectionCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

theorem projectedMainPart25 : ProjectionCover rightMainBox 1 (214789/8192) (223121/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
