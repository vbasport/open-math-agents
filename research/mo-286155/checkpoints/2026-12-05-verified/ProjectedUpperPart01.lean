import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (14039/4096) (7271/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (7271/2048) (117/32) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (117/32) (15349/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (15349/4096) (31337/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (31337/8192) (15941/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (15941/4096) (32347/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (32347/8192) (16371/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (16371/4096) (33129/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (33129/8192) (16859/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (16859/4096) (34621/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (34621/8192) (1107/256) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (1107/256) (36135/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (36135/8192) (9191/2048) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (9191/2048) (37421/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (37421/8192) (19149/4096) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (19149/4096) (2443/512) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (2443/512) (39797/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (39797/8192) (40433/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (40433/8192) (41001/8192) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (41001/8192) (10377/2048) :=
  ProjectionCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart01 : ProjectionCover rightUpperBox 1 (14039/4096) (10377/2048) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
