import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (39337/4096) (79173/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (79173/8192) (2489/256) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (2489/256) (80117/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (80117/8192) (80655/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (80655/8192) (10159/1024) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (10159/1024) (81981/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (81981/8192) (41345/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (41345/4096) (83371/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (83371/8192) (10503/1024) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (10503/1024) (42325/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (42325/4096) (85251/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (85251/8192) (42913/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (42913/4096) (43193/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (43193/4096) (86923/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (86923/8192) (87437/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (87437/8192) (43965/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (43965/4096) (44201/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (44201/4096) (88863/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (88863/8192) (89383/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (89383/8192) (44985/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart05 : ProjectionCover rightTopBox 1 (39337/4096) (44985/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
