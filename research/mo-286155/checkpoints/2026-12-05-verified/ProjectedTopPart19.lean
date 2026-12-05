import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (241849/8192) (242477/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (242477/8192) (243097/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (243097/8192) (121855/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (121855/4096) (244315/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (244315/8192) (244913/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (244913/8192) (959/32) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (959/32) (246087/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (246087/8192) (246663/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (246663/8192) (3863/128) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (3863/128) (123897/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (123897/4096) (62087/2048) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (62087/2048) (248895/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (248895/8192) (31181/1024) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (31181/1024) (31253/1024) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (31253/1024) (250623/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (250623/8192) (125623/4096) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (125623/4096) (125933/4096) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (125933/4096) (252479/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (252479/8192) (253085/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (253085/8192) (63421/2048) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart19 : ProjectionCover rightTopBox 1 (241849/8192) (63421/2048) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
