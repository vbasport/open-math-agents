import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (86801/4096) (174007/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (174007/8192) (174437/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (174437/8192) (174875/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (174875/8192) (175305/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (175305/8192) (87863/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (87863/4096) (176139/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (176139/8192) (5517/256) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (5517/256) (176941/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (176941/8192) (88665/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (88665/4096) (177711/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (177711/8192) (178089/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (178089/8192) (178489/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (178489/8192) (89457/4096) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (89457/4096) (179359/8192) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (179359/8192) (44949/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (44949/2048) (22) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (22) (45161/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (45161/2048) (2829/128) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (2829/128) (45365/2048) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (45365/2048) (5683/256) :=
  ProjectionCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart20 : ProjectionCover rightMainBox 1 (86801/4096) (5683/256) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
