import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (113539/8192) (14259/1024) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (14259/1024) (28647/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (28647/2048) (7193/512) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (7193/512) (28893/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (28893/2048) (116101/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (116101/8192) (14585/1024) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (14585/1024) (58657/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (58657/4096) (14749/1024) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (14749/1024) (29663/2048) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (29663/2048) (119295/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (119295/8192) (119921/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (119921/8192) (60265/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (60265/4096) (60561/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (60561/4096) (121697/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (121697/8192) (7641/512) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (7641/512) (122799/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (122799/8192) (123327/8192) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (123327/8192) (1935/128) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (1935/128) (62169/4096) :=
  ProjectionCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (62169/4096) (31215/2048) :=
  ProjectionCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart08 : ProjectionCover rightTopBox 1 (113539/8192) (31215/2048) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
