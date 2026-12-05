import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightTopBox 1 (74245/4096) (74527/4096) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightTopBox 1 (74527/4096) (149605/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightTopBox 1 (149605/8192) (150143/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightTopBox 1 (150143/8192) (150669/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightTopBox 1 (150669/8192) (151183/8192) :=
  ProjectionCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightTopBox 1 (151183/8192) (151725/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightTopBox 1 (151725/8192) (152305/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightTopBox 1 (152305/8192) (152925/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightTopBox 1 (152925/8192) (38395/2048) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightTopBox 1 (38395/2048) (154223/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightTopBox 1 (154223/8192) (154853/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightTopBox 1 (154853/8192) (77735/4096) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightTopBox 1 (77735/4096) (156075/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightTopBox 1 (156075/8192) (156667/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightTopBox 1 (156667/8192) (157247/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightTopBox 1 (157247/8192) (157815/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightTopBox 1 (157815/8192) (158371/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightTopBox 1 (158371/8192) (158915/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightTopBox 1 (158915/8192) (19931/1024) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightTopBox 1 (19931/1024) (159969/8192) :=
  ProjectionCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

theorem projectedTopPart11 : ProjectionCover rightTopBox 1 (74245/4096) (159969/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
