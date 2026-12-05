import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMainBox 1 (256519/8192) (256919/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMainBox 1 (256919/8192) (257319/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMainBox 1 (257319/8192) (257735/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMainBox 1 (257735/8192) (32271/1024) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMainBox 1 (32271/1024) (258607/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMainBox 1 (258607/8192) (8095/256) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMainBox 1 (8095/256) (259467/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMainBox 1 (259467/8192) (259889/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMainBox 1 (259889/8192) (260305/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMainBox 1 (260305/8192) (65179/2048) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMainBox 1 (65179/2048) (261121/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMainBox 1 (261121/8192) (261521/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMainBox 1 (261521/8192) (130963/4096) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMainBox 1 (130963/4096) (262347/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMainBox 1 (262347/8192) (262785/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMainBox 1 (262785/8192) (131613/4096) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMainBox 1 (131613/4096) (263661/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMainBox 1 (263661/8192) (264091/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMainBox 1 (264091/8192) (264515/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMainBox 1 (264515/8192) (132467/4096) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

theorem projectedMainPart30 : ProjectionCover rightMainBox 1 (256519/8192) (132467/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
