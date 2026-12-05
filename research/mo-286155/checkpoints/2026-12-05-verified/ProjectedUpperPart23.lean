import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (126209/4096) (252915/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (252915/8192) (126703/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (126703/4096) (126945/4096) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (126945/4096) (7949/256) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (7949/256) (254839/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (254839/8192) (31913/1024) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (31913/1024) (255763/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (255763/8192) (256215/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (256215/8192) (256661/8192) :=
  ProjectionCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (256661/8192) (257109/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (257109/8192) (257575/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (257575/8192) (64515/2048) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (64515/2048) (258553/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (258553/8192) (259039/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (259039/8192) (259519/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (259519/8192) (32499/1024) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (32499/1024) (260459/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (260459/8192) (32615/1024) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (32615/1024) (32673/1024) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (32673/1024) (261867/8192) :=
  ProjectionCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart23 : ProjectionCover rightUpperBox 1 (126209/4096) (261867/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
