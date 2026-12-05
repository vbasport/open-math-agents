import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightUpperBox 1 (1) (4915/4096) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightUpperBox 1 (4915/4096) (1397/1024) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightUpperBox 1 (1397/1024) (5991/4096) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightUpperBox 1 (5991/4096) (1559/1024) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightUpperBox 1 (1559/1024) (3193/2048) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightUpperBox 1 (3193/2048) (3447/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightUpperBox 1 (3447/2048) (7713/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightUpperBox 1 (7713/4096) (8367/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightUpperBox 1 (8367/4096) (4593/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightUpperBox 1 (4593/2048) (4919/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightUpperBox 1 (4919/2048) (10349/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightUpperBox 1 (10349/4096) (2687/1024) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightUpperBox 1 (2687/1024) (11059/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightUpperBox 1 (11059/4096) (22601/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightUpperBox 1 (22601/8192) (5845/2048) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightUpperBox 1 (5845/2048) (24615/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightUpperBox 1 (24615/8192) (25653/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightUpperBox 1 (25653/8192) (26523/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightUpperBox 1 (26523/8192) (27249/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightUpperBox 1 (27249/8192) (14039/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

theorem projectedUpperPart00 : ProjectionCover rightUpperBox 1 (1) (14039/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
