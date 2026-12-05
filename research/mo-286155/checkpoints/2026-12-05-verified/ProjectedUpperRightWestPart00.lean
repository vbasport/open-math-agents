import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (7/4) (15797/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (15797/8192) (263/128) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (263/128) (17567/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (17567/8192) (4725/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (4725/2048) (9969/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (9969/4096) (2593/1024) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (2593/1024) (21369/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (21369/8192) (5463/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (5463/2048) (1389/512) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (1389/512) (22511/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (22511/8192) (22731/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (22731/8192) (5725/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (5725/2048) (11515/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (11515/4096) (23239/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (23239/8192) (23641/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (23641/8192) (12209/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (12209/4096) (12685/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (12685/4096) (26165/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (26165/8192) (26827/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (26827/8192) (1711/512) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightWestPart00 : ProjectionCover upperRightWestBox 1 (7/4) (1711/512) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
