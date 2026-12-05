import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (45057/4096) (5657/512) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (5657/512) (90893/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (90893/8192) (91257/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (91257/8192) (22901/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (22901/2048) (2873/256) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (2873/256) (92253/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (92253/8192) (92555/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (92555/8192) (23211/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (23211/2048) (23285/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (23285/2048) (46737/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (46737/4096) (23463/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (23463/2048) (94279/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (94279/8192) (47381/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (47381/4096) (23825/2048) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (23825/2048) (95817/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (95817/8192) (48157/4096) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (48157/4096) (96791/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (96791/8192) (97249/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (97249/8192) (97689/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (97689/8192) (98111/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart09 : ProjectionCover upperRightEastBox 1 (45057/4096) (98111/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
