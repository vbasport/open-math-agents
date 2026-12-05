import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (281429/8192) (35237/1024) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (35237/1024) (282357/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (282357/8192) (70703/2048) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (70703/2048) (141631/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (141631/4096) (141853/4096) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (141853/4096) (284145/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (284145/8192) (284579/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (284579/8192) (285007/8192) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (285007/8192) (71359/2048) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (71359/2048) (35735/1024) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (35735/1024) (71585/2048) :=
  ProjectionCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (71585/2048) (35) :=
  ProjectionCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightWestPart29 : ProjectionCover upperRightWestBox 1 (281429/8192) (35) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 (ProjectionCover.join leaf1 leaf2)) (ProjectionCover.join leaf3 (ProjectionCover.join leaf4 leaf5))) (ProjectionCover.join (ProjectionCover.join leaf6 (ProjectionCover.join leaf7 leaf8)) (ProjectionCover.join leaf9 (ProjectionCover.join leaf10 leaf11))))

end OMA.S_mo_286155.FixedApex
