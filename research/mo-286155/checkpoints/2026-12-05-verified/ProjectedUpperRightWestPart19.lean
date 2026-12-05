import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (95585/4096) (47899/2048) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (47899/2048) (192013/8192) :=
  ProjectionCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (192013/8192) (96215/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (96215/4096) (96435/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (96435/4096) (193335/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (193335/8192) (96909/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (96909/4096) (194293/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (194293/8192) (194759/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (194759/8192) (195217/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (195217/8192) (195667/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (195667/8192) (196109/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (196109/8192) (196543/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (196543/8192) (98497/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (98497/4096) (98735/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (98735/4096) (98975/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (98975/4096) (198421/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (198421/8192) (49721/2048) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (49721/2048) (199339/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (199339/8192) (99893/4096) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (99893/4096) (200225/8192) :=
  ProjectionCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightWestPart19 : ProjectionCover upperRightWestBox 1 (95585/4096) (200225/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
