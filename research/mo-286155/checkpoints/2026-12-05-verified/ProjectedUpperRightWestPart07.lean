import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightWestBox 1 (41123/4096) (41379/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightWestBox 1 (41379/4096) (83247/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightWestBox 1 (83247/8192) (83713/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightWestBox 1 (83713/8192) (42079/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightWestBox 1 (42079/4096) (42291/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightWestBox 1 (42291/4096) (42509/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightWestBox 1 (42509/4096) (85519/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightWestBox 1 (85519/8192) (10757/1024) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightWestBox 1 (10757/1024) (43285/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightWestBox 1 (43285/4096) (43531/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightWestBox 1 (43531/4096) (21883/2048) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightWestBox 1 (21883/2048) (87981/8192) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightWestBox 1 (87981/8192) (44205/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightWestBox 1 (44205/4096) (22205/2048) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightWestBox 1 (22205/2048) (22303/2048) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightWestBox 1 (22303/2048) (44793/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightWestBox 1 (44793/4096) (44971/4096) :=
  ProjectionCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightWestBox 1 (44971/4096) (90335/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightWestBox 1 (90335/8192) (90781/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightWestBox 1 (90781/8192) (91289/8192) :=
  ProjectionCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

theorem projectedUpperRightWestPart07 : ProjectionCover upperRightWestBox 1 (41123/4096) (91289/8192) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
