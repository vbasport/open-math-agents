import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (35323/1024) (141509/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (141509/4096) (283447/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (283447/8192) (283871/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (283871/8192) (284309/8192) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (284309/8192) (142381/4096) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (142381/4096) (142611/4096) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (142611/4096) (71419/2048) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (71419/2048) (286125/8192) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (286125/8192) (286569/8192) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (286569/8192) (35) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart37 : BoxCover negativeAxisBox 1 (35323/1024) (35) :=
  (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 (BoxCover.join leaf3 leaf4))) (BoxCover.join (BoxCover.join leaf5 leaf6) (BoxCover.join leaf7 (BoxCover.join leaf8 leaf9))))

end OMA.S_mo_286155.FixedApex
