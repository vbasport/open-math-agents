import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (5/2) (20493/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (20493/8192) (20513/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (20513/8192) (20543/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (20543/8192) (20589/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (20589/8192) (10329/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (10329/4096) (20763/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (20763/8192) (10461/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (10461/4096) (5291/2048) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (5291/2048) (21533/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (21533/8192) (22099/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (22099/8192) (11487/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (11487/4096) (24155/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (24155/8192) (1573/512) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (1573/512) (26033/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (26033/8192) (1673/512) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (1673/512) (27391/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart00 : BoxCover negativeAxisBox 1 (5/2) (27391/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
