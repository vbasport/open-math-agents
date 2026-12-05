import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (134205/4096) (67211/2048) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (67211/2048) (33659/1024) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (33659/1024) (269695/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (269695/8192) (270125/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (270125/8192) (270571/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (270571/8192) (271033/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (271033/8192) (135747/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (135747/4096) (271949/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (271949/8192) (272399/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (272399/8192) (68211/2048) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (68211/2048) (273283/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (273283/8192) (273717/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (273717/8192) (137073/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (137073/4096) (274569/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (274569/8192) (275005/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (275005/8192) (275457/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart35 : BoxCover negativeAxisBox 1 (134205/4096) (275457/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
