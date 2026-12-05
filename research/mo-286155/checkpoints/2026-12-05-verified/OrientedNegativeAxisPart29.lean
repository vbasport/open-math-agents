import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (56473/2048) (113169/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (113169/4096) (113389/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (113389/4096) (227211/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (227211/8192) (113819/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (113819/4096) (228059/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (228059/8192) (228493/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (228493/8192) (114473/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (114473/4096) (229411/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (229411/8192) (229869/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (229869/8192) (230321/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (230321/8192) (115383/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (115383/4096) (231205/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (231205/8192) (115819/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (115819/4096) (232065/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (232065/8192) (232485/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (232485/8192) (232911/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart29 : BoxCover negativeAxisBox 1 (56473/2048) (232911/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
