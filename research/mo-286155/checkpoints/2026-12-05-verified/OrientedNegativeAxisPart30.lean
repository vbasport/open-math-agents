import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (232911/8192) (58339/2048) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (58339/2048) (58455/2048) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (58455/2048) (234285/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (234285/8192) (234743/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (234743/8192) (235195/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (235195/8192) (235641/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (235641/8192) (236081/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (236081/8192) (118257/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (118257/4096) (236941/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (236941/8192) (118681/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (118681/4096) (237795/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (237795/8192) (238247/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (238247/8192) (238711/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (238711/8192) (3737/128) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (3737/128) (239619/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (239619/8192) (3751/128) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart30 : BoxCover negativeAxisBox 1 (232911/8192) (3751/128) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
