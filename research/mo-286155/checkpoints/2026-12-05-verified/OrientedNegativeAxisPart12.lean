import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (25983/2048) (104437/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (104437/8192) (52463/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (52463/4096) (13175/1024) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (13175/1024) (105859/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (105859/8192) (106303/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (106303/8192) (26683/2048) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (26683/2048) (107147/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (107147/8192) (26895/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (26895/2048) (13507/1024) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (13507/1024) (108557/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (108557/8192) (27261/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (27261/2048) (27379/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (27379/2048) (54987/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (54987/4096) (55209/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (55209/4096) (433/32) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (433/32) (111265/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart12 : BoxCover negativeAxisBox 1 (25983/2048) (111265/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
