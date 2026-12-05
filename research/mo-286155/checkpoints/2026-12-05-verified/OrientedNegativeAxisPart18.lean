import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (73769/4096) (147969/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (147969/8192) (74195/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (74195/4096) (148801/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (148801/8192) (149231/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (149231/8192) (149691/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (149691/8192) (150183/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (150183/8192) (75333/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (75333/4096) (75569/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (75569/4096) (9475/512) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (9475/512) (38013/2048) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (38013/2048) (76247/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (76247/4096) (76463/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (76463/4096) (153349/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (153349/8192) (76881/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (76881/4096) (154201/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (154201/8192) (154669/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart18 : BoxCover negativeAxisBox 1 (73769/4096) (154669/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
