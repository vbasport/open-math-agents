import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (218745/8192) (27397/1024) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (27397/1024) (219627/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (219627/8192) (220093/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (220093/8192) (27569/1024) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (27569/1024) (221005/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (221005/8192) (221451/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (221451/8192) (110945/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (110945/4096) (222323/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (222323/8192) (222749/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (222749/8192) (223169/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (223169/8192) (111799/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (111799/4096) (112023/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (112023/4096) (112257/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (112257/4096) (56245/2048) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (56245/2048) (225439/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (225439/8192) (56473/2048) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart28 : BoxCover negativeAxisBox 1 (218745/8192) (56473/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
