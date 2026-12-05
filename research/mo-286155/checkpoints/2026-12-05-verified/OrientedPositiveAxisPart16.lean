import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (36035/2048) (18069/1024) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (18069/1024) (72479/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (72479/4096) (72697/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (72697/4096) (72931/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (72931/4096) (146337/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (146337/8192) (146801/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (146801/8192) (147255/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (147255/8192) (73849/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (73849/4096) (148131/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (148131/8192) (74277/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (74277/4096) (148967/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (148967/8192) (74687/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (74687/4096) (74905/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (74905/4096) (150277/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (150277/8192) (75381/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (75381/4096) (37809/2048) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart16 : BoxCover positiveAxisBox 1 (36035/2048) (37809/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
