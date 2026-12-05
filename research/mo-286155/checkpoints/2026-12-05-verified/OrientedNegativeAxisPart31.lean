import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (3751/128) (240503/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (240503/8192) (30117/1024) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (30117/1024) (241363/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (241363/8192) (30223/1024) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (30223/1024) (121107/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (121107/4096) (121331/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (121331/4096) (30391/1024) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (30391/1024) (30449/1024) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (30449/1024) (244049/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (244049/8192) (61125/2048) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (61125/2048) (244945/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (244945/8192) (30673/1024) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (30673/1024) (245817/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (245817/8192) (246245/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (246245/8192) (246667/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (246667/8192) (247103/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart31 : BoxCover negativeAxisBox 1 (3751/128) (247103/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
