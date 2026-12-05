import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (44893/2048) (90011/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (90011/4096) (11279/512) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (11279/512) (180897/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (180897/8192) (90661/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (90661/4096) (181739/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (181739/8192) (182151/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (182151/8192) (182587/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (182587/8192) (22881/1024) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (22881/1024) (45879/2048) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (45879/2048) (183975/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (183975/8192) (92213/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (92213/4096) (46217/2048) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (46217/2048) (92651/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (92651/4096) (1451/64) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (1451/64) (93073/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (93073/4096) (186557/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart21 : BoxCover positiveAxisBox 1 (44893/2048) (186557/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
