import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (271385/8192) (135923/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (135923/4096) (272301/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (272301/8192) (136375/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (136375/4096) (136597/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (136597/4096) (273633/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (273633/8192) (137033/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (137033/4096) (137247/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (137247/4096) (68729/2048) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (68729/2048) (275347/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (275347/8192) (137897/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (137897/4096) (276255/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (276255/8192) (276711/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (276711/8192) (277161/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (277161/8192) (138803/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (138803/4096) (139023/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (139023/4096) (17405/512) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart34 : BoxCover positiveAxisBox 1 (271385/8192) (17405/512) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
