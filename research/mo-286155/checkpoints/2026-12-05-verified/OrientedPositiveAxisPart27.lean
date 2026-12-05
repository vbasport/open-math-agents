import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (27745/1024) (222397/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (222397/8192) (222827/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (222827/8192) (223251/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (223251/8192) (55917/2048) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (55917/2048) (224097/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (224097/8192) (112273/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (112273/4096) (28127/1024) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (28127/1024) (225479/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (225479/8192) (225935/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (225935/8192) (226385/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (226385/8192) (56707/2048) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (56707/2048) (3551/128) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (3551/128) (113847/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (113847/4096) (228117/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (228117/8192) (114267/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (114267/4096) (228969/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart27 : BoxCover positiveAxisBox 1 (27745/1024) (228969/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
