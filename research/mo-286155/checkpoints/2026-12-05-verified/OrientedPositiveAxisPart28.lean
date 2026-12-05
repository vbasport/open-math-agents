import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (228969/8192) (14339/512) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (14339/512) (449/16) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (449/16) (230345/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (230345/8192) (230795/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (230795/8192) (231239/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (231239/8192) (57919/2048) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (57919/2048) (232107/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (232107/8192) (58133/2048) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (58133/2048) (116475/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (116475/4096) (233377/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (233377/8192) (233823/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (233823/8192) (14643/512) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (14643/512) (117375/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (117375/4096) (117603/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (117603/4096) (29457/1024) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (29457/1024) (236099/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart28 : BoxCover positiveAxisBox 1 (228969/8192) (236099/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
