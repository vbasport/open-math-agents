import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (236099/8192) (29567/1024) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (29567/1024) (236967/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (236967/8192) (237391/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (237391/8192) (237809/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (237809/8192) (238241/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (238241/8192) (59673/2048) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (59673/2048) (239155/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (239155/8192) (59903/2048) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (59903/2048) (120031/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (120031/4096) (120253/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (120253/4096) (15059/512) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (15059/512) (7543/256) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (7543/256) (120901/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (120901/4096) (121111/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (121111/4096) (121325/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf15Left : BoxCover positiveAxisBox 1 (121325/4096) (485747/16384) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf15Right : BoxCover positiveAxisBox 1 (485747/16384) (243097/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (121325/4096) (243097/8192) :=
  BoxCover.join leaf15Left leaf15Right

theorem orientedPositiveAxisPart29 : BoxCover positiveAxisBox 1 (236099/8192) (243097/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
