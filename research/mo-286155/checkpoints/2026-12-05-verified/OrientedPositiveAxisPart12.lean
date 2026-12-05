import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (57825/4096) (29019/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (29019/2048) (116489/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (116489/8192) (116889/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (116889/8192) (29331/2048) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (29331/2048) (117799/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (117799/8192) (118289/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (118289/8192) (118765/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (118765/8192) (29807/2048) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (29807/2048) (119677/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (119677/8192) (120113/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (120113/8192) (15067/1024) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (15067/1024) (120947/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (120947/8192) (60673/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (60673/4096) (121767/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (121767/8192) (61113/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (61113/4096) (61363/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart12 : BoxCover positiveAxisBox 1 (57825/4096) (61363/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
