import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (31991/4096) (32213/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (32213/4096) (16211/2048) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (16211/2048) (65237/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (65237/8192) (65657/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (65657/8192) (66155/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (66155/8192) (66747/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (66747/8192) (67311/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (67311/8192) (67845/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (67845/8192) (34175/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (34175/4096) (17207/2048) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (17207/2048) (2165/256) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (2165/256) (69707/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (69707/8192) (35055/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (35055/4096) (70519/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (70519/8192) (35499/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (35499/4096) (35775/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart05 : BoxCover positiveAxisBox 1 (31991/4096) (35775/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
