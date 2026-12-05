import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (50177/2048) (100571/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (100571/4096) (100799/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (100799/4096) (12629/512) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (12629/512) (101261/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (101261/4096) (50743/2048) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (50743/2048) (203415/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (203415/8192) (203851/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (203851/8192) (204279/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (204279/8192) (51175/2048) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (51175/2048) (102557/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (102557/4096) (205545/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (205545/8192) (205997/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (205997/8192) (206469/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (206469/8192) (103467/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (103467/4096) (207391/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (207391/8192) (207841/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart24 : BoxCover positiveAxisBox 1 (50177/2048) (207841/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
