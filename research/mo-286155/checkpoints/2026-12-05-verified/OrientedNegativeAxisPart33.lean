import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (254245/8192) (63671/2048) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (63671/2048) (127559/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (127559/4096) (127773/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (127773/4096) (7999/256) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (7999/256) (256403/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (256403/8192) (256855/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (256855/8192) (257317/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (257317/8192) (257773/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (257773/8192) (258223/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (258223/8192) (64667/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (64667/2048) (259107/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (259107/8192) (64885/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (64885/2048) (2031/64) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (2031/64) (130195/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (130195/4096) (260821/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (260821/8192) (261269/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart33 : BoxCover negativeAxisBox 1 (254245/8192) (261269/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
