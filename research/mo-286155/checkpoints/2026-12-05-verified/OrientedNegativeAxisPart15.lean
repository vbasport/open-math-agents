import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (125851/8192) (126289/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (126289/8192) (126763/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (126763/8192) (63625/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (63625/4096) (127725/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (127725/8192) (128187/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (128187/8192) (64319/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (64319/4096) (129077/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (129077/8192) (4047/256) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (4047/256) (1015/64) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (1015/64) (130331/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (130331/8192) (130775/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (130775/8192) (65627/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (65627/4096) (131753/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (131753/8192) (8265/512) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (8265/512) (132715/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (132715/8192) (66589/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart15 : BoxCover negativeAxisBox 1 (125851/8192) (66589/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
