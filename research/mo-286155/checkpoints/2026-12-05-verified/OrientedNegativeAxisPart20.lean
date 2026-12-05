import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (10117/512) (81151/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (81151/4096) (162723/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (162723/8192) (163137/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (163137/8192) (163577/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (163577/8192) (164045/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (164045/8192) (164517/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (164517/8192) (41245/2048) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (41245/2048) (82717/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (82717/4096) (165879/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (165879/8192) (166315/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (166315/8192) (83371/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (83371/4096) (167161/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (167161/8192) (167575/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (167575/8192) (168015/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (168015/8192) (168481/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (168481/8192) (168963/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart20 : BoxCover negativeAxisBox 1 (10117/512) (168963/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
