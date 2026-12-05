import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (4059/256) (130299/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (130299/8192) (130699/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (130699/8192) (32783/2048) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (32783/2048) (131601/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (131601/8192) (129/8) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (129/8) (66289/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (66289/4096) (16631/1024) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (16631/1024) (66753/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (66753/4096) (2093/128) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (2093/128) (67193/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (67193/4096) (134809/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (134809/8192) (135221/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (135221/8192) (135631/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (135631/8192) (68037/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (68037/4096) (17069/1024) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (17069/1024) (68515/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart14 : BoxCover positiveAxisBox 1 (4059/256) (68515/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
