import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (204533/8192) (204959/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (204959/8192) (102703/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (102703/4096) (205875/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (205875/8192) (206345/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (206345/8192) (206807/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (206807/8192) (103631/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (103631/4096) (103855/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (103855/4096) (208151/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (208151/8192) (208585/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (208585/8192) (52253/2048) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (52253/2048) (26179/1024) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (26179/1024) (26233/1024) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (26233/1024) (210317/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (210317/8192) (210785/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (210785/8192) (211245/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (211245/8192) (105849/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart26 : BoxCover negativeAxisBox 1 (204533/8192) (105849/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
