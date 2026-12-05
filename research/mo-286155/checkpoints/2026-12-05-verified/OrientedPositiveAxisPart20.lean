import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (172453/8192) (172869/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (172869/8192) (86655/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (86655/4096) (86889/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (86889/4096) (174247/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (174247/8192) (174707/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (174707/8192) (87579/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (87579/4096) (10975/512) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (10975/512) (176033/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (176033/8192) (88229/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (88229/4096) (176875/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (176875/8192) (177283/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (177283/8192) (177713/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (177713/8192) (22271/1024) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (22271/1024) (178645/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (178645/8192) (179113/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (179113/8192) (44893/2048) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart20 : BoxCover positiveAxisBox 1 (172453/8192) (44893/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
