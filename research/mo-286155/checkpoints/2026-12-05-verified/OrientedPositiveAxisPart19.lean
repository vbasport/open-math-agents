import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (165407/8192) (165859/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (165859/8192) (166301/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (166301/8192) (83367/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (83367/4096) (83579/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (83579/4096) (167573/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (167573/8192) (83991/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (83991/4096) (168417/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (168417/8192) (168879/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (168879/8192) (84679/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (84679/4096) (169827/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (169827/8192) (170287/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (170287/8192) (85369/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (85369/4096) (42795/2048) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (42795/2048) (171613/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (171613/8192) (172037/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (172037/8192) (172453/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart19 : BoxCover positiveAxisBox 1 (165407/8192) (172453/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
