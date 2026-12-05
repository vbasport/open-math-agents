import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (17405/512) (278909/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (278909/8192) (279333/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (279333/8192) (279761/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (279761/8192) (70051/2048) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (70051/2048) (280663/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (280663/8192) (281123/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (281123/8192) (140789/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (140789/4096) (282027/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (282027/8192) (282471/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (282471/8192) (141455/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (141455/4096) (17709/512) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (17709/512) (70943/2048) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (70943/2048) (284195/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (284195/8192) (71157/2048) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (71157/2048) (71269/2048) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (71269/2048) (285537/8192) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart35 : BoxCover positiveAxisBox 1 (17405/512) (285537/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
