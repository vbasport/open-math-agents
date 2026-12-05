import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (48427/2048) (194151/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (194151/8192) (97293/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (97293/4096) (195013/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (195013/8192) (195433/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (195433/8192) (195845/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (195845/8192) (98137/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (98137/4096) (196725/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (196725/8192) (98599/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (98599/4096) (197663/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (197663/8192) (198121/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (198121/8192) (198571/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (198571/8192) (199013/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (199013/8192) (24931/1024) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (24931/1024) (199875/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (199875/8192) (200295/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (200295/8192) (50177/2048) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart23 : BoxCover positiveAxisBox 1 (48427/2048) (50177/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
