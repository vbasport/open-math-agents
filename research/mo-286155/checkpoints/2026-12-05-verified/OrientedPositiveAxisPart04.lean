import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (27861/4096) (56197/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (56197/8192) (56779/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (56779/8192) (57413/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (57413/8192) (7251/1024) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (7251/1024) (29283/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (29283/4096) (59089/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (59089/8192) (29789/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (29789/4096) (60035/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (60035/8192) (30231/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (30231/4096) (60861/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (60861/8192) (61339/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (61339/8192) (30957/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (30957/4096) (62477/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (62477/8192) (63009/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (63009/8192) (31755/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (31755/4096) (31991/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart04 : BoxCover positiveAxisBox 1 (27861/4096) (31991/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
