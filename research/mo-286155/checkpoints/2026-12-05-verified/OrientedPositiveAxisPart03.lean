import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (47357/8192) (12013/2048) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (12013/2048) (6087/1024) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (6087/1024) (49291/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (49291/8192) (3115/512) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (3115/512) (25173/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (25173/4096) (12703/2048) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (12703/2048) (6405/1024) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (6405/1024) (51641/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (51641/8192) (52143/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (52143/8192) (52769/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (52769/8192) (26677/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (26677/4096) (53899/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (53899/8192) (27203/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (27203/4096) (54877/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (54877/8192) (55315/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (55315/8192) (27861/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart03 : BoxCover positiveAxisBox 1 (47357/8192) (27861/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
