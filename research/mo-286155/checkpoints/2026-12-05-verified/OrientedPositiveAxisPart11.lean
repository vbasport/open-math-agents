import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (27079/2048) (6801/512) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (6801/512) (54651/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (54651/4096) (109773/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (109773/8192) (110229/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (110229/8192) (110671/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (110671/8192) (55549/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (55549/4096) (13939/1024) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (13939/1024) (13989/1024) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (13989/1024) (56167/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (56167/4096) (56399/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (56399/4096) (113307/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (113307/8192) (113805/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (113805/8192) (7143/512) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (7143/512) (28689/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (28689/2048) (57605/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (57605/4096) (57825/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart11 : BoxCover positiveAxisBox 1 (27079/2048) (57825/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
