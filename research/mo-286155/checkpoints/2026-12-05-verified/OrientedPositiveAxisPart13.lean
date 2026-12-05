import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (61363/4096) (123215/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (123215/8192) (61845/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (61845/4096) (15519/1024) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (15519/1024) (124601/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (124601/8192) (125037/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (125037/8192) (125461/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (125461/8192) (125873/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (125873/8192) (126273/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (126273/8192) (126703/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (126703/8192) (63585/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (63585/4096) (63827/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (63827/4096) (128125/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (128125/8192) (16073/1024) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (16073/1024) (129031/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (129031/8192) (129465/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (129465/8192) (4059/256) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart13 : BoxCover positiveAxisBox 1 (61363/4096) (4059/256) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
