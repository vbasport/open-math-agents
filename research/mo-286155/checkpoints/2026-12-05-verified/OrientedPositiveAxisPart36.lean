import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (285537/8192) (285993/8192) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (285993/8192) (286443/8192) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (286443/8192) (35) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart36 : BoxCover positiveAxisBox 1 (285537/8192) (35) :=
  (BoxCover.join leaf0 (BoxCover.join leaf1 leaf2))

end OMA.S_mo_286155.FixedApex
