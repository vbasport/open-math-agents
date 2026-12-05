import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover nearAxisLeftBox 1 (19/8) (5/2) :=
  BoxCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

theorem orientedInnerLeftPart00 : BoxCover nearAxisLeftBox 1 (19/8) (5/2) :=
  leaf0

end OMA.S_mo_286155.FixedApex
