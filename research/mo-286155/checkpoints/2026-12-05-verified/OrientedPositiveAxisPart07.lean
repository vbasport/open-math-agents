import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (39575/4096) (79547/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (79547/8192) (79991/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (79991/8192) (20125/2048) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (20125/2048) (81027/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (81027/8192) (81531/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (81531/8192) (41007/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (41007/4096) (20619/2048) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (20619/2048) (82917/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (82917/8192) (83339/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (83339/8192) (41871/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (41871/4096) (84127/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (84127/8192) (21141/2048) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (21141/2048) (85061/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (85061/8192) (2675/256) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (2675/256) (86117/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (86117/8192) (86613/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart07 : BoxCover positiveAxisBox 1 (39575/4096) (86613/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
