import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (96621/8192) (97067/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (97067/8192) (97497/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (97497/8192) (97911/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (97911/8192) (49181/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (49181/4096) (49431/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (49431/4096) (12421/1024) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (12421/1024) (49929/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (49929/4096) (100331/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (100331/8192) (100789/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (100789/8192) (101231/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (101231/8192) (50829/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (50829/4096) (102071/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (102071/8192) (51237/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (51237/4096) (102919/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (102919/8192) (51705/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (51705/4096) (25983/2048) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart11 : BoxCover negativeAxisBox 1 (96621/8192) (25983/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
