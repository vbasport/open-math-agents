import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (18391/2048) (18497/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (18497/2048) (74425/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (74425/8192) (74927/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (74927/8192) (75503/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (75503/8192) (76073/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (76073/8192) (76619/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (76619/8192) (77141/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (77141/8192) (9705/1024) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (9705/1024) (19529/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (19529/2048) (78571/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (78571/8192) (79005/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (79005/8192) (79437/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (79437/8192) (9991/1024) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (9991/1024) (40235/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (40235/4096) (80991/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (80991/8192) (40745/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart08 : BoxCover negativeAxisBox 1 (18391/2048) (40745/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
