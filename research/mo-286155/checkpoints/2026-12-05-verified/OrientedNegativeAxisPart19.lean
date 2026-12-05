import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (154669/8192) (155145/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (155145/8192) (155611/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (155611/8192) (39017/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (39017/2048) (156515/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (156515/8192) (156953/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (156953/8192) (157381/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (157381/8192) (19725/1024) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (19725/1024) (79105/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (79105/4096) (158639/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (158639/8192) (159095/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (159095/8192) (159581/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (159581/8192) (80029/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (80029/4096) (80263/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (80263/4096) (20123/1024) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (20123/1024) (161433/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (161433/8192) (10117/512) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart19 : BoxCover negativeAxisBox 1 (154669/8192) (10117/512) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
