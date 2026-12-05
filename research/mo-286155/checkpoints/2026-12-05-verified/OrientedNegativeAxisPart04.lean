import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (20517/4096) (1295/256) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (1295/256) (20979/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (20979/4096) (42623/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (42623/8192) (21661/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (21661/4096) (43967/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (43967/8192) (22281/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (22281/4096) (45109/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (45109/8192) (11403/2048) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (11403/2048) (46073/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (46073/8192) (46547/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (46547/8192) (47143/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (47143/8192) (23853/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (23853/4096) (24107/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (24107/4096) (48673/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (48673/8192) (49087/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (49087/8192) (12365/2048) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart04 : BoxCover negativeAxisBox 1 (20517/4096) (12365/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
