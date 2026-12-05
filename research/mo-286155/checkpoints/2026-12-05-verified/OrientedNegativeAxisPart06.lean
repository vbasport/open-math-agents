import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (14313/2048) (57871/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (57871/8192) (29227/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (29227/4096) (29501/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (29501/4096) (59517/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (59517/8192) (60001/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (60001/8192) (60455/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (60455/8192) (60937/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (60937/8192) (15377/2048) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (15377/2048) (62087/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (62087/8192) (15659/2048) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (15659/2048) (63155/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (63155/8192) (31823/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (31823/4096) (32055/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (32055/4096) (16137/2048) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (16137/2048) (64961/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (64961/8192) (65411/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart06 : BoxCover negativeAxisBox 1 (14313/2048) (65411/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
