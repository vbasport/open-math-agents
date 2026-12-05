import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (197475/8192) (49483/2048) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (49483/2048) (198381/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (198381/8192) (198823/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (198823/8192) (199257/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (199257/8192) (49921/2048) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (49921/2048) (25013/1024) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (25013/1024) (50133/2048) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (50133/2048) (100491/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (100491/4096) (201451/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (201451/8192) (201913/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (201913/8192) (1581/64) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (1581/64) (202815/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (202815/8192) (203255/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (203255/8192) (25461/1024) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (25461/1024) (102057/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (102057/4096) (204533/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart25 : BoxCover negativeAxisBox 1 (197475/8192) (204533/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
