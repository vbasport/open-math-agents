import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (66589/4096) (66815/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (66815/4096) (67035/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (67035/4096) (134499/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (134499/8192) (134917/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (134917/8192) (33835/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (33835/2048) (135795/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (135795/8192) (34071/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (34071/2048) (68381/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (68381/4096) (34307/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (34307/2048) (137683/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (137683/8192) (138127/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (138127/8192) (2165/128) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (2165/128) (138983/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (138983/8192) (139395/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (139395/8192) (4369/256) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (4369/256) (35063/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart16 : BoxCover negativeAxisBox 1 (66589/4096) (35063/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
