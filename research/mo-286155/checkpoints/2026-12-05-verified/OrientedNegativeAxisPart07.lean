import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (65411/8192) (32969/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (32969/4096) (66549/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (66549/8192) (33565/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (33565/4096) (67683/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (67683/8192) (4263/512) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (4263/512) (34353/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (34353/4096) (34589/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (34589/4096) (69625/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (69625/8192) (70049/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (70049/8192) (35269/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (35269/4096) (1111/128) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (1111/128) (17911/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (17911/2048) (72159/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (72159/8192) (36325/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (36325/4096) (36559/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (36559/4096) (18391/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart07 : BoxCover negativeAxisBox 1 (65411/8192) (18391/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
