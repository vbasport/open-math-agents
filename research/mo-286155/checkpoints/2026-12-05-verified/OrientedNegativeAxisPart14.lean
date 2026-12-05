import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (118683/8192) (119141/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (119141/8192) (119587/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (119587/8192) (30005/2048) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (30005/2048) (120441/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (120441/8192) (60425/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (60425/4096) (30317/2048) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (30317/2048) (60861/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (60861/4096) (122215/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (122215/8192) (61357/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (61357/4096) (1925/128) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (1925/128) (123673/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (123673/8192) (124133/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (124133/8192) (124581/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (124581/8192) (15627/1024) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (15627/1024) (125439/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (125439/8192) (125851/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart14 : BoxCover negativeAxisBox 1 (118683/8192) (125851/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
