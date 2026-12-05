import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (91619/4096) (11481/512) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (11481/512) (92073/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (92073/4096) (46147/2048) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (46147/2048) (92511/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (92511/4096) (23181/1024) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (23181/1024) (92933/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (92933/4096) (186287/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (186287/8192) (186731/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (186731/8192) (2925/128) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (2925/128) (187675/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (187675/8192) (94071/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (94071/4096) (188601/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (188601/8192) (47263/2048) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (47263/2048) (189495/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (189495/8192) (94965/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (94965/4096) (190357/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart23 : BoxCover negativeAxisBox 1 (91619/4096) (190357/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
