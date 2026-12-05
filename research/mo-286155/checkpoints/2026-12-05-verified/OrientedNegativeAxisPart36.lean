import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (275457/8192) (275917/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (275917/8192) (69093/2048) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (69093/2048) (138411/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (138411/4096) (138633/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (138633/4096) (277705/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (277705/8192) (278139/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (278139/8192) (34821/1024) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (34821/1024) (17437/512) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (17437/512) (2183/64) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (2183/64) (4373/128) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (4373/128) (17521/512) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (17521/512) (70199/2048) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (70199/2048) (281251/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (281251/8192) (281701/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (281701/8192) (282145/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (282145/8192) (35323/1024) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart36 : BoxCover negativeAxisBox 1 (275457/8192) (35323/1024) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
