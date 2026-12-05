import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (168963/8192) (42359/2048) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (42359/2048) (42475/2048) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (42475/2048) (170355/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (170355/8192) (170801/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (170801/8192) (85619/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (85619/4096) (171667/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (171667/8192) (172087/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (172087/8192) (172509/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (172509/8192) (43239/2048) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (43239/2048) (173429/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (173429/8192) (86949/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (86949/4096) (87179/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (87179/4096) (174809/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (174809/8192) (43813/2048) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (43813/2048) (87843/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (87843/4096) (11007/512) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart21 : BoxCover negativeAxisBox 1 (168963/8192) (11007/512) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
