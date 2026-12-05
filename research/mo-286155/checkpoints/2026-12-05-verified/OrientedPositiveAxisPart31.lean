import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (250221/8192) (250653/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (250653/8192) (31385/1024) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (31385/1024) (251501/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (251501/8192) (251927/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (251927/8192) (252371/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (252371/8192) (252833/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (252833/8192) (126647/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (126647/4096) (253749/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (253749/8192) (254199/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (254199/8192) (254643/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (254643/8192) (255081/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (255081/8192) (255513/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (255513/8192) (255939/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (255939/8192) (32045/1024) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (32045/1024) (256791/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (256791/8192) (257239/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart31 : BoxCover positiveAxisBox 1 (250221/8192) (257239/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
