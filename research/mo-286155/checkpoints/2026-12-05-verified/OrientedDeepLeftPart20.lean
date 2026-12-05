import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (103345/4096) (207167/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (207167/8192) (207637/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (207637/8192) (52025/2048) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (52025/2048) (104279/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (104279/4096) (104519/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (104519/4096) (52385/2048) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (52385/2048) (210037/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (210037/8192) (210527/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (210527/8192) (105505/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (105505/4096) (105743/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (105743/4096) (105977/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (105977/4096) (212415/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (212415/8192) (106435/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (106435/4096) (106667/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (106667/4096) (213819/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (213819/8192) (107163/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart20 : BoxCover deepLeftAxisBox 1 (103345/4096) (107163/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
