import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (97041/8192) (97589/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (97589/8192) (24543/2048) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (24543/2048) (98737/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (98737/8192) (99285/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (99285/8192) (12477/1024) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (12477/1024) (100331/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (100331/8192) (50415/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (50415/4096) (101313/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (101313/8192) (101787/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (101787/8192) (102253/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (102253/8192) (12839/1024) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (12839/1024) (103163/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (103163/8192) (103607/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (103607/8192) (26011/2048) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (26011/2048) (104473/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (104473/8192) (104895/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart06 : BoxCover deepLeftAxisBox 1 (97041/8192) (104895/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
