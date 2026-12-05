import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (237233/8192) (118863/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (118863/4096) (238213/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (238213/8192) (238693/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (238693/8192) (239167/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (239167/8192) (239635/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (239635/8192) (240097/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (240097/8192) (30069/1024) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (30069/1024) (241009/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (241009/8192) (241485/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (241485/8192) (60495/2048) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (60495/2048) (242475/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (242475/8192) (60741/2048) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (60741/2048) (243447/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (243447/8192) (243923/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (243923/8192) (244393/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (244393/8192) (244857/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart24 : BoxCover deepLeftAxisBox 1 (237233/8192) (244857/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
