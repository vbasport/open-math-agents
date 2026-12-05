import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (229659/8192) (230131/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (230131/8192) (57649/2048) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (57649/2048) (231055/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (231055/8192) (57877/2048) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (57877/2048) (57993/2048) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (57993/2048) (29057/1024) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (29057/1024) (232957/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (232957/8192) (233451/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (233451/8192) (116969/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (116969/4096) (234419/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (234419/8192) (234893/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (234893/8192) (235361/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (235361/8192) (235823/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (235823/8192) (118139/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (118139/4096) (118373/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (118373/4096) (237233/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart23 : BoxCover deepLeftAxisBox 1 (229659/8192) (237233/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
