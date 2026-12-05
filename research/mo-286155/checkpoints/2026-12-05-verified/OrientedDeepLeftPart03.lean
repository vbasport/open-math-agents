import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (9317/1024) (74979/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (74979/8192) (75401/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (75401/8192) (18951/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (18951/2048) (19047/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (19047/2048) (38277/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (38277/4096) (76909/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (76909/8192) (77307/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (77307/8192) (38877/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (38877/4096) (78257/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (78257/8192) (78823/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (78823/8192) (79451/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (79451/8192) (80057/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (80057/8192) (315/32) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (315/32) (40601/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (40601/4096) (40871/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (40871/4096) (41131/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart03 : BoxCover deepLeftAxisBox 1 (9317/1024) (41131/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
