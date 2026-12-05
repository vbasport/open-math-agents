import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (128439/8192) (128915/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (128915/8192) (129393/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (129393/8192) (129897/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (129897/8192) (130395/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (130395/8192) (130887/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (130887/8192) (131373/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (131373/8192) (131853/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (131853/8192) (16541/1024) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (16541/1024) (132797/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (132797/8192) (33315/2048) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (33315/2048) (133717/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (133717/8192) (134189/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (134189/8192) (134695/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (134695/8192) (33809/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (33809/2048) (67883/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (67883/4096) (34071/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart10 : BoxCover deepLeftAxisBox 1 (128439/8192) (34071/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
