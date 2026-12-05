import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (152027/8192) (152499/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (152499/8192) (152977/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (152977/8192) (153485/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (153485/8192) (77005/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (77005/4096) (38631/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (38631/2048) (38757/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (38757/2048) (77761/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (77761/4096) (78003/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (78003/4096) (2445/128) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (2445/128) (156945/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (156945/8192) (78705/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (78705/4096) (157903/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (157903/8192) (39605/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (39605/2048) (39733/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (39733/2048) (159439/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (159439/8192) (79971/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart13 : BoxCover deepLeftAxisBox 1 (152027/8192) (79971/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
