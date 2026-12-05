import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (36017/2048) (144601/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (144601/8192) (145123/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (145123/8192) (72817/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (72817/4096) (73067/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (73067/4096) (146623/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (146623/8192) (73551/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (73551/4096) (147571/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (147571/8192) (37011/2048) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (37011/2048) (37137/2048) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (37137/2048) (37265/2048) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (37265/2048) (149567/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (149567/8192) (150069/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (150069/8192) (75283/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (75283/4096) (75529/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (75529/4096) (151545/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (151545/8192) (152027/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart12 : BoxCover deepLeftAxisBox 1 (36017/2048) (152027/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
