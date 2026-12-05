import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (747/32) (95865/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (95865/4096) (48055/2048) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (48055/2048) (96351/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (96351/4096) (193177/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (193177/8192) (48411/2048) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (48411/2048) (194103/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (194103/8192) (95/4) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (95/4) (6095/256) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (6095/256) (24443/1024) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (24443/1024) (196053/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (196053/8192) (98277/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (98277/4096) (197047/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (197047/8192) (49383/2048) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (49383/2048) (198009/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (198009/8192) (198479/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (198479/8192) (198941/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart18 : BoxCover deepLeftAxisBox 1 (747/32) (198941/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
