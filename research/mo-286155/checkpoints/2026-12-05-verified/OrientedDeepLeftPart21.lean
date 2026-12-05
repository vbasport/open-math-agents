import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (107163/4096) (107413/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (107413/4096) (107659/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (107659/4096) (215803/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (215803/8192) (216281/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (216281/8192) (13547/512) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (13547/512) (1697/64) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (1697/64) (217673/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (217673/8192) (109071/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (109071/4096) (27329/1024) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (27329/1024) (109565/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (109565/4096) (219621/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (219621/8192) (220105/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (220105/8192) (110291/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (110291/4096) (55263/2048) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (55263/2048) (221515/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (221515/8192) (55493/2048) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart21 : BoxCover deepLeftAxisBox 1 (107163/4096) (55493/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
