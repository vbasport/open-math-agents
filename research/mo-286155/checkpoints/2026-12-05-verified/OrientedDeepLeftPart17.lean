import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (183469/8192) (22993/1024) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (22993/1024) (184411/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (184411/8192) (92435/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (92435/4096) (185339/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (185339/8192) (185833/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (185833/8192) (11647/512) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (11647/512) (186863/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (186863/8192) (187365/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (187365/8192) (187859/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (187859/8192) (188345/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (188345/8192) (188823/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (188823/8192) (189293/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (189293/8192) (189755/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (189755/8192) (47557/2048) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (47557/2048) (190725/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (190725/8192) (747/32) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart17 : BoxCover deepLeftAxisBox 1 (183469/8192) (747/32) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
