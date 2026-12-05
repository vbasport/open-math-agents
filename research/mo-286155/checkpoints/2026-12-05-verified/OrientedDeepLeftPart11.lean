import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (34071/2048) (68395/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (68395/4096) (137285/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (137285/8192) (17221/1024) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (17221/1024) (135/8) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (135/8) (69351/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (69351/4096) (34799/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (34799/2048) (69851/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (69851/4096) (70101/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (70101/4096) (140697/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (140697/8192) (70593/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (70593/4096) (70835/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (70835/4096) (142149/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (142149/8192) (71311/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (71311/4096) (71545/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (71545/4096) (143563/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (143563/8192) (36017/2048) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart11 : BoxCover deepLeftAxisBox 1 (34071/2048) (36017/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
