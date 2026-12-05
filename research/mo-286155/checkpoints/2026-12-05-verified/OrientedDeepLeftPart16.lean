import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (87805/4096) (176075/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (176075/8192) (88283/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (88283/4096) (44271/2048) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (44271/2048) (177599/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (177599/8192) (178105/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (178105/8192) (89301/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (89301/4096) (89545/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (89545/4096) (89785/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (89785/4096) (180041/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (180041/8192) (22563/1024) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (22563/1024) (180981/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (180981/8192) (181483/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (181483/8192) (22749/1024) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (22749/1024) (182493/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (182493/8192) (182985/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (182985/8192) (183469/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart16 : BoxCover deepLeftAxisBox 1 (87805/4096) (183469/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
