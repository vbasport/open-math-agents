import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (56409/4096) (113273/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (113273/8192) (113721/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (113721/8192) (114163/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (114163/8192) (57299/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (57299/4096) (115035/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (115035/8192) (28877/2048) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (28877/2048) (116021/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (116021/8192) (58289/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (58289/4096) (117125/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (117125/8192) (58829/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (58829/4096) (118177/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (118177/8192) (118683/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (118683/8192) (14897/1024) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (14897/1024) (119655/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (119655/8192) (30031/2048) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (30031/2048) (60309/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart08 : BoxCover deepLeftAxisBox 1 (56409/4096) (60309/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
