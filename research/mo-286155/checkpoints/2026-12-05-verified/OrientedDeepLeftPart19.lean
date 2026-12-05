import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (198941/8192) (99703/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (99703/4096) (99947/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (99947/4096) (200399/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (200399/8192) (200897/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (200897/8192) (201387/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (201387/8192) (201869/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (201869/8192) (25293/1024) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (25293/1024) (202811/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (202811/8192) (203271/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (203271/8192) (203727/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (203727/8192) (204205/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (204205/8192) (102353/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (102353/4096) (205213/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (205213/8192) (205713/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (205713/8192) (206205/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (206205/8192) (103345/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart19 : BoxCover deepLeftAxisBox 1 (198941/8192) (103345/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
