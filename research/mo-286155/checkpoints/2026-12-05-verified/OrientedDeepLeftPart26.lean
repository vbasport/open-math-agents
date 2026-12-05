import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (252443/8192) (126461/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (126461/4096) (253395/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (253395/8192) (126931/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (126931/4096) (254323/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (254323/8192) (127389/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (127389/4096) (255241/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (255241/8192) (255721/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (255721/8192) (64053/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (64053/2048) (256697/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (256697/8192) (32147/1024) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (32147/1024) (257649/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (257649/8192) (64529/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (64529/2048) (258577/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (258577/8192) (259033/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (259033/8192) (259485/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (259485/8192) (129977/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart26 : BoxCover deepLeftAxisBox 1 (252443/8192) (129977/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
