import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (44843/4096) (705/64) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (705/64) (90775/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (90775/8192) (22823/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (22823/2048) (91791/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (91791/8192) (5767/512) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (5767/512) (1449/128) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (1449/128) (91/8) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (91/8) (23405/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (23405/2048) (2939/256) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (2939/256) (23617/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (23617/2048) (2965/256) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (2965/256) (23821/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (23821/2048) (1495/128) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (1495/128) (96091/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (96091/8192) (96543/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (96543/8192) (97041/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart05 : BoxCover deepLeftAxisBox 1 (44843/4096) (97041/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
