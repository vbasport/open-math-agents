import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (41131/4096) (82761/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (82761/8192) (83241/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (83241/8192) (41851/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (41851/4096) (5259/512) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (5259/512) (10571/1024) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (10571/1024) (84975/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (84975/8192) (85365/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (85365/8192) (5359/512) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (5359/512) (86115/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (86115/8192) (21625/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (21625/2048) (86927/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (86927/8192) (43701/4096) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (43701/4096) (87931/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (87931/8192) (11065/1024) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (11065/1024) (89113/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (89113/8192) (44843/4096) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart04 : BoxCover deepLeftAxisBox 1 (41131/4096) (44843/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
