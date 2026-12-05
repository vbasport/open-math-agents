import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (6) (6205/1024) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (6205/1024) (3139/512) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (3139/512) (12731/2048) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (12731/2048) (51679/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (51679/8192) (26197/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (26197/4096) (53069/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (53069/8192) (26853/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (26853/4096) (54307/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (54307/8192) (54873/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (54873/8192) (55405/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (55405/8192) (55905/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (55905/8192) (28187/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (28187/4096) (28407/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (28407/4096) (57227/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (57227/8192) (57613/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (57613/8192) (57975/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart00 : BoxCover deepLeftAxisBox 1 (6) (57975/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
