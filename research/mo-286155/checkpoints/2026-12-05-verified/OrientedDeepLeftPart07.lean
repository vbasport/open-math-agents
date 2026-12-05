import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (104895/8192) (52655/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (52655/4096) (52875/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (52875/4096) (53115/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (53115/4096) (106755/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (106755/8192) (107327/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (107327/8192) (26971/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (26971/2048) (108425/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (108425/8192) (108951/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (108951/8192) (54731/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (54731/4096) (109959/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (109959/8192) (110441/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (110441/8192) (55465/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (55465/4096) (27853/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (27853/2048) (111887/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (111887/8192) (28089/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (28089/2048) (56409/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart07 : BoxCover deepLeftAxisBox 1 (104895/8192) (56409/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
