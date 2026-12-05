import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (66089/2048) (264789/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (264789/8192) (259/8) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (259/8) (132819/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (132819/4096) (266071/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (266071/8192) (266521/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (266521/8192) (266983/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (266983/8192) (267439/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (267439/8192) (267889/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (267889/8192) (134167/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (134167/4096) (268773/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (268773/8192) (269207/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (269207/8192) (269635/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (269635/8192) (135029/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (135029/4096) (67621/2048) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (67621/2048) (135463/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (135463/4096) (271385/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart33 : BoxCover positiveAxisBox 1 (66089/2048) (271385/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
