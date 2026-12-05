import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (261269/8192) (130867/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (130867/4096) (65549/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (65549/2048) (65663/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (65663/2048) (131551/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (131551/4096) (263547/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (263547/8192) (131993/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (131993/4096) (66105/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (66105/2048) (16553/512) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (16553/512) (265271/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (265271/8192) (66427/2048) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (66427/2048) (266161/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (266161/8192) (133311/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (133311/4096) (267077/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (267077/8192) (267527/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (267527/8192) (267971/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (267971/8192) (134205/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart34 : BoxCover negativeAxisBox 1 (261269/8192) (134205/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
