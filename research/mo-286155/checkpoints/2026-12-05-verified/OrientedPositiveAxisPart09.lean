import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (46873/4096) (94233/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (94233/8192) (23691/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (23691/2048) (23819/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (23819/2048) (95769/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (95769/8192) (24061/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (24061/2048) (96701/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (96701/8192) (97141/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (97141/8192) (97565/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (97565/8192) (97973/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (97973/8192) (24595/2048) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (24595/2048) (49417/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (49417/4096) (24835/2048) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (24835/2048) (49919/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (49919/4096) (100319/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (100319/8192) (100783/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (100783/8192) (101231/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart09 : BoxCover positiveAxisBox 1 (46873/4096) (101231/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
