import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (13617/4096) (13935/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (13935/4096) (14457/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (14457/4096) (233/64) :=
  BoxCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (233/64) (15307/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (15307/4096) (31297/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (31297/8192) (31887/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (31887/8192) (16197/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (16197/4096) (32971/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (32971/8192) (16907/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (16907/4096) (34565/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (34565/8192) (1101/256) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (1101/256) (35823/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (35823/8192) (36345/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (36345/8192) (18427/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (18427/4096) (18783/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (18783/4096) (4799/1024) :=
  BoxCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart01 : BoxCover positiveAxisBox 1 (13617/4096) (4799/1024) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
