import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (101231/8192) (101663/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (101663/8192) (1595/128) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (1595/128) (51241/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (51241/4096) (102879/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (102879/8192) (103319/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (103319/8192) (103807/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (103807/8192) (52159/4096) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (52159/4096) (104813/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (104813/8192) (105291/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (105291/8192) (105753/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (105753/8192) (13275/1024) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (13275/1024) (13329/1024) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (13329/1024) (107049/8192) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (107049/8192) (26863/2048) :=
  BoxCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (26863/2048) (107863/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (107863/8192) (27079/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart10 : BoxCover positiveAxisBox 1 (101231/8192) (27079/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
