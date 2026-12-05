import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (158293/8192) (158697/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (158697/8192) (19891/1024) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (19891/1024) (159587/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (159587/8192) (40017/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (40017/2048) (160539/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (160539/8192) (20125/1024) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (20125/1024) (40363/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (40363/2048) (80947/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (80947/4096) (162327/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (162327/8192) (81375/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (81375/4096) (40791/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (40791/2048) (81787/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (81787/4096) (164011/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (164011/8192) (41119/2048) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (41119/2048) (82473/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (82473/4096) (165407/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart18 : BoxCover positiveAxisBox 1 (158293/8192) (165407/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
