import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (5/4) (10921/8192) :=
  BoxCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (10921/8192) (12559/8192) :=
  BoxCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (12559/8192) (14197/8192) :=
  BoxCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (14197/8192) (15815/8192) :=
  BoxCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (15815/8192) (17453/8192) :=
  BoxCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (17453/8192) (19091/8192) :=
  BoxCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (19091/8192) (20329/8192) :=
  BoxCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (20329/8192) (21167/8192) :=
  BoxCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (21167/8192) (679/256) :=
  BoxCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (679/256) (22205/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (22205/8192) (11529/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (11529/4096) (6053/2048) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (6053/2048) (12591/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (12591/4096) (12997/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (12997/4096) (26671/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (26671/8192) (13617/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart00 : BoxCover positiveAxisBox 1 (5/4) (13617/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
