import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (27391/8192) (13959/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (13959/4096) (28363/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (28363/8192) (28737/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (28737/8192) (29051/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (29051/8192) (29315/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (29315/8192) (923/256) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (923/256) (29721/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (29721/8192) (7469/2048) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (7469/2048) (15003/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (15003/4096) (15057/4096) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (15057/4096) (7551/2048) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (7551/2048) (3785/1024) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (3785/1024) (30343/8192) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (30343/8192) (7599/2048) :=
  BoxCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (7599/2048) (15223/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (15223/4096) (30515/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart01 : BoxCover negativeAxisBox 1 (27391/8192) (30515/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
