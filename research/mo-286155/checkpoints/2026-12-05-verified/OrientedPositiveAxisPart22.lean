import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (186557/8192) (93495/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (93495/4096) (187447/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (187447/8192) (93961/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (93961/4096) (47097/2048) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (47097/2048) (94423/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (94423/4096) (11831/512) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (11831/512) (94869/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (94869/4096) (47543/2048) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (47543/2048) (95299/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (95299/4096) (23877/1024) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (23877/1024) (23929/1024) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (23929/1024) (191871/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (191871/8192) (96167/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (96167/4096) (6025/256) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (6025/256) (96629/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (96629/4096) (48427/2048) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart22 : BoxCover positiveAxisBox 1 (186557/8192) (48427/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
