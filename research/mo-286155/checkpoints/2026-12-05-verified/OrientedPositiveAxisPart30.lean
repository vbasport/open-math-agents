import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (243097/8192) (121781/4096) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (121781/4096) (30503/1024) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (30503/1024) (955/32) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (955/32) (244929/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (244929/8192) (61343/2048) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (61343/2048) (245809/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (245809/8192) (7695/256) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (7695/256) (246665/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (246665/8192) (61771/2048) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (61771/2048) (123759/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (123759/4096) (123985/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (123985/4096) (248433/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (248433/8192) (248889/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (248889/8192) (249339/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (249339/8192) (249783/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (249783/8192) (250221/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart30 : BoxCover positiveAxisBox 1 (243097/8192) (250221/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
