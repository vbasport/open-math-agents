import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (282591/8192) (141525/4096) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (141525/4096) (283525/8192) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (283525/8192) (71003/2048) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (71003/2048) (142247/4096) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (142247/4096) (142485/4096) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (142485/4096) (285441/8192) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (285441/8192) (285907/8192) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (285907/8192) (8949/256) :=
  BoxCover.strip (pairs := 30) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (8949/256) (35) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart30 : BoxCover deepLeftAxisBox 1 (282591/8192) (35) :=
  (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 (BoxCover.join leaf7 leaf8))))

end OMA.S_mo_286155.FixedApex
