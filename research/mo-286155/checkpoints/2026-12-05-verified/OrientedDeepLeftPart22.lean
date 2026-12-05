import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (55493/2048) (222431/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (222431/8192) (111455/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (111455/4096) (111705/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (111705/4096) (111955/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (111955/4096) (224403/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (224403/8192) (224889/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (224889/8192) (28171/1024) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (28171/1024) (225841/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (225841/8192) (226307/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (226307/8192) (113383/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (113383/4096) (113613/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (113613/4096) (113853/4096) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (113853/4096) (57051/2048) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (57051/2048) (28587/1024) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (28587/1024) (229181/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (229181/8192) (229659/8192) :=
  BoxCover.strip (pairs := 24) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart22 : BoxCover deepLeftAxisBox 1 (55493/2048) (229659/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
