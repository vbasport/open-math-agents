import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (11007/512) (88265/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (88265/4096) (176943/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (176943/8192) (44345/2048) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (44345/2048) (88921/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (88921/4096) (11145/512) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (11145/512) (89395/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (89395/4096) (179251/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (179251/8192) (22463/1024) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (22463/1024) (45037/2048) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (45037/2048) (22573/1024) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (22573/1024) (45253/2048) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (45253/2048) (22679/1024) :=
  BoxCover.strip (pairs := 18) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (22679/1024) (181855/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (181855/8192) (182301/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (182301/8192) (45693/2048) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (45693/2048) (91619/4096) :=
  BoxCover.strip (pairs := 19) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart22 : BoxCover negativeAxisBox 1 (11007/512) (91619/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
