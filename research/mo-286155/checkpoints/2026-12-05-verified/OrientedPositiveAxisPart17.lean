import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (37809/2048) (151699/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (151699/8192) (19019/1024) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (19019/1024) (152595/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (152595/8192) (38257/2048) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (38257/2048) (153451/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (153451/8192) (19233/1024) :=
  BoxCover.strip (pairs := 15) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (19233/1024) (154279/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (154279/8192) (77361/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (77361/4096) (38799/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (38799/2048) (38917/2048) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (38917/2048) (78065/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (78065/4096) (78291/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (78291/4096) (4907/256) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (4907/256) (9841/512) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (9841/512) (157879/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (157879/8192) (158293/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart17 : BoxCover positiveAxisBox 1 (37809/2048) (158293/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
