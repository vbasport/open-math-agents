import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (247103/8192) (61889/2048) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (61889/2048) (248019/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (248019/8192) (62119/2048) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (62119/2048) (248927/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (248927/8192) (62343/2048) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (62343/2048) (249811/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (249811/8192) (62561/2048) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (62561/2048) (250671/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (250671/8192) (251093/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (251093/8192) (251521/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (251521/8192) (125983/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (125983/4096) (252429/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (252429/8192) (63223/2048) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (63223/2048) (253349/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (253349/8192) (31725/1024) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (31725/1024) (254245/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart32 : BoxCover negativeAxisBox 1 (247103/8192) (254245/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
