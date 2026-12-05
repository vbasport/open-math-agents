import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (35063/2048) (140729/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (140729/8192) (141219/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (141219/8192) (70849/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (70849/4096) (71083/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (71083/4096) (142623/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (142623/8192) (143069/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (143069/8192) (143505/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (143505/8192) (71965/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (71965/4096) (144345/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (144345/8192) (144773/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (144773/8192) (145231/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (145231/8192) (145713/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (145713/8192) (146185/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (146185/8192) (73323/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (73323/4096) (147097/8192) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (147097/8192) (73769/4096) :=
  BoxCover.strip (pairs := 15) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart17 : BoxCover negativeAxisBox 1 (35063/2048) (73769/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
