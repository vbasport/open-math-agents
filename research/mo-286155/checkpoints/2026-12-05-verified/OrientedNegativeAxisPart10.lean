import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (88953/8192) (44723/4096) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (44723/4096) (44983/4096) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (44983/4096) (90467/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (90467/8192) (45475/4096) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (45475/4096) (91415/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (91415/8192) (91863/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (91863/8192) (46147/4096) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (46147/4096) (92709/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (92709/8192) (46567/4096) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (46567/4096) (11701/1024) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (11701/1024) (11767/1024) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (11767/1024) (94669/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (94669/8192) (95183/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (95183/8192) (1495/128) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (1495/128) (96159/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (96159/8192) (96621/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart10 : BoxCover negativeAxisBox 1 (88953/8192) (96621/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
