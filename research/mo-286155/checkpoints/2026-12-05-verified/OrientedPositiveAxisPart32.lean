import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (257239/8192) (257701/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (257701/8192) (258157/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (258157/8192) (258607/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (258607/8192) (64763/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (64763/2048) (259491/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (259491/8192) (64981/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (64981/2048) (1017/32) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (1017/32) (130387/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (130387/4096) (130601/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (130601/4096) (261647/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (261647/8192) (262109/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (262109/8192) (131285/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (131285/4096) (263025/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (263025/8192) (131737/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (131737/4096) (131959/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (131959/4096) (66089/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart32 : BoxCover positiveAxisBox 1 (257239/8192) (66089/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
