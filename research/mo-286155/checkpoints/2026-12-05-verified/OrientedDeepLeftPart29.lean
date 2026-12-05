import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (137541/4096) (275561/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (275561/8192) (138017/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (138017/4096) (138251/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (138251/4096) (69241/2048) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (69241/2048) (277421/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (277421/8192) (277873/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (277873/8192) (278333/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (278333/8192) (278809/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (278809/8192) (279301/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (279301/8192) (279787/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (279787/8192) (70067/2048) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (70067/2048) (280743/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (280743/8192) (281213/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (281213/8192) (140839/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (140839/4096) (282137/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (282137/8192) (282591/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart29 : BoxCover deepLeftAxisBox 1 (137541/4096) (282591/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
