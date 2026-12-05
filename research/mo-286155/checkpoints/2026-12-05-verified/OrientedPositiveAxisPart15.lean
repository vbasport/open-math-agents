import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (68515/4096) (137497/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (137497/8192) (4311/256) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (4311/256) (34599/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (34599/2048) (138829/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (138829/8192) (139251/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (139251/8192) (69831/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (69831/4096) (140063/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (140063/8192) (35123/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (35123/2048) (70477/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (70477/4096) (141443/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (141443/8192) (4435/256) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (4435/256) (71193/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (71193/4096) (142841/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (142841/8192) (143285/8192) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (143285/8192) (71859/4096) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (71859/4096) (36035/2048) :=
  BoxCover.strip (pairs := 14) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart15 : BoxCover positiveAxisBox 1 (68515/4096) (36035/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
