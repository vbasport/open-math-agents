import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (40745/4096) (81969/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (81969/8192) (20607/2048) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (20607/2048) (20717/2048) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (20717/2048) (83289/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (83289/8192) (20923/2048) :=
  BoxCover.strip (pairs := 8) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (20923/2048) (42065/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (42065/4096) (84625/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (84625/8192) (85181/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (85181/8192) (21429/2048) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (21429/2048) (43115/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (43115/4096) (21681/2048) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (21681/2048) (87199/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (87199/8192) (87655/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (87655/8192) (88093/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (88093/8192) (88513/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (88513/8192) (88953/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart09 : BoxCover negativeAxisBox 1 (40745/4096) (88953/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
