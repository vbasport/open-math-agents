import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (30515/8192) (15305/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (15305/4096) (7685/2048) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (7685/2048) (30919/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (30919/8192) (15583/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (15583/4096) (31507/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (31507/8192) (7995/2048) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (7995/2048) (32639/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (32639/8192) (8379/2048) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (8379/2048) (17153/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (17153/4096) (4377/1024) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (4377/1024) (35653/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (35653/8192) (36223/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (36223/8192) (9183/2048) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (9183/2048) (37185/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (37185/8192) (9397/2048) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (9397/2048) (18973/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart02 : BoxCover negativeAxisBox 1 (30515/8192) (18973/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
