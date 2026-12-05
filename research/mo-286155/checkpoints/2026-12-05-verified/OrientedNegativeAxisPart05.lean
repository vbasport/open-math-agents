import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (12365/2048) (49795/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (49795/8192) (3131/512) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (3131/512) (25189/4096) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (25189/4096) (50723/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (50723/8192) (51145/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (51145/8192) (51663/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (51663/8192) (52299/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (52299/8192) (52911/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (52911/8192) (13371/2048) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (13371/2048) (13505/2048) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (13505/2048) (54521/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (54521/8192) (54989/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (54989/8192) (55427/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (55427/8192) (13989/2048) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (13989/2048) (56595/8192) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (56595/8192) (14313/2048) :=
  BoxCover.strip (pairs := 5) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart05 : BoxCover negativeAxisBox 1 (12365/2048) (14313/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
