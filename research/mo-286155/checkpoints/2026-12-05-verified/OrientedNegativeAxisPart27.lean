import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (105849/4096) (13259/512) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (13259/512) (212583/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (212583/8192) (26627/1024) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (26627/1024) (106721/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (106721/4096) (213861/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (213861/8192) (214285/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (214285/8192) (214729/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (214729/8192) (107597/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (107597/4096) (107831/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (107831/4096) (216123/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (216123/8192) (216577/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (216577/8192) (3391/128) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (3391/128) (27183/1024) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (27183/1024) (108949/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (108949/4096) (218325/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (218325/8192) (218745/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart27 : BoxCover negativeAxisBox 1 (105849/4096) (218745/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
