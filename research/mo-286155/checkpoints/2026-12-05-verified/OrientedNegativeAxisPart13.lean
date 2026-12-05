import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (111265/8192) (111675/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (111675/8192) (112123/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (112123/8192) (112613/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (112613/8192) (14141/1024) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (14141/1024) (28407/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (28407/2048) (57057/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (57057/4096) (57293/4096) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (57293/4096) (28761/2048) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (28761/2048) (3609/256) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (3609/256) (115919/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (115919/8192) (116337/8192) :=
  BoxCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (116337/8192) (116763/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (116763/8192) (117227/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (117227/8192) (58863/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (58863/4096) (118211/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (118211/8192) (118683/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart13 : BoxCover negativeAxisBox 1 (111265/8192) (118683/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
