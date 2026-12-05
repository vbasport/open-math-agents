import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (4799/1024) (39141/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (39141/8192) (19909/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (19909/4096) (40429/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (40429/8192) (40979/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (40979/8192) (41473/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (41473/8192) (41917/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (41917/8192) (42463/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (42463/8192) (21589/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (21589/4096) (21917/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (21917/4096) (22217/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (22217/4096) (44983/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (44983/8192) (11371/2048) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (11371/2048) (45941/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (45941/8192) (46357/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (46357/8192) (23397/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (23397/4096) (47357/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart02 : BoxCover positiveAxisBox 1 (4799/1024) (47357/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
