import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (207841/8192) (208283/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (208283/8192) (104359/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (104359/4096) (104573/4096) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (104573/4096) (209567/8192) :=
  BoxCover.strip (pairs := 21) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (209567/8192) (209983/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (209983/8192) (52605/2048) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (52605/2048) (105439/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (105439/4096) (211343/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (211343/8192) (211801/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (211801/8192) (212251/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (212251/8192) (106347/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (106347/4096) (106565/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (106565/4096) (213559/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (213559/8192) (213981/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (213981/8192) (214397/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (214397/8192) (26853/1024) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart25 : BoxCover positiveAxisBox 1 (207841/8192) (26853/1024) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
