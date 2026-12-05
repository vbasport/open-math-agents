import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (18973/4096) (4783/1024) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (4783/1024) (19273/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (19273/4096) (38795/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (38795/8192) (4877/1024) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (4877/1024) (39211/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (39211/8192) (39383/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (39383/8192) (39535/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (39535/8192) (19835/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (19835/4096) (39789/8192) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (39789/8192) (19947/4096) :=
  BoxCover.strip (pairs := 3) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (19947/4096) (39991/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (39991/8192) (20057/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (20057/4096) (40269/8192) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (40269/8192) (20233/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (20233/4096) (10179/2048) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (10179/2048) (20517/4096) :=
  BoxCover.strip (pairs := 4) (nearFirst := false) (by decide +kernel)

theorem orientedNegativeAxisPart03 : BoxCover negativeAxisBox 1 (18973/4096) (20517/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
