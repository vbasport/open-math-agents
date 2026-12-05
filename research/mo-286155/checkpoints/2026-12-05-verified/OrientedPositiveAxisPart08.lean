import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (86613/8192) (87089/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (87089/8192) (87545/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (87545/8192) (43991/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (43991/4096) (88401/8192) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (88401/8192) (44401/4096) :=
  BoxCover.strip (pairs := 8) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (44401/4096) (89211/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (89211/8192) (11209/1024) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (11209/1024) (5637/512) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (5637/512) (22673/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (22673/2048) (91173/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (91173/8192) (22909/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (22909/2048) (92081/8192) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (92081/8192) (23127/2048) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (23127/2048) (46459/4096) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (46459/4096) (729/64) :=
  BoxCover.strip (pairs := 9) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (729/64) (46873/4096) :=
  BoxCover.strip (pairs := 9) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart08 : BoxCover positiveAxisBox 1 (86613/8192) (46873/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
