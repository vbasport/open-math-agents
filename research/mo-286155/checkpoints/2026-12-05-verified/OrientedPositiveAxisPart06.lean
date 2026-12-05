import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (35775/4096) (18019/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (18019/2048) (567/64) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (567/64) (73051/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (73051/8192) (36751/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (36751/4096) (36965/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (36965/4096) (2323/256) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (2323/256) (74743/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (74743/8192) (37607/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (37607/4096) (4735/512) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (4735/512) (19079/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (19079/2048) (76847/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (76847/8192) (77353/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (77353/8192) (77835/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (77835/8192) (78295/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (78295/8192) (78733/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (78733/8192) (39575/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := true) (by decide +kernel)

theorem orientedPositiveAxisPart06 : BoxCover positiveAxisBox 1 (35775/4096) (39575/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
