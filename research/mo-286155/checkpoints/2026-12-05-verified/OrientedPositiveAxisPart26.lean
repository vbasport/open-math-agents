import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover positiveAxisBox 1 (26853/1024) (26909/1024) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover positiveAxisBox 1 (26909/1024) (107871/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover positiveAxisBox 1 (107871/4096) (108103/4096) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover positiveAxisBox 1 (108103/4096) (216663/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover positiveAxisBox 1 (216663/8192) (217113/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover positiveAxisBox 1 (217113/8192) (54389/2048) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover positiveAxisBox 1 (54389/2048) (27249/1024) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover positiveAxisBox 1 (27249/1024) (218421/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover positiveAxisBox 1 (218421/8192) (218843/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover positiveAxisBox 1 (218843/8192) (219259/8192) :=
  BoxCover.strip (pairs := 22) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover positiveAxisBox 1 (219259/8192) (54923/2048) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover positiveAxisBox 1 (54923/2048) (220145/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover positiveAxisBox 1 (220145/8192) (220609/8192) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover positiveAxisBox 1 (220609/8192) (110533/4096) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover positiveAxisBox 1 (110533/4096) (55379/2048) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover positiveAxisBox 1 (55379/2048) (27745/1024) :=
  BoxCover.strip (pairs := 23) (nearFirst := false) (by decide +kernel)

theorem orientedPositiveAxisPart26 : BoxCover positiveAxisBox 1 (26853/1024) (27745/1024) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
