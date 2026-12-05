import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (16611/2048) (66831/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (66831/8192) (67197/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (67197/8192) (67547/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (67547/8192) (33973/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (33973/4096) (68401/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (68401/8192) (68921/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (68921/8192) (17379/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (17379/2048) (35087/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (35087/4096) (35403/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (35403/4096) (17853/2048) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (17853/2048) (8999/1024) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (8999/1024) (72547/8192) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (72547/8192) (36539/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (36539/4096) (36793/4096) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (36793/4096) (9259/1024) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (9259/1024) (9317/1024) :=
  BoxCover.strip (pairs := 7) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart02 : BoxCover deepLeftAxisBox 1 (16611/2048) (9317/1024) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
