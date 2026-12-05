import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (267553/8192) (67003/2048) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (67003/2048) (134233/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (134233/4096) (268919/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (268919/8192) (269389/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (269389/8192) (67469/2048) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (67469/2048) (270365/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (270365/8192) (270849/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (270849/8192) (271327/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (271327/8192) (271799/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (271799/8192) (136133/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (136133/4096) (34091/1024) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (34091/1024) (8537/256) :=
  BoxCover.strip (pairs := 28) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (8537/256) (273639/8192) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (273639/8192) (137055/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (137055/4096) (137299/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (137299/4096) (137541/4096) :=
  BoxCover.strip (pairs := 29) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart28 : BoxCover deepLeftAxisBox 1 (267553/8192) (137541/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
