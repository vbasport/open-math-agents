import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (244857/8192) (245315/8192) :=
  BoxCover.strip (pairs := 25) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (245315/8192) (61443/2048) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (61443/2048) (246247/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (246247/8192) (246741/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (246741/8192) (123615/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (123615/4096) (7741/256) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (7741/256) (62047/2048) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (62047/2048) (124329/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (124329/4096) (124561/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (124561/4096) (62395/2048) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (62395/2048) (250033/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (250033/8192) (250493/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (250493/8192) (250971/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (250971/8192) (251467/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (251467/8192) (125979/4096) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (125979/4096) (252443/8192) :=
  BoxCover.strip (pairs := 26) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart25 : BoxCover deepLeftAxisBox 1 (244857/8192) (252443/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
