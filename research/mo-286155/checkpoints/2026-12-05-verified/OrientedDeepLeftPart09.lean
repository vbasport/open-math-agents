import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (60309/4096) (60553/4096) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (60553/4096) (30397/2048) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (30397/2048) (7629/512) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (7629/512) (122533/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (122533/8192) (30749/2048) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (30749/2048) (123453/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (123453/8192) (121/8) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (121/8) (124349/8192) :=
  BoxCover.strip (pairs := 12) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (124349/8192) (124819/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (124819/8192) (62663/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (62663/4096) (125873/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (125873/8192) (126411/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (126411/8192) (126937/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (126937/8192) (63725/4096) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (63725/4096) (127951/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (127951/8192) (128439/8192) :=
  BoxCover.strip (pairs := 13) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart09 : BoxCover deepLeftAxisBox 1 (60309/4096) (128439/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
