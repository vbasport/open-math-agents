import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (129977/4096) (32555/1024) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (32555/1024) (260933/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (260933/8192) (65355/2048) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (65355/2048) (261901/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (261901/8192) (32797/1024) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (32797/1024) (131423/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (131423/4096) (131655/4096) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (131655/4096) (32971/1024) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (32971/1024) (264221/8192) :=
  BoxCover.strip (pairs := 27) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (264221/8192) (264689/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (264689/8192) (132587/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (132587/4096) (265661/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (265661/8192) (133071/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (133071/4096) (133309/4096) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (133309/4096) (16693/512) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (16693/512) (267553/8192) :=
  BoxCover.strip (pairs := 28) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart27 : BoxCover deepLeftAxisBox 1 (129977/4096) (267553/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
