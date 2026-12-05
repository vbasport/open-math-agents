import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (83891/4096) (168299/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (168299/8192) (168809/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (168809/8192) (84655/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (84655/4096) (169801/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (169801/8192) (170283/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (170283/8192) (42689/2048) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (42689/2048) (42805/2048) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (42805/2048) (42925/2048) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (42925/2048) (172207/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (172207/8192) (10795/512) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (10795/512) (21653/1024) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (21653/1024) (173719/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (173719/8192) (174205/8192) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (174205/8192) (87341/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (87341/4096) (87575/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (87575/4096) (87805/4096) :=
  BoxCover.strip (pairs := 18) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart15 : BoxCover deepLeftAxisBox 1 (83891/4096) (87805/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
