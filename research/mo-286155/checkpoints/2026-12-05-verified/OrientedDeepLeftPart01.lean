import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (57975/8192) (29171/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (29171/4096) (58767/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (58767/8192) (59261/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (59261/8192) (59835/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (59835/8192) (7563/1024) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (7563/1024) (61189/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (61189/8192) (30921/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (30921/4096) (61/8) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (61/8) (3941/512) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (3941/512) (63619/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (63619/8192) (32077/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (32077/4096) (32331/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (32331/4096) (8143/1024) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (8143/1024) (65601/8192) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (65601/8192) (33017/4096) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (33017/4096) (16611/2048) :=
  BoxCover.strip (pairs := 6) (nearFirst := false) (by decide +kernel)

theorem orientedDeepLeftPart01 : BoxCover deepLeftAxisBox 1 (57975/8192) (16611/2048) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
