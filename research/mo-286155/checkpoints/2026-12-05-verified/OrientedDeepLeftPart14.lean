import OrientedDeepLeftAxis

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover deepLeftAxisBox 1 (79971/4096) (160439/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover deepLeftAxisBox 1 (160439/8192) (80463/4096) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : BoxCover deepLeftAxisBox 1 (80463/4096) (161403/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : BoxCover deepLeftAxisBox 1 (161403/8192) (161871/8192) :=
  BoxCover.strip (pairs := 16) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : BoxCover deepLeftAxisBox 1 (161871/8192) (81175/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover deepLeftAxisBox 1 (81175/4096) (81429/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover deepLeftAxisBox 1 (81429/4096) (10211/512) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover deepLeftAxisBox 1 (10211/512) (40971/2048) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover deepLeftAxisBox 1 (40971/2048) (164383/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover deepLeftAxisBox 1 (164383/8192) (20609/1024) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover deepLeftAxisBox 1 (20609/1024) (20669/1024) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover deepLeftAxisBox 1 (20669/1024) (165823/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : BoxCover deepLeftAxisBox 1 (165823/8192) (166285/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : BoxCover deepLeftAxisBox 1 (166285/8192) (166759/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover deepLeftAxisBox 1 (166759/8192) (167261/8192) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover deepLeftAxisBox 1 (167261/8192) (83891/4096) :=
  BoxCover.strip (pairs := 17) (nearFirst := true) (by decide +kernel)

theorem orientedDeepLeftPart14 : BoxCover deepLeftAxisBox 1 (79971/4096) (83891/4096) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
