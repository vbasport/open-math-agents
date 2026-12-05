import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : BoxCover negativeAxisBox 1 (190357/8192) (190777/8192) :=
  BoxCover.strip (pairs := 19) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : BoxCover negativeAxisBox 1 (190777/8192) (191205/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf2 : BoxCover negativeAxisBox 1 (191205/8192) (23957/1024) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf3 : BoxCover negativeAxisBox 1 (23957/1024) (1501/64) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf4 : BoxCover negativeAxisBox 1 (1501/64) (12037/512) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : BoxCover negativeAxisBox 1 (12037/512) (24131/1024) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : BoxCover negativeAxisBox 1 (24131/1024) (24187/1024) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : BoxCover negativeAxisBox 1 (24187/1024) (193937/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : BoxCover negativeAxisBox 1 (193937/8192) (97185/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : BoxCover negativeAxisBox 1 (97185/4096) (48699/2048) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : BoxCover negativeAxisBox 1 (48699/2048) (97607/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : BoxCover negativeAxisBox 1 (97607/4096) (97817/4096) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : BoxCover negativeAxisBox 1 (97817/4096) (196075/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : BoxCover negativeAxisBox 1 (196075/8192) (196539/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : BoxCover negativeAxisBox 1 (196539/8192) (197011/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : BoxCover negativeAxisBox 1 (197011/8192) (197475/8192) :=
  BoxCover.strip (pairs := 20) (nearFirst := true) (by decide +kernel)

theorem orientedNegativeAxisPart24 : BoxCover negativeAxisBox 1 (190357/8192) (197475/8192) :=
  (BoxCover.join (BoxCover.join (BoxCover.join (BoxCover.join leaf0 leaf1) (BoxCover.join leaf2 leaf3)) (BoxCover.join (BoxCover.join leaf4 leaf5) (BoxCover.join leaf6 leaf7))) (BoxCover.join (BoxCover.join (BoxCover.join leaf8 leaf9) (BoxCover.join leaf10 leaf11)) (BoxCover.join (BoxCover.join leaf12 leaf13) (BoxCover.join leaf14 leaf15))))

end OMA.S_mo_286155.FixedApex
