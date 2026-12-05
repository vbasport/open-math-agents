import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip24 : Band (-189/40) (-1509/320) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip25 : Band (-1509/320) (-753/160) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip26 : Band (-753/160) (-1503/320) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip27 : Band (-1503/320) (-75/16) 3 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
