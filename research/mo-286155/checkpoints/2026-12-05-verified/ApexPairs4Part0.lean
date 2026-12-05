import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip0 : Band (-61/10) (-3899/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip1 : Band (-3899/640) (-1947/320) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip2 : Band (-1947/320) (-3889/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip3 : Band (-3889/640) (-971/160) 4 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
