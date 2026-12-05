import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip4 : Band (-971/160) (-3879/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip5 : Band (-3879/640) (-1937/320) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip6 : Band (-1937/320) (-3869/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip7 : Band (-3869/640) (-483/80) 4 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
