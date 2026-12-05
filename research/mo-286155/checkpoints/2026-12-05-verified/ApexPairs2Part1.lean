import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip4 : Band (-289/80) (-115/32) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip5 : Band (-115/32) (-143/40) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip6 : Band (-143/40) (-569/160) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip7 : Band (-569/160) (-283/80) 2 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
