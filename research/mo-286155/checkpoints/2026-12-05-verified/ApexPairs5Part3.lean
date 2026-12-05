import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip12 : Band (-2833/400) (-11319/1600) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip13 : Band (-11319/1600) (-5653/800) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip14 : Band (-5653/800) (-11293/1600) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip15 : Band (-11293/1600) (-141/20) 5 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
