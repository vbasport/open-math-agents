import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip0 : Band (-359/50) (-459/64) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip1 : Band (-459/64) (-5731/800) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip2 : Band (-5731/800) (-11449/1600) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip3 : Band (-11449/1600) (-2859/400) 5 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
