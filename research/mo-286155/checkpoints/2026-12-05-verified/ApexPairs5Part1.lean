import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip4 : Band (-2859/400) (-11423/1600) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip5 : Band (-11423/1600) (-1141/160) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip6 : Band (-1141/160) (-11397/1600) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip7 : Band (-11397/1600) (-1423/200) 5 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
