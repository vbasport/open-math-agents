import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip16 : Band (-24/5) (-1533/320) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip17 : Band (-1533/320) (-153/32) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip18 : Band (-153/32) (-1527/320) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip19 : Band (-1527/320) (-381/80) 3 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
