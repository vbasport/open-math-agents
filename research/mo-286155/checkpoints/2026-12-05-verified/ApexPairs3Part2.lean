import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip8 : Band (-39/8) (-1557/320) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip9 : Band (-1557/320) (-777/160) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip10 : Band (-777/160) (-1551/320) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip11 : Band (-1551/320) (-387/80) 3 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
