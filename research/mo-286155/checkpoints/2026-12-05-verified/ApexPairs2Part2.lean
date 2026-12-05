import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip8 : Band (-283/80) (-563/160) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip9 : Band (-563/160) (-7/2) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip10 : Band (-7/2) (-557/160) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip11 : Band (-557/160) (-277/80) 2 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
