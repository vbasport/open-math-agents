import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex6_strip0 : Band (-821/100) (-41/5) 6 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex6_strip1 : Band (-41/5) (-1639/200) 6 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex6_strip2 : Band (-1639/200) (-819/100) 6 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
