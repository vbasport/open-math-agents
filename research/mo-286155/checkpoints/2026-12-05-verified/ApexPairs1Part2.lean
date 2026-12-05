import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip8 : Band (-17/8) (-167/80) 1 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip9 : Band (-167/80) (-41/20) 1 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
