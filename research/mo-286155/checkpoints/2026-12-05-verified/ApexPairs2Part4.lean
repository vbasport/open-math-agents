import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip16 : Band (-271/80) (-539/160) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip17 : Band (-539/160) (-67/20) 2 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
