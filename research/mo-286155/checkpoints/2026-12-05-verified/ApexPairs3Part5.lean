import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip20 : Band (-381/80) (-1521/320) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip21 : Band (-1521/320) (-759/160) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip22 : Band (-759/160) (-303/64) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip23 : Band (-303/64) (-189/40) 3 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
