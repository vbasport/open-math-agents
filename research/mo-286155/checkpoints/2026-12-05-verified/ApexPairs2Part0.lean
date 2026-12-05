import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip0 : Band (-73/20) (-233/64) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip1 : Band (-233/64) (-581/160) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip2 : Band (-581/160) (-1159/320) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip3 : Band (-1159/320) (-289/80) 2 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
