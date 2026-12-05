import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip0 : Band (-99/20) (-1581/320) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip1 : Band (-1581/320) (-789/160) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip2 : Band (-789/160) (-315/64) 3 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex3_strip3 : Band (-315/64) (-393/80) 3 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
