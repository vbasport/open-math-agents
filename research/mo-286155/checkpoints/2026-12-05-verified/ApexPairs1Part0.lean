import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip0 : Band (-47/20) (-373/160) 1 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip1 : Band (-373/160) (-37/16) 1 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip2 : Band (-37/16) (-367/160) 1 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip3 : Band (-367/160) (-91/40) 1 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
