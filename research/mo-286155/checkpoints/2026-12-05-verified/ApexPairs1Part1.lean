import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip4 : Band (-91/40) (-179/80) 1 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip5 : Band (-179/80) (-11/5) 1 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip6 : Band (-11/5) (-173/80) 1 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex1_strip7 : Band (-173/80) (-17/8) 1 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
