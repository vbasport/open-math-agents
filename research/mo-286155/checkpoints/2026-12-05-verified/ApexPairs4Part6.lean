import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip24 : Band (-473/80) (-3779/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip25 : Band (-3779/640) (-1887/320) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip26 : Band (-1887/320) (-3769/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip27 : Band (-3769/640) (-941/160) 4 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
