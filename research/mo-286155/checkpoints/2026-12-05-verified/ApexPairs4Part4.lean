import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip16 : Band (-239/40) (-3819/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip17 : Band (-3819/640) (-1907/320) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip18 : Band (-1907/320) (-3809/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip19 : Band (-3809/640) (-951/160) 4 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
