import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip8 : Band (-483/80) (-3859/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip9 : Band (-3859/640) (-1927/320) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip10 : Band (-1927/320) (-3849/640) 4 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex4_strip11 : Band (-3849/640) (-961/160) 4 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
