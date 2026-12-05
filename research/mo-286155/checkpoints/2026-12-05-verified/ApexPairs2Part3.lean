import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip12 : Band (-277/80) (-551/160) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip13 : Band (-551/160) (-137/40) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip14 : Band (-137/40) (-109/32) 2 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex2_strip15 : Band (-109/32) (-271/80) 2 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
