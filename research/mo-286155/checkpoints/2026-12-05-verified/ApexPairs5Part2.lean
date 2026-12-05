import AdaptiveApexData

namespace OMA.S_mo_286155.AdaptiveApex

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip8 : Band (-1423/200) (-11371/1600) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip9 : Band (-11371/1600) (-5679/800) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip10 : Band (-5679/800) (-2269/320) 5 := by
  apply Band.strip
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 23000 in
theorem apex5_strip11 : Band (-2269/320) (-2833/400) 5 := by
  apply Band.strip
  decide +kernel

end OMA.S_mo_286155.AdaptiveApex
