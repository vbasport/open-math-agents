import ObtusePivotBridgeRange

namespace OMA.S_mo_286155.ObtusePivotBridgePart4

open PivotSlopeIntervals
open ObtuseAdaptivePivotCheck (check)
open ObtusePivotBridgeRange (slopes)

section RationalChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem left_34 : bisectCheck (check 34) 2 (leftHalf (slopes 12)) = true := by
  decide +kernel

private theorem right_34 : bisectCheck (check 34) 2 (rightHalf (slopes 12)) = true := by
  decide +kernel

theorem confirmed_34 : bisectCheck (check 34) 3 (slopes 12) = true :=
  join_checks left_34 right_34

private theorem left_35 : bisectCheck (check 35) 2 (leftHalf (slopes 13)) = true := by
  decide +kernel

private theorem right_35 : bisectCheck (check 35) 2 (rightHalf (slopes 13)) = true := by
  decide +kernel

theorem confirmed_35 : bisectCheck (check 35) 3 (slopes 13) = true :=
  join_checks left_35 right_35

end RationalChecks

end OMA.S_mo_286155.ObtusePivotBridgePart4
