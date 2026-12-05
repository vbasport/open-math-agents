import ObtusePivotBridgeRange

namespace OMA.S_mo_286155.ObtusePivotBridgePart1

open PivotSlopeIntervals
open ObtuseAdaptivePivotCheck (check)
open ObtusePivotBridgeRange (slopes)

section RationalChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem left_22 : bisectCheck (check 22) 4 (leftHalf (slopes 0)) = true := by
  decide +kernel

private theorem right_22 : bisectCheck (check 22) 4 (rightHalf (slopes 0)) = true := by
  decide +kernel

theorem confirmed_22 : bisectCheck (check 22) 5 (slopes 0) = true :=
  join_checks left_22 right_22

private theorem left_23 : bisectCheck (check 23) 4 (leftHalf (slopes 1)) = true := by
  decide +kernel

private theorem right_23 : bisectCheck (check 23) 4 (rightHalf (slopes 1)) = true := by
  decide +kernel

theorem confirmed_23 : bisectCheck (check 23) 5 (slopes 1) = true :=
  join_checks left_23 right_23

private theorem left_24 : bisectCheck (check 24) 4 (leftHalf (slopes 2)) = true := by
  decide +kernel

private theorem right_24 : bisectCheck (check 24) 4 (rightHalf (slopes 2)) = true := by
  decide +kernel

theorem confirmed_24 : bisectCheck (check 24) 5 (slopes 2) = true :=
  join_checks left_24 right_24

private theorem left_25 : bisectCheck (check 25) 4 (leftHalf (slopes 3)) = true := by
  decide +kernel

private theorem right_25 : bisectCheck (check 25) 4 (rightHalf (slopes 3)) = true := by
  decide +kernel

theorem confirmed_25 : bisectCheck (check 25) 5 (slopes 3) = true :=
  join_checks left_25 right_25

end RationalChecks

end OMA.S_mo_286155.ObtusePivotBridgePart1
