import ObtusePivotBridgeRange

namespace OMA.S_mo_286155.ObtusePivotBridgePart2

open PivotSlopeIntervals
open ObtuseAdaptivePivotCheck (check)
open ObtusePivotBridgeRange (slopes)

section RationalChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem left_26 : bisectCheck (check 26) 3 (leftHalf (slopes 4)) = true := by
  decide +kernel

private theorem right_26 : bisectCheck (check 26) 3 (rightHalf (slopes 4)) = true := by
  decide +kernel

theorem confirmed_26 : bisectCheck (check 26) 4 (slopes 4) = true :=
  join_checks left_26 right_26

private theorem left_27 : bisectCheck (check 27) 3 (leftHalf (slopes 5)) = true := by
  decide +kernel

private theorem right_27 : bisectCheck (check 27) 3 (rightHalf (slopes 5)) = true := by
  decide +kernel

theorem confirmed_27 : bisectCheck (check 27) 4 (slopes 5) = true :=
  join_checks left_27 right_27

private theorem left_28 : bisectCheck (check 28) 3 (leftHalf (slopes 6)) = true := by
  decide +kernel

private theorem right_28 : bisectCheck (check 28) 3 (rightHalf (slopes 6)) = true := by
  decide +kernel

theorem confirmed_28 : bisectCheck (check 28) 4 (slopes 6) = true :=
  join_checks left_28 right_28

private theorem left_29 : bisectCheck (check 29) 3 (leftHalf (slopes 7)) = true := by
  decide +kernel

private theorem right_29 : bisectCheck (check 29) 3 (rightHalf (slopes 7)) = true := by
  decide +kernel

theorem confirmed_29 : bisectCheck (check 29) 4 (slopes 7) = true :=
  join_checks left_29 right_29

end RationalChecks

end OMA.S_mo_286155.ObtusePivotBridgePart2
