import ObtusePivotBridgeRange

namespace OMA.S_mo_286155.ObtusePivotBridgePart3

open PivotSlopeIntervals
open ObtuseAdaptivePivotCheck (check)
open ObtusePivotBridgeRange (slopes)

section RationalChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem left_30 : bisectCheck (check 30) 3 (leftHalf (slopes 8)) = true := by
  decide +kernel

private theorem right_30 : bisectCheck (check 30) 3 (rightHalf (slopes 8)) = true := by
  decide +kernel

theorem confirmed_30 : bisectCheck (check 30) 4 (slopes 8) = true :=
  join_checks left_30 right_30

private theorem left_31 : bisectCheck (check 31) 3 (leftHalf (slopes 9)) = true := by
  decide +kernel

private theorem right_31 : bisectCheck (check 31) 3 (rightHalf (slopes 9)) = true := by
  decide +kernel

theorem confirmed_31 : bisectCheck (check 31) 4 (slopes 9) = true :=
  join_checks left_31 right_31

private theorem left_32 : bisectCheck (check 32) 3 (leftHalf (slopes 10)) = true := by
  decide +kernel

private theorem right_32 : bisectCheck (check 32) 3 (rightHalf (slopes 10)) = true := by
  decide +kernel

theorem confirmed_32 : bisectCheck (check 32) 4 (slopes 10) = true :=
  join_checks left_32 right_32

private theorem left_33 : bisectCheck (check 33) 3 (leftHalf (slopes 11)) = true := by
  decide +kernel

private theorem right_33 : bisectCheck (check 33) 3 (rightHalf (slopes 11)) = true := by
  decide +kernel

theorem confirmed_33 : bisectCheck (check 33) 4 (slopes 11) = true :=
  join_checks left_33 right_33

end RationalChecks

end OMA.S_mo_286155.ObtusePivotBridgePart3
