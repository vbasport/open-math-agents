import ObtuseAdaptivePivotCheck

namespace OMA.S_mo_286155.ObtuseAdaptivePivotBand18

open MirrorSlopeArithmetic PivotSlopeIntervals
open ObtuseAdaptivePivotCheck (check)

def slopes : Range := ⟨-129/10,-1223/100⟩

section RationalChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem check_ll :
    bisectCheck (check 18) 4 (leftHalf (leftHalf slopes)) = true := by decide +kernel

private theorem check_lr :
    bisectCheck (check 18) 4 (rightHalf (leftHalf slopes)) = true := by decide +kernel

private theorem check_rl :
    bisectCheck (check 18) 4 (leftHalf (rightHalf slopes)) = true := by decide +kernel

private theorem check_rr :
    bisectCheck (check 18) 4 (rightHalf (rightHalf slopes)) = true := by decide +kernel

theorem confirmed : bisectCheck (check 18) 6 slopes = true :=
  join_checks
    (join_checks check_ll check_lr)
    (join_checks check_rl check_rr)

end RationalChecks

#print axioms confirmed

end OMA.S_mo_286155.ObtuseAdaptivePivotBand18
