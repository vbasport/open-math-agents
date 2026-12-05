import ObtuseAdaptivePivotCheck

namespace OMA.S_mo_286155.ObtuseAdaptivePivotBand17

open MirrorSlopeArithmetic PivotSlopeIntervals
open ObtuseAdaptivePivotCheck (check)

def slopes : Range := ⟨-1223/100,-1156/100⟩

section RationalChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem check_lll :
    bisectCheck (check 17) 5 (leftHalf (leftHalf (leftHalf slopes))) = true := by decide +kernel

private theorem check_llr :
    bisectCheck (check 17) 5 (rightHalf (leftHalf (leftHalf slopes))) = true := by decide +kernel

private theorem check_lrl :
    bisectCheck (check 17) 5 (leftHalf (rightHalf (leftHalf slopes))) = true := by decide +kernel

private theorem check_lrr :
    bisectCheck (check 17) 5 (rightHalf (rightHalf (leftHalf slopes))) = true := by decide +kernel

private theorem check_rll :
    bisectCheck (check 17) 5 (leftHalf (leftHalf (rightHalf slopes))) = true := by decide +kernel

private theorem check_rlr :
    bisectCheck (check 17) 5 (rightHalf (leftHalf (rightHalf slopes))) = true := by decide +kernel

private theorem check_rrl :
    bisectCheck (check 17) 5 (leftHalf (rightHalf (rightHalf slopes))) = true := by decide +kernel

private theorem check_rrr :
    bisectCheck (check 17) 5 (rightHalf (rightHalf (rightHalf slopes))) = true := by decide +kernel

theorem confirmed : bisectCheck (check 17) 8 slopes = true :=
  join_checks
    (join_checks (join_checks check_lll check_llr) (join_checks check_lrl check_lrr))
    (join_checks (join_checks check_rll check_rlr) (join_checks check_rrl check_rrr))

end RationalChecks

#print axioms confirmed

end OMA.S_mo_286155.ObtuseAdaptivePivotBand17
