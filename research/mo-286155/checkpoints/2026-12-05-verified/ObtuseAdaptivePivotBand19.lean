import ObtuseAdaptivePivotCheck

namespace OMA.S_mo_286155.ObtuseAdaptivePivotBand19

open MirrorSlopeArithmetic PivotSlopeIntervals
open ObtuseAdaptivePivotCheck (check)

def slopes : Range := ⟨-1357/100,-129/10⟩

section RationalChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem check_ll :
    bisectCheck (check 19) 4 (leftHalf (leftHalf slopes)) = true := by decide +kernel

private theorem check_lr :
    bisectCheck (check 19) 4 (rightHalf (leftHalf slopes)) = true := by decide +kernel

private theorem check_rl :
    bisectCheck (check 19) 4 (leftHalf (rightHalf slopes)) = true := by decide +kernel

private theorem check_rr :
    bisectCheck (check 19) 4 (rightHalf (rightHalf slopes)) = true := by decide +kernel

theorem confirmed : bisectCheck (check 19) 6 slopes = true :=
  join_checks
    (join_checks check_ll check_lr)
    (join_checks check_rl check_rr)

end RationalChecks

#print axioms confirmed

end OMA.S_mo_286155.ObtuseAdaptivePivotBand19
