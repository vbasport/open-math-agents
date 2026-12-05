import OrientedPivotTrace
import PivotSlopeIntervals

namespace OMA.S_mo_286155.ObtusePivotRange

open MirrorSlopeArithmetic FixedApex PivotSlopeIntervals
open MirrorAffineBounds (Box)

def sources : Box := ⟨53/10,57/10,19/20,99/100⟩
def slopes : Range := ⟨-19/2,-179/20⟩

def check (band : Range) : Bool :=
  let p := DyadicRange.enclose band
  match tightCoefficients p with
  | none => false
  | some matrix => cornerPivotTrace ⟨p,matrix,.lit (-33/4),.lit (-16/5)⟩ (107/10) sources 13

section RationalChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem check_lll : bisectCheck check 3 (leftHalf (leftHalf (leftHalf slopes))) = true := by decide +kernel

private theorem check_llr : bisectCheck check 3 (rightHalf (leftHalf (leftHalf slopes))) = true := by decide +kernel

private theorem check_lrl : bisectCheck check 3 (leftHalf (rightHalf (leftHalf slopes))) = true := by decide +kernel

private theorem check_lrr : bisectCheck check 3 (rightHalf (rightHalf (leftHalf slopes))) = true := by decide +kernel

private theorem check_rll : bisectCheck check 3 (leftHalf (leftHalf (rightHalf slopes))) = true := by decide +kernel

private theorem check_rlr : bisectCheck check 3 (rightHalf (leftHalf (rightHalf slopes))) = true := by decide +kernel

private theorem check_rrl : bisectCheck check 3 (leftHalf (rightHalf (rightHalf slopes))) = true := by decide +kernel

private theorem check_rrr : bisectCheck check 3 (rightHalf (rightHalf (rightHalf slopes))) = true := by decide +kernel

private theorem all_checked : bisectCheck check 6 slopes = true :=
  join_checks
    (join_checks (join_checks check_lll check_llr) (join_checks check_lrl check_lrr))
    (join_checks (join_checks check_rll check_rlr) (join_checks check_rrl check_rrr))

end RationalChecks

theorem certified_strip {p : ℝ} (inside : slopes.holds p) :
    ∃ band, band.holds p ∧ check band = true :=
  checked_strip inside all_checked

#print axioms certified_strip

end OMA.S_mo_286155.ObtusePivotRange
