import FixedApexIntervals

namespace OMA.S_mo_286155.PivotSlopeIntervals

open MirrorSlopeArithmetic

private def midpoint (r : Range) : ℚ := (r.lo+r.hi)/2

def leftHalf (r : Range) : Range := ⟨r.lo,midpoint r⟩
def rightHalf (r : Range) : Range := ⟨midpoint r,r.hi⟩

def bisectCheck (f : Range → Bool) : ℕ → Range → Bool
  | 0,r => f r
  | n+1,r => f r ||
      (bisectCheck f n (leftHalf r) && bisectCheck f n (rightHalf r))

theorem join_checks {f : Range → Bool} {n : ℕ} {r : Range}
    (left : bisectCheck f n (leftHalf r)=true) (right : bisectCheck f n (rightHalf r)=true) :
    bisectCheck f (n+1) r=true := by
  simp [bisectCheck,left,right]

theorem checked_strip {f : Range → Bool} {p : ℝ} {n : ℕ} {r : Range}
    (inside : r.holds p) (good : bisectCheck f n r=true) :
    ∃ s, s.holds p ∧ f s=true := by
  induction n generalizing r with
  | zero => exact ⟨r,inside,good⟩
  | succ n ih =>
    simp only [bisectCheck,Bool.or_eq_true,Bool.and_eq_true] at good
    rcases good with yes | ⟨left,right⟩
    · exact ⟨r,inside,yes⟩
    rcases le_or_gt p (midpoint r:ℝ) with west | east
    · exact ih (r := leftHalf r) ⟨inside.1,west⟩ left
    · exact ih (r := rightHalf r) ⟨east.le,inside.2⟩ right

end OMA.S_mo_286155.PivotSlopeIntervals
