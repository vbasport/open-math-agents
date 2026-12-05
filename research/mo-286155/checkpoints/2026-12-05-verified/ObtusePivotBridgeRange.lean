import ObtuseAdaptivePivotCheck

namespace OMA.S_mo_286155.ObtusePivotBridgeRange

open MirrorSlopeArithmetic

def boundary (i : ℕ) : ℚ := 149/10+(i:ℚ)/100*67

def slopes (i : ℕ) : Range := ⟨-boundary (i+1),-boundary i⟩

private theorem holds_of_bounds {k : ℝ} {i : ℕ}
    (lo : (boundary i:ℝ)≤k) (hi : k≤(boundary (i+1):ℝ)) :
    (slopes i).holds (-k) := by
  simpa [slopes,Range.holds] using And.intro (neg_le_neg hi) (neg_le_neg lo)

theorem partition {k : ℝ} (lo : (boundary 0:ℝ)≤k) (n : ℕ)
    (hi : k≤(boundary (n+1):ℝ)) :
    ∃ i≤n, (slopes i).holds (-k) := by
  induction n with
  | zero => exact ⟨0,le_rfl,holds_of_bounds lo hi⟩
  | succ n ih =>
    rcases le_or_gt k (boundary (n+1):ℝ) with early|late
    · obtain ⟨i,bound,inside⟩ := ih early
      exact ⟨i,bound.trans (Nat.le_succ n),inside⟩
    · exact ⟨n+1,le_rfl,holds_of_bounds late.le hi⟩

end OMA.S_mo_286155.ObtusePivotBridgeRange
