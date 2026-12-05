import ParametricApexCheck

namespace OMA.S_mo_286155.ObtuseRotationChecks

open MirrorSlopeArithmetic ParametricApexChart
open MirrorAffineBounds (Box)

def sourceX : ℚ := 3/50
def sourceY : ℚ := 1/2
def sourceBox : Box := ⟨sourceX,sourceX,sourceY,sourceY⟩
def nearSpan : NearSpan := ⟨(Expr.lit sourceX).add (Expr.slope.div (.lit 2)),.lit 0⟩
def launchX (pairs : ℕ) : Expr := (aim pairs).1.sub (.lit sourceX)

def passes (range : Range) (pairs : ℕ) : Bool :=
  (launchX pairs).nonzero range &&
    checkWith nearSpan range sourceBox (6/5) pairs
      (Aff.lit (.lit sourceX)) (Aff.lit (.lit sourceY)) (Aff.lit (.lit 0))

/-- A finite collection of adjacent, certified closed intervals. -/
inductive Covers : ℚ → ℚ → Prop
  | strip {lo hi : ℚ} {pairs : ℕ} (checked : passes ⟨-hi,-lo⟩ pairs = true) : Covers lo hi
  | join {lo mid hi : ℚ} : Covers lo mid → Covers mid hi → Covers lo hi

theorem Covers.checked {lo hi : ℚ} {k : ℝ} (cover : Covers lo hi)
    (lower : (lo:ℝ)≤k) (upper : k≤hi) :
    ∃ range pairs, range.holds (-k) ∧ passes range pairs=true := by
  induction cover with
  | @strip a b pairs proof =>
    refine ⟨⟨-b,-a⟩,pairs,?_,proof⟩
    simpa [Range.holds] using (And.intro (neg_le_neg upper) (neg_le_neg lower))
  | @join a mid b _ _ left right =>
    rcases le_total k (mid:ℝ) with h | h
    · exact left lower h
    · exact right h upper

end OMA.S_mo_286155.ObtuseRotationChecks
