import RotationChecks

namespace OMA.S_mo_286155.ObtuseRotationChecks

open MirrorSlopeArithmetic ParametricApexChart
open MirrorAffineBounds (Box)

/-- Each source in the box sees at least this span between the far-corner
    projections in the absence of an escape fan. -/
def boxSpan (box : Box) : NearSpan :=
  ⟨(Expr.lit box.xmax).add ((Expr.lit (1-box.ymax)).mul Expr.slope), .lit box.xmin⟩

def boxLaunchLeft (pairs : ℕ) : Aff := Aff.x.sub (Aff.lit (aim pairs).1)

def boxPasses (box : Box) (qmax : ℚ) (range : Range) (pairs : ℕ) : Bool :=
  (boxLaunchLeft pairs).positive range box &&
    checkWith (boxSpan box) range box qmax pairs Aff.x Aff.y (Aff.lit (.lit 0))

/-- Every slope in this closed interval has a certified itinerary for the box. -/
inductive BoxCover (box : Box) (qmax : ℚ) : ℚ → ℚ → Prop
  | strip {lo hi : ℚ} {pairs : ℕ} (checked : boxPasses box qmax ⟨-hi,-lo⟩ pairs = true) :
      BoxCover box qmax lo hi
  | join {lo mid hi : ℚ} : BoxCover box qmax lo mid → BoxCover box qmax mid hi →
      BoxCover box qmax lo hi

theorem BoxCover.checked {box : Box} {qmax lo hi : ℚ} {k : ℝ}
    (cover : BoxCover box qmax lo hi) (lower : (lo:ℝ)≤k) (upper : k≤hi) :
    ∃ range pairs, range.holds (-k) ∧ boxPasses box qmax range pairs=true := by
  induction cover with
  | @strip a b pairs proof =>
    refine ⟨⟨-b,-a⟩,pairs,?_,proof⟩
    simpa [Range.holds] using (And.intro (neg_le_neg upper) (neg_le_neg lower))
  | @join a mid b _ _ left right =>
    rcases le_total k (mid:ℝ) with h | h
    · exact left lower h
    · exact right h upper

def westBox : Box := ⟨-1/5,0,2/5,3/5⟩
def lowerEastBox : Box := ⟨0,3/25,2/5,1/2⟩
def centralEastBox : Box := ⟨0,3/25,9/20,11/20⟩

end OMA.S_mo_286155.ObtuseRotationChecks
