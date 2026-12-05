import ParametricApexCheck

namespace OMA.S_mo_286155.AdaptiveApex

open MirrorSlopeArithmetic ParametricApexChart
open MirrorAffineBounds (Box)

def sources : Box := ⟨1/5,11/20,13/20,4/5⟩

def tested (r : Range) (pairs : ℕ) : Bool :=
  checkWith cornerNearSpan r sources 1 pairs Aff.x Aff.y (Aff.lit (.lit 0))

/-- Each leaf certifies one closed slope interval. Adjacent intervals
with the same number of pairs combine without a gap. -/
inductive Band : ℚ → ℚ → ℕ → Prop where
  | strip {a b : ℚ} {n : ℕ} : tested ⟨a,b⟩ n=true → Band a b n
  | join {a b c : ℚ} {n : ℕ} : Band a b n → Band b c n → Band a c n

theorem Band.use {lo hi : ℚ} {n : ℕ} {p : ℝ} (h : Band lo hi n)
    (lower : (lo:ℝ)≤p) (upper : p≤hi) :
    ∃ r, r.holds p ∧ tested r n=true := by
  induction h with
  | strip checked => exact ⟨_,⟨lower,upper⟩,checked⟩
  | @join a b c n l r ihL ihR =>
    by_cases middle : p≤(b:ℝ)
    · exact ihL lower middle
    · exact ihR (le_of_not_ge middle) upper

end OMA.S_mo_286155.AdaptiveApex
