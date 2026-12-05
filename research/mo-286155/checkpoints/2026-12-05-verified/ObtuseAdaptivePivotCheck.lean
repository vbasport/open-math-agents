import OrientedPivotTrace
import PivotSlopeIntervals

namespace OMA.S_mo_286155.ObtuseAdaptivePivotCheck

open MirrorSlopeArithmetic ParametricApexChart FixedApex PivotSlopeIntervals

def sources : MirrorAffineBounds.Box := ⟨53/10,57/10,19/20,99/100⟩

def span : NearSpan :=
  ⟨(Expr.slope.mul (.lit (2001/2100))).add (.lit (19/70+1/1000)),.lit 0⟩

private def ranges (p : DyadicRange) (matrix : PointRange) : SceneRanges :=
  ⟨p,matrix,(p.mul (.lit (2001/2100))).add (.lit (19/70+1/1000)),.lit 0⟩

def check (pairs : ℕ) (band : Range) : Bool :=
  let p := DyadicRange.enclose band
  match tightCoefficients p with
  | none => false
  | some matrix => cornerPivotTrace (ranges p matrix) (107/10) sources pairs

set_option maxHeartbeats 1500000 in
theorem certificate {p x y : ℝ} {old : Aff} {n pairs : ℕ} {slopes : Range}
    (tilt : slopes.holds p) (inside : sources.contains x y)
    (good : bisectCheck (check pairs) n slopes = true) :
    ((⟨Aff.x,Aff.y,aim pairs⟩ : Chart).direction p x y).1 ≠ 0 ∧
      TraceSigns span (107/10) p x y pairs Aff.x Aff.y old := by
  obtain ⟨band,within,yes⟩ := checked_strip tilt good
  let range := DyadicRange.enclose band
  have slope : range.holds p := DyadicRange.enclose_holds within
  cases found : tightCoefficients range with
  | none => simp [ObtuseAdaptivePivotCheck.check,range,found] at yes
  | some matrix =>
    have tested : cornerPivotTrace (ranges range matrix) (107/10) sources pairs = true := by
      simpa [ObtuseAdaptivePivotCheck.check,range,found] using yes
    have lower : (ranges range matrix).lower.holds (span.low.eval p) := by
      simpa [ranges,span,Expr.eval] using
        DyadicRange.add_holds (DyadicRange.mul_holds slope (lit_sound (2001/2100)))
          (lit_sound (19/70+1/1000))
    have upper : (ranges range matrix).upper.holds (span.high.eval p) := by
      simpa [ranges,span,Expr.eval] using lit_sound 0
    exact corner_pivot_trace_sound slope (tight_coefficients_sound slope found) lower upper inside tested

#print axioms certificate

end OMA.S_mo_286155.ObtuseAdaptivePivotCheck
