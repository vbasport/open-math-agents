import ObtuseAdaptivePivotCheck
import OrientedApexBox
import ObtuseMixedCapBand

namespace OMA.S_mo_286155.ObtuseAdaptivePivotGeometry

open MirrorSlopeArithmetic ParametricApexChart FixedApex
open TrapezoidBase MirrorInteriorLeg MirrorTipConventions ObtuseWedgePhase
open MirrorAffineBounds (Box)
open AdaptiveApex (EscapeFan regular_ray_of_escape_fan)
open ObtuseMixedCapBand (escape_or_left_coverage_of_tilts)
open ObtuseDirectTipEscape (tilted_closed)
open ObtuseAdaptivePivotCheck (span)

/-- A checked rotation route works for disjoint mirrors of arbitrary span.
The admissible lower-mirror coordinate depends on the left tilt. -/
theorem escape_of_adaptive_pivot_certificate {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLo : (179/20:ℝ) ≤ k)
    (qLo : (61/10:ℝ) ≤ q) (qHi : q ≤ 107/10) (short : K ≤ 1+1/2000)
    (xBounds : x ∈ Set.Icc (53/10:ℝ) (57/10)) (yBounds : y ∈ Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (certificate : ∃ pairs : ℕ,
      ((⟨Aff.x,Aff.y,aim pairs⟩ : Chart).direction (-k) x y).1 ≠ 0 ∧
        TraceSigns span (107/10) (-k) x y pairs Aff.x Aff.y (.lit (.lit 0))) :
    ∃ v : Point, v ≠ (0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨xLo,xHi⟩ := xBounds
  obtain ⟨yLo,yHi⟩ := yBounds
  have xNonneg : 0≤x := by linarith only [xLo]
  have yPos : 0<y := by linarith only [yLo]
  have kPos : 0<k := by linarith only [kLo]
  have qPos : 0<q := by linarith only [qLo]
  have under : y<1 := by linarith only [yHi]
  have wide : 1≤k*q := by
    have bound := mul_le_mul_of_nonneg_right (show 1≤k by linarith only [kLo]) qPos.le
    linarith only [bound,qLo]
  have west : (-k)*y<x := by
    linarith only [mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos,xLo]
  have east : x<q*y := by
    have bound := mul_le_mul_of_nonneg_right qLo yPos.le
    linarith only [bound,xHi,yLo]
  have rightMargin : q*y≤2*x := by
    have bound := mul_le_mul_of_nonneg_right qHi yPos.le
    linarith only [bound,yHi,xLo]
  have margin : (q*q-1)*y≤2*q*x := by
    have scaled := mul_le_mul_of_nonneg_left rightMargin qPos.le
    nlinarith only [scaled,yPos]
  rcases escape_or_left_coverage_of_tilts geo kPos (by linarith only [qLo])
    xNonneg west east under margin (top := 4/5) (by norm_num)
    (by linarith only [yLo]) disjoint with escape | ⟨leftLow,leftHigh⟩
  · exact escape
  have apex : (0,0)∈(ms 0).closedSegment := by
    simpa using tilted_closed geo.left leftLow (show (0:ℝ)≤_ by linarith only [leftHigh])
  have denom := sub_pos.mpr (under.trans geo.heights)
  have lowerInside : -k<span.low.eval (-k) := by
    norm_num [span,Expr.eval]
    linarith only [kLo]
  have lower : x+(1-y)*((-k)*K-x)/(K-y)<span.low.eval (-k) := by
    have proj : x+(1-y)*((-k)*K-x)/(K-y)= -k+(K-1)*(x+k*y)/(K-y) := by
      field_simp [denom.ne']
      ring
    have capRatio : (K-1)/(K-y)≤(1/21:ℝ) :=
      (div_le_iff₀ denom).mpr (by linarith only [short,yHi])
    have aboveZero : 0≤x+k*y := add_nonneg xNonneg (mul_nonneg kPos.le yPos.le)
    have sourceBound : x+k*y ≤ 57/10+k*(99/100) :=
      add_le_add xHi (mul_le_mul_of_nonneg_left yHi kPos.le)
    have shiftBound : (K-1)*(x+k*y)/(K-y)≤(57/10+k*(99/100))/21 := by
      calc
        _ = (x+k*y)*((K-1)/(K-y)) := by rw [← mul_div_assoc, mul_comm (x+k*y)]
        _ ≤ (x+k*y)*(1/21) := mul_le_mul_of_nonneg_left capRatio aboveZero
        _ ≤ _ := by
          simpa only [div_eq_mul_inv,one_mul] using
            mul_le_mul_of_nonneg_right sourceBound (show 0 ≤ (21:ℝ)⁻¹ by norm_num)
    rw [proj]
    norm_num [span,Expr.eval]
    linarith only [shiftBound]
  have upper : (0:ℝ)<x+(1-y)*(q*K-x)/(K-y) := by
    have farRight := east.trans (mul_lt_mul_of_pos_left (under.trans geo.heights) qPos)
    have shift := div_pos (mul_pos (sub_pos.mpr under) (sub_pos.mpr farRight)) denom
    linarith only [shift,xNonneg]
  obtain ⟨pairs,axis,trace⟩ := certificate
  let chart : Chart := ⟨Aff.x,Aff.y,aim pairs⟩
  let old := Aff.lit (.lit 0)
  have source : chart.origin (-k) x y=(x,y) := by simp [chart,Chart.origin]
  have fan : EscapeFan ms (x,y) := by
    apply ObtuseRotationChecks.fan_of_chart_route_of_projection_bounds geo kPos yPos under
      west east wide (span := span) lower
      (by simpa [span,Expr.eval] using upper) lowerInside
      (by simpa [span,Expr.eval] using qPos) apex disjoint source axis
    intro region ready leftSide rightSide _
    have zero : old.value (-k) x y=0 := by norm_num [old,Expr.eval]
    exact zero ▸ apexRoute_of_traceSigns region (by norm_num; exact qHi) (by rw [zero]) trace
      (zero.symm ▸ ready) (zero.symm ▸ leftSide) (zero.symm ▸ rightSide)
  obtain ⟨h,s,moving,_,escaping⟩ := regular_ray_of_escape_fan fan
  exact ⟨(h,h*s),fun zero => moving (congrArg Prod.fst zero),escaping⟩

#print axioms escape_of_adaptive_pivot_certificate

end OMA.S_mo_286155.ObtuseAdaptivePivotGeometry
