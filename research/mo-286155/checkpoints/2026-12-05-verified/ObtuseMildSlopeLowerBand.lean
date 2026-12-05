import ObtuseNearApexOutwardFan
import ObtuseAdaptiveApexScaled

namespace OMA.S_mo_286155.FixedApex

open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex
open ObtuseApexEscapeFan ObtuseNearApexEscape
open ObtuseDirectApexRegion (sourceCutoff)

private theorem cutoff_ge_three_sevenths_right {k q : ℝ}
    (lower : 1≤k) (upper : k≤59/40) (qPos : 0<q) (qHi : q≤1) (wide : 1≤k*q) :
    3*q/7≤sourceCutoff k q := by
  have kPos : 0≤k := by linarith only [lower]
  have square : 1≤k*k := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lower) (show 0≤k+1 by linarith only [lower])]
  have den : 0<k*k-1+2*k*q := by nlinarith only [square,wide]
  have squareUpper := mul_le_mul_of_nonneg_right upper kPos
  have qTerm : q*(k*k-1)≤k*k-1 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right qHi (sub_nonneg.mpr square)
  have qSq : q*q≤1 := by
    simpa using mul_le_mul qHi qHi qPos.le (by norm_num : (0:ℝ)≤1)
  have qSquareTerm := mul_le_mul_of_nonneg_left qSq kPos
  unfold sourceCutoff
  exact (le_div_iff₀ den).mpr (by nlinarith only [squareUpper,qTerm,qSquareTerm,upper])

/-- For mild left slopes, the direct and near-first apex
    directions cover the full lower three fifths of the triangle. -/
theorem escape_in_lower_band_of_mild_left_slope
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (kUpper : k≤59/40) (qUpper : q≤1)
    (wide : 1≤k*q) (yPos : 0<y) (yUpper : y≤3*H/5)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have below : y<H := by linarith only [yUpper,heightPos]
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have kLower : 1≤k := by
    simpa only [mul_one] using wide.trans (mul_le_mul_of_nonneg_left qUpper kPos.le)
  have cutoff := cutoff_ge_three_sevenths_right kLower kUpper qPos qUpper wide
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  by_cases direct : x≤0
  · have cutoffPos : 0≤sourceCutoff k q := (by positivity : 0≤3*q/7).trans cutoff
    exact open_fan_of_direct_cutoff geo kPos qPos wide yPos below left right apex
      (disjoint 0 1 (by decide)) (direct.trans (mul_nonneg cutoffPos yPos.le))
  have xPos : 0≤x := le_of_not_ge direct
  have virtualPos : 0<2*H-y := by linarith only [yUpper,heightPos]
  have virtualRight : x≤k*(2*H-y) := by
    have qy := mul_le_mul_of_nonneg_right qUpper yPos.le
    have larger := mul_le_mul_of_nonneg_right kLower virtualPos.le
    linarith only [right,qy,larger,below]
  have virtualCutoff : x≤sourceCutoff k q*(2*H-y) := by
    have qy := mul_le_mul_of_nonneg_left yUpper qPos.le
    have step : q*y≤(3*q/7)*(2*H-y) := by nlinarith only [qy]
    exact right.le.trans (step.trans (mul_le_mul_of_nonneg_right cutoff virtualPos.le))
  by_cases interior : (0,0)∈(ms 0).reflectingSegment
  · exact open_fan_via_near_or_corner_cutoff geo kPos qPos wide xPos yPos below right
      interior (Or.inr virtualRight) virtualCutoff disjoint
  · exact axis_fan yPos (open_escape_fan_at_apex_tip geo yPos below left right
      (tip_of_closed_not_interior apex interior) (disjoint 0 1 (by decide)))

#print axioms escape_in_lower_band_of_mild_left_slope

end OMA.S_mo_286155.FixedApex
