import ObtuseRightMidheightCovers
import ObtuseMildSlopeLowerBand
import ProjectedMainRange
import ProjectedMiddleRange
import ProjectedTopRange
import ProjectedUpperRange

namespace OMA.S_mo_286155.FixedApex

open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex

/-- The full width of the lower part of the midheight band, and two
    additional regions, admit open escape intervals. -/
theorem escape_in_midheight_region_of_shallow_right
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (locationBound : y≤11*H/20 ∨ x≤9*H/20 ∨ k≤59/40 ∨ 35≤k)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  by_cases mild : k≤59/40
  · exact escape_in_lower_band_of_mild_left_slope geo heightPos kPos mild qUpper wide
      (by linarith only [yBounds.1,heightPos]) yBounds.2 left right apex disjoint
  by_cases large : 35≤k
  · have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
    have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
    have yPos : 0<y := by linarith only [yBounds.1,heightPos]
    have belowNear : y<H := by linarith only [yBounds.2,heightPos]
    exact common_escape_interval_large_tilt_triangle geo heightPos large qPos qUpper obtuse yPos
      belowNear (Or.inr (by linarith only [yBounds.2,heightPos])) left right apex disjoint
  have byHeightOrWidth : y≤11*H/20 ∨ x≤9*H/20 := by
    rcases locationBound with low | across | small | steep
    · exact Or.inl low
    · exact Or.inr across
    · exact (mild small).elim
    · exact (large steep).elim
  exact escape_in_midheight_region_of_right_covers mainRange middleRange topRange upperRange
    geo heightPos kPos qUpper wide yBounds byHeightOrWidth left right apex disjoint

#print axioms escape_in_midheight_region_of_shallow_right

end OMA.S_mo_286155.FixedApex
