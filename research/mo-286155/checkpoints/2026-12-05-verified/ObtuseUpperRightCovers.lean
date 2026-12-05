import ProjectedUpperRightBoxes
import ObtuseShallowRightMidheightResult

namespace OMA.S_mo_286155.FixedApex

open MirrorAffineBounds (Box)
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex

private theorem fan_of_cover {ms : Fin 4 → Mirror} {k q K x y : ℝ} {box : Box}
    (certificate : ProjectionCover box 1 (7/4) 35) (xmin : 0≤box.xmin)
    (geo : Layout ms (-k) q 1 K) (kLower : 7/4≤k) (kUpper : k≤35)
    (qUpper : q≤1) (wide : 1≤k*q) (within : box.contains x y)
    (yPos : 0<y) (belowNear : y<1) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  obtain ⟨r,pairs,nearFirst,tilt,checked⟩ := certificate.checked (k := k)
    (by simpa [Rat.cast_div] using kLower) (by simpa using kUpper)
  have kPos : 0<k := (by norm_num : (0:ℝ)<7/4).trans_le kLower
  exact box_fan_of_projection_check (pairs := pairs) (nearFirst := nearFirst) geo
    kPos yPos belowNear left right (by simpa using qUpper) wide apex disjoint tilt within xmin checked

/-- The two boxes cover the remaining right side of the upper half of the band. -/
theorem escape_in_midheight_of_upper_right_covers
    (westCover : ProjectionCover upperRightWestBox 1 (7/4) 35)
    (eastCover : ProjectionCover upperRightEastBox 1 (7/4) 35)
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (location : y≤11*H/20 ∨ x≤9*H/20 ∨ k≤59/40 ∨ 7/4≤k)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  by_cases known : y≤11*H/20 ∨ x≤9*H/20 ∨ k≤59/40 ∨ 35≤k
  · exact escape_in_midheight_region_of_shallow_right geo heightPos kPos qUpper wide
      yBounds known left right apex disjoint
  push Not at known
  obtain ⟨yHigh,xHigh,mild,steep⟩ := known
  have kLower : 7/4≤k := by
    rcases location with low | across | small | large
    · exact (yHigh.not_ge low).elim
    · exact (xHigh.not_ge across).elim
    · exact (mild.not_ge small).elim
    · exact large
  have yPos : 0<y := by linarith only [yBounds.1,heightPos]
  have below : y<H := by linarith only [yBounds.2,heightPos]
  have yMin : (11/20:ℝ)≤y/H := (le_div_iff₀ heightPos).mpr (by linarith only [yHigh])
  have yMax : y/H≤(3/5:ℝ) := (div_le_iff₀ heightPos).mpr (by linarith only [yBounds.2])
  have xMin : (9/20:ℝ)≤x/H := (le_div_iff₀ heightPos).mpr (by linarith only [xHigh])
  have xLessY : x<y :=
    right.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right qUpper yPos.le)
  have xMax : x/H≤(3/5:ℝ) :=
    (div_le_div_of_nonneg_right xLessY.le heightPos.le).trans yMax
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  apply open_fan_scaled_of_normalized geo heightPos left right apex disjoint
  intro scene mapped l r corner separate
  have normalizedPositive : 0<y/H := div_pos yPos heightPos
  have normalizedBelow : y/H<1 := (div_lt_iff₀ heightPos).mpr (by simpa using below)
  by_cases west : x/H≤(11/20:ℝ)
  · exact fan_of_cover westCover (by norm_num [upperRightWestBox]) mapped kLower steep.le
      qUpper wide (by simpa [upperRightWestBox,Box.contains] using
        (show (9/20:ℝ)≤x/H ∧ x/H≤11/20 ∧ 11/20≤y/H ∧ y/H≤3/5 from
          ⟨xMin,west,yMin,yMax⟩)) normalizedPositive normalizedBelow l r corner separate
  · exact fan_of_cover eastCover (by norm_num [upperRightEastBox]) mapped kLower steep.le
      qUpper wide (by simpa [upperRightEastBox,Box.contains] using
        (show (11/20:ℝ)≤x/H ∧ x/H≤3/5 ∧ 11/20≤y/H ∧ y/H≤3/5 from
          ⟨le_of_not_ge west,xMax,yMin,yMax⟩)) normalizedPositive normalizedBelow l r corner separate

#print axioms escape_in_midheight_of_upper_right_covers

end OMA.S_mo_286155.FixedApex
