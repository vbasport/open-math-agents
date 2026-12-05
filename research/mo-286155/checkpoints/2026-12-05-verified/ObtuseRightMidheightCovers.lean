import ProjectedRightBoxes
import ObtuseLeftMidheightBand

namespace OMA.S_mo_286155.FixedApex

open MirrorAffineBounds (Box)
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex

private theorem projected_fan_of_cover {ms : Fin 4 → Mirror} {k q K x y : ℝ} {box : Box}
    (certificate : ProjectionCover box 1 1 35) (xmin : 0≤box.xmin)
    (geo : Layout ms (-k) q 1 K) (kLower : 1≤k) (kUpper : k≤35)
    (qUpper : q≤1) (wide : 1≤k*q) (within : box.contains x y)
    (yPos : 0<y) (belowNear : y<1) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  obtain ⟨r,pairs,nearFirst,tilt,checked⟩ := certificate.checked
    (by simpa using kLower) (by simpa using kUpper)
  exact box_fan_of_projection_check (pairs := pairs) (nearFirst := nearFirst) geo
    (zero_lt_one.trans_le kLower) yPos belowNear left right (by simpa using qUpper) wide
    apex disjoint tilt within xmin checked

private theorem fan_of_right_midheight_covers
    (mainCover : ProjectionCover rightMainBox 1 1 35)
    (middleCover : ProjectionCover rightMiddleBox 1 1 35)
    (topCover : ProjectionCover rightTopBox 1 1 35)
    (upperCover : ProjectionCover rightUpperBox 1 1 35)
    {ms : Fin 4 → Mirror} {k q K x y : ℝ} (geo : Layout ms (-k) q 1 K)
    (kLower : 1≤k) (kUpper : k≤35) (qUpper : q≤1) (wide : 1≤k*q)
    (xLower : 1/5≤x) (yBounds : y∈Set.Icc (2/5:ℝ) (3/5))
    (locationBound : y≤11/20 ∨ x≤9/20)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  have yPos : 0<y := (by norm_num : (0:ℝ)<2/5).trans_le yBounds.1
  have belowNear : y<1 := yBounds.2.trans_lt (by norm_num)
  have xLessY : x<y :=
    right.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right qUpper yPos.le)
  by_cases main : x≤2/5
  · apply projected_fan_of_cover mainCover (by norm_num [rightMainBox]) geo kLower kUpper
      qUpper wide _ yPos belowNear left right apex disjoint
    simpa [rightMainBox,Box.contains] using
      (show (1/5:ℝ)≤x ∧ x≤2/5 ∧ 2/5≤y ∧ y≤3/5 from ⟨xLower,main,yBounds.1,yBounds.2⟩)
  by_cases yLow : y≤11/20
  · by_cases middle : x≤1/2
    · apply projected_fan_of_cover middleCover (by norm_num [rightMiddleBox])
        geo kLower kUpper qUpper wide _ yPos belowNear left right apex disjoint
      simpa [rightMiddleBox,Box.contains] using
        (show (2/5:ℝ)≤x ∧ x≤1/2 ∧ 2/5≤y ∧ y≤11/20 from
          ⟨le_of_not_ge main,middle,yBounds.1,yLow⟩)
    · apply projected_fan_of_cover topCover (by norm_num [rightTopBox]) geo kLower kUpper
        qUpper wide _ yPos belowNear left right apex disjoint
      have xLow : (1/2:ℝ)≤x := le_of_not_ge middle
      simpa [rightTopBox,Box.contains] using
        (show (1/2:ℝ)≤x ∧ x≤11/20 ∧ 1/2≤y ∧ y≤11/20 from
          ⟨xLow,(xLessY.trans_le yLow).le,xLow.trans xLessY.le,yLow⟩)
  · apply projected_fan_of_cover upperCover (by norm_num [rightUpperBox]) geo kLower kUpper
      qUpper wide _ yPos belowNear left right apex disjoint
    simpa [rightUpperBox,Box.contains] using
      (show (2/5:ℝ)≤x ∧ x≤9/20 ∧ 11/20≤y ∧ y≤3/5 from
        ⟨le_of_not_ge main,locationBound.resolve_left yLow,le_of_not_ge yLow,yBounds.2⟩)

theorem escape_in_midheight_region_of_right_covers
    (mainCover : ProjectionCover rightMainBox 1 1 35)
    (middleCover : ProjectionCover rightMiddleBox 1 1 35)
    (topCover : ProjectionCover rightTopBox 1 1 35)
    (upperCover : ProjectionCover rightUpperBox 1 1 35)
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (locationBound : y≤11*H/20 ∨ x≤9*H/20)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  by_cases coveredLeft : x≤H/5
  · exact escape_in_left_midheight_band_of_shallow_right geo heightPos kPos qUpper wide
      coveredLeft yBounds left right apex disjoint
  have kLower : 1≤k := by
    simpa only [mul_one] using wide.trans (mul_le_mul_of_nonneg_left qUpper kPos.le)
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have yPos : 0<y := by linarith only [yBounds.1,heightPos]
  have belowNear : y<H := by linarith only [yBounds.2,heightPos]
  by_cases large : 35≤k
  · have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
    exact common_escape_interval_large_tilt_triangle geo heightPos large qPos qUpper obtuse
      yPos belowNear (Or.inr (by linarith only [yBounds.2,heightPos])) left right apex disjoint
  have xLower : (1/5:ℝ)≤x/H :=
    (le_div_iff₀ heightPos).mpr (by linarith only [lt_of_not_ge coveredLeft])
  have heights : y/H∈Set.Icc (2/5:ℝ) (3/5) :=
    ⟨(le_div_iff₀ heightPos).mpr (by linarith only [yBounds.1]),
      (div_le_iff₀ heightPos).mpr (by linarith only [yBounds.2])⟩
  have location : y/H≤11/20 ∨ x/H≤9/20 := by
    rcases locationBound with hy | hx
    · exact Or.inl ((div_le_iff₀ heightPos).mpr (by linarith only [hy]))
    · exact Or.inr ((div_le_iff₀ heightPos).mpr (by linarith only [hx]))
  apply common_escape_interval_of_fan (source_outside_layout geo left right belowNear) disjoint
  apply open_fan_scaled_of_normalized geo heightPos left right apex disjoint
  intro scene mapped l r corner separate
  exact fan_of_right_midheight_covers mainCover middleCover topCover upperCover mapped
    kLower (le_of_not_ge large) qUpper wide xLower heights location l r corner separate

#print axioms escape_in_midheight_region_of_right_covers

end OMA.S_mo_286155.FixedApex
