import OrientedAxisRectangle

namespace OMA.S_mo_286155.FixedApex

open MirrorAffineBounds (Box)
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex
open ObtuseDirectApexRegion (sourceCutoff)

def deepLeftAxisBox : Box := ⟨-3/5,-3/10,2/5,3/5⟩

private theorem cutoff_negative_half {k q : ℝ} (lower : 1≤k) (upper : k≤6)
    (qPos : 0<q) (qUpper : q≤1) (wide : 1≤k*q) :
    (-1/2:ℝ)≤sourceCutoff k q := by
  have square : 1≤k*k := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lower) (show 0≤k+1 by linarith only [lower])]
  have den : 0<k*k-1+2*k*q := by nlinarith only [wide,square]
  unfold sourceCutoff
  apply (le_div_iff₀ den).mpr
  by_cases positive : 0≤k-(k*k-1)
  · nlinarith only [lower,square,mul_nonneg qPos.le positive]
  · have upperSquare := mul_le_mul_of_nonneg_right upper (by linarith only [lower] : 0≤k)
    have term := mul_le_mul_of_nonpos_right qUpper (le_of_not_ge positive)
    nlinarith only [upperSquare,term]

/-- Extends the axis rectangle through the rest of the left half of
    the midheight band. The far-left sources use the direct apex route. -/
theorem escape_in_left_midheight_band_of_covers
    (positiveCover : BoxCover positiveAxisBox 1 (5/4) 35)
    (innerCover : BoxCover nearAxisLeftBox 1 (19/8) (5/2))
    (negativeCover : BoxCover negativeAxisBox 1 (5/2) 35)
    (deepCover : BoxCover deepLeftAxisBox 1 6 35)
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (xUpper : x≤H/5) (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
      Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have yPos : 0<y := by linarith only [yBounds.1,heightPos]
  have below : y<H := by linarith only [yBounds.2,heightPos]
  by_cases center : -3*H/10≤x
  · exact escape_in_scaled_axis_rectangle_of_covers positiveCover innerCover negativeCover geo
      heightPos kPos qUpper wide ⟨center,xUpper⟩ yBounds right apex disjoint
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have kLower : 1≤k := by
    simpa only [mul_one] using wide.trans (mul_le_mul_of_nonneg_left qUpper kPos.le)
  have direct (withinCutoff : x≤sourceCutoff k q*y) :
      ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
        EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) :=
    common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
      (open_fan_of_direct_cutoff geo kPos qPos wide yPos below left right apex
        (disjoint 0 1 (by decide)) withinCutoff)
  by_cases far : x≤ -3*H/5
  · have onLeft : x≤(-q)*y := by
      have qy := mul_le_mul_of_nonneg_right qUpper yPos.le
      linarith only [far,qy,yBounds.2]
    exact direct (onLeft.trans ((mul_lt_mul_of_pos_right
      (ObtuseDirectApexRegion.negative_right_slope_below_cutoff kPos wide) yPos).le))
  by_cases small : k≤6
  · apply direct
    have onLeft : x≤(-1/2:ℝ)*y := by linarith only [lt_of_not_ge center,yBounds.2]
    exact onLeft.trans (mul_le_mul_of_nonneg_right
      (cutoff_negative_half kLower small qPos qUpper wide) yPos.le)
  by_cases large : 35≤k
  · have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
    have lowerRegion : y≤2*H/3 := by linarith only [yBounds.2,heightPos]
    exact common_escape_interval_large_tilt_triangle geo heightPos large qPos qUpper obtuse
      yPos below (Or.inr lowerRegion) left right apex disjoint
  have within : deepLeftAxisBox.contains (x/H) (y/H) := by
    norm_num [deepLeftAxisBox,Box.contains]
    refine ⟨(le_div_iff₀ heightPos).mpr ?_,(div_le_iff₀ heightPos).mpr ?_,
      (le_div_iff₀ heightPos).mpr ?_,(div_le_iff₀ heightPos).mpr ?_⟩
    · linarith only [lt_of_not_ge far]
    · linarith only [lt_of_not_ge center]
    · linarith only [yBounds.1]
    · linarith only [yBounds.2]
  obtain ⟨r,pairs,nearFirst,tilt,checked⟩ := deepCover.checked
    (by simpa using le_of_not_ge small) (by simpa using le_of_not_ge large)
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  apply open_fan_scaled_of_normalized geo heightPos left right apex disjoint
  intro scene mapped l rgt corner separate
  exact box_fan_of_oriented_check (pairs := pairs) (nearFirst := nearFirst) mapped kPos
    (div_pos yPos heightPos) ((div_lt_one heightPos).mpr below)
    l rgt (by simpa using qUpper) wide corner separate tilt within checked

#print axioms escape_in_left_midheight_band_of_covers

end OMA.S_mo_286155.FixedApex
