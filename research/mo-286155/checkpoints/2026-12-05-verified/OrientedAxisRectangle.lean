import OrientedAxisBoxes

namespace OMA.S_mo_286155.FixedApex

open MirrorAffineBounds (Box)
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex
open ObtuseDirectApexRegion (sourceCutoff)

private theorem tilt_sq_ge_one {k : ℝ} (lower : 1≤k) : 1≤k*k := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr lower) (show 0≤k+1 by linarith only [lower])]

private theorem cutoff_half {k q : ℝ} (lower : 1≤k) (upper : k≤5/4) (qBound : q≤1)
    (wide : 1≤k*q) : (1/2:ℝ)≤sourceCutoff k q := by
  have kPos : 0≤k := by linarith only [lower]
  have square := tilt_sq_ge_one lower
  have sqUpper := mul_le_mul_of_nonneg_right upper kPos
  have mulUpper := mul_le_mul_of_nonneg_left qBound kPos
  have mulSq := mul_le_mul_of_nonneg_right qBound (sub_nonneg.mpr square)
  have den : 0<k*k-1+2*k*q := by nlinarith only [square,wide]
  unfold sourceCutoff
  exact (le_div_iff₀ den).mpr (by nlinarith only [sqUpper,mulUpper,mulSq,upper])

private theorem cutoff_nonnegative {k q : ℝ} (lower : 1≤k) (upper : k≤19/8) (qBound : q≤1)
    (wide : 1≤k*q) : 0≤sourceCutoff k q := by
  have square := tilt_sq_ge_one lower
  have sqUpper := mul_le_mul_of_nonneg_right upper (by linarith only [lower] : 0≤k)
  have mulSq := mul_le_mul_of_nonneg_right qBound (sub_nonneg.mpr square)
  have den : 0<k*k-1+2*k*q := by nlinarith only [square,wide]
  unfold sourceCutoff
  exact div_nonneg (by nlinarith only [sqUpper,mulSq,upper]) den.le

private theorem cutoff_negative_quarter {k q : ℝ}
    (lower : 1≤k) (upper : k≤5/2) (qBound : q≤1) (wide : 1≤k*q) :
    (-1/4:ℝ)≤sourceCutoff k q := by
  have square := tilt_sq_ge_one lower
  have sqUpper := mul_le_mul_of_nonneg_right upper (by linarith only [lower] : 0≤k)
  have mulSq := mul_le_mul_of_nonneg_right qBound (sub_nonneg.mpr square)
  have den : 0<k*k-1+2*k*q := by nlinarith only [square,wide]
  unfold sourceCutoff
  exact (le_div_iff₀ den).mpr (by nlinarith only [sqUpper,mulSq,square,upper,wide])

private theorem fan_of_box_cover {ms : Fin 4 → Mirror} {k q K x y : ℝ} {box : Box}
    {lo hi : ℚ} (cover : BoxCover box 1 lo hi) (geo : Layout ms (-k) q 1 K)
    (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (lower : (lo:ℝ)≤k) (upper : k≤hi) (within : box.contains x y)
    (yPos : 0<y) (below : y<1) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  obtain ⟨r,pairs,nearFirst,tilt,checked⟩ := cover.checked lower upper
  exact box_fan_of_oriented_check (pairs := pairs) (nearFirst := nearFirst) geo kPos
    yPos below left right (by simpa using qUpper) wide apex disjoint tilt within checked

theorem normalized_axis_rectangle_fan
    (positiveCover : BoxCover positiveAxisBox 1 (5/4) 35)
    (innerCover : BoxCover nearAxisLeftBox 1 (19/8) (5/2))
    (negativeCover : BoxCover negativeAxisBox 1 (5/2) 35)
    {ms : Fin 4 → Mirror} {k q K x y : ℝ} (geo : Layout ms (-k) q 1 K)
    (kLower : 1≤k) (kUpper : k≤35) (qUpper : q≤1) (wide : 1≤k*q)
    (xBounds : x∈Set.Icc (-3/10:ℝ) (1/5)) (yBounds : y∈Set.Icc (2/5:ℝ) (3/5))
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  have yPos : 0<y := (by norm_num : (0:ℝ)<2/5).trans_le yBounds.1
  have below : y<1 := yBounds.2.trans_lt (by norm_num)
  have kPos : 0<k := zero_lt_one.trans_le kLower
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have direct (cut : x≤sourceCutoff k q*y) : EscapeFan ms (x,y) :=
    open_fan_of_direct_cutoff geo kPos qPos wide yPos below left right apex
      (disjoint 0 1 (by decide)) cut
  by_cases east : 0≤x
  · by_cases small : k≤5/4
    · apply direct
      exact (show x≤(1/2:ℝ)*y from by linarith only [xBounds.2,yBounds.1]).trans
        (mul_le_mul_of_nonneg_right (cutoff_half kLower small qUpper wide) yPos.le)
    · apply fan_of_box_cover positiveCover geo kPos qUpper wide
        (by norm_num; exact le_of_not_ge small) (by simpa using kUpper) _ yPos below left right apex disjoint
      norm_num [positiveAxisBox,Box.contains]
      exact ⟨east,xBounds.2,yBounds.1,yBounds.2⟩
  have west : x≤0 := le_of_not_ge east
  by_cases small : k≤19/8
  · exact direct (west.trans (mul_nonneg (cutoff_nonnegative kLower small qUpper wide) yPos.le))
  by_cases middle : k≤5/2
  · by_cases farLeft : x≤ -3/20
    · apply direct
      exact (show x≤(-1/4:ℝ)*y from by linarith only [farLeft,yBounds.2]).trans
        (mul_le_mul_of_nonneg_right (cutoff_negative_quarter kLower middle qUpper wide) yPos.le)
    · apply fan_of_box_cover innerCover geo kPos qUpper wide
        (by norm_num; exact le_of_not_ge small) (by norm_num; exact middle) _
        yPos below left right apex disjoint
      norm_num [nearAxisLeftBox,Box.contains]
      exact ⟨by linarith only [lt_of_not_ge farLeft],west,yBounds.1,yBounds.2⟩
  · apply fan_of_box_cover negativeCover geo kPos qUpper wide
      (by norm_num; exact le_of_not_ge middle) (by simpa using kUpper) _
      yPos below left right apex disjoint
    norm_num [negativeAxisBox,Box.contains]
    exact ⟨by linarith only [xBounds.1],west,yBounds.1,yBounds.2⟩

theorem escape_in_scaled_axis_rectangle_of_covers
    (positiveCover : BoxCover positiveAxisBox 1 (5/4) 35)
    (innerCover : BoxCover nearAxisLeftBox 1 (19/8) (5/2))
    (negativeCover : BoxCover negativeAxisBox 1 (5/2) 35)
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (xBounds : x∈Set.Icc (-3*H/10) (H/5)) (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have kLower : 1≤k := by
    simpa only [mul_one] using wide.trans (mul_le_mul_of_nonneg_left qUpper kPos.le)
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have yPos : 0<y := by linarith only [yBounds.1,heightPos]
  have below : y<H := by linarith only [yBounds.2,heightPos]
  have left : (-k)*y<x := by
    have belowY := mul_le_mul_of_nonneg_right kLower yPos.le
    nlinarith only [belowY,xBounds.1,yBounds.1,heightPos]
  by_cases large : 35≤k
  · have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
    have lowerRegion : y≤2*H/3 := by linarith only [yBounds.2,heightPos]
    exact common_escape_interval_large_tilt_triangle geo heightPos large qPos qUpper obtuse
      yPos below (Or.inr lowerRegion) left right apex disjoint
  have xn : x/H∈Set.Icc (-3/10:ℝ) (1/5) :=
    ⟨(le_div_iff₀ heightPos).mpr (by linarith only [xBounds.1]),
     (div_le_iff₀ heightPos).mpr (by linarith only [xBounds.2])⟩
  have yn : y/H∈Set.Icc (2/5:ℝ) (3/5) :=
    ⟨(le_div_iff₀ heightPos).mpr (by linarith only [yBounds.1]),
     (div_le_iff₀ heightPos).mpr (by linarith only [yBounds.2])⟩
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  apply open_fan_scaled_of_normalized geo heightPos left right apex disjoint
  intro scene mapped l r corner separate
  exact normalized_axis_rectangle_fan positiveCover innerCover negativeCover mapped
    kLower (le_of_not_ge large) qUpper wide xn yn l r corner separate

#print axioms escape_in_scaled_axis_rectangle_of_covers

end OMA.S_mo_286155.FixedApex
