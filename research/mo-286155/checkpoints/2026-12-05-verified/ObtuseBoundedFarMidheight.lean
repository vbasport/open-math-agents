import ProjectedApexBox
import ObtuseUpperRightMidheightResult

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic
open MirrorAffineBounds (Box)
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex

private def sourceBox : Box := ⟨9/20,3/5,11/20,3/5⟩
private def boundary : LeftProjection := ⟨27/53,26/53⟩

private theorem left_bound {k K x y : ℝ} (kPos : 0<k) (Klow : 1<K) (Khigh : K≤3)
    (xPos : 0<x) (xHigh : x≤3/5) (yPos : 0<y) (yHigh : y≤3/5) :
    x+(1-y)*((-k)*K-x)/(K-y)<boundary.expr.eval (-k) := by
  have den : 0<K-y := by linarith only [Klow,yHigh]
  let w := (K-1)/(K-y)
  have wUpper : w<45/53 := (div_lt_iff₀ den).mpr
    (by linarith only [Khigh,yHigh])
  have sPos : 0<x+k*y := add_pos xPos (mul_pos kPos yPos)
  have bound : x+k*y≤3/5+k*(3/5) :=
    add_le_add xHigh (mul_le_mul_of_nonneg_left yHigh kPos.le)
  have raised : w*(x+k*y)<(45/53)*(3/5+k*(3/5)) :=
    (mul_lt_mul_of_pos_right wUpper sPos).trans_le
      (mul_le_mul_of_nonneg_left bound (by norm_num))
  have rewriteProjection : x+(1-y)*((-k)*K-x)/(K-y)= -k+w*(x+k*y) := by
    dsimp [w]
    field_simp [den.ne']
    ring
  rw [rewriteProjection]
  norm_num [boundary,LeftProjection.expr,Expr.eval]
  linarith only [raised]

set_option maxHeartbeats 0 in
private theorem first_strip :
    affineProjectionCheck sourceBox boundary 1 ⟨-(6835/4096),-(47/32)⟩ 1 false=true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem second_strip :
    affineProjectionCheck sourceBox boundary 1 ⟨-(7/4),-(6835/4096)⟩ 1 false=true := by
  decide +kernel

private theorem fan_in_bounded_far_box {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLower : 59/40≤k) (kUpper : k≤7/4)
    (farBound : K≤3) (qUpper : q≤1) (wide : 1≤k*q)
    (within : sourceBox.contains x y)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  have kPos : 0<k := (by norm_num : (0:ℝ)<59/40).trans_le kLower
  have xPos : 0<x := (by norm_num [sourceBox] : 0<(sourceBox.xmin:ℝ)).trans_le within.1
  have yPos : 0<y := (by norm_num [sourceBox] : 0<(sourceBox.ymin:ℝ)).trans_le within.2.2.1
  have xMax : x≤3/5 := by simpa [sourceBox] using within.2.1
  have yMax : y≤3/5 := by simpa [sourceBox] using within.2.2.2
  have yBelow : y<1 := yMax.trans_lt (by norm_num)
  have cut := left_bound kPos geo.heights farBound xPos xMax yPos yMax
  have fits : -k<boundary.expr.eval (-k) := by
    norm_num [boundary,LeftProjection.expr,Expr.eval]
    linarith only [kPos]
  by_cases first : k≤(6835/4096:ℝ)
  · have interval : Range.holds ⟨-(6835/4096),-(47/32)⟩ (-k) := by
      constructor <;> push_cast <;> linarith only [first,kLower]
    exact box_fan_of_affine_projection_check geo kPos yPos yBelow left right
      (by simpa using qUpper) wide apex disjoint interval within
      (by norm_num [sourceBox]) cut fits first_strip
  · have interval : Range.holds ⟨-(7/4),-(6835/4096)⟩ (-k) := by
      constructor <;> push_cast <;> linarith only [lt_of_not_ge first,kUpper]
    exact box_fan_of_affine_projection_check geo kPos yPos yBelow left right
      (by simpa using qUpper) wide apex disjoint interval within
      (by norm_num [sourceBox]) cut fits second_strip

/-- If the far level is at most three times the near level, the full
    midheight band admits open escape intervals at every allowed slope. -/
theorem escape_in_midheight_band_of_bounded_far
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5)) (farBound : K≤3*H)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  by_cases known : y≤11*H/20 ∨ x≤9*H/20 ∨ k≤59/40 ∨ 7/4≤k
  · exact escape_in_extended_midheight_band geo heightPos kPos qUpper wide yBounds known
      left right apex disjoint
  push Not at known
  obtain ⟨yMin,xMin,kMin,kMax⟩ := known
  have yPos : 0<y := by linarith only [heightPos,yBounds.1]
  have below : y<H := by linarith only [heightPos,yBounds.2]
  have yHigh : y/H≤(3/5:ℝ) := (div_le_iff₀ heightPos).mpr (by linarith only [yBounds.2])
  have xHigh : x/H≤(3/5:ℝ) := by
    have xLessY : x<y :=
      right.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right qUpper yPos.le)
    exact (div_le_div_of_nonneg_right xLessY.le heightPos.le).trans yHigh
  have within : sourceBox.contains (x/H) (y/H) := by
    have xLow : (9/20:ℝ)≤x/H := (le_div_iff₀ heightPos).mpr (by linarith only [xMin])
    have yLow : (11/20:ℝ)≤y/H := (le_div_iff₀ heightPos).mpr (by linarith only [yMin])
    simpa [sourceBox,Box.contains] using And.intro xLow (And.intro xHigh (And.intro yLow yHigh))
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  apply open_fan_scaled_of_normalized geo heightPos left right apex disjoint
  intro scene mapped l r corner separate
  exact fan_in_bounded_far_box mapped kMin.le kMax.le ((div_le_iff₀ heightPos).mpr farBound)
    qUpper wide within l r corner separate

#print axioms escape_in_midheight_band_of_bounded_far

end OMA.S_mo_286155.FixedApex
