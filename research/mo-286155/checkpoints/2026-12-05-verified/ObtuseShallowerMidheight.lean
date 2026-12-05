import ObtuseFarFiveMidheight

namespace OMA.S_mo_286155.FixedApex

open MirrorAffineBounds (Box)
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex

private def sourceBox : Box := ⟨9/20,21/40,11/20,3/5⟩

set_option maxHeartbeats 0 in
private theorem shallow_cover : ProjectionCover sourceBox (7/8) (12083/8192) (7/4) :=
  .join
    (.join
      (.join
        (.strip (hi := 12627/8192) (pairs := 0) (nearFirst := true) (by decide +kernel))
        (.strip (hi := 1621/1024) (pairs := 0) (nearFirst := true) (by decide +kernel)))
      (.join
        (.strip (hi := 6591/4096) (pairs := 0) (nearFirst := true) (by decide +kernel))
        (.strip (hi := 3329/2048) (pairs := 0) (nearFirst := true) (by decide +kernel))))
    (.join
      (.join
        (.strip (hi := 13401/8192) (pairs := 0) (nearFirst := true) (by decide +kernel))
        (.strip (hi := 13599/8192) (pairs := 1) (nearFirst := false) (by decide +kernel)))
      (.join
        (.strip (hi := 14299/8192) (pairs := 1) (nearFirst := false) (by decide +kernel))
        (.strip (pairs := 1) (nearFirst := false) (by decide +kernel))))

private theorem fan_in_shallow_right_box {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLower : 59/40≤k) (kUpper : k≤7/4)
    (qUpper : q≤7/8) (wide : 1≤k*q) (within : sourceBox.contains x y)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  obtain ⟨r,pairs,nearFirst,tilt,checked⟩ := shallow_cover.checked (k := k)
    (by norm_num; linarith only [kLower]) (by simpa [Rat.cast_div] using kUpper)
  have kPos : 0<k := (by norm_num : (0:ℝ)<59/40).trans_le kLower
  have yPos : 0<y := (by norm_num [sourceBox] : 0<(sourceBox.ymin:ℝ)).trans_le within.2.2.1
  have below : y<1 := within.2.2.2.trans_lt (by norm_num [sourceBox])
  exact box_fan_of_projection_check geo kPos yPos below left right
    (by simpa [Rat.cast_div] using qUpper) wide apex disjoint tilt within
    (by norm_num [sourceBox]) checked

/-- The entire midheight band has an escape interval at every left
    slope when the right slope is at most seven eighths or the far
    mirror is at most five times the height of the near mirror. -/
theorem escape_in_midheight_band_of_height_or_right_slope
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5)) (control : K≤5*H ∨ q≤7/8)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  rcases control with farShort | shallow
  · exact escape_in_midheight_band_with_far_height_le_five geo heightPos kPos qUpper wide
      yBounds farShort left right apex disjoint
  by_cases known : y≤11*H/20 ∨ x≤9*H/20 ∨ k≤59/40 ∨ 7/4≤k
  · exact escape_in_extended_midheight_band geo heightPos kPos qUpper wide yBounds known
      left right apex disjoint
  push Not at known
  obtain ⟨yMin,xMin,kMin,kMax⟩ := known
  have yPos : 0<y := by linarith only [heightPos,yBounds.1]
  have below : y<H := by linarith only [heightPos,yBounds.2]
  have yHigh : y/H≤(3/5:ℝ) := (div_le_iff₀ heightPos).mpr (by linarith only [yBounds.2])
  have xHigh : x/H≤(21/40:ℝ) := by
    have xBound := right.le.trans (mul_le_mul_of_nonneg_right shallow yPos.le)
    have yLimit := mul_le_mul_of_nonneg_left yBounds.2 (show (0:ℝ)≤7/8 by norm_num)
    exact (div_le_iff₀ heightPos).mpr (by linarith only [xBound,yLimit])
  have within : sourceBox.contains (x/H) (y/H) := by
    have xLow : (9/20:ℝ)≤x/H := (le_div_iff₀ heightPos).mpr (by linarith only [xMin])
    have yLow : (11/20:ℝ)≤y/H := (le_div_iff₀ heightPos).mpr (by linarith only [yMin])
    simpa [sourceBox,Box.contains] using And.intro xLow (And.intro xHigh (And.intro yLow yHigh))
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  apply open_fan_scaled_of_normalized geo heightPos left right apex disjoint
  intro scene mapped l r corner separate
  exact fan_in_shallow_right_box mapped kMin.le kMax.le shallow wide within l r corner separate

#print axioms escape_in_midheight_band_of_height_or_right_slope

end OMA.S_mo_286155.FixedApex
