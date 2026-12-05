import ObtuseBoundedFarMidheight

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic
open MirrorAffineBounds (Box)
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex

private def projectionWeight : ℚ := 1091/1200

private def boundedProjection (box : Box) : LeftProjection :=
  ⟨projectionWeight*box.xmax,1-projectionWeight*box.ymax⟩

private theorem left_projection_bound {k K x y : ℝ} {box : Box}
    (kPos : 0<k) (Klow : 1<K) (Khigh : K≤5)
    (xNonnegative : 0≤x) (yPos : 0<y)
    (within : box.contains x y) (boxHeight : (box.ymax:ℝ)≤3/5) :
    x+(1-y)*((-k)*K-x)/(K-y)<(boundedProjection box).expr.eval (-k) ∧
      -k<(boundedProjection box).expr.eval (-k) := by
  have yHigh := within.2.2.2.trans boxHeight
  have den : 0<K-y := by linarith only [Klow,yHigh]
  let w := (K-1)/(K-y)
  have wUpper : w<(projectionWeight:ℝ) := (div_lt_iff₀ den).mpr (by
    norm_num [projectionWeight]
    linarith only [Khigh,yHigh])
  have wPos : 0<(projectionWeight:ℝ) := by norm_num [projectionWeight]
  have originalPos : 0<x+k*y := add_pos_of_nonneg_of_pos xNonnegative (mul_pos kPos yPos)
  have toBox : x+k*y≤(box.xmax:ℝ)+k*(box.ymax:ℝ) :=
    add_le_add within.2.1 (mul_le_mul_of_nonneg_left within.2.2.2 kPos.le)
  have raised : w*(x+k*y)<(projectionWeight:ℝ)*((box.xmax:ℝ)+k*(box.ymax:ℝ)) :=
    (mul_lt_mul_of_pos_right wUpper originalPos).trans_le
      (mul_le_mul_of_nonneg_left toBox wPos.le)
  have projection : x+(1-y)*((-k)*K-x)/(K-y)= -k+w*(x+k*y) := by
    dsimp [w]
    field_simp [den.ne']
    ring
  have expression : (boundedProjection box).expr.eval (-k)=
      -k+(projectionWeight:ℝ)*((box.xmax:ℝ)+k*(box.ymax:ℝ)) := by
    simp only [boundedProjection,LeftProjection.expr,Expr.eval,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    ring
  rw [projection,expression]
  exact ⟨by linarith only [raised],by linarith only [mul_pos wPos (originalPos.trans_le toBox)]⟩

private def midheightBox (lo hi : ℚ) : Box := ⟨lo,hi,11/20,3/5⟩

private def PairCover (box : Box) (lo hi : ℚ) : Prop :=
  ∀ {k : ℝ}, (lo:ℝ)≤k → k≤(hi:ℝ) →
    ∃ input : Range, input.holds (-k) ∧ affineProjectionCheck box (boundedProjection box) 1 input 1 false=true

private theorem pair_strip {box : Box} {lo hi : ℚ}
    (certified : affineProjectionCheck box (boundedProjection box) 1 ⟨-hi,-lo⟩ 1 false=true) :
    PairCover box lo hi := by
  intro k klo khi
  exact ⟨⟨-hi,-lo⟩,by simpa [Range.holds] using And.intro (neg_le_neg khi) (neg_le_neg klo),certified⟩

private theorem join_pair_strips {box : Box} {lo mid hi : ℚ}
    (lower : PairCover box lo mid) (upper : PairCover box mid hi) : PairCover box lo hi := by
  intro k klo khi
  rcases le_total k (mid:ℝ) with below | above
  · exact lower klo below
  · exact upper above khi

private def lowerBox : Box := midheightBox (9/20) (57/100)
private def middleBox : Box := midheightBox (57/100) (237/400)
private def upperBox : Box := midheightBox (237/400) (3/5)

set_option maxHeartbeats 0 in
private theorem lower_cover : PairCover lowerBox (12083/8192) (7/4) :=
  join_pair_strips
    (join_pair_strips
      (pair_strip (hi := 6095/4096) (by decide +kernel))
      (pair_strip (hi := 3145/2048) (by decide +kernel)))
    (join_pair_strips
      (pair_strip (hi := 877/512) (by decide +kernel))
      (pair_strip (by decide +kernel)))

set_option maxHeartbeats 0 in
private theorem middle_cover : PairCover middleBox (12083/8192) (7/4) :=
  join_pair_strips
    (pair_strip (hi := 12251/8192) (by decide +kernel))
    (join_pair_strips
      (pair_strip (hi := 6433/4096) (by decide +kernel))
      (pair_strip (by decide +kernel)))

set_option maxHeartbeats 0 in
private theorem upper_cover : PairCover upperBox (12083/8192) (7/4) :=
  join_pair_strips
    (join_pair_strips
      (pair_strip (hi := 12155/8192) (by decide +kernel))
      (pair_strip (hi := 12417/8192) (by decide +kernel)))
    (join_pair_strips
      (pair_strip (hi := 6691/4096) (by decide +kernel))
      (pair_strip (by decide +kernel)))

private theorem fan_of_pair_cover {ms : Fin 4 → Mirror} {k q K x y : ℝ} {xmin xmax : ℚ}
    (geo : Layout ms (-k) q 1 K) (kLower : 59/40≤k) (kUpper : k≤7/4)
    (farBound : K≤5) (qUpper : q≤1) (wide : 1≤k*q)
    (cover : PairCover (midheightBox xmin xmax) (12083/8192) (7/4)) (xminPos : 0≤xmin)
    (within : (midheightBox xmin xmax).contains x y)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  have kPos : 0<k := (by norm_num : (0:ℝ)<59/40).trans_le kLower
  have xNonnegative : 0≤x := (by exact_mod_cast xminPos : (0:ℝ)≤xmin).trans within.1
  have yPos : 0<y := by
    have lo := within.2.2.1
    norm_num [midheightBox] at lo
    linarith only [lo]
  have yBelow : y<1 := by
    have hi := within.2.2.2
    norm_num [midheightBox] at hi
    linarith only [hi]
  obtain ⟨low,inside⟩ := left_projection_bound kPos geo.heights farBound
    xNonnegative yPos within (by norm_num [midheightBox])
  obtain ⟨input,tilt,check⟩ := cover (k := k) (by norm_num; linarith only [kLower])
    (by simpa using kUpper)
  exact box_fan_of_affine_projection_check geo kPos yPos yBelow left right
    (by simpa using qUpper) wide apex disjoint tilt within xminPos low inside check

private theorem fan_in_upper_right {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLower : 59/40≤k) (kUpper : k≤7/4)
    (farBound : K≤5) (qUpper : q≤1) (wide : 1≤k*q)
    (xLow : 9/20≤x) (xHigh : x≤3/5) (yLow : 11/20≤y) (yHigh : y≤3/5)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  by_cases lower : x≤57/100
  · apply fan_of_pair_cover geo kLower kUpper farBound qUpper wide lower_cover
      (by norm_num) _ left right apex disjoint
    simpa [midheightBox,Box.contains] using And.intro xLow (And.intro lower (And.intro yLow yHigh))
  have aboveLower : (57/100:ℝ)≤x := le_of_not_ge lower
  by_cases middle : x≤237/400
  · apply fan_of_pair_cover geo kLower kUpper farBound qUpper wide middle_cover
      (by norm_num) _ left right apex disjoint
    simpa [midheightBox,Box.contains] using And.intro aboveLower (And.intro middle (And.intro yLow yHigh))
  have aboveMiddle : (237/400:ℝ)≤x := le_of_not_ge middle
  apply fan_of_pair_cover geo kLower kUpper farBound qUpper wide upper_cover
    (by norm_num) _ left right apex disjoint
  simpa [midheightBox,Box.contains] using And.intro aboveMiddle (And.intro xHigh (And.intro yLow yHigh))

/-- If the far level is at most five times the near level, the full
    midheight band admits open escape intervals at every allowed slope. -/
theorem escape_in_midheight_band_with_far_height_le_five
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5)) (farBound : K≤5*H)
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
  have xLow : (9/20:ℝ)≤x/H := (le_div_iff₀ heightPos).mpr (by linarith only [xMin])
  have yLow : (11/20:ℝ)≤y/H := (le_div_iff₀ heightPos).mpr (by linarith only [yMin])
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  apply open_fan_scaled_of_normalized geo heightPos left right apex disjoint
  intro scene mapped l r corner separate
  exact fan_in_upper_right mapped kMin.le kMax.le ((div_le_iff₀ heightPos).mpr farBound)
    qUpper wide xLow xHigh yLow yHigh l r corner separate

#print axioms escape_in_midheight_band_with_far_height_le_five

end OMA.S_mo_286155.FixedApex
