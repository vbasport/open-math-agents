import ObtuseHalfTurnEscape

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions

private noncomputable def phaseFromHeight (k y : ℝ) : ℝ :=
  min (k*y/5) (9*k/50)

private noncomputable def radiusForPhase (phase : ℝ) : ℝ := (25/57)*phase-2/5

private theorem projection_of_deep_source {k x y K : ℝ} (large : 100≤k)
    (depth : 25≤k*y) (xLo : 0≤x) (xHi : x≤57/10) (yPos : 0<y) (under : y<1)
    (levels : 1<K) (short : K≤1+y*(1-y)/14) :
    x+(1-y)*((-k)*K-x)/(K-y)<radiusForPhase (phaseFromHeight k y)-k := by
  have kPos : 0<k := by linarith only [large]
  have denom : 0<K-y := sub_pos.mpr (under.trans levels)
  have proj : x+(1-y)*((-k)*K-x)/(K-y)= -k+(x+k*y)*((K-1)/(K-y)) := by
    field_simp [denom.ne']
    ring
  have sourceHi : x+k*y≤57/10+k*y := add_le_add xHi le_rfl
  have sourceLo : 0≤x+k*y := add_nonneg xLo (mul_nonneg kPos.le yPos.le)
  have ratio : (K-1)/(K-y)≤y/14 := by
    apply (div_le_iff₀ denom).mpr
    have product := mul_le_mul_of_nonneg_left (by linarith only [levels] : 1-y≤K-y)
      (show 0≤y/14 by linarith only [yPos])
    nlinarith only [product,short]
  rw [proj]
  unfold radiusForPhase phaseFromHeight
  rcases le_or_gt (k*y/5) (9*k/50) with scaled|capped
  · rw [min_eq_left scaled]
    have yUpper : y≤9/10 := by
      by_contra! tooHigh
      nlinarith only [scaled,mul_pos kPos (sub_pos.mpr tooHigh)]
    rcases le_or_gt y (1/2:ℝ) with shallow|deep
    · have ratioCap : (K-1)/(K-y)≤1/28 := ratio.trans (by linarith only [shallow])
      have estimate := (mul_le_mul_of_nonneg_left ratioCap sourceLo).trans
        (mul_le_mul_of_nonneg_right sourceHi (by norm_num))
      linarith only [estimate,depth]
    · have depthDeep : 50≤k*y := by
        have bound := mul_le_mul_of_nonneg_left deep.le kPos.le
        linarith only [bound,large]
      have ratioCap : (K-1)/(K-y)≤9/140 := ratio.trans (by linarith only [yUpper])
      have estimate := (mul_le_mul_of_nonneg_left ratioCap sourceLo).trans
        (mul_le_mul_of_nonneg_right sourceHi (by norm_num))
      linarith only [estimate,depthDeep]
  · rw [min_eq_right capped.le]
    have ratioCap : (K-1)/(K-y)≤1/15 := by
      apply (div_le_iff₀ denom).mpr
      have product := mul_le_mul_of_nonneg_right under.le (sub_nonneg.mpr under.le)
      nlinarith only [short,product]
    have fullSource : 57/10+k*y≤57/10+k := by
      simpa only [mul_one] using add_le_add (le_rfl : (57/10:ℝ)≤57/10) (mul_le_mul_of_nonneg_left under.le kPos.le)
    have estimate := (mul_le_mul_of_nonneg_left ratioCap sourceLo).trans
      (mul_le_mul_of_nonneg_right (sourceHi.trans fullSource) (by norm_num))
    linarith only [estimate,large]

private noncomputable def phaseForSource (k y : ℝ) : ℝ :=
  max 4 (phaseFromHeight k y)

private theorem projection_of_height_gap {k x y K : ℝ} (large : 100≤k)
    (xLo : 0≤x) (xHi : x≤57/10) (yPos : 0<y) (under : y<1)
    (levels : 1<K) (short : K≤1+y*(1-y)/14) :
    x+(1-y)*((-k)*K-x)/(K-y)<radiusForPhase (phaseForSource k y)-k := by
  rcases le_or_gt (25:ℝ) (k*y) with deep|shallow
  · refine (projection_of_deep_source large deep xLo xHi yPos under levels short).trans_le ?_
    have phase : phaseFromHeight k y≤phaseForSource k y := le_max_right _ _
    unfold radiusForPhase
    have bound := mul_le_mul_of_nonneg_left phase (by norm_num : 0≤(25/57:ℝ))
    linarith only [bound]
  have kPos : 0<k := by linarith only [large]
  have denom : 0<K-y := sub_pos.mpr (under.trans levels)
  have proj : x+(1-y)*((-k)*K-x)/(K-y)= -k+(x+k*y)*((K-1)/(K-y)) := by
    field_simp [denom.ne']
    ring
  have yHi : y≤1/4 := by
    have bound := mul_le_mul_of_nonneg_right large yPos.le
    linarith only [shallow,bound]
  have ratio : (K-1)/(K-y)≤1/56 := by
    apply (div_le_iff₀ denom).mpr
    have product := mul_le_mul_of_nonneg_right yHi (sub_nonneg.mpr under.le)
    linarith only [short,product,levels]
  have cap : x+k*y≤307/10 := by linarith only [xHi,shallow]
  have nonneg : 0≤x+k*y := add_nonneg xLo (mul_nonneg kPos.le yPos.le)
  have bound := (mul_le_mul_of_nonneg_left ratio nonneg).trans
    (mul_le_mul_of_nonneg_right cap (by norm_num))
  have phase : 4≤phaseForSource k y := le_max_left _ _
  rw [proj]
  unfold radiusForPhase
  linarith only [bound,phase]

/-- The rotation count adapts to the source height, so sources much
farther below the lower mirror can use the same escape construction. -/
theorem escape_for_large_left_tilts_with_height_adaptive_phase {ms : Fin 4 → Mirror}
    {k q K x y : ℝ} (geo : Layout ms (-k) q 1 K) (large : 100≤k) (yPos : 0<y)
    (qLo : (1:ℝ)≤q) (qHi : q≤107/10) (short : K≤1+y*(1-y)/14)
    (xBounds : x∈Set.Icc (0:ℝ) (57/10)) (under : y<1)
    (east : x<q*y) (rightMargin : (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let phase := phaseForSource k y
  let radius := radiusForPhase phase
  have kPos : 0<k := by linarith only [large]
  have phaseLow : 4≤phase := le_max_left _ _
  have phaseHigh : phase≤9*k/50 :=
    max_le (by linarith only [large]) (min_le_right _ _)
  have rPos : 0<radius := by
    dsimp only [radius,radiusForPhase]
    linarith only [phaseLow]
  have clearance : radius*(57*k/25)<k*phase-(17/20)*k-6 := by
    dsimp only [radius,radiusForPhase]
    nlinarith only [large]
  have first : HalfTurnFirstLandingMarginAt k x y phase := by
    rcases le_or_gt (25:ℝ) (k*y) with deep|shallow
    · have close : 4≤phaseFromHeight k y := le_min (by linarith only [deep]) (by linarith only [large])
      have upper : phase≤k*y/5 := by
        dsimp only [phase,phaseForSource]
        rw [max_eq_right close]
        exact min_le_left _ _
      have product := mul_le_mul_of_nonneg_left upper kPos.le
      have space := mul_le_mul_of_nonneg_left deep kPos.le
      have conservative : HalfTurnFirstLandingMarginAt k (57/10) y phase := by
        unfold HalfTurnFirstLandingMarginAt
        nlinarith only [product,space,kPos]
      exact first_landing_margin_mono xBounds.2 kPos.le (by linarith only [phaseLow]) conservative
    · have cap : phase≤5 := max_le (by norm_num) ((min_le_left _ _).trans (by linarith only [shallow]))
      have xHi : x≤(107/10)*y :=
        east.le.trans (mul_le_mul_of_nonneg_right qHi yPos.le)
      have rate : k*phase+(37/20)*k≤(137/20)*k := by
        nlinarith only [mul_le_mul_of_nonneg_left cap kPos.le]
      have xNonneg : 0≤x := xBounds.1
      have estimate := (mul_le_mul_of_nonneg_left rate xNonneg).trans
        (mul_le_mul_of_nonneg_right xHi (by linarith only [kPos]))
      have wide := mul_le_mul_of_nonneg_right large (mul_nonneg kPos.le yPos.le)
      unfold HalfTurnFirstLandingMarginAt
      nlinarith only [estimate,wide,mul_pos kPos yPos]
  have firstNear := first_near_margin_of_height kPos large yPos.le phaseHigh
    (by norm_num) (by norm_num)
  have lower := projection_of_height_gap large xBounds.1 xBounds.2 yPos under geo.heights short
  exact escape_of_half_turn_margins_at_phase geo (by linarith only [large])
    phaseLow phaseHigh rPos clearance qLo qHi
    xBounds yPos under first firstNear lower east rightMargin disjoint

#print axioms escape_for_large_left_tilts_with_height_adaptive_phase

end OMA.S_mo_286155.ObtuseHalfTurnEscape
