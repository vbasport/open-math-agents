import ObtuseHalfTurnEscape

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions

/-- The opposing tilt limits the vertical component allowed at departure. -/
noncomputable def phaseForTilts (k q : ℝ) : ℝ :=
  min (k/8) (11*k/(10*q))

/-- The corresponding lower bound for the chord radius. -/
noncomputable def radiusForTilts (k q : ℝ) : ℝ :=
  (25/57)*phaseForTilts k q-2/5

private theorem phase_for_tilts_bounds {k q : ℝ} (large : 100≤k)
    (qLo : 1≤q) (qHi : q≤k/4) :
    4≤phaseForTilts k q ∧ phaseForTilts k q≤9*k/50 ∧
      q*phaseForTilts k q≤11*k/10 := by
  have qPos : 0<q := by linarith only [qLo]
  have denom : 0<(10:ℝ)*q := mul_pos (by norm_num) qPos
  unfold phaseForTilts
  refine ⟨le_min (by linarith only [large]) ?_, (min_le_left _ _).trans ?_,?_⟩
  · exact (le_div_iff₀ denom).mpr (by linarith only [qHi,large])
  · linarith only [large]
  · calc
      _ ≤ q*(11*k/(10*q)) := mul_le_mul_of_nonneg_left (min_le_right _ _) qPos.le
      _ = _ := by field_simp [qPos.ne']

private theorem radius_for_tilts_lower {k q : ℝ} (large : 100≤k)
    (qLo : 1≤q) (qHi : q≤k/4) :
    k/(20*q)≤radiusForTilts k q := by
  have kPos : 0<k := by linarith only [large]
  have qPos : 0<q := by linarith only [qLo]
  have denom : 0<(20:ℝ)*q := mul_pos (by norm_num) qPos
  unfold radiusForTilts phaseForTilts
  rcases le_or_gt (k/8) (11*k/(10*q)) with limited|capped
  · rw [min_eq_left limited]
    have estimate : k/(20*q)≤k/20 := (div_le_iff₀ denom).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left qLo kPos.le])
    linarith only [estimate,large]
  · rw [min_eq_right capped.le]
    have ratio : 4≤k/q := (le_div_iff₀ qPos).mpr (by linarith only [qHi])
    have h₁ : k/(20*q)=k/q/20 := by field_simp [qPos.ne']
    have h₂ : 11*k/(10*q)=11*(k/q)/10 := by field_simp [qPos.ne']
    rw [h₁,h₂]
    linarith only [ratio]

private theorem left_projection_formula (k K x y : ℝ) (denom : K-y≠0) :
    x+(1-y)*((-k)*K-x)/(K-y)= -k+(x+k*y)*((K-1)/(K-y)) := by
  field_simp [denom]
  ring

/-- The opposing tilt may grow with the left tilt. The projection
inequality is the condition required for the lower mirror coverage. -/
theorem escape_of_opposing_tilt_projection {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤k/4)
    (xBounds : x∈Set.Icc (0:ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (projection : x+(1-y)*((-k)*K-x)/(K-y)<radiusForTilts k q-k)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨phaseLo,phaseHi,limit⟩ := phase_for_tilts_bounds large qLo qHi
  have kPos : 0<k := by linarith only [large]
  have yDepth := mul_pos kPos yPos
  have rPos : 0<radiusForTilts k q := by unfold radiusForTilts; linarith only [phaseLo]
  have clearance : radiusForTilts k q*(57*k/25)<k*phaseForTilts k q-(17/20)*k-6 := by
    unfold radiusForTilts
    nlinarith only [large]
  have first : HalfTurnFirstLandingMarginAt k x y (phaseForTilts k q) := by
    have detPos : 0≤k*phaseForTilts k q+(37/20)*k := by
      exact add_nonneg (mul_nonneg kPos.le (by linarith only [phaseLo])) (by positivity)
    have estimate := mul_le_mul_of_nonneg_right east.le detPos
    have tilt := mul_le_mul_of_nonneg_left qHi (by norm_num : 0≤(37/20:ℝ))
    have combined : q*phaseForTilts k q+(37/20)*q≤(25/16)*k := by
      linarith only [tilt,limit]
    have scale := mul_le_mul_of_nonneg_right combined yDepth.le
    have strict := mul_lt_mul_of_pos_right (show (25/16)*k<(8/5)*k by linarith only [kPos]) yDepth
    unfold HalfTurnFirstLandingMarginAt
    nlinarith only [estimate,scale,strict]
  have firstNear := first_near_margin_of_height kPos large yPos.le phaseHi
    (by norm_num) (by norm_num)
  exact escape_of_half_turn_margins_for_tilts geo (by linarith only [large]) phaseLo phaseHi
    rPos clearance qLo (by linarith only [limit,kPos]) xBounds yPos under
    first firstNear projection east placement disjoint

/-- A simple sufficient relative gap bound with both tilt parameters
allowed to grow. -/
theorem escape_for_opposing_tilts_at_relative_gap {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤k/4) (short : K≤1+(1-y)/(22*q))
    (xBounds : x∈Set.Icc (0:ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have qPos : 0<q := by linarith only [qLo]
  have denom := sub_pos.mpr (under.trans geo.heights)
  have ratio : (K-1)/(K-y)≤1/(22*q) := by
    apply (div_le_iff₀ denom).mpr
    have product := mul_le_mul_of_nonneg_left
      (show 1-y≤K-y by linarith only [geo.heights])
      (show 0≤1/(22*q) by positivity)
    have gap : K-1≤(1/(22*q))*(1-y) := by
      rw [mul_comm, ← div_eq_mul_one_div]
      linarith only [short]
    exact gap.trans product
  have sourceBound : x+k*y≤57/10+k :=
    add_le_add xBounds.2 (by simpa using mul_le_mul_of_nonneg_left under.le kPos.le)
  have sourceNonneg : 0≤x+k*y := add_nonneg xBounds.1 (mul_nonneg kPos.le yPos.le)
  have estimate := (mul_le_mul_of_nonneg_left ratio sourceNonneg).trans
    (mul_le_mul_of_nonneg_right sourceBound (by positivity))
  have budget : (57/10+k)*(1/(22*q))<k/(20*q) := by
    have h₁ : (57/10+k)*(1/(22*q))=((57/10+k)/22)/q := by field_simp [qPos.ne']
    have h₂ : k/(20*q)=(k/20)/q := by field_simp [qPos.ne']
    rw [h₁,h₂]
    exact div_lt_div_of_pos_right (by linarith only [large]) qPos
  have projection : x+(1-y)*((-k)*K-x)/(K-y)<radiusForTilts k q-k := by
    rw [left_projection_formula k K x y denom.ne']
    have clear := (estimate.trans_lt budget).trans_le (radius_for_tilts_lower large qLo qHi)
    linarith only [clear]
  exact escape_of_opposing_tilt_projection geo large qLo qHi xBounds
    yPos under east placement projection disjoint

/-- A low source fits the lower mirror coverage for every upper level. -/
theorem escape_for_opposing_tilts_at_any_upper_height {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤k/4)
    (xLo : 0≤x) (yPos : 0<y)
    (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (lowSource : x+k*y≤radiusForTilts k q)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have qPos : 0<q := by linarith only [qLo]
  have yExtent : k*y≤radiusForTilts k q := by linarith only [lowSource,xLo]
  have phaseCap : phaseForTilts k q≤k/8 := min_le_left _ _
  have radiusCap : radiusForTilts k q<k := by
    unfold radiusForTilts
    linarith only [phaseCap,kPos]
  have under : y<1 := by
    apply lt_of_mul_lt_mul_left _ kPos.le
    simpa only [mul_one] using yExtent.trans_lt radiusCap
  have xHi : x≤57/10 := by
    have limit := (phase_for_tilts_bounds large qLo qHi).2.2
    have weighted : q*radiusForTilts k q≤(55/114)*k := by
      unfold radiusForTilts
      nlinarith only [limit,qLo]
    have bound := (mul_le_mul_of_nonneg_left east.le kPos.le).trans
      (show k*(q*y)≤(55/114)*k by
        nlinarith only [mul_le_mul_of_nonneg_left yExtent qPos.le,weighted])
    by_contra! outside
    nlinarith only [bound,mul_lt_mul_of_pos_left outside kPos,kPos]
  have denom := sub_pos.mpr (under.trans geo.heights)
  have ratio : (K-1)/(K-y)<1 := (div_lt_one denom).mpr (by linarith only [under])
  have sourcePos : 0<x+k*y := add_pos_of_nonneg_of_pos xLo (mul_pos kPos yPos)
  have clear := (mul_lt_mul_of_pos_left ratio sourcePos).trans_le
    (show (x+k*y)*1≤radiusForTilts k q by simpa only [mul_one] using lowSource)
  have projection : x+(1-y)*((-k)*K-x)/(K-y)<radiusForTilts k q-k := by
    rw [left_projection_formula k K x y denom.ne']
    linarith only [clear]
  exact escape_of_opposing_tilt_projection geo large qLo qHi ⟨xLo,xHi⟩
    yPos under east placement projection disjoint

#print axioms escape_of_opposing_tilt_projection
#print axioms escape_for_opposing_tilts_at_relative_gap
#print axioms escape_for_opposing_tilts_at_any_upper_height

end OMA.S_mo_286155.ObtuseHalfTurnEscape
