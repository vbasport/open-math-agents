import ObtuseOpposingTilts

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions

private theorem departure_for_balanced_tilts {k q : ℝ} {z : Point} {m : Mirror}
    (large : 100≤k) (qLo : 1≤q) (qHi : q≤(107/100)*k) (line : side m (-k) 0)
    (west : -(k+6)≤z.1) (east : z.1≤-19*k/20)
    (south : 6/5+3/20≤z.2) (north : z.2≤6/5+14/5) :
    let w := reflected m (k-z.1,-(1+z.2))
    q*|w.2|<w.1 := by
  dsimp only
  let w := reflected m (k-z.1,-(1+z.2))
  have kPos : 0<k := by linarith only [large]
  have qPos : 0≤q := by linarith only [qLo]
  obtain ⟨forward,upward,downward⟩ := near_half_turn_signed_departure_bounds
    (by linarith only [large]) line west east (by norm_num : (1:ℝ)≤6/5) south north
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have sine : pairSin k≤1/50 := (div_le_iff₀ (AcuteCapRates.denom_pos k)).mpr (by
    nlinarith only [growth])
  have vertical : |w.2|≤9/5 := abs_le.mpr ⟨by linarith only [downward,sine],
    by linarith only [upward]⟩
  have velocity := (mul_le_mul_of_nonneg_left vertical qPos).trans
    (mul_le_mul_of_nonneg_right qHi (by norm_num))
  change q*|w.2|<w.1
  linarith only [velocity,forward,kPos]

/-- Including equal tilt magnitudes, the low target phase gives an
escape whenever the source and projection satisfy the landing bounds. -/
theorem escape_of_balanced_tilt_projection_in_wedge {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤(107/100)*k)
    (xBounds : x∈Set.Icc (-(1/16):ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (central : x≤(13/25)*k*y) (west : (-k)*y<x) (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (0≤x ∧ (q*q-1)*y≤2*q*x))
    (projection : x+(1-y)*((-k)*K-x)/(K-y)<1/8-k)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have first : HalfTurnFirstLandingMarginAt k x y (6/5) := by
    have estimate := mul_le_mul_of_nonneg_right central (show 0≤k*(6/5)+(37/20)*k by positivity)
    have strict := mul_pos (mul_pos kPos kPos) yPos
    unfold HalfTurnFirstLandingMarginAt
    nlinarith only [estimate,strict]
  have firstNear := first_near_margin_of_height kPos large yPos.le
    (show (6/5:ℝ)≤9*k/50 by linarith only [large]) (by norm_num) (by norm_num)
  exact escape_of_half_turn_margins_in_wedge geo (by linarith only [large])
    (by linarith only [large]) (by linarith only [large]) (by norm_num)
    (by linarith only [large]) qLo
    (fun _ => departure_for_balanced_tilts large qLo qHi geo.left)
    xBounds yPos under first firstNear projection west east placement disjoint

theorem escape_of_balanced_tilt_projection {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤k)
    (xBounds : x∈Set.Icc (0:ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (central : x≤(13/25)*k*y) (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (projection : x+(1-y)*((-k)*K-x)/(K-y)<1/8-k)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have west : (-k)*y<x := by
    have left := mul_neg_of_neg_of_pos (show -k<0 by linarith only [large]) yPos
    linarith only [left,xBounds.1]
  exact escape_of_balanced_tilt_projection_in_wedge geo large qLo (by linarith only [qHi,large])
    ⟨by linarith only [xBounds.1],xBounds.2⟩ yPos under central west east
    (placement.imp id (fun h => ⟨xBounds.1,h⟩)) projection disjoint

private theorem left_projection_formula (k K x y : ℝ) (denom : K-y≠0) :
    x+(1-y)*((-k)*K-x)/(K-y)= -k+(x+k*y)*((K-1)/(K-y)) := by
  field_simp [denom]
  ring

/-- A sufficient gap bound that still permits the two tilt magnitudes
to be equal. -/
theorem escape_for_balanced_tilts_at_relative_gap {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤k) (short : K≤1+(1-y)/(10*k))
    (xBounds : x∈Set.Icc (0:ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (central : x≤(13/25)*k*y) (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have denom := sub_pos.mpr (under.trans geo.heights)
  have ratio : (K-1)/(K-y)≤1/(10*k) := by
    apply (div_le_iff₀ denom).mpr
    have product := mul_le_mul_of_nonneg_left
      (show 1-y≤K-y by linarith only [geo.heights]) (show 0≤1/(10*k) by positivity)
    have gap : K-1≤(1/(10*k))*(1-y) := by
      rw [mul_comm,←div_eq_mul_one_div]
      linarith only [short]
    exact gap.trans product
  have sourceBound : x+k*y≤57/10+k :=
    add_le_add xBounds.2 (by simpa using mul_le_mul_of_nonneg_left under.le kPos.le)
  have sourceNonneg : 0≤x+k*y := add_nonneg xBounds.1 (mul_nonneg kPos.le yPos.le)
  have estimate := (mul_le_mul_of_nonneg_left ratio sourceNonneg).trans
    (mul_le_mul_of_nonneg_right sourceBound (by positivity))
  have budget : (57/10+k)*(1/(10*k))<1/8 := by
    rw [←div_eq_mul_one_div]
    exact (div_lt_iff₀ (mul_pos (by norm_num) kPos)).mpr (by linarith only [large])
  have projection : x+(1-y)*((-k)*K-x)/(K-y)<1/8-k := by
    rw [left_projection_formula k K x y denom.ne']
    linarith only [estimate.trans_lt budget]
  exact escape_of_balanced_tilt_projection geo large qLo qHi xBounds yPos under
    central east placement projection disjoint

/-- Enough source clearance removes the upper-height bound even
when the two tilted line magnitudes are equal. -/
theorem escape_for_balanced_tilts_at_any_upper_height {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤k) (xLo : 0≤x) (yPos : 0<y)
    (central : x≤(13/25)*k*y) (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (lowSource : x+k*y≤1/8)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have xHi : x≤57/10 := by linarith only [lowSource,mul_pos kPos yPos]
  have under : y<1 := by
    apply lt_of_mul_lt_mul_left _ kPos.le
    rw [mul_one]
    linarith only [lowSource,large,xLo]
  have denom := sub_pos.mpr (under.trans geo.heights)
  have ratio : (K-1)/(K-y)<1 := (div_lt_one denom).mpr (by linarith only [under])
  have clear := (mul_lt_mul_of_pos_left ratio (add_pos_of_nonneg_of_pos xLo (mul_pos kPos yPos))).trans_le
    (show (x+k*y)*1≤(1/8:ℝ) by simpa only [mul_one] using lowSource)
  have projection : x+(1-y)*((-k)*K-x)/(K-y)<1/8-k := by
    rw [left_projection_formula k K x y denom.ne']
    linarith only [clear]
  exact escape_of_balanced_tilt_projection geo large qLo qHi ⟨xLo,xHi⟩ yPos under
    central east placement projection disjoint

#print axioms escape_of_balanced_tilt_projection_in_wedge
#print axioms escape_of_balanced_tilt_projection
#print axioms escape_for_balanced_tilts_at_relative_gap
#print axioms escape_for_balanced_tilts_at_any_upper_height

end OMA.S_mo_286155.ObtuseHalfTurnEscape
