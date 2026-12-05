import ObtuseBalancedApexPlacement

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions

/-- The target for the vertical coordinate of the final unfolded
source, adjusted for the size of one rotation step. -/
noncomputable def tiltTarget (k : ℝ) : ℝ := 29/20+6/k

theorem tilt_target_le {k : ℝ} {base : ℝ} (hBase : 0<base) (large : base≤k) :
    tiltTarget k≤29/20+6/base := by
  unfold tiltTarget
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hBase large)

private theorem tilt_target_mul {k : ℝ} (kPos : 0<k) :
    k*tiltTarget k=(29/20)*k+6 := by
  unfold tiltTarget
  field_simp [kPos.ne']

private theorem departure_at_tilt_target {k q : ℝ} {z : Point} {m : Mirror}
    (large : 24≤k) (qLo : 1≤q) (outward : q*tiltTarget k<(3861/2000)*k) (line : side m (-k) 0)
    (west : -(k+6)≤z.1) (east : z.1≤-19*k/20)
    (south : tiltTarget k+3/20≤z.2) (north : z.2≤tiltTarget k+14/5) :
    let w := reflected m (k-z.1,-(1+z.2))
    q*|w.2|<w.1 := by
  dsimp only
  let w := reflected m (k-z.1,-(1+z.2))
  have kPos : 0<k := by linarith only [large]
  have nonneg : 0≤6/k := div_nonneg (by norm_num) kPos.le
  obtain ⟨horizontal,upper,lower⟩ := near_half_turn_signed_departure_bounds
    large line west east
    (by unfold tiltTarget; linarith only [nonneg]) south north
  have sine : pairSin k≤2/k := by
    apply (le_div_iff₀ kPos).mpr
    unfold pairSin
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (AcuteCapRates.denom_pos k)).mpr (by nlinarith)
  have loss : 6*pairSin k≤2*(6/k) := by
    have estimate := mul_le_mul_of_nonneg_left sine (by norm_num : (0:ℝ)≤6)
    have equality : (6:ℝ)*(2/k)=2*(6/k) := by ring
    simpa only [equality] using estimate
  have inverse : (6:ℝ)/k≤1/4 := (div_le_iff₀ kPos).mpr (by linarith only [large])
  have vertical : |w.2|≤tiltTarget k := by
    apply abs_le.mpr
    refine ⟨?_,upper⟩
    unfold tiltTarget at lower ⊢
    linarith only [lower,loss,inverse]
  exact ((mul_le_mul_of_nonneg_left vertical (by linarith only [qLo])).trans_lt outward).trans_le horizontal

private theorem tilt_target_le_seventeen_tenths {k : ℝ} (large : 24≤k) :
    tiltTarget k≤17/10 := by
  have bound := tilt_target_le (show (0:ℝ)<24 by norm_num) large
  linarith only [bound]

private theorem tilt_target_le_eight_fifths {k : ℝ} (large : 40≤k) :
    tiltTarget k≤8/5 := by
  have bound := tilt_target_le (show (0:ℝ)<40 by norm_num) large
  linarith only [bound]

private theorem tilt_target_margins {k radius : ℝ} (kLarge : 24≤k) (small : radius<5/19) :
    k+6≤k*tiltTarget k ∧ tiltTarget k≤9*k/50 ∧
      radius*(57*k/25)<k*tiltTarget k-(17/20)*k-6 := by
  have kPos : 0<k := by linarith only [kLarge]
  have targetCap := tilt_target_le_seventeen_tenths kLarge
  have phaseHi : tiltTarget k≤9*k/50 := by linarith only [targetCap,kLarge]
  have phaseEquation := tilt_target_mul kPos
  have sector : k+6≤k*tiltTarget k := by linarith only [phaseEquation,kLarge]
  have clearance : radius*(57*k/25)<k*tiltTarget k-(17/20)*k-6 := by
    have bound := mul_lt_mul_of_pos_right small kPos
    linarith only [phaseEquation,bound]
  exact ⟨sector,phaseHi,clearance⟩

private theorem escape_at_tilt_target_in_wedge {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 40≤k) (qLarge : 40≤q)
    (outward : q*tiltTarget k<(3861/2000)*k)
    (xBounds : x∈Set.Icc (-(1/16):ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (center : x≤(9/20)*k*y) (west : (-k)*y<x) (east : x<q*y)
    (projection : x+(1-y)*((-k)*K-x)/(K-y)<1/5-k)
    (missing : (0,0)∉(ms 1).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [kLarge]
  have qLo : 1≤q := by linarith only [qLarge]
  obtain ⟨sector,phaseHi,clearance⟩ := tilt_target_margins (by linarith only [kLarge] : 24≤k) (by norm_num : (1/5:ℝ)<5/19)
  have targetCap := tilt_target_le_eight_fifths kLarge
  have targetPos : 0≤tiltTarget k := by unfold tiltTarget; positivity
  have first : HalfTurnFirstLandingMarginAt k x y (tiltTarget k) := by
    have detPos : 0≤k*tiltTarget k+(37/20)*k :=
      add_nonneg (mul_nonneg kPos.le targetPos) (by positivity)
    have cap : k*tiltTarget k+(37/20)*k≤(69/20)*k := by
      nlinarith only [mul_le_mul_of_nonneg_left targetCap kPos.le]
    have estimate := (mul_le_mul_of_nonneg_right center detPos).trans
      (mul_le_mul_of_nonneg_left cap (by positivity))
    have strict := mul_pos (mul_pos kPos kPos) yPos
    unfold HalfTurnFirstLandingMarginAt
    nlinarith only [estimate,strict]
  have firstNear := first_near_margin_of_height kPos kLarge yPos.le phaseHi
    (by norm_num) (by norm_num)
  exact escape_of_half_turn_margins_in_wedge geo (by linarith only [kLarge])
    sector phaseHi (by norm_num) clearance qLo
    (fun _ => departure_at_tilt_target (by linarith only [kLarge]) qLo outward geo.left)
    xBounds yPos under first firstNear projection west east (.inl missing) disjoint

private theorem escape_when_right_apex_missing_at_tilt_target {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 40≤k) (qLarge : 40≤q)
    (outward : q*tiltTarget k<(3861/2000)*k)
    (yPos : 0<y) (central : |x|≤(9/20)*(min k q)*y)
    (low : |x|+(max k q)*y≤1/5) (missing : (0,0)∉(ms 1).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_low_source_projection geo (by linarith only [kLarge])
    (by linarith only [qLarge]) yPos (by norm_num) (by norm_num)
    (by linarith only [kLarge]) (by norm_num) central low
  intro xBounds under center west east projection
  exact escape_at_tilt_target_in_wedge geo kLarge qLarge outward xBounds yPos under
    center west east projection missing disjoint

/-- Choosing the rotation target using the tilt allows either
orientation and every apex placement. -/
theorem escape_for_comparable_tilts_at_adaptive_phase {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 40≤k) (qLarge : 40≤q)
    (leftOutward : k*tiltTarget q<(3861/2000)*q) (rightOutward : q*tiltTarget k<(3861/2000)*k)
    (yPos : 0<y) (central : |x|≤(9/20)*(min k q)*y) (low : |x|+(max k q)*y≤1/5)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_by_choosing_apex_orientation geo disjoint
  · exact fun missing => escape_when_right_apex_missing_at_tilt_target geo kLarge qLarge
      rightOutward yPos central low missing disjoint
  · intro scene mapped missing apart
    exact escape_when_right_apex_missing_at_tilt_target mapped (x := -x) qLarge kLarge
      leftOutward yPos (by simpa only [abs_neg,min_comm q k] using central)
      (by simpa only [abs_neg,max_comm q k] using low) missing apart

private theorem outward_of_ratio {k q : ℝ} (large : 40≤k) (qPos : 0≤q)
    (ratio : q≤(6/5)*k) : q*tiltTarget k<(3861/2000)*k := by
  have cap := tilt_target_le_eight_fifths large
  have bound := (mul_le_mul_of_nonneg_left cap qPos).trans
    (mul_le_mul_of_nonneg_right ratio (by norm_num))
  linarith only [bound,large]

/-- A simple uniform ratio bound also survives normalization. -/
theorem escape_for_comparable_tilts_at_adaptive_phase_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (kLarge : 40≤k) (qLarge : 40≤q) (leftRatio : k≤(6/5)*q) (rightRatio : q≤(6/5)*k)
    (yPos : 0<y) (central : |x|≤(9/20)*(min k q)*y) (low : |x|+(max k q)*y≤H/5)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo hPos
  intro scene mapped
  have center : |x/H|≤(9/20)*(min k q)*(y/H) := by
    rw [abs_div,abs_of_pos hPos,←mul_div_assoc]
    exact div_le_div_of_nonneg_right central hPos.le
  have source : |x/H|+(max k q)*(y/H)≤1/5 := by
    rw [abs_div,abs_of_pos hPos,←mul_div_assoc,←add_div]
    exact (div_le_iff₀ hPos).mpr (by linarith only [low])
  exact escape_for_comparable_tilts_at_adaptive_phase mapped kLarge qLarge
    (outward_of_ratio qLarge (by linarith only [kLarge]) leftRatio)
    (outward_of_ratio kLarge (by linarith only [qLarge]) rightRatio)
    (div_pos yPos hPos) center source
    (fun i j distinct => (MirrorFrame.map_disjoint (normalizationFrame H hPos) _ _).mpr (disjoint i j distinct))

/-- When the right mirror misses the apex in its relative interior,
the left and right far corner projections have different clearance requirements. -/
theorem escape_with_small_left_corner_projection_at_phase {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 24≤k) (qLo : 1≤q)
    (outward : q*tiltTarget k<(3861/2000)*k)
    (yPos : 0<y) (under : y<1) (strip : |x|≤1)
    (lateral : |x|≤3/4 ∨ 28≤k) (west : (-k)*y<x) (east : x<q*y)
    (leftProjection : (x+k*y)*((K-1)/(K-y))<5/19)
    (rightProjection : (q*y-x)*((K-1)/(K-y))<q+1/3)
    (missing : (0,0)∉(ms 1).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have qPos : 0<q := by linarith only [qLo]
  have xLo : -1≤x := by linarith only [strip,neg_le_abs x]
  have xHi : x≤1 := (le_abs_self x).trans strip
  have denom := sub_pos.mpr (under.trans geo.heights)
  let loss := (x+k*y)*((K-1)/(K-y))
  have lossNonneg : 0≤loss := mul_nonneg
    (by linarith only [west]) (div_nonneg (sub_nonneg.mpr geo.heights.le) denom.le)
  let radius : ℝ := (loss+5/19)/2
  have lossLt : loss<5/19 := leftProjection
  have rPos : 0<radius := by dsimp [radius]; linarith only [lossNonneg]
  have rCap : radius<5/19 := by dsimp [radius]; linarith only [lossLt]
  have lower : x+(1-y)*((-k)*K-x)/(K-y)<radius-k := by
    have eq : x+(1-y)*((-k)*K-x)/(K-y)= -k+(x+k*y)*((K-1)/(K-y)) := by
      field_simp [denom.ne']
      ring
    rw [eq]
    change -k+loss<radius-k
    dsimp [radius]
    linarith only [lossLt]
  have upper : (-1/3:ℝ)<x+(1-y)*(q*K-x)/(K-y) := by
    have eq : x+(1-y)*(q*K-x)/(K-y)=q-(q*y-x)*((K-1)/(K-y)) := by
      field_simp [denom.ne']
      ring
    rw [eq]
    linarith only [rightProjection]
  obtain ⟨sector,phaseHi,clearance⟩ := tilt_target_margins large rCap
  have targetCap := tilt_target_le_seventeen_tenths large
  have targetPos : 0≤tiltTarget k := by unfold tiltTarget; positivity
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have radial : (19*k/20)^2+(tiltTarget k+14/5)^2≤(k+x)^2 := by
    have phaseSq := mul_nonneg (show 0≤9/2-(tiltTarget k+14/5) by linarith only [targetCap])
      (show 0≤9/2+(tiltTarget k+14/5) by linarith only [targetPos])
    rcases lateral with narrow | steeper
    · have xNear : -(3/4:ℝ)≤x := by linarith only [narrow,neg_le_abs x]
      have srcSq := mul_nonneg (show 0≤x+3/4 by linarith only [xNear])
        (show 0≤2*k+x-3/4 by linarith only [xNear,large])
      nlinarith only [phaseSq,srcSq,growth,large]
    · have srcSq := mul_nonneg (show 0≤x+1 by linarith only [xLo])
        (show 0≤2*k+x-1 by linarith only [xLo,large])
      have more := mul_nonneg kPos.le (sub_nonneg.mpr steeper)
      nlinarith only [phaseSq,srcSq,more,steeper]
  have firstNear : HalfTurnFirstNearMarginAtHeight k (tiltTarget k) (y+9/10) := by
    have cap := mul_le_mul_of_nonneg_left targetCap kPos.le
    have height := mul_nonneg (mul_nonneg kPos.le kPos.le) yPos.le
    unfold HalfTurnFirstNearMarginAtHeight
    nlinarith only [height,cap,growth,large]
  have coefficientPos : 0<tiltTarget k-1/20 := by
    unfold tiltTarget
    have positive : 0≤6/k := div_nonneg (by norm_num) kPos.le
    linarith only [positive]
  have smaller : tiltTarget k-1/20≤(33/34)*tiltTarget k := by
    linarith only [targetCap]
  have estimate := mul_le_mul_of_nonneg_left smaller qPos.le
  have forward := mul_lt_mul_of_pos_left outward (by norm_num : (0:ℝ)<33/34)
  have qBound : q*(tiltTarget k-1/20)<(19/10)*k := by
    nlinarith only [estimate,forward,kPos]
  have right : (tiltTarget k-1/20)*x<(19/10)*k*y := by
    have eastScaled := mul_lt_mul_of_pos_left east coefficientPos
    have cap := mul_lt_mul_of_pos_right qBound yPos
    nlinarith only [eastScaled,cap]
  have first := first_landing_certificate_of_phase large yPos under (fun _ => right)
  have route := near_half_turn_crossings_of_first_landing_certificate large sector phaseHi
    rPos.le clearance xLo (by linarith only [xHi])
    (by linarith only [west]) yPos under first radial
    (by linarith only [yPos]) (first_rotated_source_height_wide large xLo
      (by linarith only [xHi]) yPos under) firstNear
  exact escape_of_half_turn_crossings_in_wedge geo large rPos qLo
    (fun _ => departure_at_tilt_target large qLo outward geo.left)
    yPos under lower upper west east (.inl missing) route disjoint

theorem escape_with_small_left_corner_projection {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 40≤k) (qLarge : 40≤q) (ratio : q≤(6/5)*k)
    (yPos : 0<y) (under : y<1) (strip : |x|≤1)
    (west : (-k)*y<x) (east : x<q*y)
    (leftProjection : (x+k*y)*((K-1)/(K-y))<5/19)
    (rightProjection : (q*y-x)*((K-1)/(K-y))<q+1/3)
    (missing : (0,0)∉(ms 1).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact escape_with_small_left_corner_projection_at_phase geo (by linarith only [kLarge])
    (by linarith only [qLarge]) (outward_of_ratio kLarge (by linarith only [qLarge]) ratio)
    yPos under strip (.inr (by linarith only [kLarge])) west east
    leftProjection rightProjection missing disjoint

/-- The larger of the two projection losses bounds the entrance
clearance in either orientation of the same layout. -/
theorem escape_with_small_corner_projections_at_phase {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 24≤k) (qLarge : 24≤q)
    (leftOutward : k*tiltTarget q<(3861/2000)*q)
    (rightOutward : q*tiltTarget k<(3861/2000)*k)
    (yPos : 0<y) (under : y<1) (strip : |x|≤1)
    (lateral : |x|≤3/4 ∨ (28≤k ∧ 28≤q)) (west : (-k)*y<x) (east : x<q*y)
    (leftProjection : (x+k*y)*((K-1)/(K-y))<5/19)
    (rightProjection : (q*y-x)*((K-1)/(K-y))<5/19)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_by_choosing_apex_orientation geo disjoint
  · exact fun missing => escape_with_small_left_corner_projection_at_phase geo kLarge
      (by linarith only [qLarge]) rightOutward
      yPos under strip (lateral.imp id And.left) west east leftProjection (by linarith only [rightProjection,qLarge])
      missing disjoint
  · intro scene mapped missing apart
    have incoming : (-x+q*y)*((K-1)/(K-y))<5/19 := by
      simpa only [sub_eq_add_neg,add_comm] using rightProjection
    have outgoing : (k*y-(-x))*((K-1)/(K-y))<k+1/3 := by
      rw [sub_neg_eq_add,add_comm (k*y)]
      linarith only [leftProjection,kLarge]
    exact escape_with_small_left_corner_projection_at_phase mapped qLarge
      (by linarith only [kLarge]) leftOutward
      yPos under (by simpa only [abs_neg] using strip)
      (by simpa only [abs_neg] using (lateral.imp id And.right))
      (by linarith only [east]) (by linarith only [west]) incoming outgoing missing apart

theorem escape_with_small_corner_projections {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 40≤k) (qLarge : 40≤q)
    (leftRatio : k≤(6/5)*q) (rightRatio : q≤(6/5)*k)
    (yPos : 0<y) (under : y<1) (strip : |x|≤1) (west : (-k)*y<x) (east : x<q*y)
    (leftProjection : (x+k*y)*((K-1)/(K-y))<5/19)
    (rightProjection : (q*y-x)*((K-1)/(K-y))<5/19)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact escape_with_small_corner_projections_at_phase geo (by linarith only [kLarge])
    (by linarith only [qLarge]) (outward_of_ratio qLarge (by linarith only [kLarge]) leftRatio)
    (outward_of_ratio kLarge (by linarith only [qLarge]) rightRatio)
    yPos under strip (.inr ⟨by linarith only [kLarge],by linarith only [qLarge]⟩)
    west east leftProjection rightProjection disjoint

private theorem normalized_projection_loss {H K y d : ℝ} (hPos : 0<H) (endGap : y<K) :
    (d/H)*((K/H-1)/(K/H-y/H))=(d*((K-H)/(K-y)))/H := by
  have near : K/H-y/H≠0 :=
    (sub_pos.mpr (div_lt_div_of_pos_right endGap hPos)).ne'
  field_simp [hPos.ne', (sub_pos.mpr endGap).ne',near]

private theorem normalize_left_projection_bound {H K k x y cap : ℝ}
    (hPos : 0<H) (endGap : y<K) (bound : (x+k*y)*((K-H)/(K-y))<cap*H) :
    (x/H+k*(y/H))*((K/H-1)/(K/H-y/H))<cap := by
  rw [←mul_div_assoc k y H,←add_div x (k*y) H,normalized_projection_loss hPos endGap]
  exact (div_lt_iff₀ hPos).mpr bound

private theorem normalize_right_projection_bound {H K q x y cap : ℝ}
    (hPos : 0<H) (endGap : y<K) (bound : (q*y-x)*((K-H)/(K-y))<cap*H) :
    (q*(y/H)-x/H)*((K/H-1)/(K/H-y/H))<cap := by
  rw [←mul_div_assoc q y H,←sub_div (q*y) x H,normalized_projection_loss hPos endGap]
  exact (div_lt_iff₀ hPos).mpr bound

/-- The one-sided projection criterion at any positive lower height. -/
theorem escape_with_small_left_corner_projection_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (kLarge : 40≤k) (qLarge : 40≤q) (ratio : q≤(6/5)*k)
    (yPos : 0<y) (under : y<H) (strip : |x|≤H) (west : (-k)*y<x) (east : x<q*y)
    (leftProjection : (x+k*y)*((K-H)/(K-y))<(5/19)*H)
    (rightProjection : (q*y-x)*((K-H)/(K-y))<(q+1/3)*H)
    (missing : (0,0)∉(ms 1).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo hPos
  intro scene mapped
  have noRight : (0,0)∉(scene 1).reflectingSegment := by
    intro hit
    apply missing
    apply (MirrorFrame.map_reflectingSegment (normalizationFrame H hPos) (0,0) (ms 1)).mp
    simpa only [normalized_point,zero_div] using hit
  exact escape_with_small_left_corner_projection mapped kLarge qLarge ratio
    (div_pos yPos hPos) ((div_lt_one hPos).mpr under)
    (by rw [abs_div,abs_of_pos hPos]; exact (div_le_one hPos).mpr strip)
    (by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right west hPos)
    (by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right east hPos)
    (normalize_left_projection_bound hPos (under.trans geo.heights) leftProjection)
    (normalize_right_projection_bound hPos (under.trans geo.heights) rightProjection)
    noRight
    (fun i j distinct => (MirrorFrame.map_disjoint (normalizationFrame H hPos) _ _).mpr (disjoint i j distinct))

/-- The projection criterion for arbitrary apex placement and positive lower height. -/
theorem escape_with_small_corner_projections_at_phase_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (kLarge : 24≤k) (qLarge : 24≤q)
    (leftOutward : k*tiltTarget q<(3861/2000)*q)
    (rightOutward : q*tiltTarget k<(3861/2000)*k)
    (yPos : 0<y) (under : y<H) (strip : |x|≤H)
    (lateral : |x|≤(3/4)*H ∨ (28≤k ∧ 28≤q)) (west : (-k)*y<x) (east : x<q*y)
    (leftProjection : (x+k*y)*((K-H)/(K-y))<(5/19)*H)
    (rightProjection : (q*y-x)*((K-H)/(K-y))<(5/19)*H)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo hPos
  intro scene mapped
  have lateralNormalized : |x/H|≤3/4 ∨ (28≤k ∧ 28≤q) := by
    rcases lateral with narrow | angles
    · left
      rw [abs_div,abs_of_pos hPos]
      exact (div_le_iff₀ hPos).mpr narrow
    · exact .inr angles
  exact escape_with_small_corner_projections_at_phase mapped kLarge qLarge leftOutward rightOutward
    (div_pos yPos hPos) ((div_lt_one hPos).mpr under)
    (by rw [abs_div,abs_of_pos hPos]; exact (div_le_one hPos).mpr strip) lateralNormalized
    (by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right west hPos)
    (by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right east hPos)
    (normalize_left_projection_bound hPos (under.trans geo.heights) leftProjection)
    (normalize_right_projection_bound hPos (under.trans geo.heights) rightProjection)
    (fun i j distinct => (MirrorFrame.map_disjoint (normalizationFrame H hPos) _ _).mpr (disjoint i j distinct))

theorem escape_with_small_corner_projections_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (kLarge : 40≤k) (qLarge : 40≤q) (leftRatio : k≤(6/5)*q) (rightRatio : q≤(6/5)*k)
    (yPos : 0<y) (under : y<H) (strip : |x|≤H) (west : (-k)*y<x) (east : x<q*y)
    (leftProjection : (x+k*y)*((K-H)/(K-y))<(5/19)*H)
    (rightProjection : (q*y-x)*((K-H)/(K-y))<(5/19)*H)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact escape_with_small_corner_projections_at_phase_scaled geo hPos
    (by linarith only [kLarge]) (by linarith only [qLarge])
    (outward_of_ratio qLarge (by linarith only [kLarge]) leftRatio)
    (outward_of_ratio kLarge (by linarith only [qLarge]) rightRatio) yPos under strip
    (.inr ⟨by linarith only [kLarge],by linarith only [qLarge]⟩)
    west east leftProjection rightProjection disjoint

private theorem projection_of_low_source_or_short_gap {k q K x y : ℝ}
    (large : 40≤k) (levels : 1<K) (yPos : 0<y) (under : y<1)
    (coverage : |x|+max k q*y≤1/5 ∨ |x|≤1 ∧ (K-1)*(6*max k q)≤1-y) :
    |x|≤1 ∧ (|x|+max k q*y)*((K-1)/(K-y))<1/5 := by
  have maxLarge : 40≤max k q := large.trans (le_max_left k q)
  have maxPos : 0<max k q := by linarith only [maxLarge]
  have denom := sub_pos.mpr (under.trans levels)
  rcases coverage with low | ⟨strip,short⟩
  · have height := mul_pos maxPos yPos
    have source : 0 < |x|+max k q*y := add_pos_of_nonneg_of_pos (abs_nonneg x) height
    have gap : (K-1)/(K-y)<1 := (div_lt_one denom).mpr (by linarith only [under])
    have bound := mul_lt_mul_of_pos_left gap source
    exact ⟨by linarith only [low,height],by linarith only [bound,low]⟩
  · have scale : 0<(6:ℝ)*max k q := mul_pos (by norm_num) maxPos
    have limit : (K-1)/(K-y)≤1/(6*max k q) := by
      have margin : (K-1)*(6*max k q)≤K-y := by linarith only [short,levels]
      have fact : K-1≤(K-y)/(6*max k q) := (le_div_iff₀ scale).mpr margin
      apply (div_le_iff₀ denom).mpr
      rw [div_eq_mul_one_div,mul_comm (K-y)] at fact
      exact fact
    have source := add_nonneg (abs_nonneg x) (mul_nonneg maxPos.le yPos.le)
    have cap : |x|+max k q*y≤1+max k q :=
      add_le_add strip (by simpa using mul_le_mul_of_nonneg_left under.le maxPos.le)
    have bound := (mul_le_mul_of_nonneg_left limit source).trans
      (mul_le_mul_of_nonneg_right cap (by positivity))
    have strict : (1+max k q)*(1/(6*max k q))<1/5 := by
      rw [←div_eq_mul_one_div]
      exact (div_lt_iff₀ scale).mpr (by linarith only [maxLarge])
    exact ⟨strip,bound.trans_lt strict⟩

/-- With comparable steep tilts, an interior source can approach either
tilted side throughout the low region or the short-gap strip. -/
theorem escape_for_comparable_tilts_in_wedge {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 40≤k) (qLarge : 40≤q)
    (leftRatio : k≤(6/5)*q) (rightRatio : q≤(6/5)*k)
    (yPos : 0<y) (under : y<1) (west : (-k)*y<x) (east : x<q*y)
    (coverage : |x|+max k q*y≤1/5 ∨ |x|≤1 ∧ (K-1)*(6*max k q)≤1-y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨strip,projection⟩ := projection_of_low_source_or_short_gap kLarge geo.heights yPos under coverage
  have gapNonneg := div_nonneg (sub_nonneg.mpr geo.heights.le)
    (sub_nonneg.mpr (under.trans geo.heights).le)
  have leftLoss := (mul_le_mul_of_nonneg_right
    (add_le_add (le_abs_self x) (mul_le_mul_of_nonneg_right (le_max_left k q) yPos.le))
    gapNonneg).trans_lt projection
  have rightLoss : (q*y-x)*((K-1)/(K-y))<1/5 := by
    have sum := add_le_add (neg_le_abs x) (mul_le_mul_of_nonneg_right (le_max_right k q) yPos.le)
    have bound : q*y-x≤|x|+max k q*y := by linarith only [sum]
    exact (mul_le_mul_of_nonneg_right bound gapNonneg).trans_lt projection
  exact escape_with_small_corner_projections geo kLarge qLarge leftRatio rightRatio
    yPos under strip west east (by linarith only [leftLoss]) (by linarith only [rightLoss]) disjoint

/-- The low-source and short-gap alternatives at any positive height
of the lower horizontal mirror. -/
theorem escape_for_comparable_tilts_in_wedge_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (kLarge : 40≤k) (qLarge : 40≤q) (leftRatio : k≤(6/5)*q) (rightRatio : q≤(6/5)*k)
    (yPos : 0<y) (under : y<H) (west : (-k)*y<x) (east : x<q*y)
    (coverage : |x|+max k q*y≤H/5 ∨ |x|≤H ∧ (K-H)*(6*max k q)≤H-y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo hPos
  intro scene mapped
  have normalized : |x/H|+max k q*(y/H)≤1/5 ∨
      |x/H|≤1 ∧ (K/H-1)*(6*max k q)≤1-y/H := by
    rcases coverage with low | ⟨strip,short⟩
    · left
      rw [abs_div,abs_of_pos hPos,←mul_div_assoc,←add_div]
      exact (div_le_iff₀ hPos).mpr (by linarith only [low])
    · right
      constructor
      · rw [abs_div,abs_of_pos hPos]
        exact (div_le_one hPos).mpr strip
      · have l : (K/H-1)*(6*max k q)=((K-H)*(6*max k q))/H := by
          field_simp [hPos.ne']
        have r : 1-y/H=(H-y)/H := by field_simp [hPos.ne']
        rw [l,r]
        exact div_le_div_of_nonneg_right short hPos.le
  exact escape_for_comparable_tilts_in_wedge mapped kLarge qLarge leftRatio rightRatio
    (div_pos yPos hPos) ((div_lt_one hPos).mpr under)
    (by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right west hPos)
    (by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right east hPos) normalized
    (fun i j distinct => (MirrorFrame.map_disjoint (normalizationFrame H hPos) _ _).mpr (disjoint i j distinct))

private theorem wedge_of_central_source {k q x y : ℝ}
    (kLarge : 40≤k) (qLarge : 40≤q) (yPos : 0<y)
    (central : |x|≤(9/20)*(min k q)*y) : (-k)*y<x ∧ x<q*y := by
  have heightLeft := mul_pos (show 0<k by linarith only [kLarge]) yPos
  have heightRight := mul_pos (show 0<q by linarith only [qLarge]) yPos
  have centerLeft : |x|≤(9/20)*k*y :=
    central.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left k q) (by norm_num)) yPos.le)
  have centerRight : |x|≤(9/20)*q*y :=
    central.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right k q) (by norm_num)) yPos.le)
  exact ⟨by nlinarith only [centerLeft,neg_le_abs x,heightLeft],
    by nlinarith only [centerRight,le_abs_self x,heightRight]⟩

/-- At a sufficiently small horizontal gap, the same orientation
argument works at every source height below the lower mirror. -/
theorem escape_for_comparable_tilts_at_adaptive_phase_relative_gap {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 40≤k) (qLarge : 40≤q)
    (leftRatio : k≤(6/5)*q) (rightRatio : q≤(6/5)*k)
    (yPos : 0<y) (under : y<1) (strip : |x|≤1)
    (central : |x|≤(9/20)*(min k q)*y) (short : (K-1)*(6*max k q)≤1-y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨west,east⟩ := wedge_of_central_source kLarge qLarge yPos central
  exact escape_for_comparable_tilts_in_wedge geo kLarge qLarge leftRatio rightRatio
    yPos under west east (.inr ⟨strip,short⟩) disjoint

/-- The comparable-tilt gap bound at an arbitrary positive lower
level. -/
theorem escape_for_comparable_tilts_at_adaptive_phase_relative_gap_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (kLarge : 40≤k) (qLarge : 40≤q) (leftRatio : k≤(6/5)*q) (rightRatio : q≤(6/5)*k)
    (yPos : 0<y) (under : y<H) (strip : |x|≤H)
    (central : |x|≤(9/20)*(min k q)*y) (short : (K-H)*(6*max k q)≤H-y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨west,east⟩ := wedge_of_central_source kLarge qLarge yPos central
  exact escape_for_comparable_tilts_in_wedge_scaled geo hPos kLarge qLarge leftRatio rightRatio
    yPos under west east (.inr ⟨strip,short⟩) disjoint

#print axioms escape_with_small_left_corner_projection_at_phase
#print axioms escape_with_small_corner_projections_at_phase
#print axioms escape_with_small_corner_projections_at_phase_scaled
#print axioms escape_with_small_left_corner_projection
#print axioms escape_with_small_left_corner_projection_scaled
#print axioms escape_with_small_corner_projections
#print axioms escape_with_small_corner_projections_scaled
#print axioms escape_for_comparable_tilts_in_wedge
#print axioms escape_for_comparable_tilts_in_wedge_scaled
#print axioms escape_for_comparable_tilts_at_adaptive_phase
#print axioms escape_for_comparable_tilts_at_adaptive_phase_scaled
#print axioms escape_for_comparable_tilts_at_adaptive_phase_relative_gap
#print axioms escape_for_comparable_tilts_at_adaptive_phase_relative_gap_scaled

end OMA.S_mo_286155.ObtuseHalfTurnEscape
