import ObtuseUniformFarRight
import ObtuseNearApexOutwardFan

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions
open MirrorInteriorLeg MirrorEndpointPerturbation AdaptiveApex
open ObtuseApexEscapeFan ObtuseNearApexEscape

private theorem reflected_cutoff_lower {k q : ℝ} (kPos : 0<k) (qPos : 0<q)
    (qUpper : q≤1) (wide : 1≤k*q) :
    1/k≤ObtuseDirectApexRegion.sourceCutoff q k := by
  have den : 0<q*q-1+2*q*k := by nlinarith only [wide,sq_nonneg q]
  have qSquare : q*q≤1 := by
    simpa using mul_le_mul qUpper qUpper qPos.le (by norm_num : (0:ℝ)≤1)
  unfold ObtuseDirectApexRegion.sourceCutoff
  apply (div_le_div_iff₀ kPos den).mpr
  have product := mul_nonneg (AcuteCapRates.denom_pos k).le (sub_nonneg.mpr qSquare)
  nlinarith only [product]

/-- A missing interior left apex already gives escape when the
source is in the central direction range or sufficiently low in
the triangle. The right segment may contain the apex or miss it. -/
theorem escape_fan_of_left_apex_missing_in_right_region
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q) (yPos : 0<y) (below : y<H)
    (left : (-k)*y<x) (right : x<q*y)
    (place : (0,0)∉(ms 0).reflectingSegment)
    (source : -x≤y/k ∨ (1+k*k)*y≤2*H)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  by_cases hasRight : (0,0)∈(ms 1).reflectingSegment
  · have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
    have cutoff := reflected_cutoff_lower kPos qPos qUpper wide
    have mirroredWide : 1≤q*k := by simpa only [mul_comm] using wide
    apply right_apex_fan_of_reflected_interior geo left right hasRight disjoint
    intro scene mapped mirroredLeft mirroredRight corner apart
    by_cases direct : -x≤y/k
    · have directCutoff : -x≤ObtuseDirectApexRegion.sourceCutoff q k*y := by
        have bound := mul_le_mul_of_nonneg_right cutoff yPos.le
        rw [div_mul_eq_mul_div,one_mul] at bound
        exact direct.trans bound
      exact open_fan_of_direct_cutoff mapped qPos kPos mirroredWide yPos below
        mirroredLeft mirroredRight (MirrorSeparation.reflecting_closed corner)
        (apart 0 1 (by decide)) directCutoff
    have height := source.resolve_left direct
    have positive : 0≤ -x := (div_pos yPos kPos).le.trans (lt_of_not_ge direct).le
    have half : 0<2*H-y := by linarith only [yPos,below]
    have square : k*k*y≤2*H-y := by nlinarith only [height]
    have coverage : -x≤q*(2*H-y) := by
      have ge := mul_le_mul_of_nonneg_right wide (mul_nonneg kPos.le yPos.le)
      have room := mul_le_mul_of_nonneg_left square qPos.le
      nlinarith only [mirroredRight,ge,room]
    have nearCutoff : -x≤ObtuseDirectApexRegion.sourceCutoff q k*(2*H-y) := by
      have bound : k*y≤(2*H-y)/k := (le_div_iff₀ kPos).mpr (by nlinarith only [square])
      have follows := mul_le_mul_of_nonneg_right cutoff half.le
      rw [div_mul_eq_mul_div,one_mul] at follows
      exact (mirroredRight.le.trans bound).trans follows
    exact open_fan_via_near_or_corner_cutoff mapped qPos kPos mirroredWide positive
      yPos below mirroredRight corner (Or.inr coverage) nearCutoff apart
  · obtain ⟨δ,positive,σ,sign,interval⟩ := open_escape_fan_of_apex_not_interior
      geo yPos below left right place hasRight (disjoint 0 1 (by decide))
    exact axis_fan yPos ⟨δ,positive,σ,sign,fun u hu => (interval u hu).1⟩

/-- In the stated source region, a proof for a left apex extends to
every placement of the apex. -/
theorem common_interval_from_left_apex_branch
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q) (yPos : 0<y) (below : y<H)
    (left : (-k)*y<x) (right : x<q*y)
    (source : -x≤y/k ∨ (1+k*k)*y≤2*H)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (withLeft : (0,0)∈(ms 0).closedSegment →
      ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
        EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩)) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  by_cases leftApex : (0,0)∈(ms 0).reflectingSegment
  · exact withLeft (MirrorSeparation.reflecting_closed leftApex)
  exact common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
    (escape_fan_of_left_apex_missing_in_right_region geo kPos qUpper wide yPos below
      left right leftApex source disjoint)

/-- An explicit height bound below the nearer mirror gives escape
throughout the triangle for every placement of the apex. -/
theorem escape_below_height_of_left_slope_any_apex
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q) (yPos : 0<y) (below : y<H)
    (height : 2*k*y≤(2*k+1-k*k)*H)
    (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have kLower : 1≤k := by
    simpa only [mul_one] using wide.trans (mul_le_mul_of_nonneg_left qUpper kPos.le)
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have hPos := yPos.trans below
  let N := 2*k-q*(k*k-1)
  let D := k*k-1+2*k*q
  let M := 2*k+1-k*k
  let E := k*k-1+2*k
  let Y := 2*H-y
  have YPos : 0<Y := by dsimp [Y]; linarith only [yPos,hPos,below]
  have square : 0≤k*k-1 := by
    have bound := mul_le_mul kLower kLower (by norm_num) kPos.le
    linarith only [bound]
  have dPos : 0<D := by dsimp [D]; nlinarith only [wide,square]
  have mPos : 0<M := by
    apply pos_of_mul_pos_left _ hPos.le
    exact (mul_pos (mul_pos (by norm_num) kPos) yPos).trans_le height
  have nBound : M≤N := by
    dsimp [M,N]
    nlinarith only [mul_le_mul_of_nonneg_right qUpper square]
  have dBound : D≤E := by
    dsimp [D,E]
    nlinarith only [mul_le_mul_of_nonneg_left qUpper kPos.le]
  have qD : q*D≤D := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right qUpper dPos.le
  have cutoff : q*y≤ObtuseDirectApexRegion.sourceCutoff k q*Y := by
    change q*y≤(N/D)*Y
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ dPos).mpr
    calc
      q*y*D = y*(q*D) := by ring
      _ ≤ y*E := mul_le_mul_of_nonneg_left (qD.trans dBound) yPos.le
      _ ≤ M*Y := by dsimp [M,E,Y]; nlinarith only [height]
      _ ≤ N*Y := mul_le_mul_of_nonneg_right nBound YPos.le
  have upperOfRightApex : (1+k*k)*y≤2*H := by
    have poly : M*(1+k*k)≤4*k := by
      calc
        _ = 4*k-(k-1)^3*(k+1) := by dsimp [M]; ring
        _ ≤ _ := sub_le_self _ (mul_nonneg (pow_nonneg (sub_nonneg.mpr kLower) 3)
          (by linarith only [kPos]))
    have weighted := mul_le_mul_of_nonneg_right height (AcuteCapRates.denom_pos k).le
    have limit := mul_le_mul_of_nonneg_right poly hPos.le
    apply le_of_mul_le_mul_left _ (by positivity : 0<2*k)
    nlinarith only [weighted,limit]
  apply common_interval_from_left_apex_branch geo kPos qUpper wide yPos below left right
    (Or.inr upperOfRightApex) disjoint
  intro leftApex
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  by_cases interior : (0,0)∈(ms 0).reflectingSegment
  · by_cases nonpositive : x≤0
    · have cutoffPos : 0<ObtuseDirectApexRegion.sourceCutoff k q := div_pos (mPos.trans_le nBound) dPos
      exact open_fan_of_direct_cutoff geo kPos qPos wide yPos below left right
        leftApex (disjoint 0 1 (by decide)) (nonpositive.trans (mul_pos cutoffPos yPos).le)
    · have qLeK := qUpper.trans kLower
      have travel : x≤k*Y := by
        have yBefore : y≤Y := by dsimp [Y]; linarith only [below]
        exact right.le.trans ((mul_le_mul_of_nonneg_right qLeK yPos.le).trans
          (mul_le_mul_of_nonneg_left yBefore kPos.le))
      exact open_fan_via_near_or_corner_cutoff geo kPos qPos wide (le_of_not_ge nonpositive)
        yPos below right interior (Or.inr travel) (right.le.trans cutoff) disjoint
  · exact axis_fan yPos (open_escape_fan_at_apex_tip geo yPos below left right
      (tip_of_closed_not_interior leftApex interior) (disjoint 0 1 (by decide)))

#print axioms escape_below_height_of_left_slope_any_apex

/-- Mild left slopes admit escape throughout the lower three fifths of
the triangle for every apex placement and every mirror length. -/
theorem escape_in_lower_band_of_mild_left_slope_any_apex
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (kUpper : k≤59/40) (qUpper : q≤1)
    (wide : 1≤k*q) (yPos : 0<y) (yUpper : y≤3*H/5)
    (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have below : y<H := by linarith only [heightPos,yUpper]
  have sq : k*k≤(59/40:ℝ)*(59/40) :=
    mul_le_mul kUpper kUpper kPos.le (by norm_num)
  have kLower : 1≤k := by
    simpa only [mul_one] using wide.trans (mul_le_mul_of_nonneg_left qUpper kPos.le)
  have algebra : (6/5)*k≤2*k+1-k*k := by
    have term := mul_le_mul_of_nonneg_right kUpper kPos.le
    nlinarith only [term,kUpper,kLower,sq]
  have vertical := mul_le_mul_of_nonneg_left yUpper (by positivity : 0≤2*k)
  have margin := mul_le_mul_of_nonneg_right algebra heightPos.le
  have height : 2*k*y≤(2*k+1-k*k)*H := by nlinarith only [vertical,margin]
  exact escape_below_height_of_left_slope_any_apex geo kPos qUpper wide yPos below height left right disjoint

/-- The short-left or far-end criterion in the middle band applies
to every apex placement throughout the central direction range. -/
theorem escape_in_midheight_band_of_left_or_far_extent_any_apex
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (left : (-k)*y<x) (right : x<q*y)
    (source : -x≤y/k ∨ (1+k*k)*y≤2*H)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (extent : max (ms 0).startPoint.2 (ms 0).endPoint.2≤(3/5)*K ∨
      -(3/7)*k*K≤min (ms 3).startPoint.1 (ms 3).endPoint.1) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) :=
  common_interval_from_left_apex_branch geo kPos qUpper wide (by linarith only [yBounds.1,heightPos])
    (by linarith only [yBounds.2,heightPos]) left right source disjoint (fun apex =>
      escape_in_midheight_band_of_left_or_far_extent geo heightPos kPos qUpper wide
        yBounds left right apex disjoint extent)

/-- The short-right criterion also applies to every placement of the
apex in the central direction range. -/
theorem escape_in_midheight_band_of_short_right_any_apex
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kLower : 8/5≤k) (kUpper : k≤33/20) (qUpper : q≤1)
    (wide : 1≤k*q) (farHigh : 20*H≤K) (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (left : (-k)*y<x) (right : x<q*y)
    (source : -x≤y/k ∨ (1+k*k)*y≤2*H)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (short : max (ms 1).startPoint.2 (ms 1).endPoint.2≤K/10) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) :=
  common_interval_from_left_apex_branch geo (by linarith only [kLower]) qUpper wide
    (by linarith only [yBounds.1,heightPos]) (by linarith only [yBounds.2,heightPos])
    left right source disjoint (fun apex =>
      escape_in_midheight_band_of_short_right geo heightPos kLower kUpper qUpper wide farHigh
        yBounds left right apex disjoint short)

#print axioms escape_fan_of_left_apex_missing_in_right_region
#print axioms escape_in_lower_band_of_mild_left_slope_any_apex
#print axioms escape_in_midheight_band_of_left_or_far_extent_any_apex
#print axioms escape_in_midheight_band_of_short_right_any_apex

end OMA.S_mo_286155.FixedApex
