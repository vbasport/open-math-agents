import AdaptiveApexHalfTurnCrossings
import ObtuseLargeTiltApex
import ObtuseMixedCapBand
import ReflectingCornerEscapeFan

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions
open ObtuseWedgePhase MirrorEndpointEvents

private theorem lower_projection {k K x y : ℝ} (large : 24≤k) (levels : 1<K)
    (short : K≤1+1/2000) (xLo : 0≤x) (xHi : x≤57/10) (yLo : 0≤y) (yHi : y≤99/100) :
    x+(1-y)*((-k)*K-x)/(K-y)<halfTurnRadius k-k := by
  have kPos : 0≤k := by linarith only [large]
  have denom : 0<K-y := by linarith only [levels,yHi]
  have proj : x+(1-y)*((-k)*K-x)/(K-y)= -k+(x+k*y)*((K-1)/(K-y)) := by
    field_simp [denom.ne']
    ring
  have capRatio : (K-1)/(K-y)≤(1/21:ℝ) :=
    (div_le_iff₀ denom).mpr (by linarith only [short,yHi])
  have sourceBound : x+k*y≤57/10+k*(99/100) :=
    add_le_add xHi (mul_le_mul_of_nonneg_left yHi kPos)
  have estimate := (mul_le_mul_of_nonneg_left capRatio (add_nonneg xLo (mul_nonneg kPos yLo))).trans
    (mul_le_mul_of_nonneg_right sourceBound (by norm_num))
  rw [proj]
  unfold halfTurnRadius
  linarith only [estimate,large]

/-- Turns an unfolded route with verified crossings into a finite escaping ray. -/
theorem escape_of_half_turn_crossings_in_wedge {ms : Fin 4 → Mirror} {k q K x y phase radius : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 24≤k)
    (rPos : 0<radius)
    (qLo : (1:ℝ)≤q)
    (outward : ∀ z : Point, -(k+6)≤z.1 → z.1≤-19*k/20 →
      phase+3/20≤z.2 → z.2≤phase+14/5 →
      let w := reflected (ms 0) (k-z.1,-(1+z.2))
      q*|w.2|<w.1)
    (yPos : 0<y) (under : y<1)
    (lower : x+(1-y)*((-k)*K-x)/(K-y)<radius-k)
    (upper : (-1/3:ℝ)<x+(1-y)*(q*K-x)/(K-y))
    (west : (-k)*y<x) (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (0≤x ∧ (q*q-1)*y≤2*q*x))
    (route : ∃ n : ℕ, 2≤n ∧
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
      (-(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) ∧
      CrossingBoundsAt k radius (k,-1) z n)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have qPos : 0<q := by linarith only [qLo]
  have pNeg : -k<0 := neg_neg_of_pos kPos
  have obtuse : 1+(-k)*q≤0 := by
    have product := mul_le_mul_of_nonneg_right (show 1≤k by linarith only [large]) qPos.le
    linarith only [product,qLo]
  have extent : (∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) ∨
      min (ms 0).startPoint.2 (ms 0).endPoint.2≤0 := by
    by_cases apex : (0,0)∈(ms 0).reflectingSegment
    · exact .inr (ObtuseApexEscapeFan.height_range (MirrorSeparation.reflecting_closed apex)).1
    rcases placement with rightMissing | ⟨xNonneg,rightMargin⟩
    · obtain ⟨δ,positive,σ,sign,interval⟩ := ObtuseApexEscapeFan.open_escape_fan_of_apex_not_interior
        geo yPos under west east apex rightMissing (disjoint 0 1 (by decide))
      have fan := axis_fan yPos ⟨δ,positive,σ,sign,fun u hu => (interval u hu).1⟩
      obtain ⟨h,s,moving,_,escaping⟩ := regular_ray_of_escape_fan fan
      exact .inl ⟨(h,h*s),fun no => moving (congrArg Prod.fst no),escaping⟩
    · rcases ObtuseMixedCapBand.escape_or_left_coverage_of_tilts geo kPos qLo
        xNonneg west east under rightMargin (top := y/2) (by linarith only [yPos])
        (by linarith only [yPos]) disjoint with escaped | ⟨low,_⟩
      · exact .inl escaped
      · exact .inr low
  rcases extent with escaped | leftLow
  · exact escaped
  by_cases fan : EscapeFan ms (x,y)
  · obtain ⟨h,s,moving,_,escaping⟩ := regular_ray_of_escape_fan fan
    exact ⟨(h,h*s),fun no => moving (congrArg Prod.fst no),escaping⟩
  have noFan : ¬EscapeFan ms (x,y) := fan
  obtain ⟨leftCorner,_,_⟩ := ReflectingCornerEscapeFan.corners_of_no_fan geo
    pNeg qPos yPos under obtuse west east disjoint noFan
  have leftHigh : 1≤max (ms 0).startPoint.2 (ms 0).endPoint.2 :=
    (ObtuseApexEscapeFan.height_range leftCorner).2
  have leftSpan : ∀ h∈Set.Icc (0:ℝ) 1, (-k*h,h)∈(ms 0).closedSegment := by
    intro h within
    exact ObtuseDirectTipEscape.tilted_closed geo.left (leftLow.trans within.1) (within.2.trans leftHigh)
  obtain ⟨nearLow,nearHigh⟩ := ReflectingCornerEscapeFan.near_far_projection_bounds_of_no_fan geo
    pNeg qPos obtuse yPos under west east disjoint noFan
  have nearSpan : ∀ a∈Set.Icc (radius-k) (-1/3:ℝ), (a,1)∈(ms 2).closedSegment := by
    intro a within
    exact (ObtuseCornerReduction.horizontal_closed geo.near a).mpr
      ⟨nearLow.le.trans (lower.le.trans within.1),within.2.trans (upper.le.trans nearHigh.le)⟩
  obtain ⟨n,two,bounds,crossings⟩ := route
  let A : Point := (k,-1)
  let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
  let tc := crossingParameter A z (1,0)
  let E := foldedRay k 0 false A z
  have nPos : 0<n := by omega
  have base (height : (E tc).origin.2=1) (xBound : (E tc).origin.1≤-1/3)
      (pStrict : 0<sideValue (-k) (E tc).origin) : EscapesWithReflectingTips ms (E tc) := by
    have qStrict : sideValue q (E tc).origin<0 := by
      dsimp [sideValue]
      rw [height]
      linarith only [xBound,qPos]
    have start : InTriangle (-k) q 1 (E tc).origin := ⟨pStrict.le,qStrict.le,height.le⟩
    have ordered : 0<tc := (crossings 0 nPos).1
    have apexPoint : (E 0).origin=(0,0) := by simp [E,foldedRay,foldPoint,foldVector,turnSteps,blend,A]
    have land : advance (E tc).origin (E tc).direction tc=(0,0) := by
      have geometry := advance_foldedRay k 0 false A z 0 tc
      change _=(E 0).origin at geometry
      simpa only [sub_zero,apexPoint] using geometry
    have present : (0,0)∈(ms 0).closedSegment := by simpa using leftSpan 0 (by norm_num)
    have apexIn : InTriangle (-k) q 1 (0,0) := by simp [InTriangle,sideValue]
    have first := first_folded_left geo ordered land present apexIn start pStrict qStrict (by norm_num)
    let r := afterHit (E tc) (ms 0) tc
    have rpoint : r.origin=(0,0) := land
    have rdir : r.direction=reflected (ms 0) (k-z.1,-(1+z.2)) := by
      change reflected (ms 0) (k-z.1,-1-z.2)=_
      rw [show (-1:ℝ)-z.2=-(1+z.2) by ring]
    have dominance : q*|r.direction.2|<r.direction.1 := by
      rw [rdir]
      exact outward z bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
    exact escape_prepend_hit first (ReflectingApexDrift.escape geo pNeg qPos one_pos
      (Or.inl rpoint) dominance)
  let start := foldedRay k n false A z 1
  have escape : EscapesWithReflectingTips ms start := escape_after_folded_pairs_at geo kPos
    (by linarith only [large]) qPos under west east rPos
    leftSpan nearSpan A nPos crossings base
  have srcOrigin : start.origin=(x,y) := by
    change foldPoint k n false (blend A z 1)=(x,y)
    rw [show blend A z 1=z by simp [blend]]
    exact fold_source n
  have moving : start.direction≠(0,0) := by
    obtain ⟨_,_,path,nonzero,_⟩ := escape
    cases path with
    | nil => exact nonzero
    | hit first _ => intro zero; exact first.1.2.2 (by simp [zero,Mirror.sideRate])
  refine ⟨start.direction,moving,?_⟩
  have changeRay : start=⟨(x,y),start.direction⟩ := ray_eq srcOrigin rfl
  exact changeRay ▸ escape

/-- The half-turn orbit yields physical escape when the first contact
has enough source clearance and the lower projection lies within
the chord clearance. -/
theorem escape_of_half_turn_margins_in_wedge {ms : Fin 4 → Mirror} {k q K x y phase radius : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 24≤k)
    (sector : k+6≤k*phase) (phaseHi : phase≤9*k/50)
    (rPos : 0<radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6)
    (qLo : (1:ℝ)≤q)
    (outward : ∀ z : Point, -(k+6)≤z.1 → z.1≤-19*k/20 →
      phase+3/20≤z.2 → z.2≤phase+14/5 →
      let w := reflected (ms 0) (k-z.1,-(1+z.2))
      q*|w.2|<w.1)
    (xBounds : x∈Set.Icc (-(1/16):ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase)
    (lower : x+(1-y)*((-k)*K-x)/(K-y)<radius-k)
    (west : (-k)*y<x) (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (0≤x ∧ (q*q-1)*y≤2*q*x))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨xLo,xHi⟩ := xBounds
  have qPos : 0<q := by linarith only [qLo]
  have upper : (-1/3:ℝ)<x+(1-y)*(q*K-x)/(K-y) := by
    have farRight := east.trans (mul_lt_mul_of_pos_left (under.trans geo.heights) qPos)
    have shift := div_pos (mul_pos (sub_pos.mpr under) (sub_pos.mpr farRight))
      (sub_pos.mpr (under.trans geo.heights))
    linarith only [shift,xLo]
  have route := near_half_turn_crossings_in_wedge large sector phaseHi
    rPos.le clearance xLo xHi (by linarith only [west]) yPos under firstLanding firstNear
  exact escape_of_half_turn_crossings_in_wedge geo large rPos qLo outward
    yPos under lower upper west east placement route disjoint

theorem escape_of_half_turn_margins_with_departure {ms : Fin 4 → Mirror} {k q K x y phase radius : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 24≤k)
    (sector : k+6≤k*phase) (phaseHi : phase≤9*k/50)
    (rPos : 0<radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6)
    (qLo : (1:ℝ)≤q)
    (outward : ∀ z : Point, -(k+6)≤z.1 → z.1≤-19*k/20 →
      phase+3/20≤z.2 → z.2≤phase+14/5 →
      let w := reflected (ms 0) (k-z.1,-(1+z.2))
      q*|w.2|<w.1)
    (xBounds : x∈Set.Icc (0:ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase)
    (lower : x+(1-y)*((-k)*K-x)/(K-y)<radius-k)
    (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have west : (-k)*y<x := by
    have left := mul_neg_of_neg_of_pos (show -k<0 by linarith only [large]) yPos
    linarith only [left,xBounds.1]
  exact escape_of_half_turn_margins_in_wedge geo large sector phaseHi rPos clearance qLo outward
    ⟨by linarith only [xBounds.1],xBounds.2⟩ yPos under firstLanding firstNear lower west east
    (placement.imp id (fun h => ⟨xBounds.1,h⟩)) disjoint

theorem escape_of_half_turn_margins_for_tilts {ms : Fin 4 → Mirror} {k q K x y phase radius : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 24≤k)
    (phaseLo : 4≤phase) (phaseHi : phase≤9*k/50)
    (rPos : 0<radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6)
    (qLo : (1:ℝ)≤q) (outward : q*phase<(3861/2000)*k)
    (xBounds : x∈Set.Icc (0:ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase)
    (lower : x+(1-y)*((-k)*K-x)/(K-y)<radius-k)
    (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0≤k := by linarith only [large]
  have qPos : 0≤q := by linarith only [qLo]
  have bound := mul_le_mul_of_nonneg_left phaseLo kPos
  apply escape_of_half_turn_margins_with_departure geo large (by linarith only [bound,large])
    phaseHi rPos clearance qLo _ xBounds yPos under firstLanding firstNear lower east placement disjoint
  intro z west east' south north
  obtain ⟨horizontal,vertical⟩ := near_half_turn_departure_bounds large geo.left
    west east' phaseLo south north
  exact ((mul_le_mul_of_nonneg_left vertical qPos).trans_lt outward).trans_le horizontal

theorem escape_of_half_turn_margins_at_phase {ms : Fin 4 → Mirror} {k q K x y phase radius : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 24≤k)
    (phaseLo : 4≤phase) (phaseHi : phase≤9*k/50)
    (rPos : 0<radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6)
    (qLo : (1:ℝ)≤q) (qHi : q≤107/10)
    (xBounds : x∈Set.Icc (0:ℝ) (57/10)) (yPos : 0<y) (under : y<1)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase)
    (lower : x+(1-y)*((-k)*K-x)/(K-y)<radius-k)
    (east : x<q*y) (rightMargin : (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have limit := mul_le_mul_of_nonneg_left phaseHi (show 0≤q by linarith only [qLo])
  have bound := mul_le_mul_of_nonneg_right qHi (show 0≤9*k/50 by linarith only [large])
  exact escape_of_half_turn_margins_for_tilts geo large phaseLo phaseHi rPos clearance qLo
    (by nlinarith only [limit,bound,large]) xBounds yPos under firstLanding firstNear
    lower east (Or.inr rightMargin) disjoint

theorem escape_of_half_turn_margins {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 24≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤107/10)
    (xBounds : x∈Set.Icc (1:ℝ) (57/10)) (yLo : 71/100≤y) (under : y<1)
    (firstLanding : HalfTurnFirstLandingMargin k y)
    (lower : x+(1-y)*((-k)*K-x)/(K-y)<halfTurnRadius k-k)
    (east : x<q*y) (rightMargin : (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have firstNear := first_near_margin_of_height kPos large yLo (le_rfl : 9*k/50≤9*k/50)
    (by norm_num) (by norm_num)
  exact escape_of_half_turn_margins_at_phase geo large (by linarith only [large]) le_rfl
    (by unfold halfTurnRadius; linarith only [large])
    (by unfold halfTurnRadius; nlinarith only [growth,large])
    qLo qHi ⟨by linarith only [xBounds.1],xBounds.2⟩ (by linarith only [yLo]) under
    (first_landing_margin_mono xBounds.2 kPos.le (by positivity) firstLanding)
    firstNear lower east rightMargin disjoint

/-- The half-turn escape on the earlier source and gap ranges. -/
theorem escape_for_unbounded_left_tilts_with_source_margin {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 24≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤107/10) (short : K≤1+1/2000)
    (xBounds : x∈Set.Icc (1:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (east : x<q*y) (rightMargin : q*y≤2*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have yPos : 0<y := by linarith only [yBounds.1]
  have qPos : 0<q := by linarith only [qLo]
  have margin : (q*q-1)*y≤2*q*x := by
    have scaled := mul_le_mul_of_nonneg_left rightMargin qPos.le
    nlinarith only [scaled,yPos]
  have first := first_landing_margin_of_height kPos.le large yBounds.1
    (by norm_num) (by norm_num) kPos
  have lower := lower_projection large geo.heights short
    (by linarith only [xBounds.1]) xBounds.2 (by linarith only [yBounds.1]) yBounds.2
  exact escape_of_half_turn_margins geo large qLo qHi xBounds
    (by linarith only [yBounds.1]) (by linarith only [yBounds.2])
    first lower east margin disjoint

private theorem lower_projection_of_relative_gap {k K x y : ℝ} (large : 100≤k) (levels : 1<K)
    (short : K≤1+(1-y)/14) (xLo : 0≤x) (xHi : x≤57/10) (yLo : 0≤y) (under : y<1) :
    x+(1-y)*((-k)*K-x)/(K-y)<halfTurnRadius k-k := by
  have kPos : 0≤k := by linarith only [large]
  have denom : 0<K-y := sub_pos.mpr (under.trans levels)
  have proj : x+(1-y)*((-k)*K-x)/(K-y)= -k+(x+k*y)*((K-1)/(K-y)) := by
    field_simp [denom.ne']
    ring
  have capRatio : (K-1)/(K-y)≤(1/15:ℝ) :=
    (div_le_iff₀ denom).mpr (by linarith only [short])
  have sourceBound : x+k*y≤57/10+k :=
    add_le_add xHi (by simpa only [mul_one] using mul_le_mul_of_nonneg_left under.le kPos)
  have estimate := (mul_le_mul_of_nonneg_left capRatio (add_nonneg xLo (mul_nonneg kPos yLo))).trans
    (mul_le_mul_of_nonneg_right sourceBound (by norm_num))
  rw [proj]
  unfold halfTurnRadius
  linarith only [estimate,large]

/-- A larger gap is allowed when the source sits farther below the
lower mirror. The bound is relative to that vertical distance. -/
theorem escape_for_large_left_tilts_at_relative_gap {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤107/10) (short : K≤1+(1-y)/14)
    (xBounds : x∈Set.Icc (1:ℝ) (57/10)) (yLo : 71/100≤y) (under : y<1)
    (east : x<q*y) (rightMargin : (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have first := first_landing_margin_of_height kPos.le large yLo
    (by norm_num) (by norm_num) kPos
  have lower := lower_projection_of_relative_gap large geo.heights short
    (by linarith only [xBounds.1]) xBounds.2 (by linarith only [yLo]) under
  exact escape_of_half_turn_margins geo (by linarith only [large]) qLo qHi xBounds
    yLo under first lower east rightMargin disjoint

/-- The same large-tilt result on the rectangle used by the finite
certificates, with the source inequalities implied by the bounds. -/
theorem escape_for_unbounded_left_tilts {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (large : 24≤k)
    (qLo : (61/10:ℝ)≤q) (qHi : q≤107/10) (short : K≤1+1/2000)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have yNonneg : 0≤y := by linarith only [yBounds.1]
  have lower := mul_le_mul_of_nonneg_right qLo yNonneg
  have upper := mul_le_mul_of_nonneg_right qHi yNonneg
  exact escape_for_unbounded_left_tilts_with_source_margin geo large (by linarith only [qLo]) qHi
    short ⟨by linarith only [xBounds.1],xBounds.2⟩ yBounds
    (by linarith only [lower,xBounds.2,yBounds.1])
    (by linarith only [upper,xBounds.1,yBounds.2]) disjoint

/-- Reflecting the whole layout gives the same result for a large
right tilt and a source on the other side of the vertical axis. -/
theorem escape_for_large_right_tilts_at_relative_gap {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-q) k 1 K) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤107/10) (short : K≤1+(1-y)/14)
    (xBounds : -x∈Set.Icc (1:ℝ) (57/10)) (yLo : 71/100≤y) (under : y<1)
    (west : -x<q*y) (leftMargin : (q*q-1)*y≤2*q*(-x))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let flip := ObtuseCornerReduction.flip
  let swap := ObtuseApexAllSpans.swap
  have mapped : Layout (fun i => flip.mirror (ms (swap i))) (-k) q 1 K := by
    simpa [flip,swap] using ReflectingCornerEscapeFan.flipped_layout geo
  obtain ⟨w,moving,escapes⟩ := escape_for_large_left_tilts_at_relative_gap
    mapped large qLo qHi short xBounds yLo under west leftMargin
    (ReflectingCornerEscapeFan.flipped_disjoint disjoint)
  obtain ⟨v,same⟩ := MirrorFrame.vector_surj flip w
  refine ⟨v,(MirrorFrame.vector_ne_zero_iff flip v).mp (by rwa [same]),?_⟩
  apply ObtuseApexAllSpans.reindex_escape
  apply (MirrorTipFrame.map_tip_escape_iff flip (fun i => ms (swap i)) _).mp
  have shape : flip.ray ⟨(x,y),v⟩=(⟨(-x,y),w⟩ : Ray) := by
    change (⟨flip.point (x,y),flip.vector v⟩ : Ray)=_
    rw [same,show flip.point (x,y)=(-x,y) from ObtuseCornerReduction.flip_point _]
  rw [shape]
  exact escapes

#print axioms escape_of_half_turn_crossings_in_wedge
#print axioms escape_of_half_turn_margins_in_wedge
#print axioms escape_of_half_turn_margins_with_departure
#print axioms escape_of_half_turn_margins_for_tilts
#print axioms escape_of_half_turn_margins_at_phase
#print axioms escape_of_half_turn_margins
#print axioms escape_for_large_left_tilts_at_relative_gap
#print axioms escape_for_large_right_tilts_at_relative_gap
#print axioms escape_for_unbounded_left_tilts_with_source_margin
#print axioms escape_for_unbounded_left_tilts

end OMA.S_mo_286155.ObtuseHalfTurnEscape
