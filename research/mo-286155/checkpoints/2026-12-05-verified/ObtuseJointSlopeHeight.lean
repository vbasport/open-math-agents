import ObtuseApexPlacementMidheight

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions
open MirrorInteriorLeg MirrorEndpointPerturbation AdaptiveApex
open ObtuseApexEscapeFan ObtuseNearApexEscape ReflectingCornerEscapeFan
open ObtuseDirectApexRegion (sourceCutoff)
open ObtuseApexAllSpans (swap)

/-- Express the near-first aperture cutoff directly in terms of the
two slopes and the source and mirror heights. -/
private theorem near_cutoff_of_joint_slopes {k q H y : ℝ} (wide : 1≤k*q)
    (height : k*(1+q*q)*y≤(2*k-q*(k*k-1))*H) :
    q*y≤sourceCutoff k q*(2*H-y) := by
  have den : 0<k*k-1+2*k*q := by nlinarith only [wide,sq_nonneg k]
  unfold sourceCutoff
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ den).mpr (by nlinarith only [height])

private theorem swapped_height_of_joint_slopes {k q H y : ℝ}
    (qPos : 0<q) (ordered : q≤k) (hPos : 0<H)
    (height : k*(1+q*q)*y≤(2*k-q*(k*k-1))*H) :
    q*(1+k*k)*y≤(2*q-k*(q*q-1))*H := by
  have kPos := qPos.trans_le ordered
  let L := k*(1+q*q)
  let R := q*(1+k*k)
  let N := 2*k-q*(k*k-1)
  let M := 2*q-k*(q*q-1)
  have lPos : 0<L := mul_pos kPos (AcuteCapRates.denom_pos q)
  have rPos : 0<R := mul_pos qPos (AcuteCapRates.denom_pos k)
  have factors : M*L-N*R=(k*k-q*q)*(k*q-1)^2 := by dsimp [M,L,N,R]; ring
  have squares : 0≤k*k-q*q :=
    sub_nonneg.mpr (mul_le_mul ordered ordered qPos.le kPos.le)
  have cross : N*R≤M*L := sub_nonneg.mp (factors.symm ▸ mul_nonneg squares (sq_nonneg (k*q-1)))
  have weighted := mul_le_mul_of_nonneg_right (show L*y≤N*H from height) rPos.le
  have limit := mul_le_mul_of_nonneg_right cross hPos.le
  change R*y≤M*H
  apply le_of_mul_le_mul_right _ lPos
  nlinarith only [weighted,limit]

/-- The near landing of the apex-directed return is interior whenever
its far-left shadow is to the left of the aim. This clearance test
retains the actual far height. -/
private theorem near_apex_landing_of_finite_far_clearance {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q)
    (wide : 1≤k*q) (xNonnegative : 0≤x) (yPos : 0<y) (below : y<H)
    (left : (-k)*y<x) (right : x<q*y)
    (clearance : (K-2*H)*x<k*K*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    (H*x/(2*H-y),H)∈(ms 2).reflectingSegment := by
  have hPos := yPos.trans below
  have kFar := hPos.trans geo.heights
  let V := 2*H-y
  have vPos : 0<V := by dsimp [V]; linarith only [below,hPos]
  have den : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
  obtain ⟨low,high⟩ := near_far_projection_bounds_of_no_fan geo (neg_lt_zero.mpr kPos)
    qPos obtuse yPos below left right disjoint noFan
  have opensLeft : x+(H-y)*((-k)*K-x)/(K-y)<H*x/V := by
    have difference : H*x/V-(x+(H-y)*((-k)*K-x)/(K-y))=
        (H-y)*(k*K*V-(K-2*H)*x)/(V*(K-y)) := by
      field_simp [vPos.ne', den.ne']
      dsimp only [V]
      ring
    have positive : 0<H*x/V-(x+(H-y)*((-k)*K-x)/(K-y)) := by
      rw [difference]
      exact div_pos (mul_pos (sub_pos.mpr below) (sub_pos.mpr clearance)) (mul_pos vPos den)
    exact sub_pos.mp positive
  have opensRight : H*x/V<x+(H-y)*(q*K-x)/(K-y) := by
    have atMost : H*x/V≤x := by
      apply (div_le_iff₀ vPos).mpr
      dsimp [V]
      nlinarith only [mul_nonneg (sub_nonneg.mpr below.le) xNonnegative]
    have room := right.trans (mul_lt_mul_of_pos_left (below.trans geo.heights) qPos)
    exact atMost.trans_lt (by
      have term := div_pos (mul_pos (sub_pos.mpr below) (sub_pos.mpr room)) den
      linarith only [term])
  exact horizontal_interior_of_strict_bounds geo.near (low.trans opensLeft) (opensRight.trans high)

private theorem left_apex_fan_of_joint_cutoff {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (cutoff : q*y≤sourceCutoff k q*(2*H-y))
    (clearance : (K-2*H)*x<k*K*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  by_cases rightOfAxis : 0≤x
  · by_contra noFan
    have near := near_apex_landing_of_finite_far_clearance geo kPos qPos wide rightOfAxis
      yPos below left right clearance disjoint noFan
    exact noFan (open_fan_via_near_cutoff geo kPos qPos wide yPos below left right apex near
      (right.le.trans cutoff) (disjoint 0 1 (by decide)))
  · have vPos : 0<2*H-y := by linarith only [yPos,below]
    have cutPos : 0<sourceCutoff k q :=
      pos_of_mul_pos_left ((mul_pos qPos yPos).trans_le cutoff) vPos.le
    exact open_fan_of_direct_cutoff geo kPos qPos wide yPos below left right
      (MirrorSeparation.reflecting_closed apex) (disjoint 0 1 (by decide))
      ((le_of_not_ge rightOfAxis).trans (mul_pos cutPos yPos).le)

/-- If the larger slope magnitude is on the left, one height bound
and a finite-height projection test suffice for either apex placement. -/
theorem open_fan_below_joint_slope_height_ordered
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (qPos : 0<q) (ordered : q≤k) (wide : 1≤k*q) (yPos : 0<y) (below : y<H)
    (left : (-k)*y<x) (right : x<q*y)
    (height : k*(1+q*q)*y≤(2*k-q*(k*k-1))*H)
    (room : (K-2*H)*(k*y)≤q*K*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  have kPos := qPos.trans_le ordered
  have hPos := yPos.trans below
  have kFar := hPos.trans geo.heights
  have virtualPositive : 0<2*H-y := by linarith only [hPos,below]
  by_cases leftApex : (0,0)∈(ms 0).reflectingSegment
  · by_cases positive : 0≤x
    · have clearance : (K-2*H)*x<k*K*(2*H-y) := by
        by_cases late : 0≤K-2*H
        · have xBound := right.trans_le (mul_le_mul_of_nonneg_right ordered yPos.le)
          have term := mul_le_mul_of_nonneg_left xBound.le late
          have bigger := mul_lt_mul_of_pos_left (show y<2*H-y by linarith only [below]) kPos
          have scaled := mul_lt_mul_of_pos_left bigger kFar
          nlinarith only [term,scaled,mul_nonneg (mul_nonneg hPos.le kPos.le) yPos.le]
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge late) positive).trans_lt
            (mul_pos (mul_pos kPos kFar) virtualPositive)
      exact left_apex_fan_of_joint_cutoff geo kPos qPos wide yPos below left right leftApex
        (near_cutoff_of_joint_slopes wide height) clearance disjoint
    · have cutoff := near_cutoff_of_joint_slopes wide height
      have cutPos : 0<sourceCutoff k q :=
        pos_of_mul_pos_left ((mul_pos qPos yPos).trans_le cutoff) virtualPositive.le
      exact open_fan_of_direct_cutoff geo kPos qPos wide yPos below left right
        (MirrorSeparation.reflecting_closed leftApex) (disjoint 0 1 (by decide))
        ((le_of_not_ge positive).trans (mul_pos cutPos yPos).le)
  by_cases rightApex : (0,0)∈(ms 1).reflectingSegment
  · have wide' : 1≤q*k := by simpa only [mul_comm] using wide
    have cutoff := near_cutoff_of_joint_slopes wide'
      (swapped_height_of_joint_slopes qPos ordered hPos height)
    apply right_apex_fan_of_reflected_interior geo left right rightApex disjoint
    intro scene mapped left' right' corner apart
    by_cases positive : 0≤ -x
    · have clearance : (K-2*H)*(-x)<q*K*(2*H-y) := by
        by_cases late : 0<K-2*H
        · exact (mul_lt_mul_of_pos_left right' late).trans_le room
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt late) positive).trans_lt
            (mul_pos (mul_pos qPos kFar) virtualPositive)
      exact left_apex_fan_of_joint_cutoff mapped qPos kPos wide' yPos below left' right'
        corner cutoff clearance apart
    · have cutPos : 0<sourceCutoff q k :=
        pos_of_mul_pos_left ((mul_pos kPos yPos).trans_le cutoff) virtualPositive.le
      exact open_fan_of_direct_cutoff mapped qPos kPos wide' yPos below left' right'
        (MirrorSeparation.reflecting_closed corner) (apart 0 1 (by decide))
        ((le_of_not_ge positive).trans (mul_pos cutPos yPos).le)
  · obtain ⟨δ,positive,σ,sign,interval⟩ := open_escape_fan_of_apex_not_interior
      geo yPos below left right leftApex rightApex (disjoint 0 1 (by decide))
    exact axis_fan yPos ⟨δ,positive,σ,sign,fun u within => (interval u within).1⟩

/-- A symmetric full-width height bound depending on both slopes and
the separation of the horizontal mirrors, with arbitrary apex placement. -/
theorem escape_below_joint_slope_height_any_apex
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q) (yPos : 0<y) (below : y<H)
    (left : (-k)*y<x) (right : x<q*y)
    (height : let a := max k q; let b := min k q
      a*(1+b*b)*y≤(2*a-b*(a*a-1))*H)
    (room : (K-2*H)*(max k q*y)≤min k q*K*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  by_cases ordered : q≤k
  · exact open_fan_below_joint_slope_height_ordered geo qPos ordered wide yPos below left right
      (by simpa [max_eq_left ordered,min_eq_right ordered] using height)
      (by simpa [max_eq_left ordered,min_eq_right ordered] using room) disjoint
  have order : k≤q := le_of_not_ge ordered
  have mapped := flipped_layout geo
  apply unflip_fan
  exact open_fan_below_joint_slope_height_ordered (by simpa only [neg_neg] using mapped)
    kPos order (by simpa only [mul_comm] using wide) yPos below
    (by linarith only [right]) (by linarith only [left])
    (by simpa [max_eq_right order,min_eq_left order] using height)
    (by simpa [max_eq_right order,min_eq_left order] using room) (flipped_disjoint disjoint)

#print axioms escape_below_joint_slope_height_any_apex

end OMA.S_mo_286155.FixedApex
