import ObtuseHeightTenSourceBand

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg AdaptiveApex
open ObtuseApexEscapeFan ObtuseNearApexEscape ReflectingCornerEscapeFan
open ObtuseDirectApexRegion (sourceCutoff)

/-- When the reflected apex aim lies in the angular escape region,
a trap's near mirror must start strictly to the right of that aim.
A small positive displacement handles exact equality with the tip. -/
theorem near_left_tip_right_of_apex_rebound_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q) (xLo : 0≤x)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (cutoff : x≤sourceCutoff k q*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    H*x/(2*H-y)<min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
  let V := 2*H-y
  let S := (H-y)/V
  let A := H*x/V
  let P := x-(-k)*V
  let Q := q*V-x
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  let hi := max (ms 2).startPoint.1 (ms 2).endPoint.1
  by_contra! start
  change min (ms 2).startPoint.1 (ms 2).endPoint.1≤A at start
  have hPos := yPos.trans below
  have yV : y<V := by dsimp [V]; linarith only [below]
  have vPos := yPos.trans yV
  have sPos : 0<S := div_pos (sub_pos.mpr below) vPos
  have pPos : 0<P := sub_pos.mpr ((mul_lt_mul_of_neg_left yV (neg_lt_zero.mpr kPos)).trans left)
  have qRoom : 0<Q := sub_pos.mpr (right.trans (mul_lt_mul_of_pos_left yV qPos))
  have tipPos : 0<L := right_tip_above_apex_of_no_fan geo (neg_lt_zero.mpr kPos)
    qPos yPos below left right apex (disjoint 0 1 (by decide)) noFan
  obtain ⟨_,apeInside⟩ := near_apex_aim_between_supports kPos qPos yPos below left right
  change A<q*H at apeInside
  have heightRoom : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have projectionRight : 0<q*K-x :=
    sub_pos.mpr (right.trans (mul_lt_mul_of_pos_left (below.trans geo.heights) qPos))
  have projection : x<x+(H-y)*(q*K-x)/(K-y) :=
    lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr below) projectionRight) heightRoom)
  have aLe : A≤x := (div_le_iff₀ vPos).mpr (by
    dsimp [V]
    nlinarith only [mul_nonneg (sub_nonneg.mpr below.le) xLo])
  have hiBound := (near_far_projection_bounds_of_no_fan geo (neg_lt_zero.mpr kPos)
    qPos (by linarith only [wide]) yPos below left right disjoint noFan).2
  have space : A<hi := aLe.trans_lt (projection.trans hiBound)
  let room := min P (min (L*Q/V) (min ((q*H-A)/S) ((hi-A)/S)))
  have roomPos : 0<room := lt_min pPos (lt_min (div_pos (mul_pos tipPos qRoom) vPos)
    (lt_min (div_pos (sub_pos.mpr apeInside) sPos) (div_pos (sub_pos.mpr space) sPos)))
  let d := room/2
  have positive : 0<d := half_pos roomPos
  have small : d<room := half_lt_self roomPos
  have aimRate : d<P := small.trans_le (min_le_left _ _)
  have gap : V*d<L*(d-(x-q*V)) := by
    have within := small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have raw := (lt_div_iff₀ vPos).mp within
    dsimp only [Q] at raw
    nlinarith only [raw,mul_pos tipPos positive]
  have inside : A+S*d<q*H := by
    have within := small.trans_le ((min_le_right _ _).trans
      ((min_le_right (L*Q/V) _).trans (min_le_left _ _)))
    have step := (lt_div_iff₀ sPos).mp within
    nlinarith only [step]
  have upper : A+S*d<hi := by
    have within := small.trans_le ((min_le_right _ _).trans
      ((min_le_right (L*Q/V) _).trans (min_le_right ((q*H-A)/S) _)))
    have step := (lt_div_iff₀ sPos).mp within
    nlinarith only [step]
  have present : (A+S*d,H)∈(ms 2).reflectingSegment :=
    horizontal_interior_of_strict_bounds geo.near (start.trans_lt (lt_add_of_pos_right _
      (mul_pos sPos positive))) upper
  have outward : x-d≤sourceCutoff k q*V := by
    change x≤sourceCutoff k q*V at cutoff
    linarith only [positive,cutoff]
  exact noFan (open_fan_via_near_at_offset geo kPos qPos wide yPos below left right
    positive outward aimRate gap inside present)

private theorem near_tip_for_height_ten_band_of_no_fan
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    {x : ℝ} (lo : (37/25:ℝ)≤x) (hi : x≤(38/25:ℝ))
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,9/10)) :
    (23/100:ℝ)<min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
  have mapped : Layout ms (-(3/5)) (17/10) 1 10 := by
    convert geo using 2
    ring
  have floor := near_left_tip_right_of_apex_rebound_of_no_fan mapped
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [lo]) (by norm_num)
    (by norm_num) (by linarith only [lo]) (by linarith only [hi])
    (MirrorSeparation.reflecting_closed apex)
    (by norm_num [sourceCutoff]; linarith only [hi]) disjoint noFan
  have above : (23/100:ℝ)<1*x/(2*1-9/10) := by norm_num; linarith only [lo]
  exact above.trans floor

/-- The near endpoint bound forces the far branch throughout
the height-ten band, so no near-endpoint assumption is required. -/
theorem far_extent_for_height_ten_band_without_near_assumption
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    {x : ℝ} (lo : (37/25:ℝ)≤x) (hi : x≤(38/25:ℝ))
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,9/10)) :
    (441/50:ℝ)<max (ms 3).startPoint.1 (ms 3).endPoint.1 := by
  have floor := near_tip_for_height_ten_band_of_no_fan geo lo hi apex disjoint noFan
  exact far_extent_for_height_ten_source_band_of_no_fan geo lo hi apex floor.le disjoint noFan

/-- The near-return branch is excluded throughout the band, leaving
a uniform necessary lower bound on the upper tip of the right tilt. -/
theorem right_mirror_reaches_upper_return_of_no_fan
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    {x : ℝ} (lo : (37/25:ℝ)≤x) (hi : x≤(38/25:ℝ))
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,9/10)) :
    (613/100:ℝ)≤max (ms 1).startPoint.2 (ms 1).endPoint.2 := by
  have floor := near_tip_for_height_ten_band_of_no_fan geo lo hi apex disjoint noFan
  exact (opposing_and_near_extents_for_height_ten_band_of_no_fan
    geo lo hi apex disjoint noFan).resolve_left (fun near => floor.not_gt near.2)

/-- An upper right tip below 6.13 suffices for an escape interval
throughout the source band, including arbitrarily low right tips. -/
theorem open_fan_for_height_ten_band_with_short_right_mirror
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    {x : ℝ} (lo : (37/25:ℝ)≤x) (hi : x≤(38/25:ℝ))
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (short : max (ms 1).startPoint.2 (ms 1).endPoint.2<(613/100:ℝ))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,9/10) := by
  by_contra noFan
  exact short.not_ge (right_mirror_reaches_upper_return_of_no_fan geo lo hi apex disjoint noFan)

#print axioms near_left_tip_right_of_apex_rebound_of_no_fan
#print axioms far_extent_for_height_ten_band_without_near_assumption
#print axioms right_mirror_reaches_upper_return_of_no_fan
#print axioms open_fan_for_height_ten_band_with_short_right_mirror

/-- The near endpoint controls how far above the apex the right
mirror may start. Here d is the offset that places the near
reflection exactly at the left tip. -/
theorem opposing_tip_bound_from_near_left_tip_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q) (xLo : 0≤x)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (cutoff : x≤sourceCutoff k q*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let V := 2*H-y
    let A := H*x/V
    let d := (min (ms 2).startPoint.1 (ms 2).endPoint.1-A)/((H-y)/V)
    min (ms 1).startPoint.2 (ms 1).endPoint.2≤V*d/(d+q*V-x) := by
  let V := 2*H-y
  let S := (H-y)/V
  let A := H*x/V
  let lo := min (ms 2).startPoint.1 (ms 2).endPoint.1
  let hi := max (ms 2).startPoint.1 (ms 2).endPoint.1
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  let d := (lo-A)/S
  let Q := q*V-x
  let P := x-(-k)*V
  have hPos := yPos.trans below
  have yV : y<V := by dsimp [V]; linarith only [below]
  have vPos := yPos.trans yV
  have sPos : 0<S := div_pos (sub_pos.mpr below) vPos
  have qPos' : 0<Q := sub_pos.mpr (right.trans (mul_lt_mul_of_pos_left yV qPos))
  have floor : A<lo := near_left_tip_right_of_apex_rebound_of_no_fan geo kPos qPos wide
    xLo yPos below left right apex cutoff disjoint noFan
  have dPos : 0<d := div_pos (sub_pos.mpr floor) sPos
  have atTip : A+S*d=lo := by
    dsimp only [d]
    rw [mul_comm S _,div_mul_cancel₀ _ sPos.ne']
    ring
  have gPos : 0<d+Q := add_pos dPos qPos'
  have tipPos : 0<L := right_tip_above_apex_of_no_fan geo (neg_lt_zero.mpr kPos)
    qPos yPos below left right apex (disjoint 0 1 (by decide)) noFan
  have rightExtent : hi<q*H := ObtuseApexDeparture.near_right_extent_of_no_fan geo
    kPos qPos wide yPos below left right disjoint noFan
  have span : lo<hi := by
    have diff : (ms 2).startPoint.1≠(ms 2).endPoint.1 :=
      fun eq => (ms 2).nondegenerate (Prod.ext eq (geo.near.1.trans geo.near.2.symm))
    rcases lt_or_gt_of_ne diff with lt | gt
    · simpa [lo,hi,min_eq_left lt.le,max_eq_right lt.le] using lt
    · simpa [lo,hi,min_eq_right gt.le,max_eq_left gt.le] using gt
  have loLeftOfSource : lo<x := by
    have first := (near_far_projection_bounds_of_no_fan geo (neg_lt_zero.mpr kPos)
      qPos (by linarith only [wide]) yPos below left right disjoint noFan).1
    have position : (-k)*K-x<0 := by
      nlinarith only [mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos)
        (hPos.trans geo.heights),xLo]
    exact first.trans (add_lt_of_neg_right _
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr below) position)
        (sub_pos.mpr (below.trans geo.heights))))
  have aPlusSp : A+S*P=x+k*(H-y) := by
    dsimp only [A,S,P]
    field_simp [vPos.ne']
    dsimp [V]
    ring
  have dLimit : d<P := by
    have pos := mul_pos kPos (sub_pos.mpr below)
    have step : A+S*d<A+S*P := by rw [atTip,aPlusSp]; linarith only [loLeftOfSource,pos]
    exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left step) sPos.le
  change L≤V*d/(d+q*V-x)
  by_contra! above
  have gap : V*d<L*(d+Q) := by
    apply (div_lt_iff₀ gPos).mp
    have eq : d+Q=d+q*V-x := by dsimp [Q]; ring
    rwa [eq]
  let room := min (P-d) (min ((L*(d+Q)-V*d)/V) ((hi-lo)/S))
  have roomPos : 0<room := lt_min (sub_pos.mpr dLimit)
    (lt_min (div_pos (sub_pos.mpr gap) vPos) (div_pos (sub_pos.mpr span) sPos))
  let e := room/2
  have ePos : 0<e := half_pos roomPos
  have eSmall : e<room := half_lt_self roomPos
  have high : A+S*(d+e)<hi := by
    have size := eSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have step := (lt_div_iff₀ sPos).mp size
    nlinarith only [atTip,step]
  have low : lo<A+S*(d+e) := by
    nlinarith only [atTip,mul_pos sPos ePos]
  have hit : (A+S*(d+e),H)∈(ms 2).reflectingSegment :=
    horizontal_interior_of_strict_bounds geo.near low high
  have nextGap : V*(d+e)<L*(d+e-(x-q*V)) := by
    have size := eSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have step := (lt_div_iff₀ vPos).mp size
    dsimp [Q] at step
    nlinarith only [step,mul_pos tipPos ePos]
  have nextAim : d+e<P := by
    have size := eSmall.trans_le (min_le_left _ _)
    linarith only [size]
  have nextOut : x-(d+e)≤sourceCutoff k q*V := by
    change x≤sourceCutoff k q*V at cutoff
    linarith only [cutoff,dPos,ePos]
  exact noFan (open_fan_via_near_at_offset geo kPos qPos wide yPos below left right
    (add_pos dPos ePos) nextOut nextAim nextGap (high.trans rightExtent) hit)

#print axioms opposing_tip_bound_from_near_left_tip_of_no_fan

end OMA.S_mo_286155.FixedApex
