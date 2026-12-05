import ObtuseJointSlopeHeight
import ObtuseNearApexTipBound

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions
open MirrorInteriorLeg MirrorEndpointPerturbation AdaptiveApex MirrorEndpointEvents
open ObtuseDirectTipAim MirrorClearPath
open ObtuseApexEscapeFan ObtuseNearApexEscape ReflectingCornerEscapeFan
open ObtuseDirectApexRegion (sourceCutoff negative_right_slope_below_cutoff cutoff_bounds)

private theorem near_landing_between_far_rates
    {ms : Fin 4 → Mirror} {k q H K x y s : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (rateLow : x-q*K≤s*(K-y)) (rateHigh : s*(K-y)≤k*K+x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    (x-s*(H-y),H)∈(ms 2).reflectingSegment := by
  have den : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have bPos : 0<H-y := sub_pos.mpr below
  obtain ⟨low, high⟩ := near_far_projection_bounds_of_no_fan geo (neg_lt_zero.mpr kPos)
    qPos (by linarith only [wide]) yPos below left right disjoint noFan
  have lowLanding : x+(H-y)*((-k)*K-x)/(K-y)≤x-s*(H-y) := by
    have term : (H-y)*((-k)*K-x)/(K-y)≤ -(s*(H-y)) := (div_le_iff₀ den).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left rateHigh bPos.le])
    linarith only [term]
  have highLanding : x-s*(H-y)≤x+(H-y)*(q*K-x)/(K-y) := by
    have term : -(s*(H-y))≤(H-y)*(q*K-x)/(K-y) := (le_div_iff₀ den).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left rateLow bPos.le])
    linarith only [term]
  exact horizontal_interior_of_strict_bounds geo.near
    (low.trans_le lowLanding) (highLanding.trans_lt high)

/-- A critical near-mirror aim clipped to the visible far-left corner gives a
necessary bound on the opposing tip, for every horizontal separation. -/
theorem finite_projection_right_tip_bound_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
    let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
    s<q ∧ s*(2*H-y)<x ∧ 0<L ∧ L≤(x-s*(2*H-y))/(q-s) := by
  let C := sourceCutoff k q
  let s := min C ((k*K+x)/(K-y))
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  let b := H-y
  let V := 2*H-y
  have bPos : 0<b := sub_pos.mpr below
  have yV : y<V := by dsimp [V]; linarith only [below]
  have vPos := yPos.trans yV
  have hPos := yPos.trans below
  have kFar := hPos.trans geo.heights
  have den : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans_le xLo
  have sCut : s≤C := min_le_left _ _
  have farBound : s*(K-y)≤k*K+x := (le_div_iff₀ den).mp (min_le_right _ _)
  have projectionPositive : 0<(k*K+x)/(K-y) :=
    div_pos (add_pos_of_pos_of_nonneg (mul_pos kPos kFar) xLo) den
  have sNegRight : -q<s :=
    lt_min (negative_right_slope_below_cutoff kPos wide)
      ((neg_lt_zero.mpr qPos).trans projectionPositive)
  have sNegLeft : -k<s :=
    lt_min (cutoff_bounds kPos qPos wide).1 ((neg_lt_zero.mpr kPos).trans projectionPositive)
  have beyond : s*V<x := by
    by_contra! close
    have aim : x/V≤s := (div_le_iff₀ vPos).mpr close
    have high := (mul_le_mul_of_nonneg_right aim den.le).trans farBound
    have xFar := right.trans (mul_lt_mul_of_pos_left (below.trans geo.heights) qPos)
    have low : x-q*K≤x/V*(K-y) :=
      (sub_nonpos.mpr xFar.le).trans (mul_nonneg (div_nonneg xLo vPos.le) den.le)
    have near := near_landing_between_far_rates geo kPos qPos wide yPos below left right
      low high disjoint noFan
    have landing : x-x/V*(H-y)=H*x/V := by
      field_simp [vPos.ne']
      dsimp [V]
      ring
    rw [landing] at near
    exact noFan (open_fan_via_near_cutoff geo kPos qPos wide yPos below left right apex near
      (close.trans (mul_le_mul_of_nonneg_right sCut vPos.le)) (disjoint 0 1 (by decide)))
  have sRight : s<q := lt_of_mul_lt_mul_right
    (beyond.trans (right.trans_le (mul_le_mul_of_nonneg_left yV.le qPos.le))) vPos.le
  have tipPositive : 0<L := right_tip_above_apex_of_no_fan geo (neg_lt_zero.mpr kPos)
    qPos yPos below left right (MirrorSeparation.reflecting_closed apex) (disjoint 0 1 (by decide)) noFan
  have aimLow : x-q*K≤s*(K-y) := by
    have term := mul_lt_mul_of_pos_right sNegRight den
    nlinarith only [term,right]
  have hit := near_landing_between_far_rates geo kPos qPos wide yPos below left right
    aimLow farBound disjoint noFan
  have cRight : x-s*b<q*H := by
    have term := mul_lt_mul_of_pos_right sNegRight bPos
    dsimp [b] at term ⊢
    nlinarith only [term,right]
  let d := x-s*V
  have offset : 0<d := sub_pos.mpr beyond
  have shifted : H*x/V+b/V*d=x-s*b := by
    field_simp [vPos.ne']
    dsimp [d,V,b]
    ring
  have aimRate : d<x-(-k)*V := by
    have term := mul_lt_mul_of_pos_right sNegLeft vPos
    dsimp [d]
    linarith only [term]
  have outward : x-d≤C*V := by
    have term := mul_le_mul_of_nonneg_right sCut vPos.le
    dsimp [d]
    linarith only [term]
  have tipBound : L≤d/(q-s) := by
    by_contra! high
    have exceeds := (div_lt_iff₀ (sub_pos.mpr sRight)).mp high
    have gap : V*d<L*(d-(x-q*V)) := by
      have eq : d-(x-q*V)=V*(q-s) := by dsimp [d]; ring
      rw [eq]
      nlinarith only [mul_lt_mul_of_pos_right exceeds vPos]
    have hitShift : (H*x/V+b/V*d,H)∈(ms 2).reflectingSegment := by rwa [shifted]
    have sideShift : H*x/V+b/V*d<q*H := by rwa [shifted]
    exact noFan (open_fan_via_near_at_offset geo kPos qPos wide yPos below left right
      offset outward aimRate gap sideShift hitShift)
  exact ⟨sRight,beyond,tipPositive,tipBound⟩

/-- When the apex mirror's cutoff is nonnegative, an opposing segment
at or above the source height leaves an open interval of escape rays. -/
theorem open_fan_of_left_apex_and_high_tip
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (cutoff : 0≤sourceCutoff k q)
    (highTip : y≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  by_cases direct : x≤sourceCutoff k q*y
  · exact open_fan_of_direct_cutoff geo kPos qPos wide yPos below left right
      (MirrorSeparation.reflecting_closed apex) (disjoint 0 1 (by decide)) direct
  have xLo := (mul_nonneg cutoff yPos.le).trans (lt_of_not_ge direct).le
  by_contra noFan
  obtain ⟨sRight, _, _, bound⟩ := finite_projection_right_tip_bound_of_no_fan
    geo kPos qPos wide xLo yPos below right apex disjoint noFan
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  change s<q at sRight
  change min (ms 1).startPoint.2 (ms 1).endPoint.2≤(x-s*(2*H-y))/(q-s) at bound
  have farPos := (yPos.trans below).trans geo.heights
  have den : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have sNonneg : 0≤s :=
    le_min cutoff (div_nonneg (add_nonneg (mul_nonneg kPos.le farPos.le) xLo) den.le)
  have lower := (le_div_iff₀ (sub_pos.mpr sRight)).mp (highTip.trans bound)
  nlinarith only [lower,right,mul_nonneg sNonneg (sub_nonneg.mpr below.le)]

/-- The high-tip criterion is independent of which tilted segment
contains the apex. When the apex is a tip or lies in the gap, the
downward aperture suffices. -/
theorem escape_when_opposing_tip_at_or_above_source
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (leftRule : (0,0)∈(ms 0).reflectingSegment →
      0≤sourceCutoff k q ∧ y≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (rightRule : (0,0)∈(ms 1).reflectingSegment →
      0≤sourceCutoff q k ∧ y≤min (ms 0).startPoint.2 (ms 0).endPoint.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  by_cases leftApex : (0,0)∈(ms 0).reflectingSegment
  · obtain ⟨cutoff, high⟩ := leftRule leftApex
    exact open_fan_of_left_apex_and_high_tip geo kPos qPos wide yPos below left right
      leftApex cutoff high disjoint
  by_cases rightApex : (0,0)∈(ms 1).reflectingSegment
  · obtain ⟨cutoff, high⟩ := rightRule rightApex
    let flip := ObtuseCornerReduction.flip
    let scene (i : Fin 4) := flip.mirror (ms (ObtuseApexAllSpans.swap i))
    have mapped : Layout scene (-q) k H K := by
      simpa only [neg_neg] using flipped_layout geo
    have corner : (0,0)∈(scene 0).reflectingSegment := by
      have maps := (MirrorFrame.map_reflectingSegment flip ((0,0):Point) (ms 1)).mpr rightApex
      simpa [scene,flip,ObtuseApexAllSpans.swap,ObtuseCornerReduction.flip_point] using maps
    have mirroredHigh : y≤min (scene 1).startPoint.2 (scene 1).endPoint.2 := by
      change y≤min (flip.point (ms 0).startPoint).2 (flip.point (ms 0).endPoint).2
      simpa only [flip,ObtuseCornerReduction.flip_point] using high
    have mirroredWide : 1≤q*k := by simpa only [mul_comm] using wide
    exact unflip_fan (open_fan_of_left_apex_and_high_tip mapped qPos kPos mirroredWide yPos below
      (by linarith only [right]) (by linarith only [left]) corner cutoff mirroredHigh
      (flipped_disjoint disjoint))
  obtain ⟨δ,positive,σ,sign,interval⟩ := open_escape_fan_of_apex_not_interior
    geo yPos below left right leftApex rightApex (disjoint 0 1 (by decide))
  exact axis_fan yPos ⟨δ,positive,σ,sign,fun u within => (interval u within).1⟩

/-- An exact example where the earlier spacing and slope assumptions
both fail, yet the clipped ray forces an opposing tip below 460/807. -/
theorem open_fan_for_far_height_ten
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (high : (460/807:ℝ)<min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (7/5,9/10) := by
  by_contra noFan
  have mapped : Layout ms (-(3/5)) (17/10) 1 10 := by
    convert geo using 2
    ring
  obtain ⟨_, _, _, forced⟩ := finite_projection_right_tip_bound_of_no_fan
    (x := 7/5) (y := 9/10) mapped (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) apex disjoint noFan
  have picked : min (sourceCutoff (3/5) (17/10))
      (((3/5:ℝ)*10+7/5)/(10-9/10)) = ((3/5:ℝ)*10+7/5)/(10-9/10) :=
    min_eq_right (by norm_num [sourceCutoff])
  rw [picked] at forced
  norm_num at forced
  exact (not_le_of_gt high) (forced.elim
    (fun atStart => (min_le_left _ _).trans atStart)
    (fun atEnd => (min_le_right _ _).trans atEnd))

#print axioms finite_projection_right_tip_bound_of_no_fan
#print axioms escape_when_opposing_tip_at_or_above_source
#print axioms open_fan_for_far_height_ten

/-- The height of the right reflection after shifting the near-mirror
landing by e from the critical aim of rate s. -/
noncomputable def shiftedRightHeight (q H x y s e : ℝ) : ℝ :=
  ((H-y)*(x-s*(2*H-y))+e*(2*H-y))/((H-y)*(q-s)+e)

/-- An interval of rays just to the right of the clipped aim is forced
to reflect in order from the near horizontal and the right tilted
mirror. The right contact has an explicit height on the interval. -/
theorem finite_projection_shifted_prefix_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
    let c := x-s*(H-y)
    ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ,
      let h := shiftedRightHeight q H x y s e
      min (ms 1).startPoint.2 (ms 1).endPoint.2<h ∧ h<H ∧
      ClearPrefix ms ⟨(x,y),(c+e-x,H-y)⟩ [2,1]
        ⟨(q*h,h),reflected (ms 1) (c+e-x,-(H-y))⟩ := by
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  let b := H-y
  let V := 2*H-y
  let c := x-s*b
  have bPos : 0<b := sub_pos.mpr below
  have hV : H<V := by dsimp [V]; linarith only [below]
  have hPos := yPos.trans below
  have kFar := hPos.trans geo.heights
  have den : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans_le xLo
  obtain ⟨smaller,beyond,tipPos,tipBound⟩ :=
    finite_projection_right_tip_bound_of_no_fan geo kPos qPos wide xLo yPos below right
      apex disjoint noFan
  change s<q at smaller
  change s*V<x at beyond
  change L≤(x-s*V)/(q-s) at tipBound
  have projPos : 0<(k*K+x)/(K-y) :=
    div_pos (add_pos_of_pos_of_nonneg (mul_pos kPos kFar) xLo) den
  have sNegRight : -q<s := lt_min (negative_right_slope_below_cutoff kPos wide)
    ((neg_lt_zero.mpr qPos).trans projPos)
  have sNegLeft : -k<s := lt_min (cutoff_bounds kPos qPos wide).1
    ((neg_lt_zero.mpr kPos).trans projPos)
  have cLeft : (-k)*H<c := by
    dsimp [c,b,V] at beyond ⊢
    nlinarith only [beyond,mul_lt_mul_of_pos_right sNegLeft hPos]
  have cRight : c<q*H := by
    dsimp [c,b]
    nlinarith only [right,mul_lt_mul_of_pos_right sNegRight bPos]
  have aimLow : x-q*K≤s*(K-y) := by
    nlinarith only [right,mul_lt_mul_of_pos_right sNegRight den]
  have aimHigh : s*(K-y)≤k*K+x := (le_div_iff₀ den).mp (min_le_right _ _)
  have near := near_landing_between_far_rates geo kPos qPos wide yPos below left right
    aimLow aimHigh disjoint noFan
  have top : H≤max (ms 1).startPoint.2 (ms 1).endPoint.2 := by
    by_contra! tooShort
    have miss : (q*H,H)∉(ms 1).closedSegment :=
      fun on => (not_le_of_gt tooShort) (height_range on).2
    exact noFan (near_corner_escape_fan geo (neg_lt_zero.mpr kPos) qPos yPos below left right miss)
  let h₀ := (x-s*V)/(q-s)
  have gPos := sub_pos.mpr smaller
  have h₀Eq : h₀*(q-s)=x-s*V := div_mul_cancel₀ _ gPos.ne'
  have h₀Hi : h₀<H := by
    apply (div_lt_iff₀ gPos).mpr
    dsimp [c,b,V] at cRight ⊢
    nlinarith only [cRight]
  let B := b*(q-s)
  have BPos : 0<B := mul_pos bPos gPos
  have base : B*h₀=b*(x-s*V) := by
    dsimp only [B]
    rw [mul_assoc,mul_comm (q-s) h₀,h₀Eq]
  let hi := max (ms 2).startPoint.1 (ms 2).endPoint.1
  have room := ObtuseNearEndpointJump.horizontal_reflecting_range geo.near near
  let δ := min (q*H-c) (hi-c)
  refine ⟨δ,lt_min (sub_pos.mpr cRight) (sub_pos.mpr room.2),?_⟩
  intro e span
  let z := c+e
  let r : Ray := ⟨(x,y),(z-x,b)⟩
  let a : Ray := ⟨(z,H),(z-x,-b)⟩
  have moves : c<z := lt_add_of_pos_right _ span.1
  have zLeft : (-k)*H<z := cLeft.trans moves
  have zRight : z<q*H := by
    have space := span.2.trans_le (min_le_left (q*H-c) (hi-c))
    dsimp [z]
    linarith only [space]
  have zHi : z<hi := by
    have space := span.2.trans_le (min_le_right (q*H-c) (hi-c))
    dsimp [z]
    linarith only [space]
  have present : (z,H)∈(ms 2).reflectingSegment :=
    horizontal_interior_of_strict_bounds geo.near (room.1.trans moves) zHi
  obtain ⟨first,after⟩ := near_contact_at geo below left right zLeft zRight
    (MirrorSeparation.reflecting_closed present)
  change ClosedFirst ms r 2 1 at first
  change afterHit r (ms 2) 1=a at after
  have landing : advance r.origin r.direction 1=(z,H) := congrArg Ray.origin after
  have firstPath : ClearPrefix ms r [2] a := by
    rw [←after]
    exact extend_at_interior_contact .nil first (landing.symm ▸ present)
  let h := shiftedRightHeight q H x y s e
  have denom : 0<B+e := add_pos BPos span.1
  have hEq : h*(B+e)=B*h₀+e*V := by
    unfold h shiftedRightHeight
    change (b*(x-s*V)+e*V)/(B+e)*(B+e)=_
    rw [div_mul_cancel₀ _ denom.ne', base]
  have hLo : h₀<h := by
    have field : h=(B*h₀+e*V)/(B+e) := (eq_div_iff denom.ne').mpr hEq
    rw [field]
    apply (lt_div_iff₀ denom).mpr
    nlinarith only [mul_lt_mul_of_pos_right (h₀Hi.trans hV) span.1]
  have hHi : h<H := by
    apply lt_of_mul_lt_mul_right _ denom.le
    rw [hEq]
    have margin := mul_lt_mul_of_pos_right zRight bPos
    change (c+e)*b<q*H*b at margin
    dsimp [V,c,b,B] at base margin ⊢
    nlinarith only [base,margin]
  have lower : L<h := tipBound.trans_lt hLo
  have inRight : (q*h,h)∈(ms 1).reflectingSegment :=
    tilted_reflecting_of_height_bounds geo.right lower (hHi.trans_le top)
  let t := (H-h)/b
  have tPos : 0<t := div_pos (sub_pos.mpr hHi) bPos
  have arrival : advance a.origin a.direction t=(q*h,h) := by
    apply Prod.ext
    · have eq : b*z+(H-h)*(z-x)=b*(q*h) := by
        dsimp [z,c,V,B,b] at base hEq ⊢
        nlinarith only [hEq,base]
      change z+((H-h)/b)*(z-x)=q*h
      field_simp [bPos.ne']
      nlinarith only [eq]
    · change H+((H-h)/b)*(-b)=h
      field_simp [bPos.ne']
      ring
  have rate : sideValue q a.direction=B+e := by
    dsimp [a,sideValue,z,c,B]
    ring
  have hitClosed : ClosedContact a (ms 1) t :=
    ⟨tPos,arrival.symm ▸ (MirrorSeparation.reflecting_closed inRight),
      transverse_to_tilt geo.right (by rw [rate]; exact denom.ne')⟩
  have hPositive : 0<h := tipPos.trans lower
  have endLeft : 0<sideValue (-k) (q*h,h) := by
    dsimp [sideValue]
    nlinarith only [mul_pos (add_pos kPos qPos) hPositive]
  have stop : InTriangle (-k) q H (q*h,h) := ⟨endLeft.le,(sub_self _).le,hHi.le⟩
  have second := first_of_leg geo hitClosed ⟨(sub_pos.mpr zLeft).le,(sub_neg.mpr zRight).le,le_rfl⟩
    (arrival.symm ▸ stop) (Or.inl (sub_pos.mpr zLeft)) (Or.inl (sub_neg.mpr zRight))
    (Or.inr (by rw [arrival]; exact hHi))
  have full := extend_at_interior_contact firstPath second (arrival.symm ▸ inRight)
  refine ⟨lower,hHi,?_⟩
  have next : afterHit a (ms 1) t=(⟨(q*h,h),reflected (ms 1) (z-x,-b)⟩ : Ray) := by
    simp only [afterHit,arrival,a]
  rw [next] at full
  exact full

#print axioms finite_projection_shifted_prefix_of_no_fan

/-- The next support crossing lies inside the triangle if the limiting
left crossing is strictly below H. Under that inequality, all rays
in a one-sided interval have three actual interior reflections. -/
theorem finite_projection_shifted_left_return_with_projection_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (crossesBelow :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let A := q*q-1+2*q*k
      let F := (A*s+(2*q-k*(q*q-1)))*(H-y)
      (1+q*q)*((H-y)*(x-s*(2*H-y)))<H*F)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
    let c := x-s*(H-y)
    ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ, ∃ Y∈Set.Ioo (0:ℝ) H,
      Y*sideValue (-k) (reflected (ms 0) (reflected (ms 1) (c+e-x,-(H-y))))=
        (H-y)*(x-s*(2*H-y))+e*(2*H-y) ∧
      ClearPrefix ms ⟨(x,y),(c+e-x,H-y)⟩ [2,1,0]
        ⟨((-k)*Y,Y),reflected (ms 0) (reflected (ms 1) (c+e-x,-(H-y)))⟩ := by
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let b := H-y
  let V := 2*H-y
  let c := x-s*b
  let A := q*q-1+2*q*k
  let F := (A*s+(2*q-k*(q*q-1)))*b
  let N := b*(x-s*V)
  let Q := 1+q*q
  let B := b*(q-s)
  change Q*N<H*F at crossesBelow
  have hPos := yPos.trans below
  have vPos : 0<V := by dsimp [V]; linarith only [below,hPos]
  have bPos := sub_pos.mpr below
  have aPos : 0<A := by dsimp [A]; nlinarith only [wide,sq_nonneg q]
  have qDen : 0<Q := AcuteCapRates.denom_pos q
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans_le xLo
  obtain ⟨smaller,beyond,tipPos,_⟩ := finite_projection_right_tip_bound_of_no_fan
    geo kPos qPos wide xLo yPos below right apex disjoint noFan
  change s<q at smaller
  change s*V<x at beyond
  have nPos : 0<N := mul_pos bPos (sub_pos.mpr beyond)
  have bRate : 0<B := mul_pos bPos (sub_pos.mpr smaller)
  obtain ⟨δ,δPos,prefixFor⟩ := finite_projection_shifted_prefix_of_no_fan
    geo kPos qPos wide xLo yPos below right apex disjoint noFan
  obtain ⟨leftCorner,_,_⟩ := corners_of_no_fan geo (neg_lt_zero.mpr kPos) qPos yPos below
    (by linarith only [wide]) left right disjoint noFan
  have leftLower : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0 :=
    (height_range (MirrorSeparation.reflecting_closed apex)).1
  have leftUpper : H≤max (ms 0).startPoint.2 (ms 0).endPoint.2 :=
    (height_range leftCorner).2
  let room := (H*F-Q*N)/(H*A+Q*V)
  have roomDen : 0<H*A+Q*V := add_pos (mul_pos hPos aPos) (mul_pos qDen vPos)
  have roomPos : 0<room := div_pos (sub_pos.mpr crossesBelow) roomDen
  refine ⟨min δ room,lt_min δPos roomPos,?_⟩
  intro e span
  obtain ⟨hLow,hHi,path⟩ := prefixFor e ⟨span.1,span.2.trans_le (min_le_left _ _)⟩
  let h := shiftedRightHeight q H x y s e
  let w := reflected (ms 1) (c+e-x,-b)
  let r : Ray := ⟨(q*h,h),w⟩
  let E := F-A*e
  let Y := Q*(N+e*V)/E
  change h<H at hHi
  have hPositive : 0<h := tipPos.trans hLow
  have fit := (lt_div_iff₀ roomDen).mp (span.2.trans_le (min_le_right δ room))
  have rise : 0<N+e*V := add_pos nPos (mul_pos span.1 vPos)
  have yBound : Q*(N+e*V)<H*E := by
    dsimp [E]
    nlinarith only [fit]
  have ePos : 0<E := pos_of_mul_pos_right ((mul_pos qDen rise).trans yBound) hPos.le
  have yPos' : 0<Y := div_pos (mul_pos qDen rise) ePos
  have yHi : Y<H := (div_lt_iff₀ ePos).mpr yBound
  have hEq : h*(B+e)=N+e*V :=
    div_mul_cancel₀ _ (add_pos bRate span.1).ne'
  have turn := ObtuseDirectTipEscape.reflection_coordinates geo.right (c+e-x,-b)
  have pScaled : sideValue (-k) w*Q= -E := by
    have first := turn.1
    have second := turn.2
    change w.1*Q=(q*q-1)*(c+e-x)+2*q*(-b) at first
    change w.2*Q=2*q*(c+e-x)+(1-q*q)*(-b) at second
    change (w.1-(-k)*w.2)*Q= -E
    dsimp [E,F,A,c] at first second ⊢
    nlinarith only [first,congrArg (fun z : ℝ => k*z) second]
  have qRate : sideValue q w= -(B+e) := by
    change sideValue q (reflected (ms 1) (c+e-x,-b))=_
    rw [own_turn geo.right]
    dsimp [sideValue,B,c]
    ring
  let t := (k+q)*h*Q/E
  have timePos : 0<t := div_pos (mul_pos (mul_pos (add_pos kPos qPos) hPositive) qDen) ePos
  have tEq : t*E=(k+q)*h*Q := div_mul_cancel₀ _ ePos.ne'
  let z := advance r.origin r.direction t
  have onLeft : sideValue (-k) z=0 := by
    have side0 : sideValue (-k) r.origin=(k+q)*h := by dsimp [r,sideValue]; ring
    change sideValue (-k) (advance r.origin r.direction t)=0
    rw [sideValue_advance,side0]
    apply (mul_left_inj' qDen.ne').mp
    change ((k+q)*h+t*sideValue (-k) w)*Q=0*Q
    calc
      _ = (k+q)*h*Q+t*(sideValue (-k) w*Q) := by ring
      _ = 0*Q := by rw [pScaled]; linarith only [tEq,show t*(-E)= -(t*E) by ring]
  have onRight : sideValue q z= -(k+q)*Y := by
    have side0 : sideValue q r.origin=0 := sub_self _
    change sideValue q (advance r.origin r.direction t)=_
    rw [sideValue_advance,side0,zero_add]
    change t*sideValue q w=_
    rw [qRate]
    apply (mul_left_inj' ePos.ne').mp
    have yEq : Y*E=Q*(N+e*V) := div_mul_cancel₀ _ ePos.ne'
    calc
      t*(-(B+e))*E = -(t*E)*(B+e) := by ring
      _ = -(k+q)*Q*(h*(B+e)) := by rw [tEq]; ring
      _ = -(k+q)*(Y*E) := by rw [hEq,yEq]; ring
      _ = _ := by ring
  have arrival : z=((-k)*Y,Y) := by
    change z.1-(-k)*z.2=0 at onLeft
    change z.1-q*z.2= -(k+q)*Y at onRight
    have equalY : (k+q)*(z.2-Y)=0 := by nlinarith only [onLeft,onRight]
    have vertical : z.2=Y :=
      sub_eq_zero.mp ((mul_eq_zero.mp equalY).resolve_left (add_pos kPos qPos).ne')
    apply Prod.ext
    · change z.1=(-k)*Y
      rw [←vertical]
      linarith only [onLeft]
    · exact vertical
  have interior : ((-k)*Y,Y)∈(ms 0).reflectingSegment :=
    tilted_reflecting_of_height_bounds geo.left (leftLower.trans_lt yPos') (yHi.trans_le leftUpper)
  have transverse : sideValue (-k) w≠0 := by
    intro zero
    rw [zero,zero_mul] at pScaled
    linarith only [pScaled,ePos]
  have landed : z∈(ms 0).reflectingSegment := by rw [arrival]; exact interior
  have contact : ClosedContact r (ms 0) t :=
    ⟨timePos,MirrorSeparation.reflecting_closed landed,
      transverse_to_tilt geo.left transverse⟩
  have pStart : 0<sideValue (-k) r.origin := by
    dsimp [sideValue,r]
    nlinarith only [mul_pos (add_pos kPos qPos) hPositive]
  have qEnd : sideValue q z<0 := by
    rw [onRight]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (add_pos kPos qPos)) yPos'
  have stop : InTriangle (-k) q H z :=
    ⟨onLeft.ge,qEnd.le,(congrArg Prod.snd arrival).trans_le yHi.le⟩
  have first := first_of_leg geo contact ⟨pStart.le,(sub_self _).le,hHi.le⟩ stop
    (Or.inl pStart) (Or.inr qEnd) (Or.inl hHi)
  change ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1] r at path
  have full := extend_at_interior_contact path first landed
  have next : afterHit r (ms 0) t=(⟨((-k)*Y,Y),reflected (ms 0) w⟩ : Ray) := by
    change (⟨z,reflected (ms 0) w⟩ : Ray)=_
    rw [arrival]
  rw [next] at full
  have flux : Y*sideValue (-k) (reflected (ms 0) w)=N+e*V := by
    rw [own_turn geo.left]
    apply (mul_left_inj' qDen.ne').mp
    have yEq : Y*E=Q*(N+e*V) := div_mul_cancel₀ _ ePos.ne'
    calc
      Y*(-sideValue (-k) w)*Q = -(Y*(sideValue (-k) w*Q)) := by ring
      _ = Y*E := by rw [pScaled]; ring
      _ = (N+e*V)*Q := by rw [yEq]; ring
  exact ⟨Y,⟨yPos',yHi⟩,flux,full⟩

#print axioms finite_projection_shifted_left_return_with_projection_of_no_fan

theorem finite_projection_shifted_left_return_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (crossesBelow :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let A := q*q-1+2*q*k
      let F := (A*s+(2*q-k*(q*q-1)))*(H-y)
      (1+q*q)*((H-y)*(x-s*(2*H-y)))<H*F)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
    let c := x-s*(H-y)
    ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ, ∃ Y∈Set.Ioo (0:ℝ) H,
      ClearPrefix ms ⟨(x,y),(c+e-x,H-y)⟩ [2,1,0]
        ⟨((-k)*Y,Y),reflected (ms 0) (reflected (ms 1) (c+e-x,-(H-y)))⟩ := by
  obtain ⟨δ,positive,forShift⟩ := finite_projection_shifted_left_return_with_projection_of_no_fan
    geo kPos qPos wide xLo yPos below right apex crossesBelow disjoint noFan
  refine ⟨δ,positive,?_⟩
  intro e span
  obtain ⟨Y,inside,_,path⟩ := forShift e span
  exact ⟨Y,inside,path⟩

#print axioms finite_projection_shifted_left_return_of_no_fan

/-- The height-ten example requires the clipped ray family and its
first three interior reflections if there is no escape interval. -/
theorem three_reflections_for_far_height_ten_of_no_fan
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (7/5,9/10)) :
    ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ, ∃ Y∈Set.Ioo (0:ℝ) 1,
      ClearPrefix ms ⟨(7/5,9/10),(120/91+e-7/5,1-9/10)⟩ [2,1,0]
        ⟨((-3/5)*Y,Y),reflected (ms 0) (reflected (ms 1) (120/91+e-7/5,-(1-9/10)))⟩ := by
  have mapped : Layout ms (-(3/5)) (17/10) 1 10 := by
    convert geo using 2
    ring
  have picked : min (sourceCutoff (3/5) (17/10))
      (((3/5:ℝ)*10+7/5)/(10-9/10)) = ((3/5:ℝ)*10+7/5)/(10-9/10) :=
    min_eq_right (by norm_num [sourceCutoff])
  have finite := finite_projection_shifted_left_return_of_no_fan (x := 7/5) (y := 9/10)
    mapped (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) apex (by rw [picked]; norm_num) disjoint noFan
  have aim : (7/5:ℝ)-(((3/5:ℝ)*10+7/5)/(10-9/10))*(1-9/10)=120/91 := by
    norm_num
  simpa only [picked,aim,neg_div] using finite

#print axioms three_reflections_for_far_height_ten_of_no_fan

/-- Direction after the right and left tilted reflections, indexed
by displacement e along the first horizontal mirror. -/
noncomputable def shiftedReturnDirection (ms : Fin 4 → Mirror) (b s e : ℝ) : Point :=
  reflected (ms 0) (reflected (ms 1) (e-s*b,-b))

theorem shiftedReturnDirection_affine (ms : Fin 4 → Mirror) (b s e : ℝ) :
    let v := shiftedReturnDirection ms b s 0
    let d := reflected (ms 0) (reflected (ms 1) (1,0))
    shiftedReturnDirection ms b s e=(v.1+e*d.1,v.2+e*d.2) := by
  apply Prod.ext <;> dsimp [shiftedReturnDirection,reflected,dot] <;> ring

private theorem horizontal_miss_persists {m : Mirror} {P N V : ℝ} (line : base m P)
    {v d : Point} (up : 0<v.2) (miss : ((P*v.1-N)/v.2,P)∉m.closedSegment) :
    HoldsNear 0 (fun e =>
      P*(v.1+e*d.1)-(N+e*V)<min m.startPoint.1 m.endPoint.1*(v.2+e*d.2) ∨
      max m.startPoint.1 m.endPoint.1*(v.2+e*d.2)<P*(v.1+e*d.1)-(N+e*V)) := by
  let lo := min m.startPoint.1 m.endPoint.1
  let hi := max m.startPoint.1 m.endPoint.1
  by_cases low : (P*v.1-N)/v.2<lo
  · have positive : 0<(lo*v.2-(P*v.1-N))+(lo*d.2-P*d.1+V)*0 :=
      by simpa only [mul_zero,add_zero] using sub_pos.mpr ((div_lt_iff₀ up).mp low)
    apply (affine_positive positive).imp
    intro e h
    left
    dsimp [lo] at h
    nlinarith only [h]
  · have high : hi<(P*v.1-N)/v.2 := by
      by_contra! bounded
      exact miss ((ObtuseCornerReduction.horizontal_closed line _).mpr
        ⟨le_of_not_gt low,bounded⟩)
    have positive : 0<(P*v.1-N-hi*v.2)+(P*d.1-V-hi*d.2)*0 :=
      by simpa only [mul_zero,add_zero] using sub_pos.mpr ((lt_div_iff₀ up).mp high)
    apply (affine_positive positive).imp
    intro e h
    right
    dsimp [hi] at h
    nlinarith only [h]

theorem horizontal_contact_projects
    {m : Mirror} {P N : ℝ} (line : base m P)
    {k Y : ℝ} {v : Point} (up : 0<v.2) (flux : Y*sideValue (-k) v=N)
    {t : ℝ} (hit : ClosedContact ⟨((-k)*Y,Y),v⟩ m t) :
    ((P*v.1-N)/v.2,P)∈m.closedSegment := by
  let r : Ray := ⟨((-k)*Y,Y),v⟩
  let z := advance r.origin r.direction t
  have atLevel : z.2=P := level_at_closed_point line hit.2.1
  have on : (z.1,P)∈m.closedSegment := by
    rw [←atLevel]
    exact hit.2.1
  have coordinate : z.1*v.2=P*v.1-N := by
    change Y+t*v.2=P at atLevel
    change Y*(v.1-(-k)*v.2)=N at flux
    change (((-k)*Y+t*v.1)*v.2)=_
    nlinarith only [flux,congrArg (fun p : ℝ => p*v.1) atLevel]
  rw [←coordinate,mul_div_cancel_right₀ _ up.ne']
  exact on

/-- No escape fan requires the near and far mirrors to cover an
entire one-sided interval of projected return positions between them. -/
theorem shifted_return_horizontal_coverage_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (crossesBelow :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let A := q*q-1+2*q*k
      let F := (A*s+(2*q-k*(q*q-1)))*(H-y)
      (1+q*q)*((H-y)*(x-s*(2*H-y)))<H*F)
    (towardHorizontals :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      0<v.2 ∧ sideValue q v<0)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
    let b := H-y
    let V := 2*H-y
    let N := b*(x-s*V)
    ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ,
      let w := shiftedReturnDirection ms b s e
      0<w.2 ∧ (((H*w.1-(N+e*V))/w.2,H)∈(ms 2).closedSegment ∨
        ((K*w.1-(N+e*V))/w.2,K)∈(ms 3).closedSegment) := by
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let b := H-y
  let V := 2*H-y
  let N := b*(x-s*V)
  let c := x-s*b
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  obtain ⟨up,inward⟩ := towardHorizontals
  change 0<v.2 at up
  change sideValue q v<0 at inward
  have upStays : HoldsNear 0 (fun e => 0<v.2+e*d.2) := by
    apply (affine_positive (b := d.2) (u := 0) (by simpa using up)).imp
    intro e h
    simpa only [mul_comm d.2 e] using h
  have rightStays : HoldsNear 0 (fun e => sideValue q (v.1+e*d.1,v.2+e*d.2)<0) := by
    have pos : 0<(-sideValue q v)+(-sideValue q d)*0 := by simpa using inward
    apply (affine_positive pos).imp
    intro e h
    dsimp [sideValue] at h ⊢
    nlinarith only [h]
  obtain ⟨ε,εPos,stable⟩ := upStays.and rightStays
  obtain ⟨δ,δPos,prefixFor⟩ := finite_projection_shifted_left_return_with_projection_of_no_fan
    geo kPos qPos wide xLo yPos below right apex crossesBelow disjoint noFan
  let limit := if 0<s*b then s*b else 1
  have limitPos : 0<limit := by dsimp [limit]; split <;> positivity
  let u := min (min δ ε) limit
  have uPos : 0<u := lt_min (lt_min δPos εPos) limitPos
  refine ⟨u,uPos,?_⟩
  intro e span
  have ePos := span.1
  have eSmall := span.2
  have eδ : e<δ := eSmall.trans_le ((min_le_left _ _).trans (min_le_left δ ε))
  have eε : e<ε := eSmall.trans_le ((min_le_left _ _).trans (min_le_right δ ε))
  have eLimit : e<limit := eSmall.trans_le (min_le_right _ _)
  have shiftClose : |e-0|<ε := by simpa only [sub_zero,abs_of_pos ePos] using eε
  obtain ⟨stillUp,stillIn⟩ := stable e shiftClose
  obtain ⟨Y,Yinside,flux,path⟩ := prefixFor e ⟨ePos,eδ⟩
  let w := shiftedReturnDirection ms b s e
  have wEq : w=(v.1+e*d.1,v.2+e*d.2) := shiftedReturnDirection_affine ms b s e
  have wDirection : w=reflected (ms 0) (reflected (ms 1) (c+e-x,-b)) := by
    unfold w shiftedReturnDirection
    rw [show c+e-x=e-s*b by dsimp [c]; ring]
  have axis : c+e-x≠0 := by
    rw [show c+e-x=e-s*b by dsimp [c]; ring]
    by_cases pos : 0<s*b
    · have bound : e<s*b := by simpa only [limit,if_pos pos] using eLimit
      exact (sub_neg.mpr bound).ne
    · exact (sub_pos.mpr ((le_of_not_gt pos).trans_lt ePos)).ne'
  let r : Ray := ⟨((-k)*Y,Y),w⟩
  have path' : ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1,0] r := by
    simpa only [r,wDirection] using path
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans_le xLo
  obtain ⟨j,t,hit⟩ := contact_after_interior_prefix_of_no_fan axis
    (source_outside_layout geo left right below) disjoint path' noFan
  have balanced : Y*sideValue (-k) w=N+e*V := by
    rw [wDirection]
    exact flux
  have bPos : 0<b := sub_pos.mpr below
  have vPos : 0<V := by dsimp [V]; linarith only [yPos,below]
  have shift := finite_projection_right_tip_bound_of_no_fan geo kPos qPos wide
    xLo yPos below right apex disjoint noFan
  have ratePos : 0<sideValue (-k) w := by
    have beyond : s*V<x := shift.2.1
    have inc : 0<N+e*V := add_pos (mul_pos bPos (sub_pos.mpr beyond)) (mul_pos ePos vPos)
    rw [←balanced] at inc
    exact pos_of_mul_pos_right inc Yinside.1.le
  have wUp : 0<w.2 := by simpa only [wEq] using stillUp
  refine ⟨wUp,?_⟩
  rcases index_values j with rfl | rfl | rfl | rfl
  · have on := side_at_closed_point geo.left hit.2.1
    rw [sideValue_advance] at on
    change ((-k)*Y-(-k)*Y)+t*sideValue (-k) w=0 at on
    linarith only [on,mul_pos hit.1 ratePos]
  · have before : sideValue q r.origin<0 := by
      change (-k)*Y-q*Y<0
      nlinarith only [mul_pos (add_pos kPos qPos) Yinside.1]
    have rate : sideValue q w<0 := by simpa only [wEq] using stillIn
    have on := side_at_closed_point geo.right hit.2.1
    rw [sideValue_advance] at on
    exact ((add_neg before (mul_neg_of_pos_of_neg hit.1 rate)).ne on).elim
  · exact Or.inl (horizontal_contact_projects geo.near wUp balanced hit)
  · exact Or.inr (horizontal_contact_projects geo.far wUp balanced hit)

#print axioms shifted_return_horizontal_coverage_of_no_fan

/-- If the limiting return points miss both horizontal segments and
the return direction stays between the two tilted supports, there is
an open interval of escaping rays. -/
theorem open_fan_when_shifted_return_misses_horizontals
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (crossesBelow :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let A := q*q-1+2*q*k
      let F := (A*s+(2*q-k*(q*q-1)))*(H-y)
      (1+q*q)*((H-y)*(x-s*(2*H-y)))<H*F)
    (returnMisses :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      let N := (H-y)*(x-s*(2*H-y))
      0<v.2 ∧ sideValue q v<0 ∧
      ((H*v.1-N)/v.2,H)∉(ms 2).closedSegment ∧
      ((K*v.1-N)/v.2,K)∉(ms 3).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  by_contra noFan
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let b := H-y
  let V := 2*H-y
  let N := b*(x-s*V)
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  obtain ⟨up,inward,nearMiss,farMiss⟩ := returnMisses
  change 0<v.2 at up
  change ((H*v.1-N)/v.2,H)∉(ms 2).closedSegment at nearMiss
  change ((K*v.1-N)/v.2,K)∉(ms 3).closedSegment at farMiss
  obtain ⟨δ,δPos,cover⟩ := shifted_return_horizontal_coverage_of_no_fan
    geo kPos qPos wide xLo yPos below right apex crossesBelow ⟨up,inward⟩ disjoint noFan
  have nearStays := horizontal_miss_persists geo.near (V := V) (d := d) up nearMiss
  have farStays := horizontal_miss_persists geo.far (V := V) (d := d) up farMiss
  obtain ⟨ε,εPos,miss⟩ := nearStays.and farStays
  let limit := min δ ε
  have limitPos : 0<limit := lt_min δPos εPos
  let e := limit/2
  have ePos : 0<e := half_pos limitPos
  have eSmall : e<limit := half_lt_self limitPos
  have eδ : e<δ := eSmall.trans_le (min_le_left δ ε)
  have eε : e<ε := eSmall.trans_le (min_le_right δ ε)
  obtain ⟨wUp,covered⟩ := cover e ⟨ePos,eδ⟩
  obtain ⟨stillNear,stillFar⟩ := miss e (by simpa only [sub_zero,abs_of_pos ePos] using eε)
  let w := shiftedReturnDirection ms b s e
  have wEq : w=(v.1+e*d.1,v.2+e*d.2) := shiftedReturnDirection_affine ms b s e
  change 0<w.2 at wUp
  have excludes {m : Mirror} {P : ℝ} (line : base m P)
      (missed : P*(v.1+e*d.1)-(N+e*V)<min m.startPoint.1 m.endPoint.1*(v.2+e*d.2) ∨
        max m.startPoint.1 m.endPoint.1*(v.2+e*d.2)<P*(v.1+e*d.1)-(N+e*V)) :
      ((P*w.1-(N+e*V))/w.2,P)∉m.closedSegment := by
    intro on
    obtain ⟨lo,hi⟩ := (ObtuseCornerReduction.horizontal_closed line _).mp on
    have low := (le_div_iff₀ wUp).mp lo
    have high := (div_le_iff₀ wUp).mp hi
    rw [wEq] at low high
    exact missed.elim (not_lt_of_ge low) (not_lt_of_ge high)
  exact covered.elim (excludes geo.near stillNear) (excludes geo.far stillFar)

#print axioms open_fan_when_shifted_return_misses_horizontals

/-- Exact limiting upward direction after the two tilted
reflections in the height-ten example. -/
theorem shifted_return_direction_for_far_height_ten
    {ms : Fin 4 → Mirror} (geo : Layout ms (-(3/5)) (17/10) 1 10) :
    shiftedReturnDirection ms (1-9/10) (74/91) 0=
      ((478823/6017830:ℝ),(305101/3008915:ℝ)) := by
  have turnRight : reflected (ms 1) (-(37/455:ℝ),-(1/10:ℝ))=
      (-(3209/25285:ℝ),-(7961/353990:ℝ)) := by
    obtain ⟨first,second⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.right
      (-(37/455:ℝ),-(1/10:ℝ))
    apply Prod.ext
    · norm_num at first ⊢
      linarith only [first]
    · norm_num at second ⊢
      linarith only [second]
  have turnLeft : reflected (ms 0) (-(3209/25285:ℝ),-(7961/353990:ℝ))=
      ((478823/6017830:ℝ),(305101/3008915:ℝ)) := by
    obtain ⟨first,second⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.left
      (-(3209/25285:ℝ),-(7961/353990:ℝ))
    apply Prod.ext
    · norm_num at first ⊢
      linarith only [first]
    · norm_num at second ⊢
      linarith only [second]
  have finished : shiftedReturnDirection ms (1-9/10) (74/91) 0=
      ((478823/6017830:ℝ),(305101/3008915:ℝ)) := by
    unfold shiftedReturnDirection
    rw [show (0-(74/91:ℝ)*(1-9/10),-(1-9/10))=(-(37/455:ℝ),-(1/10:ℝ)) by
      apply Prod.ext <;> norm_num]
    rw [turnRight,turnLeft]
  exact finished

/-- The exact post-return landing coordinates for the height-ten
layout give an escape test using only the two horizontal segments. -/
theorem open_fan_for_far_height_ten_of_missing_horizontal_landings
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (nearMiss : ((174625/610202:ℝ),1)∉(ms 2).closedSegment)
    (farMiss : ((2242016/305101:ℝ),10)∉(ms 3).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (7/5,9/10) := by
  have mapped : Layout ms (-(3/5)) (17/10) 1 10 := by
    convert geo using 2
    ring
  have picked : min (sourceCutoff (3/5) (17/10))
      (((3/5:ℝ)*10+7/5)/(10-9/10)) = (74/91:ℝ) := by
    rw [min_eq_right (by norm_num [sourceCutoff])]
    norm_num
  have finished := shifted_return_direction_for_far_height_ten mapped
  apply open_fan_when_shifted_return_misses_horizontals mapped
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) apex (by rw [picked]; norm_num) _ disjoint
  simp only [picked,finished]
  norm_num [sideValue]
  exact ⟨nearMiss,farMiss⟩

#print axioms open_fan_for_far_height_ten_of_missing_horizontal_landings

end OMA.S_mo_286155.FixedApex
