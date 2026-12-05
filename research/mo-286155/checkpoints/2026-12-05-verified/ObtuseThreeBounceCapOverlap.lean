import ObtuseThreeBounceCapBudget

namespace OMA.S_mo_286155.ObtuseThreeBounceCapOverlap

open TrapezoidBase ObtuseWedgePhase ObtuseDirectTipAim ObtuseDirectTipEscape
open MirrorEndpointEvents MirrorTipConventions MirrorInteriorLeg AdaptiveApex
open MirrorEndpointPerturbation ObtuseRightTipAngleIntervals ObtuseTipProjectionPair
open ObtuseNearLeftHeightSpread ObtuseThreeBounceCapBudget

private theorem miss_closed_span_holds_near {a b s : ℝ} (miss : s∉Set.Icc a b) :
    HoldsNear s (fun u => u∉Set.Icc a b) := by
  by_cases lo : a≤s
  · have hi : b<s := lt_of_not_ge (fun bound => miss ⟨lo,bound⟩)
    refine ⟨s-b,sub_pos.mpr hi,?_⟩
    intro u close hit
    have distance := (abs_lt.mp close).1
    linarith only [distance,hit.2]
  · have hi : s<a := lt_of_not_ge lo
    refine ⟨a-s,sub_pos.mpr hi,?_⟩
    intro u close hit
    have distance := (abs_lt.mp close).2
    linarith only [distance,hit.1]

/-- A union of two closed intervals that covers an open interval
also covers its two endpoints. -/
theorem closed_two_span_cover_of_open {lo hi a b c d : ℝ} (width : lo<hi)
    (cover : Set.Ioo lo hi ⊆ Set.Icc a b ∪ Set.Icc c d) :
    Set.Icc lo hi ⊆ Set.Icc a b ∪ Set.Icc c d := by
  intro s inside
  by_contra! missing
  have notFirst : s∉Set.Icc a b := fun h => missing (.inl h)
  have notSecond : s∉Set.Icc c d := fun h => missing (.inr h)
  obtain ⟨ε,εPos,near⟩ := (miss_closed_span_holds_near notFirst).and
    (miss_closed_span_holds_near notSecond)
  let step := min (ε/2) ((hi-lo)/2)
  have stepPos : 0<step := lt_min (half_pos εPos) (half_pos (sub_pos.mpr width))
  have small : step<ε := (min_le_left _ _).trans_lt (half_lt_self εPos)
  have narrow : step<hi-lo := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr width))
  obtain ⟨t,member,close⟩ : ∃ t∈Set.Ioo lo hi, |t-s|<ε := by
    rcases lt_or_eq_of_le inside.1 with earlier | atLo
    · rcases lt_or_eq_of_le inside.2 with later | atHi
      · exact ⟨s,⟨earlier,later⟩,by simpa using εPos⟩
      · subst hi
        refine ⟨s-step,⟨by linarith only [narrow],by linarith only [stepPos]⟩,?_⟩
        have distance : s-step-s= -step := by ring
        rwa [distance,abs_neg,abs_of_pos stepPos]
    · subst lo
      refine ⟨s+step,⟨by linarith only [stepPos],by linarith only [narrow]⟩,?_⟩
      rwa [add_sub_cancel_left,abs_of_pos stepPos]
  rcases cover member with hit | hit
  · exact (near t close).1 hit
  · exact (near t close).2 hit

/-- Every outgoing slope between the limiting rays must be covered
by the two cap windows, including both limits even when the launch
itinerary changes at either boundary. -/
theorem trapped_near_left_requires_exact_cap_cover {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (ordered : p<q) (wide : 1+p*q≤0)
    (below : y<H) (positiveRight : ∀ z∈(ms 1).closedSegment, 0<z.2) (width : lo<hi)
    (route : ∀ u∈Set.Ioo lo hi, NearLeftDownRoute ms p H x y u)
    (blocked : ∀ u∈Set.Ioo lo hi, ¬EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩) :
    let c (u : ℝ) := doubleImageRay (ms 1) (ms 0) (x,2*H-y) u
    let A := (c lo).origin
    let a := (c hi).direction.1/(c hi).direction.2
    let b := (c lo).direction.1/(c lo).direction.2
    A.2<H ∧ a<b ∧
      Set.Icc a b ⊆ horizontalSlopeSpan A (ms 2) H ∪ horizontalSlopeSpan A (ms 3) K := by
  let c (u : ℝ) := doubleImageRay (ms 1) (ms 0) (x,2*H-y) u
  let A := (c lo).origin
  let f := ((⟨(0,-1),(1,0)⟩ : AffineDirection).turn (ms 0)).turn (ms 1)
  have velocity (u : ℝ) : f.eval u=(c u).direction := by
    dsimp only [f]
    rw [affine_direction_turn_eval,affine_direction_turn_eval]
    simp [c,doubleImageRay,AffineDirection.eval]
  have area : orientedArea (f.eval lo) (f.eval hi)=hi-lo := by
    rw [velocity,velocity]
    change MirrorAngularTipRate.determinant
      (reflected (ms 1) (reflected (ms 0) (lo,-1)))
      (reflected (ms 1) (reflected (ms 0) (hi,-1)))=hi-lo
    rw [reflection_negates_determinant,reflection_negates_determinant]
    dsimp [MirrorAngularTipRate.determinant]
    ring
  have middle : (lo+hi)/2∈Set.Ioo lo hi := ⟨by linarith only [width],by linarith only [width]⟩
  have belowNear : A.2<H := (trapped_near_left_forces_cap_window geo ordered wide below positiveRight
    (route _ middle) (blocked _ middle)).1
  obtain ⟨_,_,spread,cover⟩ := affine_slope_fan_covers_open_span width area
    (capWindow A (ms 2) H) (capWindow A (ms 3) K) (fun u h => by
      rw [velocity]
      exact (trapped_near_left_forces_cap_window geo ordered wide below positiveRight
        (route u h) (blocked u h)).2)
  rw [velocity,velocity] at spread cover
  exact ⟨belowNear,spread,closed_two_span_cover_of_open spread cover⟩

/-- A missed slope anywhere between the limiting outgoing rays
certifies escape from an interior launch direction. -/
theorem escape_of_uncovered_three_bounce_slope {ms : Fin 4 → Mirror}
    {p q H K x y lo hi s : ℝ} (geo : Layout ms p q H K) (ordered : p<q) (wide : 1+p*q≤0)
    (below : y<H) (positiveRight : ∀ z∈(ms 1).closedSegment, 0<z.2) (width : lo<hi)
    (route : ∀ u∈Set.Ioo lo hi, NearLeftDownRoute ms p H x y u)
    (uncovered :
      let c (u : ℝ) := doubleImageRay (ms 1) (ms 0) (x,2*H-y) u
      let A := (c lo).origin
      s∈Set.Icc ((c hi).direction.1/(c hi).direction.2) ((c lo).direction.1/(c lo).direction.2) ∧
        s∉horizontalSlopeSpan A (ms 2) H ∪ horizontalSlopeSpan A (ms 3) K) :
    ∃ u∈Set.Ioo lo hi, EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩ := by
  by_contra! blocked
  exact uncovered.2 ((trapped_near_left_requires_exact_cap_cover geo ordered wide below
    positiveRight width route blocked).2.2 uncovered.1)

/-- When the lower limiting slope can only hit the lower mirror
and the upper limiting slope can only hit the upper mirror,
trapping forces their two windows to meet. -/
theorem trapped_three_bounce_split_windows_meet {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (ordered : p<q) (wide : 1+p*q≤0)
    (below : y<H) (positiveRight : ∀ z∈(ms 1).closedSegment, 0<z.2) (width : lo<hi)
    (route : ∀ u∈Set.Ioo lo hi, NearLeftDownRoute ms p H x y u)
    (blocked : ∀ u∈Set.Ioo lo hi, ¬EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩)
    (separateEnds :
      let c (u : ℝ) := doubleImageRay (ms 1) (ms 0) (x,2*H-y) u
      let A := (c lo).origin
      (c hi).direction.1/(c hi).direction.2∉horizontalSlopeSpan A (ms 3) K ∧
        (c lo).direction.1/(c lo).direction.2∉horizontalSlopeSpan A (ms 2) H) :
    let A := (doubleImageRay (ms 1) (ms 0) (x,2*H-y) lo).origin
    (capWindow A (ms 3) K).1≤(capWindow A (ms 2) H).2 := by
  obtain ⟨_,order,cover⟩ := trapped_near_left_requires_exact_cap_cover geo ordered wide
    below positiveRight width route blocked
  obtain ⟨leftOutside,rightOutside⟩ := separateEnds
  rcases (closed_spans_cover_iff order.le).mp cover with
    ⟨_,rightNear⟩ | ⟨leftFar,_⟩ | ⟨_,_,overlap⟩ | ⟨leftFar,_,_⟩
  · exact (rightOutside rightNear).elim
  · exact (leftOutside leftFar).elim
  · exact overlap
  · exact (leftOutside leftFar).elim

private noncomputable def gapNear : Mirror :=
  ⟨(-17/20,2),(21/5,2),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

private noncomputable def gapFar : Mirror :=
  ⟨(13/2,4),(7,4),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

noncomputable def capGapScene (i : Fin 4) : Mirror :=
  if i=2 then gapNear else if i=3 then gapFar else capBudgetScene i

private theorem gap_left : capGapScene 0=capBudgetScene 0 := rfl
private theorem gap_right : capGapScene 1=capBudgetScene 1 := rfl
private theorem gap_near : capGapScene 2=gapNear := rfl
private theorem gap_far : capGapScene 3=gapFar := rfl
private theorem gap_left_start : (capGapScene 0).startPoint=(1/2,-1) := rfl
private theorem gap_left_end : (capGapScene 0).endPoint=(-5/4,5/2) := rfl
private theorem gap_right_start : (capGapScene 1).startPoint=(12/5,4/5) := rfl
private theorem gap_right_end : (capGapScene 1).endPoint=(21/5,7/5) := rfl

private theorem gap_layout : Layout capGapScene (-(1/2)) 3 2 4 := by
  constructor <;> norm_num [side,base,gap_left_start,gap_left_end,gap_right_start,gap_right_end,
    gap_near,gap_far,gapNear,gapFar]

theorem cap_gap_scene_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (capGapScene i).closedSegment (capGapScene j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro z a b
  obtain ⟨s,sLo,sHi,atA⟩ := a
  obtain ⟨t,tLo,tHi,atB⟩ := b
  have X := congrArg Prod.fst (atA.symm.trans atB)
  have Y := congrArg Prod.snd (atA.symm.trans atB)
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact different rfl
  all_goals
    norm_num [advance,Mirror.tangent,gap_left_start,gap_left_end,gap_right_start,gap_right_end,
      gap_near,gap_far,gapNear,gapFar] at X Y <;> linarith only [sLo,sHi,tLo,tHi,X,Y]

private theorem right_is_positive (z : Point) (hit : z∈(capGapScene 1).closedSegment) :
    0<z.2 := by
  have low := (ObtusePairedTipContinuations.closed_point_height_bounds hit).1
  norm_num [gap_right_start,gap_right_end,min_def] at low
  exact (by norm_num : (0:ℝ)<4/5).trans_le low

private theorem gap_route (u : ℝ) (within : u∈Set.Ioo (-(3/5)) (-(1/2))) :
    NearLeftDownRoute capGapScene (-(1/2)) 2 (-(1/5)) 1 u := by
  obtain ⟨fromInside,down,_,s,second⟩ := budget_route u within
  have lo := within.1
  have hi := within.2
  have left : (-(1/2):ℝ)*2< -(1/5)+(2-1)*u := by linarith only [lo]
  have right : -(1/5)+(2-1)*u<(3:ℝ)*2 := by linarith only [hi]
  have onNear : (-(1/5)+(2-1)*u,2)∈(capGapScene 2).closedSegment := by
    apply (ObtuseCornerReduction.horizontal_closed gap_layout.near _).mpr
    norm_num [gap_near,gapNear,min_def,max_def]
    constructor <;> linarith only [lo,hi]
  have near := ObtuseNearLowerGapFan.first_near_of_inside_landing gap_layout
    (by norm_num : (1:ℝ)<2) (by norm_num : (-(1/2):ℝ)*1< -(1/5))
    (by norm_num : (-(1/5):ℝ)<3*1) left right onNear
  let a : Ray := ⟨(-(1/5)+(2-1)*u,2),(u,-1)⟩
  change ClosedFirst capBudgetScene a 0 s at second
  have next : ClosedFirst capGapScene a 0 s := by
    refine ⟨gap_left.symm ▸ second.1,?_⟩
    intro i t early hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact second.2 0 t early (gap_left ▸ hit)
    · exact second.2 1 t early (gap_right ▸ hit)
    · have level := level_at_closed_point gap_layout.near hit.2.1
      norm_num [advance,a] at level
      linarith only [level,hit.1]
    · have level := level_at_closed_point gap_layout.far hit.2.1
      norm_num [advance,a] at level
      linarith only [level,hit.1]
  exact ⟨fromInside,gap_left.symm ▸ down,near,s,next⟩

private theorem gap_origin (u : ℝ) :
    (doubleImageRay (capGapScene 1) (capGapScene 0) (-(1/5),3) u).origin=
      (-(81/125),-(367/125)) := by
  rw [gap_left,gap_right]
  exact budget_double_origin u

private theorem gap_velocity (u : ℝ) :
    (doubleImageRay (capGapScene 1) (capGapScene 0) (-(1/5),3) u).direction=
      ((7-24*u)/25,(24+7*u)/25) := by
  rw [gap_left,gap_right]
  exact budget_double_velocity u

/-- The earlier total-width test allows the gap layout. Thus it is
the placement of the two cap windows that forces the new escape. -/
theorem cap_gap_scene_has_enough_total_width :
    let c (u : ℝ) := doubleImageRay (capGapScene 1) (capGapScene 0) (-(1/5),3) u
    let A := (c (-(3/5))).origin
    let v := (c (-(3/5))).direction
    let w := (c (-(1/2))).direction
    (-(1/2):ℝ)-(-(3/5))≤
      (horizontalSlopeWidth A (capGapScene 2) 2+horizontalSlopeWidth A (capGapScene 3) 4)*v.2*w.2 := by
  norm_num [gap_origin,gap_velocity,horizontalSlopeWidth,gap_near,gap_far,gapNear,gapFar,min_def,max_def]

/-- In the gap layout each of these launches misses both horizontal
windows after the lower, left, and right reflection sequence. -/
theorem cap_gap_scene_escape_interval {u : ℝ} (lo : -(246/433)<u) (hi : u< -(409/762)) :
    EscapesWithReflectingTips capGapScene ⟨(-(1/5),1),(u,1)⟩ := by
  by_contra blocked
  have member : u∈Set.Ioo (-(3/5)) (-(1/2)) := ⟨by linarith only [lo],by linarith only [hi]⟩
  have trapped := trapped_near_left_forces_cap_window gap_layout (by norm_num) (by norm_num)
    (by norm_num) right_is_positive (gap_route u member) blocked
  let A : Point := (-(81/125),-(367/125))
  let z := (7-24*u)/(24+7*u)
  have den : 0<24+7*u := by linarith only [lo]
  have ratio : ((7-24*u)/25)/((24+7*u)/25)=z := by
    dsimp only [z]
    field_simp [den.ne']
  have covered := trapped.2.2
  have level : 2*(2:ℝ)-1=3 := by norm_num
  rw [level,gap_origin,gap_velocity] at covered
  change ((7-24*u)/25)/((24+7*u)/25)∈
    horizontalSlopeSpan A (capGapScene 2) 2 ∪ horizontalSlopeSpan A (capGapScene 3) 4 at covered
  rw [ratio] at covered
  have lower : (606/617:ℝ)<z :=
    (lt_div_iff₀ den).mpr (by linarith only [hi])
  have upper : z<(1787/1734:ℝ) :=
    (div_lt_iff₀ den).mpr (by linarith only [lo])
  rcases covered with atNear | atFar
  · have limit := atNear.2
    norm_num [A,horizontalSlopeSpan,gap_near,gapNear,max_def] at limit
    exact lower.not_ge limit
  · have limit := atFar.1
    norm_num [A,horizontalSlopeSpan,gap_far,gapFar,min_def] at limit
    exact upper.not_ge limit

/-- The two limiting slopes are covered by distinct mirrors,
while the right edge of the lower window lies below the left
edge of the upper window. -/
theorem cap_gap_scene_limiting_slopes_split :
    let c (u : ℝ) := doubleImageRay (capGapScene 1) (capGapScene 0) (-(1/5),3) u
    let A := (c (-(3/5))).origin
    let a := (c (-(1/2))).direction.1/(c (-(1/2))).direction.2
    let b := (c (-(3/5))).direction.1/(c (-(3/5))).direction.2
    a∈horizontalSlopeSpan A (capGapScene 2) 2 ∧ a∉horizontalSlopeSpan A (capGapScene 3) 4 ∧
    b∈horizontalSlopeSpan A (capGapScene 3) 4 ∧ b∉horizontalSlopeSpan A (capGapScene 2) 2 ∧
    (capWindow A (capGapScene 2) 2).2<(capWindow A (capGapScene 3) 4).1 := by
  norm_num [gap_origin,gap_velocity,horizontalSlopeSpan,capWindow,gap_near,gap_far,
    gapNear,gapFar,max_def,min_def,Set.mem_Icc]

#print axioms closed_two_span_cover_of_open
#print axioms trapped_near_left_requires_exact_cap_cover
#print axioms escape_of_uncovered_three_bounce_slope
#print axioms trapped_three_bounce_split_windows_meet
#print axioms cap_gap_scene_disjoint
#print axioms cap_gap_scene_has_enough_total_width
#print axioms cap_gap_scene_escape_interval
#print axioms cap_gap_scene_limiting_slopes_split

end OMA.S_mo_286155.ObtuseThreeBounceCapOverlap
