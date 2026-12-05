import ObtuseRightTipCandidates

namespace OMA.S_mo_286155.ObtuseNearTipCandidates

open TrapezoidBase MirrorInteriorLeg MirrorDoubleTip ObtuseFarTargetSource MirrorWordUnfold
open MirrorTipConventions MirrorEndpointEvents ObtuseWedgePhase
open ObtuseTrappedTipDensity ObtuseTipTransitionLimit ObtuseRightTipCandidates
open ObtuseReflectingStateClosure ObtuseReflectingEndpointNeighborhood MirrorSeparation

/-- The vertical separator passes through the lower right tip. -/
noncomputable def rightTipX (ms : Fin 4 → Mirror) (q : ℝ) : ℝ :=
  q*min (ms 1).startPoint.2 (ms 1).endPoint.2

/-- The ordinary left hits satisfy a strict horizontal margin from
the separator. The closed inequality retains that margin. -/
noncomputable def leftContactXBound (ms : Fin 4 → Mirror) (p q : ℝ) : ℝ :=
  p*p*rightTipX ms q/(1+p*p)

theorem closed_left_contact_x_bound {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {v : Point} {word : List (Fin 4)} {a : Ray} (moving : v≠(0,0))
    (path : ClosedFollows ms (word++[0]) ⟨(x,y),v⟩ a) :
    a.origin.1≤leftContactXBound ms p q := by
  by_contra! exposed
  let ε := a.origin.1-leftContactXBound ms p q
  have pos : 0<ε := sub_pos.mpr exposed
  obtain ⟨w,b,_,wMoving,prefixPath,near⟩ :=
    generic_closed_state_approximation moving outside disjoint generic path ε pos
  have ordinary := MirrorTipFrame.reflecting_tip_trap_implies_transparent_trap ms 0
    (x,y) outside disjoint generic trapped
  obtain ⟨r,i,time,initial,steps⟩ := MirrorWordAvoidance.infinite_path ms ⟨(x,y),w⟩
    wMoving (fun escape => ordinary ⟨w,wMoving,escape⟩)
  obtain ⟨z,t,earlier,first,land⟩ := MirrorSlopePaths.split_last prefixPath
  have state := MirrorWordAvoidance.agrees_with_trace earlier disjoint r i time initial steps
  have indexed := (steps word.length).1
  rw [state] at indexed
  obtain ⟨which,when⟩ := first_unique disjoint indexed first
  have onLeft : side (ms (i word.length)) p 0 := which.symm ▸ geo.left
  have cap := (ObtuseSwitchPosition.tilted_contact_gap ms 0 1 2 3 p q H K x y
    pNeg qPos obtuse yPos under geo.heights west east index_values geo.left geo.right
    geo.near geo.far apex disjoint ordinary r i time (congrArg Ray.origin initial) steps
    word.length).1 onLeft
  rw [state,when] at cap
  have bBound : b.origin.1≤leftContactXBound ms p q := by
    rw [land]
    change (advance z.origin z.direction t).1≤leftContactXBound ms p q
    exact (le_div_iff₀ (AcuteCapRates.denom_pos p)).mpr (by simpa only [rightTipX,mul_comm] using cap)
  have coordinate : |b.origin.1-a.origin.1|≤rayDistance b a := by
    exact (le_add_of_nonneg_right (abs_nonneg _) :
      |b.origin.1-a.origin.1|≤distance b.origin a.origin).trans
      (le_add_of_nonneg_right (by unfold distance; positivity))
  have difference := (abs_lt.mp (coordinate.trans_lt near)).1
  dsimp only [ε] at difference
  linarith only [bBound,difference]

/-- A horizontal tip reflection preserves horizontal direction and
reverses vertical direction. The two neighboring hits therefore
lie on the same strict side of the mirror's height. A return to the
same tilt has the indicated separator constraint at the tip. -/
theorem near_tip_transition_geometry {ms : Fin 4 → Mirror}
    {p q H K x y u : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {before after : Fin 4} {tip : Bool} {depth : ℕ}
    (visit : FirstTipTransitionAfter ms (x,y) before 2 tip after depth u) :
    let e := if tip then (ms 2).endPoint else (ms 2).startPoint
    (∃ a∈(ms before).reflectingSegment, ∃ b∈(ms after).closedSegment,
      (a.2<H ∧ b.2<H) ∨ (H<a.2 ∧ H<b.2)) ∧
    (before=0 → after=0 → e.1≤leftContactXBound ms p q) ∧
    (before=1 → after=1 → rightTipX ms q<e.1) := by
  dsimp only
  let e := if tip then (ms 2).endPoint else (ms 2).startPoint
  obtain ⟨word,a,t,τ,_,last,event,atTip,next⟩ := visit
  let b := afterHit a (ms 2) t
  let z := advance b.origin b.direction τ
  have moving : (1,u)≠((0,0):Point) :=
    fun same => one_ne_zero (congrArg Prod.fst same)
  obtain ⟨past,shape⟩ := List.getLast?_eq_some_iff.mp last
  have prefixPath := event.path.follows
  rw [shape] at prefixPath
  obtain ⟨r,s,_,prior,aEq⟩ := MirrorSlopePaths.split_last prefixPath
  have beforeOn : a.origin∈(ms before).reflectingSegment := by
    rw [aEq]
    exact prior.1.2.1
  have afterOn : z∈(ms after).closedSegment := next.1.2.1
  have atLevel : e.2=H := by
    cases tip
    · exact geo.near.1
    · exact geo.near.2
  have direction : b.direction=(a.direction.1,-a.direction.2) := by
    have reflected := reflected_base geo.near a.direction.1 a.direction.2
    rw [Prod.eta] at reflected
    exact reflected
  have beforeY : a.origin.2+t*a.direction.2=H := by
    have contactY := (congrArg Prod.snd atTip).trans atLevel
    exact contactY
  have afterY : z.2=H-τ*a.direction.2 := by
    have bOrigin : b.origin=e := atTip
    change b.origin.2+τ*b.direction.2=_
    rw [bOrigin,atLevel,direction]
    ring
  have vertical : a.direction.2≠0 := by
    intro still
    have tangent : (ms 2).tangent.2=0 := by simp [Mirror.tangent,geo.near.1,geo.near.2]
    exact event.transverse (by simp [Mirror.sideRate,tangent,still])
  have beforeX : e.1=a.origin.1+t*a.direction.1 := (congrArg Prod.fst atTip).symm
  have afterX : z.1=e.1+τ*a.direction.1 := by
    have bOrigin : b.origin=e := atTip
    change b.origin.1+τ*b.direction.1=_
    rw [bOrigin,direction]
  refine ⟨⟨a.origin,beforeOn,z,afterOn,?_⟩,?_,?_⟩
  · rcases lt_or_gt_of_ne vertical with down | up
    · exact .inr ⟨by linarith only [beforeY,mul_neg_of_pos_of_neg event.positive down],
        by linarith only [afterY,mul_neg_of_pos_of_neg next.1.1 down]⟩
    · exact .inl ⟨by linarith only [beforeY,mul_pos event.positive up],
        by linarith only [afterY,mul_pos next.1.1 up]⟩
  · intro previousLeft nextLeft
    have preceding : ClosedFollows ms (past++[0]) ⟨(x,y),(1,u)⟩ a := by
      have path := clear_prefix_follows_with_tips event.path
      rwa [shape,previousLeft] at path
    have following : ClosedFollows ms ((word++[2])++[0]) ⟨(x,y),(1,u)⟩ (afterHit b (ms after) τ) := by
      have path := append_first (first_endpoint_reflects_with_tips event) next
      rwa [nextLeft] at path ⊢
    have aBound := closed_left_contact_x_bound geo pNeg qPos obtuse yPos under west east apex
      outside disjoint generic trapped moving preceding
    have zBound := closed_left_contact_x_bound geo pNeg qPos obtuse yPos under west east apex
      outside disjoint generic trapped moving following
    change z.1≤leftContactXBound ms p q at zBound
    rcases le_or_gt 0 a.direction.1 with increasing | decreasing
    · linarith only [afterX,zBound,mul_nonneg next.1.1.le increasing]
    · linarith only [beforeX,aBound,mul_nonpos_of_nonneg_of_nonpos event.positive.le decreasing.le]
  · intro previousRight nextRight
    have beforeRight : a.origin∈(ms 1).reflectingSegment := previousRight ▸ beforeOn
    have nextRightOn : z∈(ms 1).closedSegment := nextRight ▸ afterOn
    have rightInterior : min (ms 1).startPoint.2 (ms 1).endPoint.2<a.origin.2 :=
      ObtuseUpperInterior.above_lower_height geo.right beforeRight
    have rightAtLeast : min (ms 1).startPoint.2 (ms 1).endPoint.2≤z.2 := by
      obtain ⟨l,lLo,lHi,position⟩ := nextRightOn
      have yEq : z.2=(1-l)*(ms 1).startPoint.2+l*(ms 1).endPoint.2 := by
        rw [position]
        dsimp [advance,Mirror.tangent]
        ring
      have start := mul_le_mul_of_nonneg_left
        (min_le_left (ms 1).startPoint.2 (ms 1).endPoint.2) (sub_nonneg.mpr lHi)
      have stop := mul_le_mul_of_nonneg_left
        (min_le_right (ms 1).startPoint.2 (ms 1).endPoint.2) lLo
      linarith only [yEq,start,stop]
    have beforeXEq := ObtuseDirectTipAim.side_at_closed_point geo.right (reflecting_closed beforeRight)
    have afterXEq := ObtuseDirectTipAim.side_at_closed_point geo.right nextRightOn
    have beforePos : rightTipX ms q<a.origin.1 := by
      dsimp only [rightTipX,sideValue] at beforeXEq ⊢
      linarith only [beforeXEq,mul_lt_mul_of_pos_left rightInterior qPos]
    have afterPos : rightTipX ms q≤z.1 := by
      dsimp only [rightTipX,sideValue] at afterXEq ⊢
      linarith only [afterXEq,mul_le_mul_of_nonneg_left rightAtLeast qPos.le]
    change rightTipX ms q<e.1
    rcases le_or_gt 0 a.direction.1 with increasing | decreasing
    · linarith only [beforeX,beforePos,mul_nonneg event.positive.le increasing]
    · linarith only [afterX,afterPos,mul_neg_of_pos_of_neg next.1.1 decreasing]

/-- Horizontal coordinate of the selected endpoint of the near mirror. -/
noncomputable def nearTipX (ms : Fin 4 → Mirror) (tip : Bool) : ℝ :=
  (if tip then (ms 2).endPoint else (ms 2).startPoint).1

private def nearBaseTransitions (tip : Bool) : List (Fin 4 × Fin 4 × Bool × Fin 4) :=
  [(0,2,tip,1),(0,2,tip,3),(1,2,tip,0),(1,2,tip,3),(3,2,tip,0),(3,2,tip,1),(3,2,tip,3)]

private noncomputable def sameTiltTransitions (ms : Fin 4 → Mirror) (p q : ℝ)
    (tip : Bool) : List (Fin 4 × Fin 4 × Bool × Fin 4) :=
  if nearTipX ms tip≤leftContactXBound ms p q then [(0,2,tip,0)]
  else if rightTipX ms q<nearTipX ms tip then [(1,2,tip,1)] else []

/-- Keep the unequal-neighbor and far-mirror transitions at a near
tip, and at most one return to the same tilted mirror. -/
noncomputable def nearTipCandidates (ms : Fin 4 → Mirror) (p q : ℝ) (tip : Bool) :
    List (Fin 4 × Fin 4 × Bool × Fin 4) :=
  nearBaseTransitions tip ++ sameTiltTransitions ms p q tip

noncomputable def refinedTipCandidates (ms : Fin 4 → Mirror) (p q : ℝ) :
    List (Fin 4 × Fin 4 × Bool × Fin 4) :=
  nearTipCandidates ms p q false ++ nearTipCandidates ms p q true ++ rightTipCandidateTransitions ms p q

private theorem near_tip_candidates_length_le (ms : Fin 4 → Mirror) (p q : ℝ) (tip : Bool) :
    (nearTipCandidates ms p q tip).length≤8 := by
  unfold nearTipCandidates sameTiltTransitions
  split
  · simp [nearBaseTransitions]
  · split <;> simp [nearBaseTransitions]

theorem refined_tip_candidates_length_le (ms : Fin 4 → Mirror) (p q : ℝ) :
    (refinedTipCandidates ms p q).length≤if q*q≤1+2*q/(-p) then 18 else 22 := by
  have left := near_tip_candidates_length_le ms p q false
  have right := near_tip_candidates_length_le ms p q true
  rw [refinedTipCandidates,List.length_append,List.length_append,right_tip_candidate_transitions_length]
  split <;> omega

/-- A near tip in the separator gap retains neither same-tilt return. -/
theorem near_tip_candidates_length_in_gap (ms : Fin 4 → Mirror) (p q : ℝ) (tip : Bool)
    (left : leftContactXBound ms p q<nearTipX ms tip)
    (right : nearTipX ms tip≤rightTipX ms q) :
    (nearTipCandidates ms p q tip).length=7 := by
  simp [nearTipCandidates,nearBaseTransitions,sameTiltTransitions,left.not_ge,right.not_gt]

theorem refined_tip_candidates_length_in_gap (ms : Fin 4 → Mirror) (p q : ℝ)
    (gap : ∀ tip : Bool, leftContactXBound ms p q<nearTipX ms tip ∧ nearTipX ms tip≤rightTipX ms q) :
    (refinedTipCandidates ms p q).length=if q*q≤1+2*q/(-p) then 16 else 20 := by
  rw [refinedTipCandidates,List.length_append,List.length_append,
    near_tip_candidates_length_in_gap ms p q false (gap false).1 (gap false).2,
    near_tip_candidates_length_in_gap ms p q true (gap true).1 (gap true).2,
    right_tip_candidate_transitions_length]
  split <;> decide

private theorem keep_near_candidate {ms : Fin 4 → Mirror} {p q : ℝ} {before after : Fin 4}
    {tip : Bool} (previous : before≠2) (following : after≠2)
    (leftAllowed : before=0 → after=0 → nearTipX ms tip≤leftContactXBound ms p q)
    (rightAllowed : before=1 → after=1 → rightTipX ms q<nearTipX ms tip)
    (separator : leftContactXBound ms p q<rightTipX ms q) :
    (before,2,tip,after)∈nearTipCandidates ms p q tip := by
  by_cases leftPair : before=0 ∧ after=0
  · rw [leftPair.1,leftPair.2,nearTipCandidates,sameTiltTransitions,
      if_pos (leftAllowed leftPair.1 leftPair.2)]
    exact List.mem_append_right _ (by simp)
  by_cases rightPair : before=1 ∧ after=1
  · have keep := rightAllowed rightPair.1 rightPair.2
    rw [rightPair.1,rightPair.2,nearTipCandidates,sameTiltTransitions,
      if_neg (separator.trans keep).not_ge,if_pos keep]
    exact List.mem_append_right _ (by simp)
  apply List.mem_append_left
  rcases index_values before with l | r | n | f <;>
    rcases index_values after with l' | r' | n' | f' <;>
    simp_all [nearBaseTransitions]

/-- At a lower horizontal tip the previous and next points must
lie on the same side of the horizontal support. -/
def NearTipNeighborHeights (before after : Mirror) (H : ℝ) : Prop :=
  ∃ a∈before.reflectingSegment, ∃ b∈after.closedSegment,
    (a.2<H ∧ b.2<H) ∨ (H<a.2 ∧ H<b.2)

/-- Any one neighbor at the far height forces the other above
the near horizontal line. -/
theorem near_tip_far_neighbor_requires_other_above {before after : Mirror} {H K : ℝ}
    (heights : H<K) (compatible : NearTipNeighborHeights before after H) :
    (base before K → ∃ b∈after.closedSegment, H<b.2) ∧
    (base after K → ∃ a∈before.reflectingSegment, H<a.2) := by
  obtain ⟨a,ha,b,hb,sameSide⟩ := compatible
  constructor
  · intro flat
    have atK := ObtuseDirectTipAim.level_at_closed_point flat (reflecting_closed ha)
    refine ⟨b,hb,sameSide.elim ?_ And.right⟩
    exact fun tooLow => (heights.not_ge (atK ▸ tooLow.1.le)).elim
  · intro flat
    have atK := ObtuseDirectTipAim.level_at_closed_point flat hb
    refine ⟨a,ha,sameSide.elim ?_ And.left⟩
    exact fun tooLow => (heights.not_ge (atK ▸ tooLow.2.le)).elim

/-- A fully trapped layout forces a transition from the shorter
list. At a near tip the neighboring heights must agree in side.
The right-tip candidates retain their arrival windows. -/
theorem obtuse_trap_requires_refined_tip_candidate {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (width : lo<hi)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
    ∃ (before i : Fin 4) (tip : Bool) (after : Fin 4),
      (before,i,tip,after)∈refinedTipCandidates ms p q ∧
      (i=2 → NearTipNeighborHeights (ms before) (ms after) H) ∧
      (i=1 → RightTipArrivalWindow (ms before) p q L) ∧
      (i=1 → (after=2 ∨ after=3) → RightTipCapArrivalWindow (ms before) p q L) ∧
      (∀ depth, ∃ u, lo<u ∧ u<hi ∧ FirstTipTransitionAfter ms (x,y) before i tip after depth u) ∧
      TransverseVisibleTipTransition ms (ms before) (ms i) (ms after)
        (if tip then (ms i).endPoint else (ms i).startPoint) := by
  dsimp only
  obtain ⟨before,i,tip,after,listed,window,capWindow,visits,visible⟩ :=
    obtuse_trap_requires_pruned_candidate geo width pNeg qPos obtuse yPos under west east
      apex outside disjoint generic trapped
  rcases pruned_candidate_middle listed with ⟨rfl,beforeNe,afterNe⟩ | rfl
  · obtain ⟨_,_,_,exactHit⟩ := visits 0
    obtain ⟨heights,leftAllowed,rightAllowed⟩ :=
      near_tip_transition_geometry geo pNeg qPos obtuse yPos under west east
        apex outside disjoint generic trapped exactHit
    have ordinary := MirrorTipFrame.reflecting_tip_trap_implies_transparent_trap ms 0
      (x,y) outside disjoint generic trapped
    have lowerHeight := (ObtuseLowerGapMap.necessary_source_margin ms 0 1 2 3 p q H K x y
      pNeg qPos obtuse yPos under geo.heights west east index_values geo.left geo.right geo.near
      geo.far apex disjoint ordinary).1
    have cutPos : 0<rightTipX ms q := mul_pos qPos lowerHeight
    have gap : leftContactXBound ms p q<rightTipX ms q := by
      apply (div_lt_iff₀ (AcuteCapRates.denom_pos p)).mpr
      linarith only [cutPos]
    have kept := keep_near_candidate beforeNe afterNe leftAllowed rightAllowed gap
    have member : (before,2,tip,after)∈refinedTipCandidates ms p q := by
      cases tip
      · exact List.mem_append_left _ (List.mem_append_left _ kept)
      · exact List.mem_append_left _ (List.mem_append_right _ kept)
    exact ⟨before,2,tip,after,member,fun _ => heights,window,capWindow,visits,visible⟩
  · have member : (before,1,tip,after)∈refinedTipCandidates ms p q :=
      List.mem_append_right _ (pruned_right_candidate_is_in_right_list listed)
    exact ⟨before,1,tip,after,member,fun impossible =>
      ((by decide : (1:Fin 4)≠2) impossible).elim,window,capWindow,visits,visible⟩

/-- Escape follows from local exclusions of all candidates remaining
after the right-tip and near-tip geometric tests. -/
theorem escape_of_excluding_refined_tip_candidates {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (width : lo<hi)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (excluded : ∀ (before i : Fin 4) (tip : Bool) (after : Fin 4),
      (before,i,tip,after)∈refinedTipCandidates ms p q →
      (i=2 → NearTipNeighborHeights (ms before) (ms after) H) →
      (i=1 → RightTipArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) →
      (i=1 → (after=2 ∨ after=3) → RightTipCapArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) →
      (∃ depth, ∀ u, lo<u → u<hi → ¬FirstTipTransitionAfter ms (x,y) before i tip after depth u) ∨
      ¬TransverseVisibleTipTransition ms (ms before) (ms i) (ms after)
        (if tip then (ms i).endPoint else (ms i).startPoint)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  obtain ⟨before,i,tip,after,listed,neighbors,window,capWindow,visits,visible⟩ :=
    obtuse_trap_requires_refined_tip_candidate geo width pNeg qPos obtuse yPos under west east
      apex outside disjoint generic trapped
  rcases excluded before i tip after listed neighbors window capWindow with ⟨depth,cutoff⟩ | impossible
  · obtain ⟨u,left,right,exactHit⟩ := visits depth
    exact cutoff u left right exactHit
  · exact impossible visible

private noncomputable def gapExampleLeft : Mirror :=
  ⟨(2,-1),(-5,5/2),by
    intro same
    have different := congrArg Prod.fst same
    norm_num at different⟩

private def gapExampleRight : Mirror :=
  ⟨(1,1),(2,2),by
    intro same
    have different := congrArg Prod.fst same
    norm_num at different⟩

private noncomputable def gapExampleNear : Mirror :=
  ⟨(9/10,2),(19/20,2),by
    intro same
    have different := congrArg Prod.fst same
    norm_num at different⟩

private def gapExampleFar : Mirror :=
  ⟨(0,3),(3,3),by
    intro same
    have different := congrArg Prod.fst same
    norm_num at different⟩

private noncomputable def gapExample (i : Fin 4) : Mirror :=
  if i=0 then gapExampleLeft else if i=1 then gapExampleRight
  else if i=2 then gapExampleNear else gapExampleFar

example : (refinedTipCandidates gapExample (-2) 1).length=16 := by
  rw [refined_tip_candidates_length_in_gap]
  · norm_num
  · have right : gapExample (1:Fin 4)=gapExampleRight := by
      simp [gapExample,show (1:Fin 4)≠0 by decide]
    have near : gapExample (2:Fin 4)=gapExampleNear := by
      simp [gapExample,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide]
    intro tip
    cases tip <;> norm_num [nearTipX,leftContactXBound,rightTipX,right,near,
      gapExampleRight,gapExampleNear,min_def]

#print axioms refined_tip_candidates_length_le
#print axioms near_tip_candidates_length_in_gap
#print axioms refined_tip_candidates_length_in_gap
#print axioms near_tip_far_neighbor_requires_other_above
#print axioms obtuse_trap_requires_refined_tip_candidate
#print axioms escape_of_excluding_refined_tip_candidates

#print axioms closed_left_contact_x_bound
#print axioms near_tip_transition_geometry

end OMA.S_mo_286155.ObtuseNearTipCandidates
