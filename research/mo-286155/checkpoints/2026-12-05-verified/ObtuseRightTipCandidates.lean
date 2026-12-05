import ObtuseAllowedTipTransitions

namespace OMA.S_mo_286155.ObtuseRightTipCandidates

open TrapezoidBase MirrorInteriorLeg MirrorDoubleTip ObtuseFarTargetSource MirrorWordUnfold
open MirrorTipConventions MirrorEndpointEvents ObtuseExteriorCertificate ObtuseWedgePhase
open ObtuseTrappedTipDensity ObtuseTipTransitionLimit ObtuseAllowedTipTransitions
open ObtuseExactTipBranches MirrorSeparation

/-- A predecessor to the right tip must have a reflecting point
strictly inside this horizontal window. -/
def RightTipArrivalWindow (m : Mirror) (p q L : ℝ) : Prop :=
  ∃ a∈m.reflectingSegment, q*L+(a.2-L)/(-p)<a.1 ∧ a.1<q*a.2

/-- A following horizontal reflection requires a steeper upward
departure from the right tip, which narrows the arrival window. -/
def RightTipCapArrivalWindow (m : Mirror) (p q L : ℝ) : Prop :=
  ∃ a∈m.reflectingSegment, q*L+(a.2-L)/(-p)<a.1 ∧
    a.1<q*L+(a.2-L)*((q*q-1)/(2*q))

private theorem reflecting_point_horizontal_bounds {m : Mirror} {a : Point}
    (onMirror : a∈m.reflectingSegment) :
    min m.startPoint.1 m.endPoint.1≤a.1 ∧ a.1≤max m.startPoint.1 m.endPoint.1 := by
  obtain ⟨s,sPos,sLt,point⟩ := onMirror
  have horizontal : a.1=(1-s)*m.startPoint.1+s*m.endPoint.1 := by
    rw [point]
    dsimp [advance,Mirror.tangent]
    ring
  let high := max m.startPoint.1 m.endPoint.1
  let low := min m.startPoint.1 m.endPoint.1
  have upper : a.1≤high := by
    have first := mul_le_mul_of_nonneg_left (le_max_left m.startPoint.1 m.endPoint.1)
      (sub_nonneg.mpr sLt.le)
    have second := mul_le_mul_of_nonneg_left (le_max_right m.startPoint.1 m.endPoint.1) sPos.le
    linarith only [first,second,horizontal]
  have lower : low≤a.1 := by
    have first := mul_le_mul_of_nonneg_left (min_le_left m.startPoint.1 m.endPoint.1)
      (sub_nonneg.mpr sLt.le)
    have second := mul_le_mul_of_nonneg_left (min_le_right m.startPoint.1 m.endPoint.1) sPos.le
    linarith only [first,second,horizontal]
  exact ⟨lower,upper⟩

private theorem reflecting_point_at_horizontal_level {m : Mirror} {a : Point} {Y : ℝ}
    (flat : base m Y) (onMirror : a∈m.reflectingSegment) : a.2=Y := by
  obtain ⟨s,_,_,point⟩ := onMirror
  rw [point]
  simp [advance,Mirror.tangent,flat.1,flat.2]

/-- Endpoint bounds are necessary for a horizontal predecessor to
supply an arrival at the right tip. -/
theorem right_tip_arrival_window_needs_endpoint_bounds {m : Mirror} {p q L Y : ℝ}
    (flat : base m Y) (arrival : RightTipArrivalWindow m p q L) :
    q*L+(Y-L)/(-p)<max m.startPoint.1 m.endPoint.1 ∧
      min m.startPoint.1 m.endPoint.1<q*Y := by
  obtain ⟨a,onMirror,left,right⟩ := arrival
  obtain ⟨lower,upper⟩ := reflecting_point_horizontal_bounds onMirror
  rw [reflecting_point_at_horizontal_level flat onMirror] at left right
  exact ⟨left.trans_le upper,lower.trans_lt right⟩

/-- When the following mirror is horizontal as well, the
predecessor must reach the smaller arrival window. -/
theorem right_tip_cap_window_needs_endpoint_bounds {m : Mirror} {p q L Y : ℝ}
    (flat : base m Y) (arrival : RightTipCapArrivalWindow m p q L) :
    q*L+(Y-L)/(-p)<max m.startPoint.1 m.endPoint.1 ∧
      min m.startPoint.1 m.endPoint.1<q*L+(Y-L)*((q*q-1)/(2*q)) := by
  obtain ⟨a,onMirror,left,right⟩ := arrival
  obtain ⟨lower,upper⟩ := reflecting_point_horizontal_bounds onMirror
  rw [reflecting_point_at_horizontal_level flat onMirror] at left right
  exact ⟨left.trans_le upper,lower.trans_lt right⟩

/-- An exact arrival at the lower right tip comes from one of the
horizontal mirrors after any nonempty prefix. The preceding position
lies in a strict horizontal window. When the outgoing direction at
the right tip necessarily points down, the next reflection must
be on the left segment below the height of the tip. -/
theorem right_tip_transition_neighbors {ms : Fin 4 → Mirror}
    {p q H K x y u : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {before after : Fin 4} {tip : Bool} {depth : ℕ}
    (visit : FirstTipTransitionAfter ms (x,y) before 1 tip after depth u) :
    let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
    (before=2 ∨ before=3) ∧ after≠1 ∧
      RightTipArrivalWindow (ms before) p q L ∧
      ((after=2 ∨ after=3) → RightTipCapArrivalWindow (ms before) p q L) ∧
      (q*q≤1+2*q/(-p) → after=0 ∧ ∃ b∈(ms 0).closedSegment, b.2<L) := by
  dsimp only
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  obtain ⟨word,a,t,τ,late,last,event,_,firstAfter⟩ := visit
  have moving : (1,u)≠((0,0):Point) :=
    fun same => one_ne_zero (congrArg Prod.fst same)
  have ordinary := MirrorTipFrame.reflecting_tip_trap_implies_transparent_trap ms 0
    (x,y) outside disjoint generic trapped
  have restriction := first_endpoint_restriction ms 0 1 2 3 p q H K x y
    pNeg qPos obtuse yPos under geo.heights west east index_values
    geo.left geo.right geo.near geo.far apex disjoint outside ordinary one_ne_zero event
  have right := restriction.resolve_left (by decide : (1:Fin 4)≠2)
  have atLower : (advance a.origin a.direction t).2=L := right.2.1
  have outward := right.2.2
  have exactBranches := exact_lower_tip_branches ms 0 1 2 3 p q H K x y
    pNeg qPos obtuse yPos under geo.heights west east index_values geo.left geo.right
    geo.near geo.far apex disjoint outside generic trapped moving event atLower outward
  obtain ⟨rhoLow,rhoHi,fromAbove,sourceX,previous,_⟩ := exactBranches
  change a.origin.1=q*L+(a.origin.2-L)*(a.direction.1/a.direction.2) at sourceX
  have previousFlat : before=2 ∨ before=3 := by
    rcases previous with empty | ⟨earlier,j,shape,flat⟩
    · simp [empty] at last
    · rw [shape] at last
      have same : j=before := by simpa using last
      exact same ▸ flat
  obtain ⟨earlier,shape⟩ := List.getLast?_eq_some_iff.mp last
  have prefixPath := event.path.follows
  rw [shape] at prefixPath
  obtain ⟨r,s,_,prior,aEq⟩ := MirrorSlopePaths.split_last prefixPath
  have onBefore : a.origin∈(ms before).reflectingSegment := by
    rw [aEq]
    exact prior.1.2.1
  let b := afterHit a (ms 1) t
  have atRight : b.origin∈(ms 1).closedSegment := by
    change advance a.origin a.direction t∈(ms 1).closedSegment
    rcases event.endpoint with start | stop
    · exact ⟨0,le_rfl,zero_le_one,by rw [start]; simp [advance]⟩
    · refine ⟨1,zero_le_one,le_rfl,?_⟩
      rw [stop]
      apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring
  have nextNotRight : after≠1 := by
    intro same
    rw [same] at firstAfter
    exact ObtuseProjectionTrimming.no_contact_from_own_segment atRight firstAfter.1
  have gap : 0<a.origin.2-L := sub_pos.mpr fromAbove
  have productLow := mul_lt_mul_of_pos_left rhoLow gap
  have productHi := mul_lt_mul_of_pos_left rhoHi gap
  have windowLow : q*L+(a.origin.2-L)/(-p)<a.origin.1 := by
    rw [sourceX,div_eq_mul_one_div]
    linarith only [productLow]
  have windowHi : a.origin.1<q*a.origin.2 := by
    rw [sourceX]
    nlinarith only [productHi]
  have verticalEq : a.origin.2+t*a.direction.2=L := atLower
  have down : a.direction.2<0 := by
    by_contra! nonnegative
    linarith only [verticalEq,fromAbove,mul_nonneg event.positive.le nonnegative]
  let rho := a.direction.1/a.direction.2
  have velocity : a.direction.1=rho*a.direction.2 := (div_mul_cancel₀ _ down.ne).symm
  have turnEq := AcuteCapRates.reflection geo.right a.direction.1 a.direction.2
  rw [Prod.eta] at turnEq
  have reflectedRate :
      b.direction.2*(1+q*q)=(1+2*q*rho-q*q)*a.direction.2 := by
    change (reflected (ms 1) a.direction).2*(1+q*q)=_
    rw [turnEq]
    dsimp only [AcuteCapRates.turn]
    have kick := AcuteCapRates.kick_eq q a.direction.1 a.direction.2
    nlinarith only [congrArg (fun z : ℝ => q*z) kick,congrArg (fun z : ℝ => 2*q*z) velocity]
  let landing := advance b.origin b.direction τ
  have Lbelow : L<H := (ObtuseLowerGapMap.necessary_source_margin ms 0 1 2 3 p q H K x y
    pNeg qPos obtuse yPos under geo.heights west east index_values geo.left geo.right geo.near
    geo.far apex disjoint ordinary).2.1.trans under
  have onAfter : landing∈(ms after).closedSegment := firstAfter.1.2.1
  have responseHeight {Z : ℝ} (flat : base (ms after) Z) : landing.2=Z := by
    obtain ⟨s,_,_,point⟩ := onAfter
    rw [point]
    simp [advance,Mirror.tangent,flat.1,flat.2]
  refine ⟨previousFlat,nextNotRight,⟨a.origin,onBefore,windowLow,windowHi⟩,?_,?_⟩
  · intro flatIndex
    have higher : L<landing.2 := by
      rcases flatIndex with near | far
      · rw [responseHeight (near.symm ▸ geo.near)]
        exact Lbelow
      · rw [responseHeight (far.symm ▸ geo.far)]
        exact Lbelow.trans geo.heights
    have afterUp : 0<b.direction.2 := by
      by_contra! nonpositive
      have displacement := mul_nonpos_of_nonneg_of_nonpos firstAfter.1.1.le nonpositive
      change L<b.origin.2+τ*b.direction.2 at higher
      have startHeight : b.origin.2=L := atLower
      linarith only [higher,displacement,startHeight]
    have negative : 1+2*q*rho-q*q<0 := by
      by_contra! nonnegative
      have leftPositive := mul_pos afterUp (AcuteCapRates.denom_pos q)
      have rightNonpositive := mul_nonpos_of_nonneg_of_nonpos nonnegative down.le
      linarith only [reflectedRate,leftPositive,rightNonpositive]
    have ratioCap : rho<(q*q-1)/(2*q) :=
      (lt_div_iff₀ (mul_pos (by norm_num) qPos)).mpr (by nlinarith only [negative])
    have limit := mul_lt_mul_of_pos_left ratioCap gap
    refine ⟨a.origin,onBefore,windowLow,?_⟩
    rw [sourceX]
    linarith only [limit]
  · intro small
    have coefficient : 0<1+2*q*rho-q*q := by
      have bigger := mul_lt_mul_of_pos_left rhoLow (mul_pos (by norm_num : (0:ℝ)<2) qPos)
      rw [mul_one_div] at bigger
      nlinarith only [bigger,small]
    have afterDown : b.direction.2<0 := by
      by_contra! nonnegative
      have leftProduct := mul_nonneg nonnegative (AcuteCapRates.denom_pos q).le
      have rightProduct := mul_neg_of_pos_of_neg coefficient down
      linarith only [reflectedRate,leftProduct,rightProduct]
    have landingLow : landing.2<L := by
      have belowZero := mul_neg_of_pos_of_neg firstAfter.1.1 afterDown
      change b.origin.2+τ*b.direction.2<L
      have startHeight : b.origin.2=L := atLower
      linarith only [belowZero,startHeight]
    have afterLeft : after=0 := by
      rcases index_values after with rfl | onRight | near | far
      · rfl
      · exact (nextNotRight onRight).elim
      · have flat : base (ms after) H := near.symm ▸ geo.near
        linarith only [responseHeight flat,Lbelow,landingLow]
      · have flat : base (ms after) K := far.symm ▸ geo.far
        linarith only [responseHeight flat,Lbelow,landingLow,geo.heights]
    exact ⟨afterLeft,landing,afterLeft ▸ onAfter,landingLow⟩

private def transitionsForTip (i : Fin 4) (tip : Bool)
    (before after : List (Fin 4)) : List (Fin 4 × Fin 4 × Bool × Fin 4) :=
  before.flatMap fun j => after.map fun k => (j,i,tip,k)

/-- The entries whose middle reflection is at the right lower tip. -/
noncomputable def rightTipCandidateTransitions (ms : Fin 4 → Mirror)
    (p q : ℝ) : List (Fin 4 × Fin 4 × Bool × Fin 4) :=
  transitionsForTip 1 (lowerTipFlag (ms 1)) [2,3]
    (if q*q≤1+2*q/(-p) then [0] else [0,2,3])

theorem right_tip_candidate_transitions_length (ms : Fin 4 → Mirror) (p q : ℝ) :
    (rightTipCandidateTransitions ms p q).length=if q*q≤1+2*q/(-p) then 2 else 6 := by
  by_cases small : q*q≤1+2*q/(-p) <;>
    simp [rightTipCandidateTransitions,transitionsForTip,small]

/-- The right tip follows a horizontal hit, and in the downward
branch it leads immediately to the left tilt. -/
noncomputable def prunedCandidateTransitions (ms : Fin 4 → Mirror)
    (p q : ℝ) : List (Fin 4 × Fin 4 × Bool × Fin 4) :=
  transitionsForTip 2 false [0,1,3] [0,1,3] ++
  transitionsForTip 2 true [0,1,3] [0,1,3] ++
  rightTipCandidateTransitions ms p q

theorem pruned_candidate_transitions_length (ms : Fin 4 → Mirror) (p q : ℝ) :
    (prunedCandidateTransitions ms p q).length=if q*q≤1+2*q/(-p) then 20 else 24 := by
  by_cases small : q*q≤1+2*q/(-p) <;>
    simp [prunedCandidateTransitions,transitionsForTip,right_tip_candidate_transitions_length,small]

private theorem mem_for_tip {i before after : Fin 4} {tip : Bool} {bs ns : List (Fin 4)}
    (previous : before∈bs) (following : after∈ns) :
    (before,i,tip,after)∈transitionsForTip i tip bs ns :=
  List.mem_flatMap.mpr ⟨before,previous,List.mem_map.mpr ⟨after,following,rfl⟩⟩

private theorem keep_near_transition {ms : Fin 4 → Mirror} {p q : ℝ} {before after : Fin 4}
    {tip : Bool} (previous : before≠2) (following : after≠2) :
    (before,2,tip,after)∈prunedCandidateTransitions ms p q := by
  have left : before∈([0,1,3] : List (Fin 4)) := by
    rcases index_values before with h | h | h | h <;> simp_all
  have right : after∈([0,1,3] : List (Fin 4)) := by
    rcases index_values after with h | h | h | h <;> simp_all
  have near : (before,2,tip,after)∈transitionsForTip 2 tip [0,1,3] [0,1,3] :=
    mem_for_tip left right
  cases tip
  · exact List.mem_append_left _ (List.mem_append_left _ near)
  · exact List.mem_append_left _ (List.mem_append_right _ near)

private theorem keep_right_transition {ms : Fin 4 → Mirror} {p q : ℝ} {before after : Fin 4}
    (previous : before=2 ∨ before=3) (following : after≠1)
    (downward : q*q≤1+2*q/(-p) → after=0) :
    (before,1,lowerTipFlag (ms 1),after)∈prunedCandidateTransitions ms p q := by
  have left : before∈([2,3] : List (Fin 4)) := by simpa using previous
  apply List.mem_append_right
  apply mem_for_tip left
  by_cases small : q*q≤1+2*q/(-p)
  · simp [small,downward small]
  · have right : after∈([0,2,3] : List (Fin 4)) := by
      rcases index_values after with h | h | h | h <;> simp_all
    simpa [small] using right

theorem pruned_right_candidate_is_in_right_list {ms : Fin 4 → Mirror}
    {p q : ℝ} {before after : Fin 4} {tip : Bool}
    (mem : (before,1,tip,after)∈prunedCandidateTransitions ms p q) :
    (before,1,tip,after)∈rightTipCandidateTransitions ms p q := by
  have notNear (flag : Bool) :
      (before,1,tip,after)∉transitionsForTip 2 flag [0,1,3] [0,1,3] := by
    intro listed
    obtain ⟨_,_,follow⟩ := List.mem_flatMap.mp listed
    obtain ⟨_,_,eq⟩ := List.mem_map.mp follow
    exact (by decide : (2:Fin 4)≠1) (congrArg (fun key => key.2.1) eq)
  rcases List.mem_append.mp mem with near | right
  · exact ((List.mem_append.mp near).elim (notNear false) (notNear true)).elim
  · exact right

theorem pruned_candidate_middle {ms : Fin 4 → Mirror} {p q : ℝ}
    {before i after : Fin 4} {tip : Bool}
    (listed : (before,i,tip,after)∈prunedCandidateTransitions ms p q) :
    (i=2 ∧ before≠2 ∧ after≠2) ∨ i=1 := by
  have indexOfBlock {middle : Fin 4} {flag : Bool} {xs ys : List (Fin 4)}
      (member : (before,i,tip,after)∈transitionsForTip middle flag xs ys) :
      i=middle ∧ before∈xs ∧ after∈ys := by
    obtain ⟨prev,pm,rest⟩ := List.mem_flatMap.mp member
    obtain ⟨next,nm,eq⟩ := List.mem_map.mp rest
    cases eq
    exact ⟨rfl,pm,nm⟩
  have nearBlock {tag : Bool}
      (member : (before,i,tip,after)∈transitionsForTip 2 tag [0,1,3] [0,1,3]) :
      i=2 ∧ before≠2 ∧ after≠2 := by
    obtain ⟨middle,prev,next⟩ := indexOfBlock member
    refine ⟨middle,?_,?_⟩
    · intro eq
      simp [eq] at prev
    · intro eq
      simp [eq] at next
  rcases List.mem_append.mp listed with near | right
  · exact .inl ((List.mem_append.mp near).elim nearBlock nearBlock)
  · exact .inr (indexOfBlock right).1

/-- A fully trapped obtuse layout has a transverse, visible transition
from the pruned list, with arbitrarily late occurrences in the chosen
launch interval. -/
theorem obtuse_trap_requires_pruned_candidate {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (width : lo<hi)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ∃ (before i : Fin 4) (tip : Bool) (after : Fin 4),
      (before,i,tip,after)∈prunedCandidateTransitions ms p q ∧
      (i=1 → RightTipArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) ∧
      (i=1 → (after=2 ∨ after=3) → RightTipCapArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) ∧
      (∀ depth, ∃ u, lo<u ∧ u<hi ∧ FirstTipTransitionAfter ms (x,y) before i tip after depth u) ∧
      TransverseVisibleTipTransition ms (ms before) (ms i) (ms after)
        (if tip then (ms i).endPoint else (ms i).startPoint) := by
  obtain ⟨before,i,tip,after,listed,visits,_,visible⟩ :=
    obtuse_trap_requires_one_of_candidate_transitions geo width pNeg qPos obtuse yPos under
      west east apex outside disjoint generic trapped
  obtain ⟨previous,following,label⟩ := candidate_transition_data listed
  have data : (before,i,tip,after)∈prunedCandidateTransitions ms p q ∧
      (i=1 → RightTipArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) ∧
      (i=1 → (after=2 ∨ after=3) → RightTipCapArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) := by
    simp only [tipLabels,List.mem_cons,List.not_mem_nil,or_false] at label
    rcases label with near | near | right
    · cases near
      exact ⟨keep_near_transition previous following,
        fun impossible => ((by decide : (2:Fin 4)≠1) impossible).elim,
        fun impossible => ((by decide : (2:Fin 4)≠1) impossible).elim⟩
    · cases near
      exact ⟨keep_near_transition previous following,
        fun impossible => ((by decide : (2:Fin 4)≠1) impossible).elim,
        fun impossible => ((by decide : (2:Fin 4)≠1) impossible).elim⟩
    · cases right
      obtain ⟨_,_,_,visit⟩ := visits 0
      obtain ⟨previousFlat,nextNotRight,window,capWindow,downward⟩ :=
        right_tip_transition_neighbors geo pNeg qPos obtuse yPos under west east apex
          outside disjoint generic trapped visit
      exact ⟨keep_right_transition previousFlat nextNotRight (fun small => (downward small).1),
        fun _ => window,fun _ => capWindow⟩
  exact ⟨before,i,tip,after,data.1,data.2.1,data.2.2,visits,visible⟩

/-- Excluding the pruned list, after checking the arrival window
for any candidate at the right tip, is enough to certify escape. -/
theorem escape_of_excluding_pruned_candidates {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (width : lo<hi)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (excluded : ∀ (before i : Fin 4) (tip : Bool) (after : Fin 4),
      (before,i,tip,after)∈prunedCandidateTransitions ms p q →
      (i=1 → RightTipArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) →
      (i=1 → (after=2 ∨ after=3) → RightTipCapArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) →
      (∃ depth, ∀ u, lo<u → u<hi → ¬FirstTipTransitionAfter ms (x,y) before i tip after depth u) ∨
      ¬TransverseVisibleTipTransition ms (ms before) (ms i) (ms after)
        (if tip then (ms i).endPoint else (ms i).startPoint)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  obtain ⟨before,i,tip,after,listed,window,capWindow,visits,visible⟩ :=
    obtuse_trap_requires_pruned_candidate geo width pNeg qPos obtuse yPos under west east
      apex outside disjoint generic trapped
  rcases excluded before i tip after listed window capWindow with ⟨depth,cutoff⟩ | impossible
  · obtain ⟨u,left,right,exactHit⟩ := visits depth
    exact cutoff u left right exactHit
  · exact impossible visible

example (ms : Fin 4 → Mirror) :
    (prunedCandidateTransitions ms (-2) (6/5)).length=20 := by
  rw [pruned_candidate_transitions_length]
  norm_num

example (ms : Fin 4 → Mirror) :
    (prunedCandidateTransitions ms (-2) 2).length=24 := by
  rw [pruned_candidate_transitions_length]
  norm_num

#print axioms right_tip_arrival_window_needs_endpoint_bounds
#print axioms right_tip_cap_window_needs_endpoint_bounds
#print axioms escape_of_excluding_pruned_candidates
#print axioms right_tip_transition_neighbors
#print axioms pruned_candidate_transitions_length
#print axioms right_tip_candidate_transitions_length
#print axioms pruned_right_candidate_is_in_right_list
#print axioms pruned_candidate_middle
#print axioms obtuse_trap_requires_pruned_candidate

end OMA.S_mo_286155.ObtuseRightTipCandidates
