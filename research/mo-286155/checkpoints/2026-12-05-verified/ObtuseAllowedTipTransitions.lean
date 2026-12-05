import ObtuseTipTransitionLimit

namespace OMA.S_mo_286155.ObtuseAllowedTipTransitions

open TrapezoidBase MirrorInteriorLeg MirrorDoubleTip ObtuseFarTargetSource
open MirrorTipConventions MirrorEndpointEvents ObtuseExteriorCertificate
open ObtuseTrappedTipDensity ObtuseTipTransitionLimit

/-- The flag selects the endpoint with smaller vertical coordinate.
Only the actual tilted support uses this flag in the list below. -/
noncomputable def lowerTipFlag (m : Mirror) : Bool :=
  if m.startPoint.2≤m.endPoint.2 then false else true

/-- In the orientation with the apex in the left mirror's interior,
the only first tip hits are the near tips and the right lower tip. -/
noncomputable def tipLabels (ms : Fin 4 → Mirror) : List (Fin 4 × Bool) :=
  [(2,false),(2,true),(1,lowerTipFlag (ms 1))]

private theorem lower_tip_flag_eq {m : Mirror} {q : ℝ} (line : side m q 0)
    {tip : Bool}
    (height : (if tip then m.endPoint else m.startPoint).2=min m.startPoint.2 m.endPoint.2) :
    tip=lowerTipFlag m := by
  have different : m.startPoint.2≠m.endPoint.2 := by
    intro same
    apply m.nondegenerate
    apply Prod.ext
    · have horizontal := congrArg (fun y : ℝ => q*y) same
      linarith only [horizontal,line.1,line.2]
    · exact same
  cases tip
  · change m.startPoint.2=min m.startPoint.2 m.endPoint.2 at height
    have ordered := min_le_right m.startPoint.2 m.endPoint.2
    exact (if_pos (by linarith only [height,ordered] : m.startPoint.2≤m.endPoint.2)).symm
  · change m.endPoint.2=min m.startPoint.2 m.endPoint.2 at height
    have ordered := min_le_left m.startPoint.2 m.endPoint.2
    have strict : m.endPoint.2<m.startPoint.2 :=
      lt_of_le_of_ne (by linarith only [height,ordered]) different.symm
    exact (if_neg strict.not_ge).symm

theorem first_endpoints_belong_to_obtuse_tip_labels {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    RestrictsFirstEndpoints ms (x,y) lo hi (fun i tip => (i,tip)∈tipLabels ms) := by
  intro u word z i t tip _ _ event landed
  have ordinary := MirrorTipFrame.reflecting_tip_trap_implies_transparent_trap ms 0
    (x,y) outside disjoint generic trapped
  have restrictions := first_endpoint_restriction ms 0 1 2 3 p q H K x y
    pNeg qPos obtuse yPos under geo.heights west east index_values
    geo.left geo.right geo.near geo.far apex disjoint outside ordinary one_ne_zero event
  rcases restrictions with near | ⟨right,atLower,_⟩
  · subst i
    cases tip <;> simp [tipLabels]
  · subst i
    rw [landed] at atLower
    have which := lower_tip_flag_eq geo.right atLower
    simp [tipLabels,which]

private def otherMirrors (i : Fin 4) : List (Fin 4) :=
  (List.finRange 4).filter (fun j => decide (j≠i))

private theorem mem_otherMirrors {i j : Fin 4} :
    j∈otherMirrors i ↔ j≠i := by
  simp [otherMirrors]

private theorem otherMirrors_length (i : Fin 4) : (otherMirrors i).length=3 := by
  rcases index_values i with rfl | rfl | rfl | rfl <;> decide

/-- A candidate is ordered as predecessor, middle mirror, tip flag,
and successor. A neighbor may occur on both sides of a transition. -/
noncomputable def candidateTransitions (ms : Fin 4 → Mirror) : List (Fin 4 × Fin 4 × Bool × Fin 4) :=
  (tipLabels ms).flatMap fun (i,tip) =>
    (otherMirrors i).flatMap fun before =>
      (otherMirrors i).map fun after => (before,i,tip,after)

theorem candidate_transitions_length (ms : Fin 4 → Mirror) :
    (candidateTransitions ms).length=27 := by
  have oneTip (label : Fin 4 × Bool) :
      ((otherMirrors label.1).flatMap fun before =>
        (otherMirrors label.1).map fun after => (before,label.1,label.2,after)).length=9 := by
    simp [List.length_flatMap,List.map_const',otherMirrors_length]
  unfold candidateTransitions
  rw [List.length_flatMap]
  simp only [oneTip,List.map_const']
  simp [tipLabels]

theorem mem_candidate_transitions {ms : Fin 4 → Mirror} {before i after : Fin 4} {tip : Bool}
    (previous : before≠i) (following : after≠i) (allowed : (i,tip)∈tipLabels ms) :
    (before,i,tip,after)∈candidateTransitions ms := by
  unfold candidateTransitions
  exact List.mem_flatMap.mpr ⟨(i,tip),allowed,List.mem_flatMap.mpr
    ⟨before,mem_otherMirrors.mpr previous,List.mem_map.mpr
      ⟨after,mem_otherMirrors.mpr following,rfl⟩⟩⟩

theorem candidate_transition_data {ms : Fin 4 → Mirror} {before i after : Fin 4}
    {tip : Bool} (listed : (before,i,tip,after)∈candidateTransitions ms) :
    before≠i ∧ after≠i ∧ (i,tip)∈tipLabels ms := by
  obtain ⟨⟨m,flag⟩,mf,transition⟩ := List.mem_flatMap.mp listed
  obtain ⟨prev,pm,following⟩ := List.mem_flatMap.mp transition
  obtain ⟨next,nm,same⟩ := List.mem_map.mp following
  cases same
  exact ⟨mem_otherMirrors.mp pm,mem_otherMirrors.mp nm,mf⟩

/-- A trap forces a transverse visible transition in the list
for the obtuse geometry. The same transition occurs at arbitrarily
late exact tips and recurs along nearby interior-hit itineraries. -/
theorem obtuse_trap_requires_one_of_candidate_transitions {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (width : lo<hi)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ∃ (before i : Fin 4) (tip : Bool) (after : Fin 4),
      (before,i,tip,after)∈candidateTransitions ms ∧
      (∀ depth, ∃ u, lo<u ∧ u<hi ∧ FirstTipTransitionAfter ms (x,y) before i tip after depth u) ∧
      (∃ u, lo<u ∧ u<hi ∧ ∀ depth, ApproachesTipThenHits ms (x,y) before i tip after depth u) ∧
      TransverseVisibleTipTransition ms (ms before) (ms i) (ms after)
        (if tip then (ms i).endPoint else (ms i).startPoint) := by
  have different := ObtuseFourReturns.distinct_layout ms 0 1 2 3 p q H K geo.heights
    (pNeg.trans qPos) index_values geo.left geo.right geo.near geo.far
  have intervalTrapped (u : ℝ) (_ : lo<u) (_ : u<hi) :
      ¬EscapesWithReflectingTips ms ⟨(x,y),(1,u)⟩ := by
    intro escape
    exact trapped ⟨(1,u),fun zero => one_ne_zero (congrArg Prod.fst zero),escape⟩
  have restrict : RestrictsFirstEndpoints ms (x,y) lo hi
      (fun i tip => (i,tip)∈tipLabels ms) :=
    first_endpoints_belong_to_obtuse_tip_labels geo pNeg qPos obtuse yPos under
      west east apex outside disjoint generic trapped
  obtain ⟨before,i,tip,after,beforeNe,afterNe,allowed,exactVisits,visits,_⟩ :=
    trapped_interval_requires_visible_limiting_allowed_tip_transition ms (x,y) width
      (fun i tip => (i,tip)∈tipLabels ms) outside different disjoint generic intervalTrapped restrict
  obtain ⟨_,_,_,exactHit⟩ := exactVisits 0
  exact ⟨before,i,tip,after,mem_candidate_transitions beforeNe afterNe allowed,
    exactVisits,visits,first_tip_transition_is_transverse_visible exactHit⟩

/-- It suffices to exclude the 27 listed transitions to obtain an
escaping direction at a generic source in the obtuse geometry. -/
theorem escape_of_excluding_obtuse_candidate_transitions {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (width : lo<hi)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (excluded : ∀ (before i : Fin 4) (tip : Bool) (after : Fin 4),
      (before,i,tip,after)∈candidateTransitions ms →
      (∃ depth, ∀ u, lo<u → u<hi → ¬FirstTipTransitionAfter ms (x,y) before i tip after depth u) ∨
      ¬TransverseVisibleTipTransition ms (ms before) (ms i) (ms after)
        (if tip then (ms i).endPoint else (ms i).startPoint)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  obtain ⟨before,i,tip,after,index,exactVisits,_,visible⟩ :=
    obtuse_trap_requires_one_of_candidate_transitions geo width pNeg qPos obtuse yPos under
      west east apex outside disjoint generic trapped
  rcases excluded before i tip after index with ⟨depth,cutoff⟩ | impossible
  · obtain ⟨u,left,right,visit⟩ := exactVisits depth
    exact cutoff u left right visit
  · exact impossible visible

#print axioms first_endpoints_belong_to_obtuse_tip_labels
#print axioms candidate_transitions_length
#print axioms mem_candidate_transitions
#print axioms candidate_transition_data
#print axioms obtuse_trap_requires_one_of_candidate_transitions
#print axioms escape_of_excluding_obtuse_candidate_transitions

end OMA.S_mo_286155.ObtuseAllowedTipTransitions
