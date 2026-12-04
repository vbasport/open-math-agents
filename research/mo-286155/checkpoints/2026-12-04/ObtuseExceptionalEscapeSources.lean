import ObtuseOpenEscapeSources

namespace OMA.S_mo_286155.ObtuseExceptionalEscapeSources

open MirrorSeparation MirrorDoubleTip MirrorEndpointEvents MirrorClearPath MirrorTipConventions
open MirrorWordUnfold ObtuseWedgePhase ObtuseFarTargetSource ObtuseUnfoldedTarget
open ObtuseJointEscapeWords ObtuseReflectingEndpointNeighborhood ObtuseReflectingStateClosure
open ObtuseOpenEscapeSources

private theorem distance_triangle (a b c : Point) :
    distance a c≤distance a b+distance b c := by
  have horizontal : |a.1-c.1|≤|a.1-b.1|+|b.1-c.1| := by
    rw [show a.1-c.1=(a.1-b.1)+(b.1-c.1) by ring]
    exact abs_add_le _ _
  have vertical : |a.2-c.2|≤|a.2-b.2|+|b.2-c.2| := by
    rw [show a.2-c.2=(a.2-b.2)+(b.2-c.2) by ring]
    exact abs_add_le _ _
  dsimp only [distance]
  linarith only [horizontal,vertical]

/-- Every neighborhood contains a source off the exceptional
endpoint-pair rays at all unfolding depths. -/
theorem generic_sources_are_dense {n : ℕ} (ms : Fin n → Mirror) (p : Point) {ε : ℝ} (pos : 0<ε) :
    ∃ q, distance q p<ε ∧ ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay q pair := by
  obtain ⟨q,left,right,bottom,top,avoid⟩ := exists_source_off_ray_lists (doubleTipRays ms)
    (p.1-ε/2) (p.1+ε/2) (p.2-ε/2) (p.2+ε/2) (by linarith) (by linarith)
  have dx : |q.1-p.1|<ε/2 := abs_lt.mpr ⟨by linarith only [left],by linarith only [right]⟩
  have dy : |q.2-p.2|<ε/2 := abs_lt.mpr ⟨by linarith only [bottom],by linarith only [top]⟩
  exact ⟨q,by dsimp only [distance]; linarith only [dx,dy],avoid⟩

private theorem no_clear_escape_near_generic_trap {n : ℕ} {ms : Fin n → Mirror}
    {o p v : Point} {ρ : ℝ} (close : distance p o<ρ)
    (outside : ∀ k, p∉(ms k).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearTrap : ∀ q, distance q o<ρ → (∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay q pair) →
      ∀ w : Point, ¬EscapesWithReflectingTips ms ⟨q,w⟩)
    (moving : v≠(0,0)) (clear : ClearEscape ms ⟨p,v⟩) : False := by
  obtain ⟨δ,pos,stable⟩ := clear_escape_open_in_source moving outside disjoint clear
  obtain ⟨q,near,avoid⟩ := generic_sources_are_dense ms p (lt_min pos (sub_pos.mpr close))
  have localDistance : distance q p<δ := near.trans_le (min_le_left _ _)
  have toCenter : distance q o<ρ := by
    have gap := near.trans_le (min_le_right _ _)
    linarith only [gap,distance_triangle q p o]
  exact nearTrap q toCenter avoid v (stable q localDistance).1

/-- If the generic sources near a center trap every direction, any
reflecting escape at the center must reflect at three or more tips. -/
theorem escape_near_generic_traps_needs_three_tips {n : ℕ} {ms : Fin n → Mirror}
    {o v : Point} {word : List (Fin n)} {z : Ray} {count : ℕ} {ρ : ℝ} (pos : 0<ρ)
    (outside : ∀ i, o∉(ms i).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearTrap : ∀ q, distance q o<ρ → (∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay q pair) →
      ∀ w : Point, ¬EscapesWithReflectingTips ms ⟨q,w⟩)
    (moving : v≠(0,0)) (path : CountedTipPrefix ms ⟨o,v⟩ word z count)
    (final : ∀ i t, ¬ClosedContact z (ms i) t) : 3≤count := by
  by_contra! smaller
  obtain ⟨δ,dPos,safe⟩ := source_clearance outside
  obtain ⟨w,_,near,nonzero,escape⟩ := clear_escapes_near_at_most_two_tip_escape moving outside different
    disjoint path (by omega) final _ (lt_min pos dPos)
  have within : distance w.origin o<min ρ δ := by
    have nonnegative : 0≤distance w.direction v := by dsimp only [distance]; positivity
    change distance w.origin o+distance w.direction v<min ρ δ at near
    linarith only [near,nonnegative]
  have clearSource (i : Fin n) : w.origin∉(ms i).closedSegment :=
    safe i w.origin (within.trans_le (min_le_right _ _))
  exact no_clear_escape_near_generic_trap (within.trans_le (min_le_left _ _))
    clearSource disjoint nearTrap nonzero escape

/-- In a horizontal chart the same trapping neighborhood imposes the
stronger requirement of an alternating triple of tip conditions. -/
theorem escape_near_generic_traps_needs_alternating_tips {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T ρ : ℝ} {word : List (Fin n)} {z : Ray}
    {flights : List (@Flight n)} {tips : List (ℝ × ℝ)} (pos : 0<ρ) (axis : h≠0)
    (outside : ∀ i, o∉(ms i).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearTrap : ∀ q, distance q o<ρ → (∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay q pair) →
      ∀ w : Point, ¬EscapesWithReflectingTips ms ⟨q,w⟩)
    (path : RecordedPrefix ms o h u word z T flights tips)
    (final : ∀ i t, ¬ClosedContact z (ms i) t) : AlternatingTipSigns tips := by
  by_contra noAlternation
  obtain ⟨δ,dPos,safe⟩ := source_clearance outside
  obtain ⟨y,v,w,_,near,route,clear,_,_⟩ :=
    (nearby_interior_escape_word_iff_no_alternation axis outside different disjoint path final).mpr
      noAlternation _ (lt_min pos dPos)
  have within : distance (o.1,y) o<min ρ δ := by
    dsimp only [distance,Prod.fst,Prod.snd]
    rw [sub_self,abs_zero,zero_add]
    linarith only [near,abs_nonneg (v-u)]
  have clearSource (i : Fin n) : (o.1,y)∉(ms i).closedSegment :=
    safe i _ (within.trans_le (min_le_right _ _))
  have moving : w.direction≠(0,0) := by
    have velocities := (unfolded route.follows).1
    intro stopped
    rw [stopped] at velocities
    have zero : (wordLinear (word.map ms)).apply (0,0)=(0,0) := by simp [Orthogonal.apply]
    rw [zero] at velocities
    exact axis (congrArg Prod.fst velocities).symm
  exact no_clear_escape_near_generic_trap (within.trans_le (min_le_left _ _)) clearSource disjoint
    nearTrap (fun stopped => axis (congrArg Prod.fst stopped)) ⟨word,w,route,moving,clear⟩

private theorem counted_tip_times {n : ℕ} {ms : Fin n → Mirror} {r z : Ray}
    {word : List (Fin n)} {count : ℕ} (path : CountedTipPrefix ms r word z count)
    (B : ℕ) (bounded : word.length≤B) :
    ∃ (T : ℝ) (times : List ℝ), 0≤T ∧
      wordPoint (word.map ms) z.origin=advance r.origin r.direction T ∧
      times.length=count ∧ times.Pairwise (fun later earlier => earlier<later) ∧
      ∀ t∈times, 0<t ∧ t≤T ∧ advance r.origin r.direction t∈endpointImages ms B := by
  have impact {word : List (Fin n)} {a : Ray} {i : Fin n} {T t : ℝ}
      (prior : ClosedFollows ms word r a)
      (position : wordPoint (word.map ms) a.origin=advance r.origin r.direction T)
      (contact : ClosedContact a (ms i) t) :
      wordPoint ((word++[i]).map ms) (afterHit a (ms i) t).origin =
        advance r.origin r.direction (T+t) ∧
      wordPoint (word.map ms) (advance a.origin a.direction t) =
        advance r.origin r.direction (T+t) := by
    have unfoldedHit : wordPoint (word.map ms) (advance a.origin a.direction t) =
        advance r.origin r.direction (T+t) := by
      rw [word_advance,position,(closed_unfolded prior).1]
      apply Prod.ext <;> dsimp [advance] <;> ring
    refine ⟨?_,unfoldedHit⟩
    rw [List.map_append,wordPoint_append]
    change wordPoint (word.map ms) (ObtuseTwoGlue.image (ms i) (advance a.origin a.direction t))=_
    rw [ObtuseTwoGlue.image_fixes_closed _ _ contact.2.1]
    exact unfoldedHit
  induction path with
  | nil => refine ⟨0,[],le_rfl,by simp [wordPoint,advance],rfl,.nil,by simp⟩
  | @interior word a i t count past first _ ih =>
    have priorBound : word.length≤B := by simp at bounded; omega
    obtain ⟨T,times,elapsed,position,length,order,earlier⟩ := ih priorBound
    refine ⟨T+t,times,add_nonneg elapsed first.1.1.le,(impact past.follows position first.1).1,
      length,order,fun time member => ?_⟩
    obtain ⟨positive,within,listed⟩ := earlier time member
    exact ⟨positive,within.trans (le_add_of_nonneg_right first.1.1.le),listed⟩
  | @tip word a i t count past first tip ih =>
    have priorBound : word.length≤B := by simp at bounded; omega
    obtain ⟨T,times,elapsed,position,length,order,earlier⟩ := ih priorBound
    obtain ⟨positionAfter,image⟩ := impact past.follows position first.1
    have tipPos := add_pos_of_nonneg_of_pos elapsed first.1.1
    refine ⟨T+t,(T+t)::times,tipPos.le,positionAfter,by simp [length],
      .cons (fun time member => (earlier time member).2.1.trans_lt
        (lt_add_of_pos_right T first.1.1)) order,?_⟩
    intro time member
    rcases List.mem_cons.mp member with rfl | old
    · refine ⟨tipPos,le_rfl,?_⟩
      rw [←image]
      exact endpoint_image_mem priorBound (reaches_endpoint_if_skipped first.1 tip)
    · obtain ⟨positive,within,listed⟩ := earlier time old
      exact ⟨positive,within.trans (le_add_of_nonneg_right first.1.1.le),listed⟩

/-- Three tip reflections force three strictly ordered endpoint
images on the unfolded forward launch ray. -/
theorem three_tip_reflections_force_three_endpoint_images {n : ℕ} {ms : Fin n → Mirror}
    {r z : Ray} {word : List (Fin n)} {count : ℕ}
    (path : CountedTipPrefix ms r word z count) (many : 3≤count) :
    ∃ a b c : ℝ, 0<a ∧ a<b ∧ b<c ∧
      advance r.origin r.direction a∈endpointImages ms word.length ∧
      advance r.origin r.direction b∈endpointImages ms word.length ∧
      advance r.origin r.direction c∈endpointImages ms word.length := by
  obtain ⟨_,times,_,_,length,ordered,images⟩ := counted_tip_times path word.length le_rfl
  cases times with
  | nil => simp at length; omega
  | cons c tail =>
    cases tail with
    | nil => simp at length; omega
    | cons b tail =>
      cases tail with
      | nil => simp at length; omega
      | cons a rest =>
        obtain ⟨late,ordered⟩ := List.pairwise_cons.mp ordered
        obtain ⟨early,_⟩ := List.pairwise_cons.mp ordered
        exact ⟨a,b,c,(images a (by simp)).1,early a (by simp),late b (by simp),
          (images a (by simp)).2.2,(images b (by simp)).2.2,(images c (by simp)).2.2⟩

/-- Keep just the endpoint pairs with a third endpoint image strictly
between them. Each retained pair defines an exceptional source ray. -/
noncomputable def tripleTipRays {n : ℕ} (ms : Fin n → Mirror) (B : ℕ) : List (Point × Point) := by
  classical
  exact (doubleTipRays ms B).filter (fun pair => decide (∃ mid∈endpointImages ms B,
    ∃ t : ℝ, 0<t ∧ t<1 ∧ mid=advance pair.2 (pair.1.1-pair.2.1,pair.1.2-pair.2.2) t))

private theorem triple_images_locate_source {n : ℕ} {ms : Fin n → Mirror}
    {o v : Point} (moving : v≠(0,0)) {B : ℕ} {a b c : ℝ}
    (positive : 0<a) (early : a<b) (late : b<c)
    (first : advance o v a∈endpointImages ms B) (second : advance o v b∈endpointImages ms B)
    (third : advance o v c∈endpointImages ms B) :
    ∃ pair∈tripleTipRays ms B, OnSourceRay o pair := by
  classical
  let A := advance o v a
  let C := advance o v c
  let t := (b-a)/(c-a)
  have span : 0<c-a := sub_pos.mpr (early.trans late)
  have fraction : 0<t := div_pos (sub_pos.mpr early) span
  have between : t<1 := (div_lt_iff₀ span).mpr (by linarith only [late])
  have relation : t*(c-a)=b-a := div_mul_cancel₀ _ span.ne'
  have middle : advance o v b=advance A (C.1-A.1,C.2-A.2) t := by
    apply Prod.ext <;> dsimp only [A,C,advance]
    · nlinarith only [congrArg (fun x : ℝ => x*v.1) relation]
    · nlinarith only [congrArg (fun x : ℝ => x*v.2) relation]
  have listed : (C,A)∈doubleTipRays ms B :=
    List.mem_flatMap.mpr ⟨C,third,List.mem_map.mpr ⟨A,first,rfl⟩⟩
  refine ⟨(C,A),List.mem_filter.mpr ⟨listed,?_⟩,
    source_ray_of_ordered_times moving positive (early.trans late)⟩
  exact decide_eq_true ⟨advance o v b,second,t,fraction,between,middle⟩

/-- A finite escape in a neighborhood of generic traps is possible
only on a source ray associated with three unfolded endpoint images. -/
theorem escape_near_generic_traps_locates_source {n : ℕ} {ms : Fin n → Mirror}
    {o v : Point} {ρ : ℝ} (pos : 0<ρ)
    (outside : ∀ i, o∉(ms i).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearTrap : ∀ q, distance q o<ρ → (∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay q pair) →
      ∀ w : Point, ¬EscapesWithReflectingTips ms ⟨q,w⟩)
    (moving : v≠(0,0)) (escape : EscapesWithReflectingTips ms ⟨o,v⟩) :
    ∃ B, ∃ pair∈tripleTipRays ms B, OnSourceRay o pair := by
  obtain ⟨word,z,path,_,final⟩ := escape
  obtain ⟨count,counted⟩ := closed_prefix_has_tip_count path
  have many := escape_near_generic_traps_needs_three_tips pos outside different disjoint
    nearTrap moving counted final
  obtain ⟨a,b,c,positive,early,late,first,second,third⟩ :=
    three_tip_reflections_force_three_endpoint_images counted many
  obtain ⟨pair,listed,onRay⟩ := triple_images_locate_source moving positive early late first second third
  exact ⟨word.length,pair,listed,onRay⟩

/-- Generic trapping throughout a neighborhood extends to a
center off the thinner list of triple-tip alignment rays. -/
theorem generic_trap_extends_off_triple_tip_rays {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {ρ : ℝ} (pos : 0<ρ)
    (outside : ∀ i, o∉(ms i).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearTrap : ∀ q, distance q o<ρ → (∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay q pair) →
      ∀ w : Point, ¬EscapesWithReflectingTips ms ⟨q,w⟩)
    (offTriple : ∀ B, ∀ pair∈tripleTipRays ms B, ¬OnSourceRay o pair) :
    ∀ v : Point, v≠(0,0) → ¬EscapesWithReflectingTips ms ⟨o,v⟩ := by
  intro v moving escape
  obtain ⟨B,pair,listed,onRay⟩ := escape_near_generic_traps_locates_source pos outside different
    disjoint nearTrap moving escape
  exact offTriple B pair listed onRay

#print axioms three_tip_reflections_force_three_endpoint_images
#print axioms escape_near_generic_traps_locates_source
#print axioms generic_trap_extends_off_triple_tip_rays
#print axioms generic_sources_are_dense
#print axioms escape_near_generic_traps_needs_three_tips
#print axioms escape_near_generic_traps_needs_alternating_tips

end OMA.S_mo_286155.ObtuseExceptionalEscapeSources
