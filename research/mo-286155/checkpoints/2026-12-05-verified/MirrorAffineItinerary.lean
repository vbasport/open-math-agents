import MirrorAffineVisibility
import ObtuseReflectingEndpointNeighborhood

namespace OMA.S_mo_286155.MirrorAffineItinerary

open MirrorEndpointEvents MirrorTipConventions MirrorWordUnfold MirrorSlopePaths
open ObtuseReflectingEndpointNeighborhood
open ObtuseRightTipAngleIntervals (AffineDirection)
open MirrorAffineContactOrder MirrorAffineVisibility

/-- A candidate lies on the forward part of the unfolded flight.
With a previous contact, its intersection must be strictly later. -/
noncomputable def forwardConstraints (e : Point) (v : AffineDirection)
    (previous : Option Mirror) (target : Mirror) : List AngleConstraint :=
  contactConstraints e v target false ++
    (previous.toList.map fun m => ⟨orderForm e v m target,true⟩)

noncomputable def nextChecks {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (prior : List (Fin n)) (i : Fin n) : VisibilityChecks :=
  let scene := copy ms prior
  let previous := prior.getLast?.map scene
  ⟨forwardConstraints e v previous (scene i), (List.finRange n).map fun j =>
    forwardConstraints e v previous (scene j) ++ [⟨orderForm e v (scene j) (scene i),true⟩]⟩

noncomputable def clearChecks {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (prior : List (Fin n)) : VisibilityChecks :=
  let scene := copy ms prior
  let previous := prior.getLast?.map scene
  ⟨[], (List.finRange n).map fun j => forwardConstraints e v previous (scene j)⟩

private theorem holds_group {n : ℕ} (required : List AngleConstraint)
    (groups : Fin n → List AngleConstraint) (u : ℝ) :
    (VisibilityChecks.mk required ((List.finRange n).map groups)).holds u ↔
      Satisfies required u ∧ ∀ j, ¬Satisfies (groups j) u := by
  unfold VisibilityChecks.holds
  simp only [List.forall_mem_map, List.mem_finRange, true_implies]

private theorem order_constraint {e : Point} {v : AffineDirection}
    {m k : Mirror} {u t s : ℝ}
    (first : ClosedContact ⟨e,v.eval u⟩ m t) (second : ClosedContact ⟨e,v.eval u⟩ k s) :
    Satisfies [⟨orderForm e v m k,true⟩] u ↔ t<s := by
  simpa [Satisfies,AngleConstraint.holds] using order_form_iff first second

private theorem forward_iff {n : ℕ} {ms : Fin n → Mirror} {prior : List (Fin n)}
    {e : Point} {v : AffineDirection} {u T : ℝ} {a : Ray}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T) (i : Fin n) :
    Satisfies (forwardConstraints e v (prior.getLast?.map (copy ms prior)) (copy ms prior i)) u ↔
      ∃ s, T<s ∧ ClosedContact ⟨e,v.eval u⟩ (copy ms prior i) s := by
  have vec : ((v.eval u).1,(v.eval u).2)=v.eval u := Prod.eta _
  unfold forwardConstraints
  cases last : prior.getLast? with
  | none =>
    have zero := state.empty_time (List.getLast?_eq_none_iff.mp last)
    rw [zero]
    simp only [Option.map_none, Option.toList_none, List.map_nil, List.append_nil,
      closed_contact_constraints_iff]
    exact exists_congr fun _ => ⟨fun hit => ⟨hit.1,hit⟩, And.right⟩
  | some j =>
    have previous := state.previous_hit j last.symm
    rw [vec] at previous
    simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, satisfies_append,
      closed_contact_constraints_iff]
    exact ⟨fun ⟨⟨s,hit⟩,later⟩ => ⟨s,(order_constraint previous hit).mp later,hit⟩,
      fun ⟨s,later,hit⟩ => ⟨⟨s,hit⟩,(order_constraint previous hit).mpr later⟩⟩

private theorem physical_from_unfolded {n : ℕ} {ms : Fin n → Mirror} {prior : List (Fin n)}
    {e : Point} {v : AffineDirection} {u T s : ℝ} {a : Ray}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T) (i : Fin n)
    (later : T<s) (contact : ClosedContact ⟨e,v.eval u⟩ (copy ms prior i) s) :
    ClosedContact a (ms i) (s-T) := by
  apply (closed_chart_contact state (sub_pos.mpr later) i).mpr
  simpa only [Prod.eta, show T+(s-T)=s by ring] using contact

/-- The affine test agrees exactly with the first physical contact
after the prefix, with both tips included. -/
theorem next_checks_iff {n : ℕ} {ms : Fin n → Mirror} {prior : List (Fin n)}
    {e : Point} {v : AffineDirection} {u T : ℝ} {a : Ray} {i : Fin n}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T) :
    (nextChecks ms e v prior i).holds u ↔ ∃ t, ClosedFirst ms a i t := by
  unfold nextChecks
  rw [holds_group,forward_iff state i]
  simp only [satisfies_append]
  constructor
  · rintro ⟨⟨s,later,hit⟩,unblocked⟩
    refine ⟨s-T,physical_from_unfolded state i later hit,?_⟩
    intro j b early contact
    have abs := (closed_chart_contact state contact.1 j).mp contact
    rw [Prod.eta] at abs
    refine unblocked j ⟨(forward_iff state j).mpr
      ⟨T+b,lt_add_of_pos_right _ contact.1,abs⟩,(order_constraint abs hit).mpr ?_⟩
    linarith only [early]
  · rintro ⟨t,first⟩
    have hit := (closed_chart_contact state first.1.1 i).mp first.1
    rw [Prod.eta] at hit
    refine ⟨⟨T+t,lt_add_of_pos_right _ first.1.1,hit⟩,?_⟩
    rintro j ⟨block,earlier⟩
    obtain ⟨b,later,abs⟩ := (forward_iff state j).mp block
    have order := (order_constraint abs hit).mp earlier
    exact first.2 j (b-T) (by linarith only [order]) (physical_from_unfolded state j later abs)

theorem clear_checks_iff {n : ℕ} {ms : Fin n → Mirror} {prior : List (Fin n)}
    {e : Point} {v : AffineDirection} {u T : ℝ} {a : Ray}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T) :
    (clearChecks ms e v prior).holds u ↔ ∀ j t, ¬ClosedContact a (ms j) t := by
  unfold clearChecks
  rw [holds_group]
  simp only [Satisfies, List.not_mem_nil, false_implies, implies_true, true_and]
  constructor
  · intro clear j t hit
    apply clear j
    apply (forward_iff state j).mpr
    exact ⟨T+t,lt_add_of_pos_right _ hit.1,by
      simpa only [Prod.eta] using (closed_chart_contact state hit.1 j).mp hit⟩
  · intro clear j forward
    obtain ⟨s,later,contact⟩ := (forward_iff state j).mp forward
    exact clear j (s-T) (physical_from_unfolded state j later contact)

noncomputable def itineraryChecks {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (finishClear : Bool) (prior : List (Fin n)) :
    List (Fin n) → VisibilityChecks
  | [] => if finishClear then clearChecks ms e v prior else ⟨[],[]⟩
  | i::tail => (nextChecks ms e v prior i).combined
      (itineraryChecks ms e v finishClear (prior++[i]) tail)

/-- The finite conjunction describes the full set of angles realizing
the word. With the terminal check, it describes the escaping angles
with that word. The prefix is already known to have occurred. -/
theorem itinerary_checks_iff {n : ℕ} {ms : Fin n → Mirror} {prior : List (Fin n)}
    {e : Point} {v : AffineDirection} {u : ℝ} {a : Ray}
    (prefixPath : ClosedFollows ms prior ⟨e,v.eval u⟩ a)
    (finishClear : Bool) (word : List (Fin n)) :
    (itineraryChecks ms e v finishClear prior word).holds u ↔
      ∃ z, ClosedFollows ms word a z ∧
        (finishClear=true → ∀ i t, ¬ClosedContact z (ms i) t) := by
  induction word generalizing prior a with
  | nil =>
    have endEq (z : Ray) (path : ClosedFollows ms [] a z) : z=a := by cases path; rfl
    cases finishClear
    · simp [itineraryChecks,VisibilityChecks.holds,Satisfies]
      exact ⟨a,.nil _⟩
    · have chartPath : ClosedFollows ms prior ⟨e,((v.eval u).1,(v.eval u).2)⟩ a := by
        simpa only [Prod.eta] using prefixPath
      obtain ⟨T,state⟩ := exists_closed_checkpoint chartPath
      rw [itineraryChecks,if_pos rfl,clear_checks_iff state]
      exact ⟨fun clear => ⟨a,.nil _,fun _ => clear⟩,
        fun ⟨z,path,clear⟩ => endEq z path ▸ clear rfl⟩
  | cons i tail ih =>
    have chartPath : ClosedFollows ms prior ⟨e,((v.eval u).1,(v.eval u).2)⟩ a := by
      simpa only [Prod.eta] using prefixPath
    obtain ⟨T,state⟩ := exists_closed_checkpoint chartPath
    rw [itineraryChecks,combined_visibility_iff,next_checks_iff state]
    constructor
    · rintro ⟨⟨t,first⟩,rest⟩
      obtain ⟨z,path,clear⟩ := (ih (append_first prefixPath first)).mp rest
      exact ⟨z,.hit first path,clear⟩
    · rintro ⟨z,path,clear⟩
      cases path with
      | hit first rest =>
        exact ⟨⟨_,first⟩,(ih (append_first prefixPath first)).mpr ⟨z,rest,clear⟩⟩

theorem launch_itinerary_iff {n : ℕ} (ms : Fin n → Mirror) (e : Point) (v : AffineDirection)
    (u : ℝ) (finishClear : Bool) (word : List (Fin n)) :
    (itineraryChecks ms e v finishClear [] word).holds u ↔
      ∃ z, ClosedFollows ms word ⟨e,v.eval u⟩ z ∧
        (finishClear=true → ∀ i t, ¬ClosedContact z (ms i) t) :=
  itinerary_checks_iff (.nil _) finishClear word

private theorem forward_count (e : Point) (v : AffineDirection)
    (previous : Option Mirror) (m : Mirror) :
    (forwardConstraints e v previous m).length ≤ 4 := by
  cases previous <;> simp [forwardConstraints,contactConstraints]

private theorem blocker_count {α : Type*} (indices : List α) (groups : α → List AngleConstraint)
    (cap : ℕ) (bound : ∀ i, (groups i).length ≤ cap) :
    ((indices.map groups).flatten).length ≤ cap * indices.length := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
    simpa only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,
      Nat.mul_succ, Nat.add_comm (cap * rest.length) cap] using Nat.add_le_add (bound i) ih

theorem next_checks_length {n : ℕ} (ms : Fin n → Mirror) (e : Point) (v : AffineDirection)
    (prior : List (Fin n)) (i : Fin n) :
    (nextChecks ms e v prior i).allConstraints.length ≤ 4 + 5*n := by
  let scene := copy ms prior
  let previous := prior.getLast?.map scene
  have count := blocker_count (List.finRange n) (fun j =>
    forwardConstraints e v previous (scene j) ++ [⟨orderForm e v (scene j) (scene i),true⟩])
    5 (fun j => by simpa using Nat.add_le_add_right (forward_count e v previous (scene j)) 1)
  simp only [List.length_finRange] at count
  simp only [nextChecks, VisibilityChecks.allConstraints, List.length_append]
  exact Nat.add_le_add (forward_count e v previous (scene i)) count

theorem clear_checks_length {n : ℕ} (ms : Fin n → Mirror) (e : Point) (v : AffineDirection)
    (prior : List (Fin n)) :
    (clearChecks ms e v prior).allConstraints.length ≤ 4*n := by
  have count := blocker_count (List.finRange n) (fun j =>
    forwardConstraints e v (prior.getLast?.map (copy ms prior)) (copy ms prior j))
    4 (fun j => forward_count e v _ _)
  simpa [clearChecks,VisibilityChecks.allConstraints] using count

theorem itinerary_checks_length {n : ℕ} (ms : Fin n → Mirror) (e : Point) (v : AffineDirection)
    (finishClear : Bool) (prior word : List (Fin n)) :
    (itineraryChecks ms e v finishClear prior word).allConstraints.length ≤
      (4 + 5*n)*word.length + (if finishClear then 4*n else 0) := by
  induction word generalizing prior with
  | nil =>
    cases finishClear
    · simp [itineraryChecks,VisibilityChecks.allConstraints]
    · simpa [itineraryChecks] using clear_checks_length ms e v prior
  | cons i tail ih =>
    rw [itineraryChecks,combined_constraint_count,List.length_cons,Nat.mul_succ]
    have bounds := Nat.add_le_add (next_checks_length ms e v prior i) (ih (prior++[i]))
    omega

theorem itinerary_samples_length {n : ℕ} (ms : Fin n → Mirror) (e : Point) (v : AffineDirection)
    (finishClear : Bool) (prior word : List (Fin n)) :
    (visibilitySamples (itineraryChecks ms e v finishClear prior word)).length ≤
      2*((4 + 5*n)*word.length + (if finishClear then 4*n else 0))+1 := by
  have samples := constraint_samples_length
    (itineraryChecks ms e v finishClear prior word).allConstraints
  have constraints := itinerary_checks_length ms e v finishClear prior word
  unfold visibilitySamples
  omega

/-- A tested terminal word with a moving launch actually escapes. -/
theorem escape_of_itinerary_check {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {u : ℝ} {word : List (Fin n)}
    (moving : v.eval u ≠ (0,0))
    (valid : (itineraryChecks ms e v true [] word).holds u) :
    EscapesWithReflectingTips ms ⟨e,v.eval u⟩ := by
  obtain ⟨a,path,clear⟩ := (launch_itinerary_iff ms e v u true word).mp valid
  refine ⟨word,a,path,?_,clear rfl⟩
  intro zero
  have direction := (closed_unfolded path).1
  rw [zero] at direction
  exact moving (direction.symm.trans (by simp [Orthogonal.apply]))

/-- An escaping direction exists in a moving launch chart exactly
when one of the finite words has a valid sample. -/
theorem escaping_angle_iff_sampled_word {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (moving : ∀ u, v.eval u ≠ (0,0)) :
    (∃ u, EscapesWithReflectingTips ms ⟨e,v.eval u⟩) ↔
      ∃ word, ∃ u∈visibilitySamples (itineraryChecks ms e v true [] word),
        (itineraryChecks ms e v true [] word).holds u := by
  constructor
  · rintro ⟨u,word,a,path,_,clear⟩
    have valid := (launch_itinerary_iff ms e v u true word).mpr ⟨a,path,fun _ => clear⟩
    exact ⟨word,(visibility_feasible_iff_sample _).mp ⟨u,valid⟩⟩
  · rintro ⟨word,u,_,valid⟩
    exact ⟨u,escape_of_itinerary_check (moving u) valid⟩

#print axioms next_checks_iff
#print axioms clear_checks_iff
#print axioms itinerary_checks_iff
#print axioms launch_itinerary_iff
#print axioms itinerary_samples_length
#print axioms escape_of_itinerary_check
#print axioms escaping_angle_iff_sampled_word

end OMA.S_mo_286155.MirrorAffineItinerary
