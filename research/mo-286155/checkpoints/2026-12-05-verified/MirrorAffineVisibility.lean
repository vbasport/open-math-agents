import MirrorAffineContactOrder

namespace OMA.S_mo_286155.MirrorAffineVisibility

open MirrorEndpointEvents MirrorTipConventions ObtusePairedTipSlopeCells
open ObtuseRightTipAngleIntervals (AffineDirection)
open MirrorAffineContactOrder

/-- Every required inequality must hold. Each forbidden group must
have at least one failed inequality. A group describes a blocker. -/
structure VisibilityChecks where
  required : List AngleConstraint
  forbidden : List (List AngleConstraint)

def VisibilityChecks.holds (checks : VisibilityChecks) (u : ℝ) : Prop :=
  Satisfies checks.required u ∧ ∀ blockers∈checks.forbidden, ¬Satisfies blockers u

def VisibilityChecks.combined (checks other : VisibilityChecks) : VisibilityChecks :=
  ⟨checks.required++other.required,checks.forbidden++other.forbidden⟩

theorem combined_visibility_iff (first second : VisibilityChecks) (u : ℝ) :
    (first.combined second).holds u ↔ first.holds u ∧ second.holds u := by
  simp only [VisibilityChecks.combined,VisibilityChecks.holds,satisfies_append,List.forall_mem_append]
  tauto

def VisibilityChecks.allConstraints (checks : VisibilityChecks) : List AngleConstraint :=
  checks.required++checks.forbidden.flatten

theorem combined_constraint_count (checks other : VisibilityChecks) :
    (checks.combined other).allConstraints.length =
      checks.allConstraints.length + other.allConstraints.length := by
  simp only [VisibilityChecks.combined, VisibilityChecks.allConstraints,
    List.flatten_append, List.length_append]
  omega

noncomputable def visibilitySamples (checks : VisibilityChecks) : List ℝ :=
  constraintSamples checks.allConstraints

theorem visibility_feasible_iff_sample (checks : VisibilityChecks) :
    (∃ u, checks.holds u) ↔ ∃ u∈visibilitySamples checks, checks.holds u := by
  refine ⟨?_,fun ⟨v,_,valid⟩ => ⟨v,valid⟩⟩
  rintro ⟨u,valid⟩
  obtain ⟨v,listed,same⟩ := constraints_have_equivalent_sample checks.allConstraints u
  refine ⟨v,listed,⟨?_,?_⟩⟩
  · intro c member
    exact (same c (List.mem_append_left _ member)).mp (valid.1 c member)
  · intro group listedGroup blocked
    apply valid.2 group listedGroup
    intro c member
    have listedFlat : c∈checks.forbidden.flatten := List.mem_flatten.mpr ⟨group,listedGroup,member⟩
    exact (same c (List.mem_append_right _ listedFlat)).mpr (blocked c member)

private noncomputable def beforeBlocker (e : Point) (v : AffineDirection) (target blocker : Mirror) :
    List AngleConstraint :=
  contactConstraints e v blocker false ++ [⟨orderForm e v blocker target,true⟩]

private noncomputable def betweenBlocker (e : Point) (v : AffineDirection)
    (first target blocker : Mirror) : List AngleConstraint :=
  contactConstraints e v blocker false ++
    [⟨orderForm e v first blocker,true⟩,⟨orderForm e v blocker target,true⟩]

private theorem before_blocker_iff {e : Point} {v : AffineDirection} {target blocker : Mirror} {u t : ℝ}
    (atT : ClosedContact ⟨e,v.eval u⟩ target t) :
    Satisfies (beforeBlocker e v target blocker) u ↔ ∃ s, s<t ∧ ClosedContact ⟨e,v.eval u⟩ blocker s := by
  have single : Satisfies [⟨orderForm e v blocker target,true⟩] u ↔ 0<(orderForm e v blocker target).eval u := by
    simp [Satisfies,AngleConstraint.holds]
  unfold beforeBlocker
  rw [satisfies_append,closed_contact_constraints_iff,single]
  exact ⟨fun ⟨⟨s,hit⟩,earlier⟩ => ⟨s,(order_form_iff hit atT).mp earlier,hit⟩,
    fun ⟨s,earlier,hit⟩ => ⟨⟨s,hit⟩,(order_form_iff hit atT).mpr earlier⟩⟩

private theorem between_blocker_iff {e : Point} {v : AffineDirection}
    {first target blocker : Mirror} {u t s : ℝ}
    (atFirst : ClosedContact ⟨e,v.eval u⟩ first t) (atTarget : ClosedContact ⟨e,v.eval u⟩ target s) :
    Satisfies (betweenBlocker e v first target blocker) u ↔
      ∃ w, t<w ∧ w<s ∧ ClosedContact ⟨e,v.eval u⟩ blocker w := by
  have two :
      Satisfies [⟨orderForm e v first blocker,true⟩,⟨orderForm e v blocker target,true⟩] u ↔
        0<(orderForm e v first blocker).eval u ∧ 0<(orderForm e v blocker target).eval u := by
    simp [Satisfies,AngleConstraint.holds]
  unfold betweenBlocker
  rw [satisfies_append,closed_contact_constraints_iff,two]
  constructor
  · rintro ⟨⟨w,hit⟩,after,before⟩
    exact ⟨w,(order_form_iff atFirst hit).mp after,(order_form_iff hit atTarget).mp before,hit⟩
  · rintro ⟨w,after,before,hit⟩
    exact ⟨⟨w,hit⟩,(order_form_iff atFirst hit).mpr after,(order_form_iff hit atTarget).mpr before⟩

private theorem no_blocker_groups_iff {n : ℕ} (groups : Fin n → List AngleConstraint) (u : ℝ) :
    (∀ c∈(List.finRange n).map groups, ¬Satisfies c u) ↔ ∀ j, ¬Satisfies (groups j) u := by
  constructor
  · intro safe j
    exact safe _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  · intro safe c member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    exact safe j

noncomputable def firstVisibilityChecks {n : ℕ} (ms : Fin n → Mirror)
    (e : Point) (v : AffineDirection) (i : Fin n) : VisibilityChecks :=
  ⟨contactConstraints e v (ms i) true,
    (List.finRange n).map (fun j => beforeBlocker e v (ms i) (ms j))⟩

/-- The actual first transverse contact is at the nominated mirror
and lies in its relative interior. -/
theorem first_visibility_iff {n : ℕ} {ms : Fin n → Mirror}
    {e : Point} {v : AffineDirection} {u : ℝ} {i : Fin n} :
    (firstVisibilityChecks ms e v i).holds u ↔ InteriorFirst ms ⟨e,v.eval u⟩ i := by
  unfold firstVisibilityChecks VisibilityChecks.holds
  rw [interior_contact_constraints_iff,no_blocker_groups_iff]
  constructor
  · rintro ⟨⟨t,hit⟩,safe⟩
    have actual := closed_contact_of_hit hit
    exact ⟨t,⟨actual,fun j s early contact =>
      safe j ((before_blocker_iff actual).mpr ⟨s,early,contact⟩)⟩,hit⟩
  · rintro ⟨t,first,hit⟩
    refine ⟨⟨t,hit⟩,fun j blocked => ?_⟩
    obtain ⟨s,early,contact⟩ := (before_blocker_iff first.1).mp blocked
    exact first.2 j s early contact

/-- The two intended contacts must occur, and no transverse contact
can come before either of them on its own leg. -/
noncomputable def twoVisibilityChecks {n : ℕ} (ms : Fin n → Mirror)
    (e : Point) (v : AffineDirection) (first second : Fin n) : VisibilityChecks :=
  let m := ms first
  let future := mirrorAfterUnfolding m (ms second)
  ⟨reflectedContactConstraints e v m (ms second),
    (List.finRange n).map (fun j => beforeBlocker e v m (ms j)) ++
      (List.finRange n).map (fun j => betweenBlocker e v m future (mirrorAfterUnfolding m (ms j)))⟩

/-- Two actual first contacts, with the first in its relative interior.
The later contact may be a reflecting endpoint. -/
def TwoVisibleContacts {n : ℕ} (ms : Fin n → Mirror) (r : Ray) (first second : Fin n) : Prop :=
  ∃ t s, ClosedFirst ms r first t ∧ Hit r (ms first) t ∧
    ClosedFirst ms (afterHit r (ms first) t) second s

private theorem reflected_blocker_iff {e : Point} {v : AffineDirection} {u t s : ℝ}
    {first target blocker : Mirror} (firstHit : ClosedContact ⟨e,v.eval u⟩ first t)
    (laterHit : ClosedContact (afterHit ⟨e,v.eval u⟩ first t) target s) :
    Satisfies (betweenBlocker e v first (mirrorAfterUnfolding first target)
      (mirrorAfterUnfolding first blocker)) u ↔
      ∃ b, b<s ∧ ClosedContact (afterHit ⟨e,v.eval u⟩ first t) blocker b := by
  have unfolded := ((second_contact_iff_later_unfolded firstHit).mp laterHit).2
  rw [between_blocker_iff firstHit unfolded]
  constructor
  · rintro ⟨b,after,before,hit⟩
    refine ⟨b-t,by linarith only [before],(second_contact_iff_later_unfolded firstHit).mpr ⟨sub_pos.mpr after,?_⟩⟩
    rwa [show t+(b-t)=b by ring]
  · rintro ⟨b,early,hit⟩
    obtain ⟨positive,contact⟩ := (second_contact_iff_later_unfolded firstHit).mp hit
    exact ⟨t+b,lt_add_of_pos_right _ positive,add_lt_add_right early t,contact⟩

theorem two_visibility_iff {n : ℕ} {ms : Fin n → Mirror}
    {e : Point} {v : AffineDirection} {u : ℝ} {i j : Fin n} :
    (twoVisibilityChecks ms e v i j).holds u ↔ TwoVisibleContacts ms ⟨e,v.eval u⟩ i j := by
  unfold twoVisibilityChecks VisibilityChecks.holds
  rw [reflected_contact_constraints_iff,List.forall_mem_append,no_blocker_groups_iff,no_blocker_groups_iff]
  constructor
  · rintro ⟨⟨t,s,hit,rebound⟩,earlySafe,lateSafe⟩
    have first := closed_contact_of_hit hit
    refine ⟨t,s,⟨first,?_⟩,hit,⟨rebound,?_⟩⟩
    · intro k b early contact
      exact earlySafe k ((before_blocker_iff first).mpr ⟨b,early,contact⟩)
    · intro k b early contact
      exact lateSafe k ((reflected_blocker_iff first rebound).mpr ⟨b,early,contact⟩)
  · rintro ⟨t,s,first,hit,rebound⟩
    refine ⟨⟨t,s,hit,rebound.1⟩,?_,?_⟩
    · intro k blocked
      obtain ⟨b,early,contact⟩ := (before_blocker_iff first.1).mp blocked
      exact first.2 k b early contact
    · intro k blocked
      obtain ⟨b,early,contact⟩ := (reflected_blocker_iff first.1 rebound.1).mp blocked
      exact rebound.2 k b early contact

private theorem mapped_flatten_count {α : Type*} (groups : α → List AngleConstraint) (k : ℕ)
    (each : ∀ i, (groups i).length = k) (indices : List α) :
    ((indices.map groups).flatten).length = k * indices.length := by
  induction indices with
  | nil => simp
  | cons i rest ih => simp [each, ih, Nat.mul_succ, Nat.add_comm]

theorem first_visibility_forms_count {n : ℕ} (ms : Fin n → Mirror)
    (e : Point) (v : AffineDirection) (i : Fin n) :
    (firstVisibilityChecks ms e v i).allConstraints.length = 3 + 4 * n := by
  have count := mapped_flatten_count (fun j => beforeBlocker e v (ms i) (ms j)) 4
    (fun _ => rfl) (List.finRange n)
  simp [firstVisibilityChecks, VisibilityChecks.allConstraints, contactConstraints, count]
  omega

theorem two_visibility_forms_count {n : ℕ} (ms : Fin n → Mirror)
    (e : Point) (v : AffineDirection) (i j : Fin n) :
    (twoVisibilityChecks ms e v i j).allConstraints.length = 7 + 9 * n := by
  have before := mapped_flatten_count (fun k => beforeBlocker e v (ms i) (ms k)) 4
    (fun _ => rfl) (List.finRange n)
  have between := mapped_flatten_count (fun k => betweenBlocker e v (ms i)
    (mirrorAfterUnfolding (ms i) (ms j)) (mirrorAfterUnfolding (ms i) (ms k))) 5
    (fun _ => rfl) (List.finRange n)
  simp only [twoVisibilityChecks, VisibilityChecks.allConstraints, List.flatten_append,
    List.length_append, before, between, List.length_finRange,
    reflectedContactConstraints, contactConstraints, List.length_cons, List.length_nil]
  omega

#print axioms visibility_feasible_iff_sample
#print axioms first_visibility_iff
#print axioms two_visibility_iff

end OMA.S_mo_286155.MirrorAffineVisibility
