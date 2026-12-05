import ObtuseCapRotationBound

namespace OMA.S_mo_286155.ObtusePhysicalCapSwitch

open ObtuseWedgePhase TrapezoidBase MirrorEndpointEvents MirrorTipConventions
open ObtuseSignedCapRecurrence ObtuseMixedCapClearance ObtuseDirectTipAim
open ObtuseCapRotationBound MirrorEndpointPerturbation

/-- Actual first contacts with the tilted mirror and the far horizontal
mirror give the signed recurrence, independently of sufficient landing tests. -/
theorem follows_left_far_pair_state {n : ℕ} {ms : Fin n → Mirror} {P D : Fin n}
    {p K : ℝ} {s : CapState} {r : Ray}
    (left : side (ms P) p 0) (far : base (ms D) K) (down : 0<s.velocity.2)
    (path : ClosedFollows ms [P,D] (s.ray K) r) :
    r=(s.reflect p K).ray K ∧ 0<(s.reflect p K).velocity.2 := by
  cases path with
  | @hit _ t _ _ _ first rest =>
    cases rest with
    | @hit _ τ _ _ _ second tail =>
      cases tail
      let u := s.velocity.1
      let d := s.velocity.2
      let G := s.gap
      let X := (G-K*u)/d
      let Y := K+t*(-d)
      let v := capLeftVelocity p s
      have xEq : X*d=G-K*u := div_mul_cancel₀ _ down.ne'
      have onLeft := side_at_closed_point left first.1.2.1
      change X+t*u-p*Y=0 at onLeft
      have position : advance (s.ray K).origin (s.ray K).direction t=(p*Y,Y) :=
        Prod.ext (sub_eq_zero.mp onLeft) rfl
      have leftState : afterHit (s.ray K) (ms P) t=⟨(p*Y,Y),v⟩ := by
        change (⟨advance _ _ _,reflected (ms P) (u,-d)⟩ : Ray)=_
        rw [position,AcuteCapRates.reflection left]
        rfl
      have leftGap : Y*(p*d+u)=G := by
        have scaled := congrArg (fun x : ℝ => x*d) onLeft
        dsimp only [Y] at scaled ⊢
        nlinarith only [scaled,xEq]
      have normal : p*v.2-v.1=p*d+u := by
        have kick := AcuteCapRates.kick_eq p u (-d)
        dsimp [v,capLeftVelocity,AcuteCapRates.turn]
        linarith only [kick]
      have outgoingGap : Y*(p*v.2-v.1)=G := by rw [normal,leftGap]
      have onFar := level_at_closed_point far second.1.2.1
      rw [leftState] at onFar
      change Y+τ*v.2=K at onFar
      have rise : 0<v.2 := by
        by_contra! nonpos
        have never := mul_nonpos_of_nonneg_of_nonpos second.1.1.le nonpos
        dsimp only [Y] at onFar
        linarith only [never,onFar,mul_pos first.1.1 down]
      have landing : p*Y+τ*v.1=(K*v.1+G)/v.2 := by
        apply (eq_div_iff rise.ne').mpr
        have scaled := congrArg (fun x : ℝ => x*v.1) onFar
        linarith only [outgoingGap,scaled]
      refine ⟨?_,rise⟩
      rw [leftState]
      change (⟨(p*Y+τ*v.1,Y+τ*v.2),reflected (ms D) v⟩ : Ray)=_
      rw [landing,onFar,reflected_base far]
      change (⟨((K*v.1+G)/v.2,K),(v.1,-v.2)⟩ : Ray)=
        ⟨(((G+2*K*v.1)-K*v.1)/v.2,K),(v.1,-v.2)⟩
      rw [show G+2*K*v.1-K*v.1=K*v.1+G by ring]

/-- A nonpositive downward component in the algebraic recurrence forces an
earlier end of the actual two-mirror path. Every hit in the prefix uses
the original closed first-contact definition. -/
theorem left_far_pair_must_end {n : ℕ} {ms : Fin n → Mirror} {P D : Fin n}
    {p K : ℝ} (left : side (ms P) p 0) (far : base (ms D) K)
    (s : CapState) (down : 0<s.velocity.2) {N : ℕ}
    (stops : ∃ k≤N, ¬0<(leftReturns p K k s).velocity.2) :
    ∃ k≤N,
      let a := leftReturns p K k s
      ClosedFollows ms (List.replicate k [P,D]).flatten (s.ray K) (a.ray K) ∧
      0<a.velocity.2 ∧ ¬∃ r, ClosedFollows ms [P,D] (a.ray K) r := by
  by_contra noEnd
  have reach (k : ℕ) (within : k≤N) :
      ClosedFollows ms (List.replicate k [P,D]).flatten (s.ray K) ((leftReturns p K k s).ray K) ∧
      0<(leftReturns p K k s).velocity.2 := by
    induction k with
    | zero => exact ⟨.nil _,down⟩
    | succ k ih =>
      have earlier := (Nat.le_succ k).trans within
      obtain ⟨prefixPath,incoming⟩ := ih earlier
      have continues : ∃ r, ClosedFollows ms [P,D] ((leftReturns p K k s).ray K) r := by
        by_contra ends
        exact noEnd ⟨k,earlier,prefixPath,incoming,ends⟩
      obtain ⟨r,pair⟩ := continues
      obtain ⟨rfl,outgoing⟩ := follows_left_far_pair_state left far incoming pair
      rw [left_returns_succ,List.replicate_succ',List.flatten_append]
      exact ⟨append_itinerary prefixPath pair,outgoing⟩
  obtain ⟨k,within,stopped⟩ := stops
  exact stopped (reach k within).2

private theorem first_of_no_escape {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    (moving : r.direction≠(0,0)) (blocked : ¬EscapesWithReflectingTips ms r) :
    ∃ i t, ClosedFirst ms r i t := by
  by_contra! none
  apply blocked
  refine ⟨[],r,.nil _,moving,?_⟩
  intro i t hit
  obtain ⟨j,u,contact,_,earlier⟩ := ObtuseTwoCross.earliest_of_unique_time
    (fun j v => ClosedContact r (ms j) v)
    (fun _ _ _ => closed_contact_time_unique) hit
  exact none j u ⟨contact,earlier⟩

private theorem first_not_pair {n : ℕ} {ms : Fin n → Mirror} {P D : Fin n} {r : Ray}
    (moving : r.direction≠(0,0)) (blocked : ¬EscapesWithReflectingTips ms r)
    (ends : ¬∃ a, ClosedFollows ms [P,D] r a) :
    (∃ j≠P, ∃ t, ClosedFirst ms r j t) ∨
    (∃ t, ClosedFirst ms r P t ∧
      ∃ j≠D, ∃ u, ClosedFirst ms (afterHit r (ms P) t) j u) := by
  obtain ⟨j,t,first⟩ := first_of_no_escape moving blocked
  by_cases other : j≠P
  · exact .inl ⟨j,other,t,first⟩
  · have same : j=P := not_ne_iff.mp other
    subst j
    have stillBlocked : ¬EscapesWithReflectingTips ms (afterHit r (ms P) t) :=
      fun escaped => blocked (ObtuseCapTipHandoff.prepend_closed_prefix (.hit first (.nil _)) escaped)
    have stillMoving : (afterHit r (ms P) t).direction≠(0,0) := by
      intro zero
      change reflected (ms P) r.direction=(0,0) at zero
      apply moving
      rw [←MirrorWordUnfold.mirror_involution (ms P) r.direction,zero]
      simp [reflected,dot]
    obtain ⟨j,u,next⟩ := first_of_no_escape stillMoving stillBlocked
    refine .inr ⟨t,first,j,?_,u,next⟩
    rintro rfl
    exact ends ⟨_,.hit first (.hit next (.nil _))⟩

/-- For every nearby launch that has reached the far mirror and does not
escape, a bounded initial repetition is followed by a different first
contact with the right tilt or the lower horizontal mirror. The final
reflection of the repeating pattern can be either the left tilt or
the far horizontal mirror. -/
theorem left_far_physical_switch_near {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {p K a : ℝ} (leftNegative : p<0)
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (left : side (ms P) p 0) (far : base (ms D) K)
    {s : ℝ → CapState} (affine : CapState.IsAffine s) (down : 0<(s a).velocity.2) :
    ∃ N : ℕ, HoldsNear a (fun α =>
      ¬EscapesWithReflectingTips ms ((s α).ray K) →
      ∃ k≤N,
        let r := (leftReturns p K k (s α)).ray K
        ClosedFollows ms (List.replicate k [P,D]).flatten ((s α).ray K) r ∧
        ((∃ j, (j=Q ∨ j=C) ∧ ∃ t, ClosedFirst ms r j t) ∨
          (∃ t, ClosedFirst ms r P t ∧
            ∃ j, (j=Q ∨ j=C) ∧ ∃ u, ClosedFirst ms (afterHit r (ms P) t) j u))) := by
  obtain ⟨N,near⟩ := cap_left_rotation_bound_near (H:=K) leftNegative affine down
  let d := fun α => (s α).velocity.2
  have dAffine (α : ℝ) : d α=d 0+(d 1-d 0)*α := by
    change (s α).velocity.2=_
    rw [affine α]
    rfl
  have downNear : HoldsNear a (fun α => 0<d α) :=
    (affine_positive (dAffine a ▸ down)).imp (fun α positive => (dAffine α).symm ▸ positive)
  refine ⟨N,(near.and downNear).imp (fun α ⟨stops,incoming⟩ blocked => ?_)⟩
  obtain ⟨k,within,path,stillDown,ends⟩ := left_far_pair_must_end left far (s α) incoming stops
  let r := (leftReturns p K k (s α)).ray K
  have moving : r.direction≠(0,0) := by
    intro zero
    have vertical := congrArg Prod.snd zero
    change -(leftReturns p K k (s α)).velocity.2=0 at vertical
    linarith only [vertical,stillDown]
  have stillBlocked : ¬EscapesWithReflectingTips ms r :=
    fun escaped => blocked (ObtuseCapTipHandoff.prepend_closed_prefix path escaped)
  refine ⟨k,within,path,?_⟩
  rcases first_not_pair moving stillBlocked ends with ⟨j,other,t,hit⟩ |
      ⟨t,atLeft,j,other,u,hit⟩
  · refine .inl ⟨j,?_,t,hit⟩
    rcases complete j with atP | atQ | atC | atD
    · exact (other atP).elim
    · exact .inl atQ
    · exact .inr atC
    · subst j
      have y := level_at_closed_point far hit.1.2.1
      change K+t*(-(leftReturns p K k (s α)).velocity.2)=K at y
      have lower := mul_pos hit.1.1 stillDown
      exact False.elim (by linarith only [y,lower])
  · refine .inr ⟨t,atLeft,j,?_,u,hit⟩
    rcases complete j with atP | atQ | atC | atD
    · subst j
      exact (ObtuseProjectionTrimming.no_contact_from_own_segment atLeft.1.2.1 hit.1).elim
    · exact .inl atQ
    · exact .inr atC
    · exact (other atD).elim

#print axioms follows_left_far_pair_state
#print axioms left_far_pair_must_end
#print axioms left_far_physical_switch_near

end OMA.S_mo_286155.ObtusePhysicalCapSwitch
