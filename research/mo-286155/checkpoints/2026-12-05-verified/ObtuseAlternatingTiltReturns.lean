import ObtuseConsecutiveTiltReturns

namespace OMA.S_mo_286155.ObtuseAlternatingTiltReturns

open Function TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseSignedCapRecurrence ObtuseCapRotationBound ObtuseAlternatingCapDrift
open ObtuseSymmetricVelocitySet ObtuseClosedTiltBridge ObtuseConsecutiveTiltReturns

noncomputable def effectiveTilt (p q : ℝ) : ℝ := (1+p*q)/(p-q)

private theorem effective_tilt_swap (p q : ℝ) : effectiveTilt q p= -effectiveTilt p q := by
  unfold effectiveTilt
  rw [show q-p= -(p-q) by ring,div_neg,mul_comm q p]

/-- Two tilted reflections and a horizontal reflection give a single
velocity reflection, whose effective support depends only on the tilt order. -/
theorem bridge_velocity_as_reflection {p q : ℝ} (distinct : p≠q) (v : Point) :
    bridgeVelocity p q v=AcuteCapRates.turn (effectiveTilt p q) v.1 v.2 := by
  have den : -p+q≠0 := by
    intro h
    exact distinct (by linarith only [h])
  let v' : Point := (v.1,-v.2)
  have product := two_tilt_effective_velocity (p:= -p) (q:=q) den 0 0 ⟨0,v'⟩
  change tiltReturnVelocity q (tiltReturnVelocity (-p) v')=
    tiltReturnVelocity (((-p)*q-1)/(-p+q)) v' at product
  have parameter : ((-p)*q-1)/(-p+q)=effectiveTilt p q := by
    rw [show (-p)*q-1= -(1+p*q) by ring,show -p+q= -(p-q) by ring,neg_div_neg_eq]
    rfl
  rw [parameter] at product
  have flip : tiltReturnVelocity (-p) v'=
      ((tiltReturnVelocity p v).1,-(tiltReturnVelocity p v).2) := by
    apply Prod.ext <;>
      (dsimp [tiltReturnVelocity,AcuteCapRates.turn,AcuteCapRates.kick,v']
       rw [show 1+(-p)*(-p)=1+p*p by ring]
       ring)
  rw [flip] at product
  simpa only [tiltReturnVelocity,bridgeVelocity,v',neg_neg] using product

/-- Reversing the tilt order on the next return composes two velocity
reflections into a rotation. Away from a right angle it is a nonidentity
single-tilt return rotation with the effective slope below. -/
theorem alternating_bridge_velocity {p q : ℝ} (distinct : p≠q) (wide : 1+p*q≠0)
    (v : Point) :
    let k := effectiveTilt p q
    bridgeVelocity q p (bridgeVelocity p q v)=tiltReturnVelocity ((1-k*k)/(2*k)) v := by
  let k := effectiveTilt p q
  change bridgeVelocity q p (bridgeVelocity p q v)=tiltReturnVelocity ((1-k*k)/(2*k)) v
  rw [bridge_velocity_as_reflection distinct,bridge_velocity_as_reflection distinct.symm,
    effective_tilt_swap p q]
  have nonzero : k≠0 := div_ne_zero wide (sub_ne_zero.mpr distinct)
  have sum : -k+(-k)≠0 := by
    intro zero
    exact nonzero (by linarith only [zero])
  have product := two_tilt_effective_velocity (p:= -k) (q:= -k) sum 0 0 ⟨0,v⟩
  change tiltReturnVelocity (-k) (tiltReturnVelocity (-k) v)=
    tiltReturnVelocity (((-k)*(-k)-1)/(-k+(-k))) v at product
  have parameter : ((-k)*(-k)-1)/(-k+(-k))=(1-k*k)/(2*k) := by
    rw [show (-k)*(-k)-1= -(1-k*k) by ring,show -k+(-k)= -(2*k) by ring,neg_div_neg_eq]
  rw [parameter] at product
  rw [←product]
  have reflect : AcuteCapRates.turn k v.1 v.2=
      ((tiltReturnVelocity (-k) v).1,-(tiltReturnVelocity (-k) v).2) := by
    apply Prod.ext <;>
      (dsimp [tiltReturnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
       rw [show 1+(-k)*(-k)=1+k*k by ring]
       ring)
  change AcuteCapRates.turn (-k) (AcuteCapRates.turn k v.1 v.2).1
    (AcuteCapRates.turn k v.1 v.2).2=_
  rw [reflect]
  rfl

private theorem tilt_iteration_stops (p : ℝ) (v : Point) :
    ∃ j, ¬0<((tiltReturnVelocity p)^[j] v).2 := by
  have iterate (j : ℕ) :
      (leftReturns p 0 j ⟨0,v⟩).velocity=(tiltReturnVelocity p)^[j] v := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [left_returns_succ,iterate_succ_apply',←ih]
      rfl
  by_contra! all
  apply no_infinite_single_tilt_returns p 0 ⟨0,v⟩
  intro j
  rw [iterate]
  exact all j

private noncomputable def bridgeAdvance (p q : ℝ) (s : Point × Bool) : Point × Bool :=
  if s.2 then (bridgeVelocity p q s.1,false) else (bridgeVelocity q p s.1,true)

private theorem bridge_advance_inverse (p q : ℝ) :
    LeftInverse (bridgeAdvance q p) (bridgeAdvance p q) := by
  rintro ⟨v,b⟩
  cases b <;>
    simp [bridgeAdvance,bridge_velocity_involutive p q v,bridge_velocity_involutive q p v]

private theorem bridge_even_iterate {p q : ℝ} (distinct : p≠q) (wide : 1+p*q≠0)
    (v : Point) (j : ℕ) :
    let k := effectiveTilt p q
    (bridgeAdvance p q)^[2*j] (v,true)=
      ((tiltReturnVelocity ((1-k*k)/(2*k)))^[j] v,true) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only at ih ⊢
    rw [show 2*(j+1)=2*j+1+1 by omega,iterate_succ_apply',iterate_succ_apply',ih,
      iterate_succ_apply']
    simp [bridgeAdvance,alternating_bridge_velocity distinct wide]

private theorem bridge_iteration_stops {p q : ℝ} (distinct : p≠q) (wide : 1+p*q≠0)
    (s : Point × Bool) : ∃ j, ¬0<(((bridgeAdvance p q)^[j] s).1).2 := by
  rcases s with ⟨v,b⟩
  cases b with
  | false =>
    obtain ⟨j,stop⟩ := tilt_iteration_stops
      ((1-(effectiveTilt p q)*(effectiveTilt p q))/(2*(effectiveTilt p q))) (bridgeVelocity q p v)
    refine ⟨2*j+1,?_⟩
    rw [iterate_succ_apply]
    change ¬0<(((bridgeAdvance p q)^[2*j] (bridgeVelocity q p v,true)).1).2
    rwa [bridge_even_iterate distinct wide]
  | true =>
    obtain ⟨j,stop⟩ := tilt_iteration_stops
      ((1-(effectiveTilt p q)*(effectiveTilt p q))/(2*(effectiveTilt p q))) v
    exact ⟨2*j,by rwa [bridge_even_iterate distinct wide]⟩

/-- The two orders of consecutive tilt hits give only finitely many
possible velocities while every horizontal departure remains downward.
The choice of order may change at every step. -/
theorem finite_bridge_velocities {p q : ℝ} (distinct : p≠q) (v : Point) (down : 0<v.2) :
    ∃ vs : List Point, v∈vs ∧ ∀ x∈vs,
      (0<(bridgeVelocity p q x).2 → bridgeVelocity p q x∈vs) ∧
      (0<(bridgeVelocity q p x).2 → bridgeVelocity q p x∈vs) := by
  by_cases wide : 1+p*q=0
  · have same (x : Point) : bridgeVelocity q p x=bridgeVelocity p q x := by
      rw [bridge_velocity_as_reflection distinct.symm,bridge_velocity_as_reflection distinct,
        effective_tilt_swap]
      have zero : effectiveTilt p q=0 := by simp [effectiveTilt,wide]
      rw [zero,neg_zero]
    refine ⟨[v,bridgeVelocity p q v],by simp,?_⟩
    intro x member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · rw [same]
      simp
    · rw [same,bridge_velocity_involutive p q v]
      simp
  obtain ⟨states,start,steps⟩ := finite_inverse_walk_envelope
    (bridgeAdvance p q) (bridgeAdvance q p)
    (bridge_advance_inverse p q) (bridge_advance_inverse q p)
    (fun s => 0<s.1.2) (v,true) down
    (bridge_iteration_stops distinct wide (v,true))
    (bridge_iteration_stops distinct.symm (by simpa [mul_comm q p] using wide) (v,true))
  refine ⟨states.map Prod.fst,List.mem_map.mpr ⟨(v,true),start,rfl⟩,?_⟩
  intro x member
  obtain ⟨⟨y,b⟩,inStates,same⟩ := List.mem_map.mp member
  change y=x at same
  subst x
  obtain ⟨forward,backward⟩ := steps (y,b) inStates
  cases b
  · exact ⟨fun pos => List.mem_map.mpr ⟨_,backward pos,rfl⟩,
      fun pos => List.mem_map.mpr ⟨_,forward pos,rfl⟩⟩
  · exact ⟨fun pos => List.mem_map.mpr ⟨_,forward pos,rfl⟩,
      fun pos => List.mem_map.mpr ⟨_,backward pos,rfl⟩⟩

private theorem cap_turn_down {m : Mirror} {p q H t : ℝ} {r : Ray}
    (ordered : p<q) (cap : base m H) (inside : MovesInsideWedge p q r) :
    0< -(afterHit r m t).direction.2 := by
  have turn := reflected_base cap r.direction.1 r.direction.2
  rw [Prod.eta] at turn
  change 0< -(reflected m r.direction).2
  rw [turn]
  simpa only [neg_neg] using moves_inside_wedge_rises ordered inside

/-- Both orders descend after a return. Only the initial cap
departure needs an independent downward-speed hypothesis. -/
theorem physical_bridge_departs_down {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {p q H : ℝ} {r a : Ray}
    (ordered : p<q) (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) H)
    (path : PositiveTiltReturn ms P Q C r a ∨ PositiveTiltReturn ms Q P C r a) :
    0< -a.direction.2 := by
  rcases path with forward | backward
  · obtain ⟨_,_,_,atP,highP,atQ,highQ,_,rfl⟩ := forward
    have onP := ObtuseDirectTipAim.side_at_closed_point left atP.1.2.1
    exact cap_turn_down ordered cap
      (positive_left_to_right_turn ordered wide right onP highP atQ.1 highQ)
  · obtain ⟨_,_,_,atQ,highQ,atP,highP,_,rfl⟩ := backward
    have onQ := ObtuseDirectTipAim.side_at_closed_point right atQ.1.2.1
    exact cap_turn_down ordered cap
      (positive_right_to_left_turn ordered wide left onQ highQ atP.1 highP)

/-- Any infinite sequence of such returns, all leaving their
horizontal mirrors downward, has only finitely many physical velocities.
The horizontal mirror and tilt order can both change on each return. -/
theorem physical_bridge_velocities_finite {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p q : ℝ} (ordered : p<q) (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (C : ℕ → Fin n) (H : ℕ → ℝ) (caps : ∀ j, base (ms (C j)) (H j))
    (r : ℕ → Ray) (down : 0< -(r 0).direction.2)
    (paths : ∀ j, PositiveTiltReturn ms P Q (C j) (r j) (r (j+1)) ∨
      PositiveTiltReturn ms Q P (C j) (r j) (r (j+1))) :
    ∃ vs : List Point, ∀ j, signedVelocity (r j)∈vs := by
  obtain ⟨vs,start,steps⟩ := finite_bridge_velocities ordered.ne (signedVelocity (r 0)) down
  refine ⟨vs,?_⟩
  intro j
  induction j with
  | zero => exact start
  | succ j ih =>
    have positive : 0<(signedVelocity (r (j+1))).2 :=
      physical_bridge_departs_down ordered wide left right (caps j) (paths j)
    rcases paths j with path | path
    · have step := return_velocity left right (caps j) path
      rw [step] at positive ⊢
      exact (steps _ ih).1 positive
    · have step := return_velocity right left (caps j) path
      rw [step] at positive ⊢
      exact (steps _ ih).2 positive

/-- In a strictly obtuse wedge, a ray cannot continue indefinitely
by reversing the tilt order on every above-apex return. -/
theorem no_infinite_alternating_physical_bridges {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p q : ℝ} (ordered : p<q) (wide : 1+p*q<0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (C : ℕ → Fin n) (H : ℕ → ℝ) (caps : ∀ j, base (ms (C j)) (H j))
    (r : ℕ → Ray) (down : 0< -(r 0).direction.2)
    (even : ∀ j, PositiveTiltReturn ms P Q (C (2*j)) (r (2*j)) (r (2*j+1)))
    (odd : ∀ j, PositiveTiltReturn ms Q P (C (2*j+1)) (r (2*j+1)) (r (2*j+1+1))) :
    False := by
  let k := effectiveTilt p q
  let turn := tiltReturnVelocity ((1-k*k)/(2*k))
  have iter (j : ℕ) : turn^[j] (signedVelocity (r 0))=signedVelocity (r (2*j)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',ih,show 2*(j+1)=2*j+1+1 by omega,
        return_velocity right left (caps (2*j+1)) (odd j),
        return_velocity left right (caps (2*j)) (even j)]
      exact (alternating_bridge_velocity ordered.ne wide.ne _).symm
  obtain ⟨j,stop⟩ := tilt_iteration_stops ((1-k*k)/(2*k)) (signedVelocity (r 0))
  change ¬0<(turn^[j] (signedVelocity (r 0))).2 at stop
  rw [iter] at stop
  apply stop
  cases j with
  | zero => exact down
  | succ j =>
    rw [show 2*(j+1)=2*j+1+1 by omega]
    exact physical_bridge_departs_down ordered wide.le left right (caps (2*j+1)) (.inr (odd j))

#print axioms bridge_velocity_as_reflection
#print axioms alternating_bridge_velocity
#print axioms finite_bridge_velocities
#print axioms physical_bridge_departs_down
#print axioms physical_bridge_velocities_finite
#print axioms no_infinite_alternating_physical_bridges

end OMA.S_mo_286155.ObtuseAlternatingTiltReturns
