import ObtuseBridgeTermination

namespace OMA.S_mo_286155.ObtuseTiltOnlyTermination

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseSignedCapRecurrence ObtuseSymmetricVelocitySet ObtuseCapRotationBound
open ObtuseClosedTiltBridge ObtuseAlternatingTiltReturns

theorem nonzero_support_rate {m : Mirror} {k : ℝ} {v : Point}
    (line : side m k 0) (transverse : m.sideRate v≠0) : sideValue k v≠0 := by
  have tangent : m.tangent.1=k*m.tangent.2 := by
    dsimp only [Mirror.tangent]
    rw [line.1,line.2]
    ring
  intro along
  apply transverse
  unfold Mirror.sideRate
  rw [tangent,show v.1*m.tangent.2-v.2*(k*m.tangent.2)=sideValue k v*m.tangent.2 by
    dsimp [sideValue]; ring,along,zero_mul]

/-- The angular action of two tilted reflections with no horizontal
reflection between them is an ordinary single return rotation. -/
theorem two_tilt_reflections_rotate {P Q : Mirror} {p q : ℝ} (distinct : p≠q)
    (left : side P p 0) (right : side Q q 0) (v : Point) :
    reflected Q (reflected P v)=tiltReturnVelocity (effectiveTilt p q) v := by
  have first := AcuteCapRates.reflection left v.1 v.2
  rw [Prod.eta] at first
  have second := AcuteCapRates.reflection right (reflected P v).1 (reflected P v).2
  rw [Prod.eta] at second
  rw [second,first]
  have rotation := bridge_velocity_as_reflection distinct (v.1,-v.2)
  simpa only [bridgeVelocity,tiltReturnVelocity,neg_neg] using rotation

private noncomputable def supportChart (k scale : ℝ) (v : Point) : Point :=
  (scale*(-k*v.1-v.2),scale*sideValue k v)

/-- The chart's vertical component measures the incidence rate of
the chosen support. The chart commutes with every planar rotation. -/
private theorem support_chart_commutes (k a scale : ℝ) (v : Point) :
    supportChart k scale (tiltReturnVelocity a v)=
      tiltReturnVelocity a (supportChart k scale v) := by
  apply Prod.ext <;>
    (dsimp [supportChart,sideValue,tiltReturnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
     field_simp [(AcuteCapRates.denom_pos a).ne']
     ring)

/-- Consecutive two-tilt blocks cannot continue forever. At the
intervening reflection on Q the incidence rate changes sign, which
makes the Q rates at the starts of successive blocks have the same sign.
An endless sequence would keep a nonidentity rotation in one open half-plane. -/
theorem no_infinite_tilt_pairs {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {p q : ℝ} (distinct : p≠q) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (r : ℕ → Ray) (paths : ∀ j, ClosedFollows ms [Q,P] (r j) (r (j+1))) : False := by
  have block (j : ℕ) : ∃ t u : ℝ,
      ClosedFirst ms (r j) Q t ∧
      ClosedFirst ms (afterHit (r j) (ms Q) t) P u ∧
      r (j+1)=afterHit (afterHit (r j) (ms Q) t) (ms P) u := by
    have path := paths j
    generalize outcome : r (j+1)=finish at path
    cases path with
    | @hit _ t _ _ _ first tail =>
      cases tail with
      | @hit _ u _ _ _ second finished =>
        cases finished
        exact ⟨t,u,first,second,rfl⟩
  choose t u first second arrival using block
  let rate := fun j => sideValue q (r j).direction
  let scale := rate 0
  have nonzero : scale≠0 := nonzero_support_rate right (first 0).1.2.2
  have startOn (j : ℕ) : sideValue q (r j).origin+t j*rate j=0 := by
    have on := side_at_closed_point right (first j).1.2.1
    rwa [sideValue_advance] at on
  have nextOrigin (j : ℕ) : sideValue q (r (j+1)).origin= -(u j*rate j) := by
    have on := side_at_closed_point right (first j).1.2.1
    rw [arrival j]
    change sideValue q (advance (advance (r j).origin (r j).direction (t j))
      (reflected (ms Q) (r j).direction) (u j))= _
    rw [sideValue_advance,on,zero_add,own_turn right,mul_neg]
  have sign (j : ℕ) : 0<scale*rate j := by
    induction j with
    | zero => exact mul_self_pos.mpr nonzero
    | succ j ih =>
      have relation : t (j+1)*rate (j+1)=u j*rate j := by
        have next := startOn (j+1)
        rw [nextOrigin j] at next
        linarith only [next]
      have product : t (j+1)*(scale*rate (j+1))=u j*(scale*rate j) := by
        calc
          _ = scale*(t (j+1)*rate (j+1)) := by ring
          _ = _ := by rw [relation]; ring
      exact pos_of_mul_pos_right (product.symm ▸ mul_pos (second j).1.1 ih) (first (j+1)).1.1.le
  let a := effectiveTilt q p
  let v := fun j => supportChart q scale (r j).direction
  have step (j : ℕ) : v (j+1)=tiltReturnVelocity a (v j) := by
    have turn : (r (j+1)).direction=tiltReturnVelocity a (r j).direction := by
      rw [arrival j]
      exact two_tilt_reflections_rotate distinct.symm right left (r j).direction
    dsimp only [v]
    rw [turn,support_chart_commutes]
  have agrees (j : ℕ) : (leftReturns a 0 j ⟨0,v 0⟩).velocity=v j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [left_returns_succ,step j]
      change tiltReturnVelocity a (leftReturns a 0 j ⟨0,v 0⟩).velocity=_
      rw [ih]
  apply no_infinite_single_tilt_returns a 0 ⟨0,v 0⟩
  intro j
  rw [agrees]
  exact sign j

/-- Any infinite reflection itinerary on two tilted supports and two
horizontal supports must visit a horizontal mirror arbitrarily late. -/
theorem infinite_ray_reaches_horizontal_cofinally {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q : ℝ} (distinct : p≠q)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    (a : ℕ) : ∃ j≥a, i j=C ∨ i j=D := by
  by_contra! avoids
  have names (j : ℕ) (after : a≤j) : i j=P ∨ i j=Q := by
    rcases complete (i j) with pHit | qHit | cHit | dHit
    · exact .inl pHit
    · exact .inr qHit
    · exact ((avoids j after).1 cHit).elim
    · exact ((avoids j after).2 dHit).elim
  have changes (j : ℕ) : i j≠i (j+1) :=
    ObtuseRepeatedTrimming.trace_consecutive_distinct r i t steps j
  have fromQ : ∃ b≥a, i b=Q := by
    rcases names a le_rfl with firstP | firstQ
    · have next := names (a+1) (Nat.le_succ a)
      exact ⟨a+1,Nat.le_succ a,next.resolve_left (fun hit => changes a (firstP.trans hit.symm))⟩
    · exact ⟨a,le_rfl,firstQ⟩
  obtain ⟨b,after,starts⟩ := fromQ
  have alternating (j : ℕ) : i (b+2*j)=Q ∧ i (b+2*j+1)=P := by
    have nextOfQ (k : ℕ) (early : a≤k) (h : i k=Q) : i (k+1)=P :=
      (names (k+1) (early.trans (Nat.le_succ k))).resolve_right
        (fun eq => changes k (h.trans eq.symm))
    induction j with
    | zero => exact ⟨starts,nextOfQ b after starts⟩
    | succ j ih =>
      have shift : b+2*(j+1)=b+2*j+1+1 := by omega
      have kAfter : a≤b+2*(j+1) := after.trans (Nat.le_add_right _ _)
      have atQ : i (b+2*(j+1))=Q :=
        (names _ kAfter).resolve_left (fun eq => changes (b+2*j+1) (ih.2.trans ((shift ▸ eq).symm)))
      exact ⟨atQ,nextOfQ _ kAfter atQ⟩
  apply no_infinite_tilt_pairs distinct left right (fun j => r (b+2*j))
  intro j
  have onQ := steps (b+2*j)
  have onP := steps (b+2*j+1)
  rw [(alternating j).1] at onQ
  rw [(alternating j).2] at onP
  rw [onQ.2] at onP
  rw [show b+2*(j+1)=b+2*j+1+1 by omega,onP.2]
  exact .hit onQ.1 (.hit onP.1 (.nil _))

theorem cross_rate_on_reflection {m : Mirror} {j k : ℝ}
    (line : side m j 0) (v : Point) :
    sideValue k (reflected m v)=
      sideValue k v+AcuteCapRates.kick j v.1 v.2*(1+k*j) := by
  have turn := AcuteCapRates.reflection line v.1 v.2
  rw [Prod.eta] at turn
  rw [turn]
  dsimp [sideValue,AcuteCapRates.turn]
  ring

theorem cross_rates_before_hit {m : Mirror} {k j t : ℝ} {r : Ray}
    (line : side m j 0) (onStart : sideValue k r.origin=0) (hit : ClosedContact r m t) :
    let z := advance r.origin r.direction t
    t*sideValue k r.direction=(j-k)*z.2 ∧
      t*sideValue j r.direction=(j-k)*r.origin.2 := by
  let z := advance r.origin r.direction t
  have on := side_at_closed_point line hit.2.1
  have xOrigin : r.origin.1=k*r.origin.2 := sub_eq_zero.mp onStart
  have xEnd : z.1=j*z.2 := sub_eq_zero.mp on
  have otherStart : sideValue j r.origin=(k-j)*r.origin.2 := by
    dsimp [sideValue]
    rw [xOrigin]
    ring
  have otherEnd : sideValue k z=(j-k)*z.2 := by
    dsimp [sideValue]
    rw [xEnd]
    ring
  change sideValue k (advance r.origin r.direction t)=(j-k)*z.2 at otherEnd
  rw [sideValue_advance,onStart,zero_add] at otherEnd
  rw [sideValue_advance,otherStart] at on
  exact ⟨otherEnd,by linarith only [on]⟩

private theorem clears_negative_sector {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K : ℝ} {r : Ray} (ordered : p<q)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (positiveH : 0<H) (positiveK : 0<K) (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (below : r.origin.2≤0)
    (leftOrigin : sideValue p r.origin≤0) (rightOrigin : 0≤sideValue q r.origin)
    (leftRate : sideValue p r.direction≤0) (rightRate : 0≤sideValue q r.direction)
    (strict : sideValue p r.direction<0 ∨ 0<sideValue q r.direction) :
    EscapesWithReflectingTips ms r := by
  have compare : sideValue p r.direction<sideValue q r.direction :=
    strict.elim (fun h => h.trans_le rightRate) (fun h => leftRate.trans_lt h)
  have down : r.direction.2<0 := by
    have signed : (q-p)*r.direction.2<0 := by
      dsimp [sideValue] at compare
      linarith only [compare]
    exact neg_of_mul_neg_right signed (sub_nonneg.mpr ordered.le)
  have missesCap {m : Mirror} {level : ℝ} (line : base m level) (high : 0<level) (t : ℝ) :
      ¬ClosedContact r m t := by
    intro hit
    have landing := level_at_closed_point line hit.2.1
    change r.origin.2+t*r.direction.2=level at landing
    linarith only [landing,below,high,mul_neg_of_pos_of_neg hit.1 down]
  refine ⟨[],r,.nil _,?_,?_⟩
  · intro zero
    rw [zero] at down
    exact (lt_irrefl (0:ℝ)) down
  intro i t hit
  rcases complete i with rfl | rfl | rfl | rfl
  · have contact := side_at_closed_point left hit.2.1
    rw [sideValue_advance] at contact
    have moving := nonzero_support_rate left hit.2.2
    have negative := mul_neg_of_pos_of_neg hit.1 (lt_of_le_of_ne leftRate moving)
    exact (add_neg_of_nonpos_of_neg leftOrigin negative).ne contact
  · have contact := side_at_closed_point right hit.2.1
    rw [sideValue_advance] at contact
    have moving := nonzero_support_rate right hit.2.2
    have positive := mul_pos hit.1 (lt_of_le_of_ne rightRate moving.symm)
    exact (add_pos_of_nonneg_of_pos rightOrigin positive).ne' contact
  · exact missesCap near positiveH t hit
  · exact missesCap far positiveK t hit

/-- After consecutive tilted contacts below the apex, the ray
leaves downward into the opposite sector and escapes both positive
horizontal levels. The second contact may be at the apex itself. -/
theorem two_nonpositive_tilt_hits_escape {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K t : ℝ} {r : Ray}
    (ordered : p<q) (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (positiveH : 0<H) (positiveK : 0<K) (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (firstBelow : r.origin.2<0) (secondBelow : (advance r.origin r.direction t).2≤0)
    (path : (sideValue p r.origin=0 ∧ ClosedContact r (ms Q) t) ∨
      (sideValue q r.origin=0 ∧ ClosedContact r (ms P) t)) :
    (sideValue p r.origin=0 ∧ ClosedContact r (ms Q) t ∧
      EscapesWithReflectingTips ms (afterHit r (ms Q) t)) ∨
    (sideValue q r.origin=0 ∧ ClosedContact r (ms P) t ∧
      EscapesWithReflectingTips ms (afterHit r (ms P) t)) := by
  let z := advance r.origin r.direction t
  have gap := sub_pos.mpr ordered
  rcases path with ⟨fromP,atQ⟩ | ⟨fromQ,atP⟩
  · obtain ⟨px,qx⟩ := cross_rates_before_hit right fromP atQ
    have pin : sideValue p r.direction≤0 := by
      by_contra! pos
      exact (mul_pos atQ.1 pos).not_ge
        (px ▸ mul_nonpos_of_nonneg_of_nonpos gap.le secondBelow)
    have qin : sideValue q r.direction<0 :=
      neg_of_mul_neg_right (qx ▸ mul_neg_of_pos_of_neg gap firstBelow) atQ.1.le
    have kick : 0≤AcuteCapRates.kick q r.direction.1 r.direction.2 := by
      apply div_nonneg _ (AcuteCapRates.denom_pos q).le
      dsimp [sideValue] at qin
      linarith only [qin]
    have pout : sideValue p (reflected (ms Q) r.direction)≤0 := by
      rw [cross_rate_on_reflection right]
      exact add_nonpos pin (mul_nonpos_of_nonneg_of_nonpos kick wide)
    have qout : 0<sideValue q (reflected (ms Q) r.direction) := by
      rw [own_turn right]
      exact neg_pos.mpr qin
    have onQ := side_at_closed_point right atQ.2.1
    have leftOrigin : sideValue p z≤0 := by
      have x : z.1=q*z.2 := sub_eq_zero.mp onQ
      change z.1-p*z.2≤0
      rw [x,←sub_mul]
      exact mul_nonpos_of_nonneg_of_nonpos gap.le secondBelow
    exact .inl ⟨fromP,atQ,clears_negative_sector ordered left right near far positiveH positiveK
      complete secondBelow leftOrigin onQ.ge pout qout.le (.inr qout)⟩
  · obtain ⟨qx,px⟩ := cross_rates_before_hit left fromQ atP
    have otherGap := sub_neg.mpr ordered
    have qin : 0≤sideValue q r.direction := by
      by_contra! neg
      exact (mul_neg_of_pos_of_neg atP.1 neg).not_ge
        (qx ▸ mul_nonneg_of_nonpos_of_nonpos otherGap.le secondBelow)
    have pin : 0<sideValue p r.direction :=
      pos_of_mul_pos_right (px ▸ mul_pos_of_neg_of_neg otherGap firstBelow) atP.1.le
    have kick : AcuteCapRates.kick p r.direction.1 r.direction.2≤0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (AcuteCapRates.denom_pos p).le
      dsimp [sideValue] at pin
      linarith only [pin]
    have qout : 0≤sideValue q (reflected (ms P) r.direction) := by
      rw [cross_rate_on_reflection left,mul_comm q p]
      exact add_nonneg qin (mul_nonneg_of_nonpos_of_nonpos kick wide)
    have pout : sideValue p (reflected (ms P) r.direction)<0 := by
      rw [own_turn left]
      exact neg_lt_zero.mpr pin
    have onP := side_at_closed_point left atP.2.1
    have rightOrigin : 0≤sideValue q z := by
      have x : z.1=p*z.2 := sub_eq_zero.mp onP
      change 0≤z.1-q*z.2
      rw [x,←sub_mul]
      exact mul_nonneg_of_nonpos_of_nonpos otherGap.le secondBelow
    exact .inr ⟨fromQ,atP,clears_negative_sector ordered left right near far positiveH positiveK
      complete secondBelow onP.le rightOrigin pout.le qout (.inl pout)⟩

/-- A flight from a below-apex contact to the opposite tilt reflects
to the outside of the destination support, even if the hit is above the apex.
If the horizontal segments lie on the wedge side of that support, the
ray either escapes or next reaches the starting tilt below the apex. -/
theorem below_apex_departure_next_hit_below_or_escape {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q t : ℝ} {r : Ray} (distinct : p≠q)
    (first : side (ms P) p 0) (second : side (ms Q) q 0)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, (q-p)*sideValue q z≤0)
    (startsBelow : r.origin.2<0) (onFirst : sideValue p r.origin=0)
    (hit : ClosedContact r (ms Q) t) :
    let a := afterHit r (ms Q) t
    (∃ u, ClosedFirst ms a P u ∧ (afterHit a (ms P) u).origin.2<0) ∨
      EscapesWithReflectingTips ms a := by
  let a := afterHit r (ms Q) t
  let gap := q-p
  have gapSquare : 0<gap*gap := mul_self_pos.mpr (sub_ne_zero.mpr distinct.symm)
  have onQ : sideValue q a.origin=0 := side_at_closed_point second hit.2.1
  have incoming := (cross_rates_before_hit second onFirst hit).2
  change t*sideValue q r.direction=gap*r.origin.2 at incoming
  have outgoing : sideValue q a.direction= -sideValue q r.direction := own_turn second r.direction
  have away : 0<gap*sideValue q a.direction := by
    have scale : t*(gap*sideValue q a.direction)=-(gap*gap)*r.origin.2 := by
      rw [outgoing]
      calc
        _ = -gap*(t*sideValue q r.direction) := by ring
        _ = _ := by rw [incoming]; ring
    exact pos_of_mul_pos_right (scale.symm ▸
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr gapSquare) startsBelow) hit.1.le
  have outside {u : ℝ} (positive : 0<u) :
      0<gap*sideValue q (advance a.origin a.direction u) := by
    rw [sideValue_advance,onQ,zero_add,show gap*(u*sideValue q a.direction)=
      u*(gap*sideValue q a.direction) by ring]
    exact mul_pos positive away
  have onlyFirst {i : Fin n} {u : ℝ} (contact : ClosedContact a (ms i) u) : i=P := by
    have separation := outside contact.1
    rcases complete i with rfl | rfl | onC | onD
    · rfl
    · rw [side_at_closed_point second contact.2.1,mul_zero] at separation
      exact (lt_irrefl _ separation).elim
    · exact (separation.not_ge (insideCaps i (.inl onC) _ contact.2.1)).elim
    · exact (separation.not_ge (insideCaps i (.inr onD) _ contact.2.1)).elim
  by_cases reaches : ∃ u, ClosedContact a (ms P) u
  · obtain ⟨u,contact⟩ := reaches
    refine .inl ⟨u,⟨contact,fun j v early before => ?_⟩,?_⟩
    · have identifies := onlyFirst before
      subst j
      exact early.ne (closed_contact_time_unique before contact)
    · let z := advance a.origin a.direction u
      have atP := side_at_closed_point first contact.2.1
      have x : z.1=p*z.2 := sub_eq_zero.mp atP
      have height := outside contact.1
      change 0<gap*(z.1-q*z.2) at height
      rw [x,←sub_mul,show p-q= -gap by dsimp [gap]; ring] at height
      have signed : 0<(-(gap*gap))*z.2 := by nlinarith only [height]
      exact neg_of_mul_pos_right signed (neg_nonpos.mpr gapSquare.le)
  · refine .inr ⟨[],a,.nil _,?_,?_⟩
    · intro zero
      rw [zero] at away
      simp [sideValue] at away
    · intro j u contact
      have identifies := onlyFirst contact
      subst j
      exact reaches ⟨u,contact⟩

#print axioms nonzero_support_rate
#print axioms two_tilt_reflections_rotate
#print axioms no_infinite_tilt_pairs
#print axioms infinite_ray_reaches_horizontal_cofinally
#print axioms cross_rate_on_reflection
#print axioms cross_rates_before_hit
#print axioms two_nonpositive_tilt_hits_escape
#print axioms below_apex_departure_next_hit_below_or_escape

end OMA.S_mo_286155.ObtuseTiltOnlyTermination
