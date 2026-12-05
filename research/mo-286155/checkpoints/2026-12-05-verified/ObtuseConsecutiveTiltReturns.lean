import ObtuseClosedTiltBridge

namespace OMA.S_mo_286155.ObtuseConsecutiveTiltReturns

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseSignedCapRecurrence ObtuseDirectTipAim
open OMA.S_mo_286155.ObtuseClosedTiltBridge

/-- A physical pair of above-apex tilt hits, then a horizontal hit. -/
def PositiveTiltReturn {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n) (r a : Ray) : Prop :=
  ∃ t u v : ℝ,
    ClosedFirst ms r P t ∧ 0<(afterHit r (ms P) t).origin.2 ∧
    ClosedFirst ms (afterHit r (ms P) t) Q u ∧
    0<(afterHit (afterHit r (ms P) t) (ms Q) u).origin.2 ∧
    ClosedFirst ms (afterHit (afterHit r (ms P) t) (ms Q) u) C v ∧
    a=afterHit (afterHit (afterHit r (ms P) t) (ms Q) u) (ms C) v

theorem PositiveTiltReturn.follows {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {r a : Ray} (path : PositiveTiltReturn ms P Q C r a) :
    ClosedFollows ms [P,Q,C] r a := by
  obtain ⟨_,_,_,atP,_,atQ,_,atC,rfl⟩ := path
  exact .hit atP (.hit atQ (.hit atC (.nil _)))

/-- The sum of the two signed velocities lies on the fixed line of
the two-tilt velocity reflection. -/
theorem bridge_velocity_sum (p q : ℝ) (w : Point) :
    (q-p)*(w.1+(bridgeVelocity p q w).1)+
      (1+p*q)*(w.2+(bridgeVelocity p q w).2)=0 := by
  dsimp [bridgeVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
  field_simp [(AcuteCapRates.denom_pos p).ne',(AcuteCapRates.denom_pos q).ne']
  ring

noncomputable def signedVelocity (r : Ray) : Point := (r.direction.1,-r.direction.2)

theorem return_velocity {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H : ℝ} {r a : Ray} (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (cap : base (ms C) H) (path : PositiveTiltReturn ms P Q C r a) :
    signedVelocity a=bridgeVelocity p q (signedVelocity r) := by
  obtain ⟨t,u,v,_,_,_,_,_,rfl⟩ := path
  have first := AcuteCapRates.reflection left r.direction.1 r.direction.2
  rw [Prod.eta] at first
  have second := AcuteCapRates.reflection right
    (reflected (ms P) r.direction).1 (reflected (ms P) r.direction).2
  rw [Prod.eta] at second
  have last := reflected_base cap
    (reflected (ms Q) (reflected (ms P) r.direction)).1
    (reflected (ms Q) (reflected (ms P) r.direction)).2
  rw [Prod.eta] at last
  change ((reflected (ms C) (reflected (ms Q) (reflected (ms P) r.direction))).1,
    -(reflected (ms C) (reflected (ms Q) (reflected (ms P) r.direction))).2)=_
  rw [last,second,first]
  simp [signedVelocity,bridgeVelocity]

private theorem arrival_intercept {c : Mirror} {k H t : ℝ} {r : Ray}
    (cap : base c H) (fromTilt : sideValue k r.origin=0)
    (hit : ClosedContact r c t) :
    let a := afterHit r c t
    a.origin.2=H ∧ a.direction.2= -r.direction.2 ∧ a.direction.1=r.direction.1 ∧
      a.origin.1*r.direction.2-H*r.direction.1=
        r.origin.2*(k*r.direction.2-r.direction.1) := by
  have height := level_at_closed_point cap hit.2.1
  have horizontal : r.origin.1=k*r.origin.2 := sub_eq_zero.mp fromTilt
  have turned := reflected_base cap r.direction.1 r.direction.2
  rw [Prod.eta] at turned
  refine ⟨height,?_,?_,?_⟩
  · change (reflected c r.direction).2= _
    rw [turned]
  · change (reflected c r.direction).1= _
    rw [turned]
  · change (r.origin.1+t*r.direction.1)*r.direction.2-H*r.direction.1= _
    change r.origin.2+t*r.direction.2=H at height
    rw [←height,horizontal]
    ring

private theorem departure_intercept {m : Mirror} {k t : ℝ} {r : Ray}
    (tilted : side m k 0) (hit : ClosedContact r m t) :
    r.origin.1*(-r.direction.2)+r.origin.2*r.direction.1=
      (advance r.origin r.direction t).2*(r.direction.1-k*r.direction.2) := by
  have contact := side_at_closed_point tilted hit.2.1
  have x := sub_eq_zero.mp contact
  change r.origin.1+t*r.direction.1=k*(r.origin.2+t*r.direction.2) at x
  change _=(r.origin.2+t*r.direction.2)*(r.direction.1-k*r.direction.2)
  have horizontal : r.origin.1=k*(r.origin.2+t*r.direction.2)-t*r.direction.1 := by
    linarith only [x]
  rw [horizontal]
  ring

private theorem rate_of_contact {m : Mirror} {k t : ℝ} {r : Ray}
    (tilted : side m k 0) (hit : ClosedContact r m t) :
    t*sideValue k r.direction= -sideValue k r.origin := by
  have contact := side_at_closed_point tilted hit.2.1
  rw [sideValue_advance] at contact
  linarith only [contact]

private theorem cap_junction {C M : Mirror} {p q k j H v t : ℝ} {s : Ray}
    (ordered : p<q) (cap : base C H) (next : side M j 0)
    (inside : MovesInsideWedge p q s) (onTilt : sideValue k s.origin=0)
    (high : 0<s.origin.2) (atCap : ClosedContact s C v)
    (again : ClosedContact (afterHit s C v) M t)
    (highAgain : 0<(afterHit (afterHit s C v) M t).origin.2) :
    let a := afterHit s C v
    0< -a.direction.2 ∧ 0<H ∧
      (k=q → 0<a.origin.1*s.direction.2-H*a.direction.1) ∧
      (k=p → a.origin.1*s.direction.2-H*a.direction.1<0) ∧
      (j=p → a.origin.1*s.direction.2+H*a.direction.1<0) ∧
      (j=q → 0<a.origin.1*s.direction.2+H*a.direction.1) := by
  let a := afterHit s C v
  have rise := moves_inside_wedge_rises ordered inside
  obtain ⟨height,down,horizontal,past⟩ := arrival_intercept cap onTilt atCap
  change a.origin.2=H at height
  change a.direction.2= -s.direction.2 at down
  change a.direction.1=s.direction.1 at horizontal
  have heightStep := height
  change s.origin.2+v*s.direction.2=H at heightStep
  have positiveH : 0<H := by linarith only [high,heightStep,mul_pos atCap.1 rise]
  obtain ⟨landLeft,landRight,_⟩ := inward_bridge_lands_inside ordered cap inside atCap
  change p*H<a.origin.1 at landLeft
  change a.origin.1<q*H at landRight
  have crossing := rate_of_contact next again
  change t*sideValue j a.direction= -sideValue j a.origin at crossing
  have future := departure_intercept next again
  change a.origin.1*(-a.direction.2)+a.origin.2*a.direction.1=
    (afterHit a M t).origin.2*sideValue j a.direction at future
  rw [down,neg_neg,height] at future
  change a.origin.1*s.direction.2-H*s.direction.1=
    s.origin.2*(k*s.direction.2-s.direction.1) at past
  rw [←horizontal] at past
  dsimp [sideValue] at crossing future
  rw [height] at crossing
  change 0< -a.direction.2 ∧ _
  refine ⟨by rw [down,neg_neg]; exact rise,positiveH,?_,?_,?_,?_⟩
  · intro h
    have rate := inside.2.2.2
    dsimp [sideValue] at rate
    rw [past,h, horizontal]
    exact mul_pos high (by linarith only [rate])
  · intro h
    have rate := inside.2.2.1
    dsimp [sideValue] at rate
    rw [past,h,horizontal]
    exact mul_neg_of_pos_of_neg high (by linarith only [rate])
  · intro h
    rw [h] at crossing future
    have rate := neg_of_mul_neg_right (show t*(a.direction.1-p*a.direction.2)<0 by
      linarith only [crossing,landLeft]) again.1.le
    rw [future]
    exact mul_neg_of_pos_of_neg highAgain rate
  · intro h
    rw [h] at crossing future
    have rate := pos_of_mul_pos_right (show 0<t*(a.direction.1-q*a.direction.2) by
      linarith only [crossing,landRight]) again.1.le
    rw [future]
    exact mul_pos highAgain rate

/-- At the junction of two left-to-right above-apex returns, the
intervening cap must send the ray leftwards. -/
theorem repeated_left_to_right_heads_left {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H : ℝ} {r a b : Ray}
    (ordered : p<q) (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) H)
    (first : PositiveTiltReturn ms P Q C r a) (second : PositiveTiltReturn ms P Q D a b) :
    0< -a.direction.2 ∧ a.direction.1<0 := by
  obtain ⟨t,u,v,atP,highP,atQ,highQ,atCap,rfl⟩ := first
  obtain ⟨t₂,_,_,again,highAgain,_,_,_,_⟩ := second
  have onP := side_at_closed_point left atP.1.2.1
  have onQ := side_at_closed_point right atQ.1.2.1
  have inside := positive_left_to_right_turn ordered wide right onP highP atQ.1 highQ
  obtain ⟨down,height,fromRight,_,toLeft,_⟩ :=
    cap_junction ordered cap left inside onQ highQ atCap.1 again.1 highAgain
  exact ⟨down,neg_of_mul_neg_left (show _ * H<0 by
    linarith only [fromRight rfl,toLeft rfl]) height.le⟩

/-- At the junction of two right-to-left above-apex returns, the
intervening cap must send the ray rightwards. -/
theorem repeated_right_to_left_heads_right {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H : ℝ} {r a b : Ray}
    (ordered : p<q) (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) H)
    (first : PositiveTiltReturn ms Q P C r a) (second : PositiveTiltReturn ms Q P D a b) :
    0< -a.direction.2 ∧ 0<a.direction.1 := by
  obtain ⟨t,u,v,atQ,highQ,atP,highP,atCap,rfl⟩ := first
  obtain ⟨t₂,_,_,again,highAgain,_,_,_,_⟩ := second
  have onQ := side_at_closed_point right atQ.1.2.1
  have onP := side_at_closed_point left atP.1.2.1
  have inside := positive_right_to_left_turn ordered wide left onQ highQ atP.1 highP
  obtain ⟨down,height,_,fromLeft,_,toRight⟩ :=
    cap_junction ordered cap right inside onP highP atCap.1 again.1 highAgain
  refine ⟨down,pos_of_mul_pos_left ?_ height.le⟩
  linarith only [fromLeft rfl,toRight rfl]

/-- Three left-to-right above-apex returns are impossible, even when
the three horizontal contacts use different caps. -/
theorem no_three_left_to_right_returns {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D E : Fin n} {p q H K : ℝ} {r a b c : Ray}
    (ordered : p<q) (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (cap : base (ms C) H) (cap' : base (ms D) K)
    (first : PositiveTiltReturn ms P Q C r a) (second : PositiveTiltReturn ms P Q D a b)
    (third : PositiveTiltReturn ms P Q E b c) : False := by
  obtain ⟨downA,leftA⟩ := repeated_left_to_right_heads_left ordered wide left right cap first second
  obtain ⟨downB,leftB⟩ := repeated_left_to_right_heads_left ordered wide left right cap' second third
  have sum := bridge_velocity_sum p q (signedVelocity a)
  rw [←return_velocity left right cap' second] at sum
  change (q-p)*(a.direction.1+b.direction.1)+
    (1+p*q)*(-a.direction.2 + -b.direction.2)=0 at sum
  exact (add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (sub_pos.mpr ordered) (add_neg leftA leftB))
    (mul_nonpos_of_nonpos_of_nonneg wide (add_pos downA downB).le)).ne sum

/-- The bound of two consecutive returns also holds in reverse order. -/
theorem no_three_right_to_left_returns {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D E : Fin n} {p q H K : ℝ} {r a b c : Ray}
    (ordered : p<q) (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (cap : base (ms C) H) (cap' : base (ms D) K)
    (first : PositiveTiltReturn ms Q P C r a) (second : PositiveTiltReturn ms Q P D a b)
    (third : PositiveTiltReturn ms Q P E b c) : False := by
  obtain ⟨downA,rightA⟩ := repeated_right_to_left_heads_right ordered wide left right cap first second
  obtain ⟨downB,rightB⟩ := repeated_right_to_left_heads_right ordered wide left right cap' second third
  have sum := bridge_velocity_sum q p (signedVelocity a)
  rw [←return_velocity right left cap' second] at sum
  change (p-q)*(a.direction.1+b.direction.1)+
    (1+q*p)*(-a.direction.2 + -b.direction.2)=0 at sum
  rw [mul_comm q p] at sum
  exact (add_neg_of_neg_of_nonpos
    (mul_neg_of_neg_of_pos (sub_neg.mpr ordered) (add_pos rightA rightB))
    (mul_nonpos_of_nonpos_of_nonneg wide (add_pos downA downB).le)).ne sum

#print axioms PositiveTiltReturn.follows
#print axioms bridge_velocity_sum
#print axioms return_velocity
#print axioms repeated_left_to_right_heads_left
#print axioms repeated_right_to_left_heads_right
#print axioms no_three_left_to_right_returns
#print axioms no_three_right_to_left_returns

end OMA.S_mo_286155.ObtuseConsecutiveTiltReturns
