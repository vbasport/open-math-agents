import ObtuseLeftNearLeftEscape

namespace OMA.S_mo_286155.ObtuseUnderTipCapReturn

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseThreeReflectionExit
open ObtuseThreeBounceWindow ObtuseLeftNearLeftEscape

noncomputable def capReturnSlope (p α : ℝ) : ℝ :=
  -(returnVelocity p α).1/(returnVelocity p α).2

/-- A downward flight that clears the right tip in both directions
returns from the left tilt to the lower cap if it lands on its span. -/
theorem follows_left_and_cap_of_under_tip {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q h H K X α : ℝ}
    (launchPositive : 0<h) (underNear : h≤H) (higher : H<K)
    (leftDen : 0<α-p) (rightDen : 0<q-α)
    (positiveGap : 0<gapAtApex X h α)
    (upward : 0<(returnVelocity p α).2)
    (approaches : 0<rightApproach p q α)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(α-p)≤ -gapAtApex X h α ∧
      -gapAtApex X h α≤max (ms P).startPoint.2 (ms P).endPoint.2*(α-p))
    (missTip : gapAtApex X h α<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-α))
    (missReturn : gapAtApex X h α<
      min (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α)
    (capEnds :
      min (ms C).startPoint.1 (ms C).endPoint.1*(returnVelocity p α).2≤
        H*(returnVelocity p α).1+gapAtApex X h α ∧
      H*(returnVelocity p α).1+gapAtApex X h α≤
        max (ms C).startPoint.1 (ms C).endPoint.1*(returnVelocity p α).2) :
    ClosedFollows ms [P,C] ⟨(X,h),(-α,-1)⟩
      ⟨((H*(returnVelocity p α).1+gapAtApex X h α)/(returnVelocity p α).2,H),
        ((returnVelocity p α).1,-(returnVelocity p α).2)⟩ := by
  let G := gapAtApex X h α
  let v := returnVelocity p α
  let Y := -G/(α-p)
  let t := h-Y
  let a : Point := (p*Y,Y)
  let start : Ray := ⟨(X,h),(-α,-1)⟩
  let middle : Ray := ⟨a,v⟩
  let u := (H-Y)/v.2
  let W := (H*v.1+G)/v.2
  have yEq : Y*(α-p)= -G := div_mul_cancel₀ _ leftDen.ne'
  have yNegative : Y<0 := div_neg_of_neg_of_pos (neg_neg_of_pos positiveGap) leftDen
  have firstPosition : advance start.origin start.direction t=a := by
    apply Prod.ext
    · change X+(h-Y)*(-α)=p*Y
      dsimp [G,gapAtApex] at yEq
      nlinarith only [yEq]
    · change h+(h-Y)*(-1)=Y
      ring
  have leftPoint : a∈(ms P).closedSegment := tilted_closed left
    ((le_div_iff₀ leftDen).mpr leftEnds.1) ((div_le_iff₀ leftDen).mpr leftEnds.2)
  have contact : ClosedContact start (ms P) t :=
    ⟨sub_pos.mpr (yNegative.trans launchPositive),firstPosition.symm ▸ leftPoint,
      transverse_to_tilt left (by
        change -α-p*(-1)≠0
        exact (show -α-p*(-1)<0 by linarith only [leftDen]).ne)⟩
  have first : ClosedFirst ms start P t :=
    first_left_of_downward_miss_right_tip ms P Q C D underNear higher rightDen complete
      right near far contact missTip
  have leftRay : afterHit start (ms P) t=middle := by
    change (⟨advance start.origin start.direction t,reflected (ms P) (-α,-1)⟩ : Ray)=⟨a,v⟩
    rw [firstPosition,AcuteCapRates.reflection left]
    rfl
  have normal : v.1-p*v.2=α-p := by
    have kick := AcuteCapRates.kick_eq p (-α) (-1)
    dsimp [v,returnVelocity,AcuteCapRates.turn]
    linarith only [kick]
  have invariant (s : ℝ) : (p*Y+s*v.1)*v.2-(Y+s*v.2)*v.1=G := by
    have scaled := congrArg (fun value : ℝ => Y*value) normal
    change Y*(v.1-p*v.2)=Y*(α-p) at scaled
    nlinarith only [scaled,yEq]
  have uEq : u*v.2=H-Y := div_mul_cancel₀ _ upward.ne'
  have uPositive : 0<u :=
    div_pos (sub_pos.mpr (yNegative.trans_le (launchPositive.le.trans underNear))) upward
  have xEq : xAtHeight middle H=W := by
    apply mul_right_cancel₀ upward.ne'
    have exactW : W*v.2=H*v.1+G := div_mul_cancel₀ _ upward.ne'
    have value := invariant u
    have level : Y+u*v.2=H := by linarith only [uEq]
    rw [level] at value
    change (p*Y+u*v.1)*v.2=W*v.2
    linarith only [exactW,value]
  have secondContact : ClosedContact middle (ms C) u :=
    (horizontal_contact_exact near).mpr ⟨upward.ne',rfl,uPositive,
      xEq.symm ▸ (le_div_iff₀ upward).mpr capEnds.1,
      xEq.symm ▸ (div_le_iff₀ upward).mpr capEnds.2⟩
  have second : ClosedFirst ms middle C u := by
    refine ⟨secondContact,?_⟩
    intro i s earlier hit
    rcases complete i with same | same | same | same
    · subst i
      exact ObtuseProjectionTrimming.no_contact_from_own_segment leftPoint hit
    · subst i
      have support := side_at_closed_point right hit.2.1
      change p*Y+s*v.1-q*(Y+s*v.2)=0 at support
      have eEq : rightApproach p q α=q*v.2-v.1 := by
        dsimp [rightApproach,sideValue,v]
        ring
      have hitHeight := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).1
      change min (ms Q).startPoint.2 (ms Q).endPoint.2≤Y+s*v.2 at hitHeight
      have bound := mul_le_mul_of_nonneg_right hitHeight approaches.le
      have value := invariant s
      have cross : (Y+s*v.2)*rightApproach p q α=G := by
        rw [eEq]
        rw [sub_eq_zero.mp support] at value
        nlinarith only [value]
      linarith only [bound,cross,missReturn]
    · subst i
      exact earlier.ne (closed_contact_time_unique hit secondContact)
    · subst i
      have level := level_at_closed_point far hit.2.1
      change Y+s*v.2=K at level
      linarith only [level,uEq,higher,mul_lt_mul_of_pos_right earlier upward]
  have capRay : afterHit middle (ms C) u=⟨(W,H),(v.1,-v.2)⟩ := by
    have position : advance middle.origin middle.direction u=(W,H) := by
      apply Prod.ext
      · exact xEq
      · change Y+u*v.2=H
        linarith only [uEq]
    change (⟨advance middle.origin middle.direction u,reflected (ms C) v⟩ : Ray)=_
    rw [position,reflected_base near]
  exact .hit first (leftRay.symm ▸ .hit second (capRay.symm ▸ .nil _))

theorem cap_return_slope_drop {p α : ℝ} (upward : 0<(returnVelocity p α).2) :
    (α-capReturnSlope p α)*((1+p*p)*(returnVelocity p α).2)= -2*p*(1+α*α) := by
  let v := returnVelocity p α
  have reduced : (α-capReturnSlope p α)*v.2=α*v.2+v.1 := by
    change (α-(-v.1/v.2))*v.2=_
    rw [sub_mul,div_mul_cancel₀ _ upward.ne']
    ring
  rw [mul_left_comm, reduced]
  have kick := AcuteCapRates.kick_eq p (-α) (-1)
  dsimp [v,returnVelocity,AcuteCapRates.turn]
  have scaled := congrArg (fun w : ℝ => (1-α*p)*w) kick
  change (1-α*p)*(AcuteCapRates.kick p (-α) (-1)*(1+p*p))=
    (1-α*p)*(2*(p*(-1)-(-α))) at scaled
  nlinarith only [scaled]

/-- The upward component after dividing out the downward launch speed. -/
theorem return_vertical_scaled (p α : ℝ) :
    (1+p*p)*(returnVelocity p α).2=p*p-1-2*p*α := by
  have kick := AcuteCapRates.kick_eq p (-α) (-1)
  have scaled := congrArg (fun w : ℝ => p*w) kick
  change p*(AcuteCapRates.kick p (-α) (-1)*(1+p*p))=
    p*(2*(p*(-1)-(-α))) at scaled
  dsimp [returnVelocity,AcuteCapRates.turn]
  nlinarith only [scaled]

/-- On a bounded range of downward slopes, each qualifying return decreases
the slope by at least the same positive amount. -/
theorem cap_return_slope_drop_uniform {p q α : ℝ} (leftNegative : p<0)
    (upper : α≤q) (upward : 0<(returnVelocity p α).2) :
    0<p*p-1-2*p*q ∧
      (-2*p)/(p*p-1-2*p*q)≤α-capReturnSlope p α := by
  let A := (1+p*p)*(returnVelocity p α).2
  let B := p*p-1-2*p*q
  have aPositive : 0<A := mul_pos (by linarith only [mul_self_nonneg p]) upward
  have aEq : A=p*p-1-2*p*α := return_vertical_scaled p α
  have aLe : A≤B := by
    dsimp [B]
    nlinarith only [aEq,mul_le_mul_of_nonpos_left upper leftNegative.le]
  have bPositive : 0<B := aPositive.trans_le aLe
  have changeEq : (α-capReturnSlope p α)*A= -2*p*(1+α*α) :=
    cap_return_slope_drop upward
  have changePos : 0<α-capReturnSlope p α := by
    by_contra! h
    have nonpositive := mul_nonpos_of_nonpos_of_nonneg h aPositive.le
    have positive : 0< -2*p*(1+α*α) :=
      mul_pos (by linarith only [leftNegative]) (by linarith only [mul_self_nonneg α])
    linarith only [nonpositive,positive,changeEq]
  refine ⟨bPositive,(div_le_iff₀ bPositive).mpr ?_⟩
  have bound := mul_le_mul_of_nonneg_left aLe changePos.le
  have extra := mul_nonneg (show 0≤ -2*p by linarith only [leftNegative]) (mul_self_nonneg α)
  nlinarith only [changeEq,bound,extra]

/-- A succession of these two-reflection returns cannot stay forever in
the same bounded slope range. -/
theorem cap_return_count_bound_between {p q low : ℝ} (leftNegative : p<0) (slopes : ℕ → ℝ)
    (N : ℕ) (start : slopes 0≤q) (finish : low≤slopes N)
    (repeats : ∀ i<N, slopes i≤q ∧ 0<(returnVelocity p (slopes i)).2 ∧
      slopes (i+1)=capReturnSlope p (slopes i)) :
    (N:ℝ)*((-2*p)/(p*p-1-2*p*q))≤q-low := by
  let δ := (-2*p)/(p*p-1-2*p*q)
  have summed (i : ℕ) (through : i≤N) : (i:ℝ)*δ≤slopes 0-slopes i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have within : i<N := Nat.lt_of_succ_le through
      obtain ⟨upper,upward,update⟩ := repeats i within
      have drop := (cap_return_slope_drop_uniform leftNegative upper upward).2
      rw [←update] at drop
      have previous := ih (Nat.le_of_lt within)
      rw [Nat.cast_succ,add_mul,one_mul]
      change δ≤slopes i-slopes (i+1) at drop
      linarith only [previous,drop]
  exact (summed N le_rfl).trans (by linarith only [start,finish])

/-- A succession of these two-reflection returns cannot stay forever in
the same bounded slope range. -/
theorem cap_return_count_bound {p q : ℝ} (leftNegative : p<0) (slopes : ℕ → ℝ)
    (N : ℕ) (start : slopes 0≤q) (finish : p≤slopes N)
    (repeats : ∀ i<N, slopes i≤q ∧ 0<(returnVelocity p (slopes i)).2 ∧
      slopes (i+1)=capReturnSlope p (slopes i)) :
    (N:ℝ)*((-2*p)/(p*p-1-2*p*q))≤q-p :=
  cap_return_count_bound_between leftNegative slopes N start finish repeats

#print axioms follows_left_and_cap_of_under_tip
#print axioms cap_return_slope_drop
#print axioms cap_return_slope_drop_uniform
#print axioms cap_return_count_bound
#print axioms cap_return_count_bound_between
#print axioms return_vertical_scaled

end OMA.S_mo_286155.ObtuseUnderTipCapReturn
