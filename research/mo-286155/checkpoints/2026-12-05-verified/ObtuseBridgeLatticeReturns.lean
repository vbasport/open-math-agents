import ObtuseAlternatingTiltReturns

namespace OMA.S_mo_286155.ObtuseBridgeLatticeReturns

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions
open ObtuseSignedCapRecurrence ObtuseClosedCapTransport ObtuseClosedTiltBridge
open ObtuseConsecutiveTiltReturns ObtuseAlternatingTiltReturns
open ObtuseSymmetricVelocitySet ObtuseRationalSymmetricReturns

/-- Positive physical returns have the exact signed gap and velocity
specified by the two-tilt state map. -/
theorem positive_return_state {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H K : ℝ} {a b : CapState}
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) K)
    (moving : a.velocity.2≠0) (arriving : b.velocity.2≠0)
    (path : PositiveTiltReturn ms P Q C (a.ray H) (b.ray K)) :
    b=bridgeState p q K a := by
  obtain ⟨t,u,v,atP,_,atQ,_,atC,last⟩ := path
  have tilted := ClosedFollows.hit atP (.hit atQ (.nil _))
  obtain ⟨nextMoving,landed⟩ := bridge_state_of_closed_cap_hit left right cap moving tilted atC.1
  have sameRay := last.trans landed
  have gap : b.gap=(bridgeState p q K a).gap := by
    rw [←cap_state_moment b K arriving,←cap_state_moment _ K nextMoving,sameRay]
  have velocity : b.velocity=(bridgeState p q K a).velocity := by
    have x := congrArg (fun r : Ray => r.direction.1) sameRay
    have y := congrArg (fun r : Ray => -r.direction.2) sameRay
    change -(-b.velocity.2)= -(-(bridgeState p q K a).velocity.2) at y
    exact Prod.ext x (by simpa only [neg_neg] using y)
  calc
    b = ⟨b.gap,b.velocity⟩ := by cases b; rfl
    _ = bridgeState p q K a := by rw [gap,velocity]

private theorem positive_return_updates {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H K : ℝ} {a b : CapState}
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) K)
    (moving : a.velocity.2≠0) (arriving : b.velocity.2≠0)
    (path : PositiveTiltReturn ms P Q C (a.ray H) (b.ray K) ∨
      PositiveTiltReturn ms Q P C (a.ray H) (b.ray K)) :
    (b.velocity=bridgeVelocity p q a.velocity ∨ b.velocity=bridgeVelocity q p a.velocity) ∧
      b.gap=2*K*b.velocity.1-a.gap := by
  rcases path with forward | backward
  · rw [positive_return_state left right cap moving arriving forward]
    exact ⟨.inl rfl,rfl⟩
  · rw [positive_return_state right left cap moving arriving backward]
    exact ⟨.inr rfl,rfl⟩

private theorem scaled_rational_bridge (p q x y : ℚ) (scale : ℝ) :
    ∃ u d : ℚ, bridgeVelocity (p:ℝ) (q:ℝ) (scale*(x:ℝ),scale*(y:ℝ))=
      (scale*(u:ℝ),scale*(d:ℝ)) := by
  obtain ⟨a,b,first⟩ := scaled_rational_velocity_step p x y scale
  obtain ⟨u,d,second⟩ := scaled_rational_velocity_step q a (-b) scale
  refine ⟨u,d,?_⟩
  change AcuteCapRates.turn (p:ℝ) (scale*(x:ℝ)) (-(scale*(y:ℝ)))=_ at first
  change AcuteCapRates.turn (q:ℝ) (scale*(a:ℝ)) (-(scale*((-b:ℚ):ℝ)))=_ at second
  rw [Rat.cast_neg,mul_neg,neg_neg] at second
  unfold bridgeVelocity
  rw [first]
  exact second

/-- For rational tilt slopes and commensurate horizontal levels, any
infinite sequence of positive two-tilt returns from a velocity proportional
to a rational vector has a periodic physical reflecting-tip itinerary.
The order of the two tilts and the horizontal level may vary freely. -/
theorem rational_bridge_returns_repeat {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {p q : ℚ} (distinct : (p:ℝ)≠(q:ℝ))
    (left : side (ms P) (p:ℝ) 0) (right : side (ms Q) (q:ℝ) 0)
    (cap : Bool → Fin n) (levels : Bool → ℚ)
    {heightScale speedScale : ℝ} (heightPositive : 0<heightScale) (speedPositive : 0<speedScale)
    (horizontal : ∀ b, base (ms (cap b)) (heightScale*(levels b:ℝ)))
    (chooseCap : ℕ → Bool) (s : ℕ → CapState) (down : ∀ j, 0<(s j).velocity.2)
    (start : ∃ u d : ℚ, (s 0).velocity=(speedScale*(u:ℝ),speedScale*(d:ℝ)))
    (contacts : ∀ j, ((s j).ray (heightScale*(levels (chooseCap j):ℝ))).origin∈
      (ms (cap (chooseCap j))).closedSegment)
    (paths : let r := fun j => (s j).ray (heightScale*(levels (chooseCap j):ℝ))
      ∀ j, PositiveTiltReturn ms P Q (cap (chooseCap (j+1))) (r j) (r (j+1)) ∨
        PositiveTiltReturn ms Q P (cap (chooseCap (j+1))) (r j) (r (j+1))) :
    RepeatsWithReflectingTips ms ((s 0).ray (heightScale*(levels (chooseCap 0):ℝ))) := by
  classical
  let height := fun b => heightScale*(levels b:ℝ)
  let r := fun j => (s j).ray (height (chooseCap j))
  have updates (j : ℕ) := positive_return_updates left right (horizontal (chooseCap (j+1)))
    (down j).ne' (down (j+1)).ne' (paths j)
  have rational (j : ℕ) : ∃ u d : ℚ, (s j).velocity=(speedScale*(u:ℝ),speedScale*(d:ℝ)) := by
    induction j with
    | zero => exact start
    | succ j ih =>
      obtain ⟨u,d,val⟩ := ih
      rcases (updates j).1 with forward | backward
      · rw [forward,val]
        exact scaled_rational_bridge p q u d speedScale
      · rw [backward,val]
        exact scaled_rational_bridge q p u d speedScale
  obtain ⟨velocities,initial,closed⟩ := finite_bridge_velocities distinct (s 0).velocity (down 0)
  have includes (j : ℕ) : (s j).velocity∈velocities := by
    induction j with
    | zero => exact initial
    | succ j ih =>
      rcases (updates j).1 with forward | backward
      · exact forward.symm ▸ (closed _ ih).1 (forward ▸ down (j+1))
      · exact backward.symm ▸ (closed _ ih).2 (backward ▸ down (j+1))
  obtain ⟨lo,boundLo⟩ := finite_cap_velocities_bound_absolute_gap (horizontal false) velocities
  obtain ⟨hi,boundHi⟩ := finite_cap_velocities_bound_absolute_gap (horizontal true) velocities
  have gapBound (j : ℕ) : |(s j).gap|≤max lo hi := by
    have belongs := contacts j
    cases label : chooseCap j
    · exact (boundLo (s j) (includes j) (down j).ne' (label ▸ belongs)).trans (le_max_left _ _)
    · exact (boundHi (s j) (includes j) (down j).ne' (label ▸ belongs)).trans (le_max_right _ _)
  let rate := fun b (v : Point) => (levels b:ℝ)*(v.1/speedScale)
  let candidates := velocities.flatMap (fun v => [rate false v,rate true v])
  let shifts := candidates.filter (fun y => decide (∃ a : ℚ, y=(a:ℝ)))
  obtain ⟨D,Dpos,common⟩ := rational_list_common_denominator shifts
    (fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2)
  let unit := (2*heightScale*speedScale)/(D:ℝ)
  have unitPos : 0<unit := div_pos (mul_pos (mul_pos (by norm_num) heightPositive) speedPositive)
    (Nat.cast_pos.mpr Dpos)
  have lattice (j : ℕ) : ∃ z : ℤ, (s (j+1)).gap+(s j).gap=(z:ℝ)*unit := by
    let v := (s (j+1)).velocity
    let b := chooseCap (j+1)
    obtain ⟨u,d,entry⟩ := rational (j+1)
    have quotient : v.1/speedScale=(u:ℝ) := by
      change (s (j+1)).velocity.1/speedScale=_
      rw [entry]
      exact mul_div_cancel_left₀ _ speedPositive.ne'
    have inShifts : rate b v∈shifts := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨v,includes (j+1),?_⟩,decide_eq_true ?_⟩
      · cases b <;> simp
      · refine ⟨levels b*u,?_⟩
        dsimp [rate]
        rw [quotient,Rat.cast_mul]
    obtain ⟨z,value⟩ := common _ inShifts
    have summed : (s (j+1)).gap+(s j).gap=(2*heightScale*speedScale)*rate b v := by
      rw [(updates j).2,sub_add_cancel]
      dsimp [height,rate,b,v]
      field_simp [speedPositive.ne']
    exact ⟨z,by rw [summed,value]; unfold unit; ring⟩
  let evenState := fun j => s (2*j)
  let evenCap := fun j => chooseCap (2*j)
  have increments (j : ℕ) : ∃ z : ℤ, (evenState (j+1)).gap-(evenState j).gap=(z:ℝ)*unit := by
    obtain ⟨a,first⟩ := lattice (2*j)
    obtain ⟨b,second⟩ := lattice (2*j+1)
    refine ⟨b-a,?_⟩
    dsimp [evenState]
    rw [show 2*(j+1)=2*j+1+1 by omega,Int.cast_sub,sub_mul]
    linarith only [first,second]
  have bounded (j : ℕ) : |(evenState j).gap-(evenState 0).gap|≤max lo hi+max lo hi :=
    (abs_sub _ _).trans (add_le_add (gapBound _) (gapBound _))
  obtain ⟨i,j,before,same⟩ := finite_cap_lattice_state_revisits unitPos evenCap evenState
    bounded increments velocities (fun k => includes (2*k))
  have sameRay : r (2*i)=r (2*j) := congrArg (fun a : Bool × CapState => a.2.ray (height a.1)) same
  apply repeat_of_revisited_cap_ray (length:=3) r (show 2*i<2*j by omega) sameRay (by decide)
  intro k
  rcases paths k with forward | backward
  · exact ⟨[P,Q,cap (chooseCap (k+1))],rfl,forward.follows⟩
  · exact ⟨[Q,P,cap (chooseCap (k+1))],rfl,backward.follows⟩

private theorem perpendicular_bridge_velocity {p q : ℝ} (distinct : p≠q)
    (perp : 1+p*q=0) (v : Point) :
    bridgeVelocity p q v=(-v.1,v.2) := by
  rw [bridge_velocity_as_reflection distinct]
  have zero : effectiveTilt p q=0 := by simp [effectiveTilt,perp]
  rw [zero]
  simp [AcuteCapRates.turn,AcuteCapRates.kick]
  ring

/-- At a right angle the two orders give the same velocity transformation.
Positive horizontal levels force a nonzero horizontal departure speed to
drift out of the bounded contact span, regardless of the choice of cap. -/
theorem perpendicular_bridge_returns_repeat {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {p q : ℝ} (distinct : p≠q) (perp : 1+p*q=0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (cap : Bool → Fin n) (height : Bool → ℝ) (heightPos : ∀ b, 0<height b)
    (horizontal : ∀ b, base (ms (cap b)) (height b))
    (chooseCap : ℕ → Bool) (s : ℕ → CapState) (down : ∀ j, 0<(s j).velocity.2)
    (contacts : ∀ j, ((s j).ray (height (chooseCap j))).origin∈
      (ms (cap (chooseCap j))).closedSegment)
    (paths : let r := fun j => (s j).ray (height (chooseCap j))
      ∀ j, PositiveTiltReturn ms P Q (cap (chooseCap (j+1))) (r j) (r (j+1)) ∨
        PositiveTiltReturn ms Q P (cap (chooseCap (j+1))) (r j) (r (j+1))) :
    (s 0).velocity.1=0 ∧ RepeatsWithReflectingTips ms ((s 0).ray (height (chooseCap 0))) := by
  let r := fun j => (s j).ray (height (chooseCap j))
  let h := fun j => height (chooseCap j)
  let x := (s 0).velocity.1
  have updates (j : ℕ) := positive_return_updates left right (horizontal (chooseCap (j+1)))
    (down j).ne' (down (j+1)).ne' (paths j)
  have velocity (j : ℕ) : (s (j+1)).velocity=(-(s j).velocity.1,(s j).velocity.2) := by
    rcases (updates j).1 with a | b
    · rw [a,perpendicular_bridge_velocity distinct perp]
    · rw [b,perpendicular_bridge_velocity distinct.symm (by simpa only [mul_comm q p] using perp)]
  have evenVelocity (j : ℕ) : (s (2*j)).velocity=(s 0).velocity := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2*(j+1)=2*j+1+1 by omega,velocity (2*j+1),velocity (2*j),ih]
      simp
  have drift (j : ℕ) : (s (2*(j+1))).gap=(s (2*j)).gap+2*(h (2*j+1+1)+h (2*j+1))*x := by
    rw [show 2*(j+1)=2*j+1+1 by omega,(updates (2*j+1)).2,(updates (2*j)).2,
      velocity (2*j+1),velocity (2*j),evenVelocity j]
    dsimp only [h,x]
    ring
  obtain ⟨B₀,bound₀⟩ :=
    finite_cap_velocities_bound_absolute_gap (horizontal false) [(s 0).velocity]
  obtain ⟨B₁,bound₁⟩ :=
    finite_cap_velocities_bound_absolute_gap (horizontal true) [(s 0).velocity]
  have bounded (j : ℕ) : |(s (2*j)).gap|≤max B₀ B₁ := by
    have member : (s (2*j)).velocity∈[(s 0).velocity] := by rw [evenVelocity]; simp
    have belongs := contacts (2*j)
    cases label : chooseCap (2*j)
    · exact (bound₀ _ member (down _).ne' (label ▸ belongs)).trans (le_max_left _ _)
    · exact (bound₁ _ member (down _).ne' (label ▸ belongs)).trans (le_max_right _ _)
  have zero : x=0 := by
    by_contra nonzero
    let lower := min (height false) (height true)
    let gain := 4*lower*(x*x)
    have lowerPos : 0<lower := lt_min (heightPos false) (heightPos true)
    have sq : 0<x*x := mul_self_pos.mpr nonzero
    have gainPos : 0<gain := mul_pos (mul_pos (by norm_num) lowerPos) sq
    have minH (j : ℕ) : lower≤h j := by
      dsimp only [h,lower]
      cases chooseCap j
      · exact min_le_left _ _
      · exact min_le_right _ _
    have grows (j : ℕ) : (s 0).gap*x+(j:ℝ)*gain≤(s (2*j)).gap*x := by
      induction j with
      | zero => simp
      | succ j ih =>
        have step := mul_le_mul_of_nonneg_right (add_le_add (minH (2*j+1+1)) (minH (2*j+1))) sq.le
        rw [Nat.cast_succ,drift j]
        dsimp only [gain]
        nlinarith only [step,ih]
    obtain ⟨j,large⟩ := exists_nat_gt ((max B₀ B₁*|x|-(s 0).gap*x)/gain)
    have big := (div_lt_iff₀ gainPos).mp large
    have top : (s (2*j)).gap*x≤max B₀ B₁*|x| := by
      calc
        _ ≤ |(s (2*j)).gap*x| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bounded j) (abs_nonneg x)
    linarith only [top,grows j,big]
  have evenState (j : ℕ) : s (2*j)=s 0 := by
    have gap (k : ℕ) : (s (2*k)).gap=(s 0).gap := by
      induction k with
      | zero => rfl
      | succ k ih => rw [drift k,zero,mul_zero,add_zero,ih]
    calc
      s (2*j) = ⟨(s (2*j)).gap,(s (2*j)).velocity⟩ := by cases s (2*j); rfl
      _ = s 0 := by rw [gap,evenVelocity]
  obtain ⟨i,j,before,sameCap⟩ := sequence_in_list_repeats (fun k => chooseCap (2*k))
    [false,true] (by intro k; cases chooseCap (2*k) <;> simp)
  have sameRay : r (2*i)=r (2*j) := by
    dsimp [r]
    rw [evenState i,evenState j,sameCap]
  refine ⟨zero,repeat_of_revisited_cap_ray (length:=3) r (by omega) sameRay (by decide) ?_⟩
  intro k
  rcases paths k with forward | backward
  · exact ⟨[P,Q,cap (chooseCap (k+1))],rfl,forward.follows⟩
  · exact ⟨[Q,P,cap (chooseCap (k+1))],rfl,backward.follows⟩

#print axioms positive_return_state
#print axioms rational_bridge_returns_repeat
#print axioms perpendicular_bridge_returns_repeat

end OMA.S_mo_286155.ObtuseBridgeLatticeReturns
