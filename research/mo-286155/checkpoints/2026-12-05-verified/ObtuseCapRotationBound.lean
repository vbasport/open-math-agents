import ObtuseSignedCapRecurrence
import ObtuseUpperLeftCapReturn

namespace OMA.S_mo_286155.ObtuseCapRotationBound

open ObtuseUpperLeftCapReturn MirrorEndpointPerturbation ObtuseNearTipEscapeInterval
open ObtuseThreeBounceWindow ObtuseUnderTipCapReturn ObtuseSignedCapRecurrence

/-- The normalized slope must exceed this threshold to return upward. -/
theorem slope_above_return_threshold {p α : ℝ}
    (leftNegative : p<0) (upward : 0<(returnVelocity p α).2) :
    (1-p*p)/(-2*p)<α := by
  have scaled := return_vertical_scaled p α
  have positive : 0<(1+p*p)*(returnVelocity p α).2 :=
    mul_pos (by linarith only [mul_self_nonneg p]) upward
  exact (div_lt_iff₀ (show 0< -2*p by linarith only [leftNegative])).mpr
    (by nlinarith only [scaled,positive])

/-- A run of physically downward departures from the horizontal mirror has
finite length, independently of the endpoints of either mirror. -/
theorem cap_left_rotation_bound {p H : ℝ} (leftNegative : p<0)
    (s : CapState) (N : ℕ)
    (down : ∀ k≤N+1, 0<(leftReturns p H k s).velocity.2) :
    (N:ℝ)*((-2*p)/(p*p-1-2*p*s.slope))≤s.slope-(1-p*p)/(-2*p) := by
  let slope (k : ℕ) := (leftReturns p H k s).slope
  have data (k : ℕ) (within : k≤N) :
      0<(returnVelocity p (slope k)).2 ∧ slope (k+1)=capReturnSlope p (slope k) := by
    have next := down (k+1) (Nat.succ_le_succ within)
    rw [left_returns_succ] at next
    obtain ⟨rises,update⟩ :=
      reflected_left_slope (down k (within.trans (Nat.le_succ N))) next
    refine ⟨rises,?_⟩
    change (leftReturns p H (k+1) s).slope=_
    rw [left_returns_succ]
    exact update
  have upper (k : ℕ) (within : k≤N) : slope k≤slope 0 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have earlier := (Nat.lt_of_succ_le within).le
      obtain ⟨rises,update⟩ := data k earlier
      obtain ⟨denom,drop⟩ := cap_return_slope_drop_uniform leftNegative le_rfl rises
      have stepPos := div_pos (show 0< -2*p by linarith only [leftNegative]) denom
      exact (show slope (k+1)≤slope k by linarith only [update,drop,stepPos]).trans (ih earlier)
  exact cap_return_count_bound_between leftNegative slope N
    (show slope 0≤s.slope from le_rfl)
    (slope_above_return_threshold leftNegative (data N le_rfl).1).le
    (fun k within => ⟨upper k within.le,data k within.le⟩)

/-- The bound depends only on the initial slope's distance above the
threshold for the tilt to send the ray back to the horizontal mirror. -/
theorem cap_left_rotation_bound_squared {p H : ℝ} (leftNegative : p<0)
    (s : CapState) (N : ℕ)
    (down : ∀ k≤N+1, 0<(leftReturns p H k s).velocity.2) :
    (N:ℝ)≤(s.slope-(1-p*p)/(-2*p))^2 := by
  let threshold := (1-p*p)/(-2*p)
  have sign : 0< -2*p := by linarith only [leftNegative]
  have first := down 1 (Nat.succ_le_succ (Nat.zero_le N))
  rw [left_returns_succ] at first
  have rises := (reflected_left_slope (down 0 (Nat.zero_le _)) first).1
  have gap : 0<s.slope-threshold :=
    sub_pos.mpr (slope_above_return_threshold leftNegative rises)
  have thresholdEq : threshold*(-2*p)=1-p*p := div_mul_cancel₀ _ sign.ne'
  have denominator : p*p-1-2*p*s.slope=(-2*p)*(s.slope-threshold) := by
    nlinarith only [thresholdEq]
  have rate : (-2*p)/(p*p-1-2*p*s.slope)=1/(s.slope-threshold) := by
    rw [denominator]
    field_simp [leftNegative.ne,sign.ne',gap.ne']
  have count := cap_left_rotation_bound leftNegative s N down
  rw [rate,mul_one_div] at count
  simpa only [pow_two] using (div_le_iff₀ gap).mp count

/-- A ray cannot alternate forever between this nonparallel tilt and the
horizontal mirror while departing downwards after each horizontal hit. -/
theorem no_infinite_cap_left_reflections {p H : ℝ} (leftNegative : p<0)
    (s : CapState) : ¬ ∀ k, 0<(leftReturns p H k s).velocity.2 := by
  intro down
  have first := down 1
  rw [left_returns_succ] at first
  have rises := (reflected_left_slope (down 0) first).1
  have denom := (cap_return_slope_drop_uniform leftNegative le_rfl rises).1
  let δ := (-2*p)/(p*p-1-2*p*s.slope)
  have positive : 0<δ := div_pos (by linarith only [leftNegative]) denom
  obtain ⟨N, large⟩ := exists_nat_gt ((s.slope-(1-p*p)/(-2*p))/δ)
  have bound := cap_left_rotation_bound leftNegative s N (fun k _ => down k)
  exact (not_lt_of_ge bound) ((div_lt_iff₀ positive).mp large)

private noncomputable def flipHorizontal (s : CapState) : CapState :=
  ⟨-s.gap,(-s.velocity.1,s.velocity.2)⟩

private theorem flip_reflect (p H : ℝ) (s : CapState) :
    (flipHorizontal s).reflect (-p) H=flipHorizontal (s.reflect p H) := by
  have kick :
      AcuteCapRates.kick (-p) (-s.velocity.1) (-s.velocity.2)=
        -AcuteCapRates.kick p s.velocity.1 (-s.velocity.2) := by
    unfold AcuteCapRates.kick
    rw [show 1+(-p)*(-p)=1+p*p by ring,←neg_div]
    congr 1
    ring
  simp only [flipHorizontal,CapState.reflect,AcuteCapRates.turn,kick]
  congr 1
  · ring
  · exact Prod.ext (by ring) (by ring)

private theorem flip_returns (p H : ℝ) (k : ℕ) (s : CapState) :
    leftReturns (-p) H k (flipHorizontal s)=flipHorizontal (leftReturns p H k s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [left_returns_succ,left_returns_succ,ih,flip_reflect]

/-- No single finite-slope mirror can sustain arbitrarily many consecutive
returns toward the same horizontal mirror. -/
theorem no_infinite_single_tilt_returns (p H : ℝ) (s : CapState) :
    ¬ ∀ k, 0<(leftReturns p H k s).velocity.2 := by
  intro down
  rcases lt_trichotomy p 0 with neg | zero | pos
  · exact no_infinite_cap_left_reflections neg s down
  · subst p
    have first := down 1
    rw [left_returns_succ] at first
    change 0< -s.velocity.2-0*AcuteCapRates.kick 0 s.velocity.1 (-s.velocity.2) at first
    have start : 0<s.velocity.2 := down 0
    simp only [zero_mul, sub_zero] at first
    linarith only [start,first]
  · apply no_infinite_cap_left_reflections (neg_neg_of_pos pos) (flipHorizontal s)
    intro k
    rw [flip_returns]
    exact down k

/-- A sequence of certified upper-left descents must eventually fail one
of the descent tests, even if every preceding far-cap landing fits. -/
theorem upper_left_descent_eventually_fails {n : ℕ} (ms : Fin n → Mirror) (P : Fin n)
    {p q H K : ℝ} (leftNegative : p<0) (s : CapState) :
    ∃ k, ¬UpperLeftDescentFits ms P p q H K (leftReturns p K k s) := by
  by_contra! remains
  exact no_infinite_cap_left_reflections leftNegative s (fun k => (remains k).1)

/-- Every affine interval of cap states with positive central downward
speed has a neighborhood with one common bound on the left-return count. -/
theorem cap_left_rotation_bound_near {p H a : ℝ} (leftNegative : p<0)
    {s : ℝ → CapState} (affine : CapState.IsAffine s) (down : 0<(s a).velocity.2) :
    ∃ N : ℕ, HoldsNear a (fun α =>
      ∃ k≤N, ¬0<(leftReturns p H k (s α)).velocity.2) := by
  let threshold := (1-p*p)/(-2*p)
  let limit := max (s a).slope threshold+1
  let d := fun α => (s α).velocity.2
  let room := fun α => limit*d α+(s α).velocity.1
  have slopeBelow : (s a).slope<limit := by
    exact (le_max_left (s a).slope threshold).trans_lt (by dsimp [limit]; linarith)
  have roomPos : 0<room a := by
    change -(s a).velocity.1/(s a).velocity.2<limit at slopeBelow
    have scaled := (div_lt_iff₀ down).mp slopeBelow
    dsimp [room,d]
    linarith only [scaled]
  have tests := list_positive_near_of_affine (a:=a) [d,room] (by
    intro f member α
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;>
      (dsimp only [d,room]; rw [affine α]; dsimp [CapState.interpolate]; try ring)) (by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
    exact ⟨down,roomPos,fun _ => trivial⟩)
  obtain ⟨N,tooLarge⟩ := exists_nat_gt ((limit-threshold)^2)
  refine ⟨N+1,tests.imp (fun α available => ?_)⟩
  have stillDown := available d (by simp)
  have stillRoom := available room (by simp)
  have slopeBound : (s α).slope<limit := by
    change -(s α).velocity.1/(s α).velocity.2<limit
    apply (div_lt_iff₀ stillDown).mpr
    dsimp [room,d] at stillRoom
    linarith only [stillRoom]
  by_contra! persists
  have rises := (reflected_left_slope stillDown (by
    have first := persists 1 (Nat.succ_le_succ (Nat.zero_le N))
    rwa [left_returns_succ] at first)).1
  have above : 0<(s α).slope-threshold :=
    sub_pos.mpr (slope_above_return_threshold leftNegative rises)
  have leGap : (s α).slope-threshold≤limit-threshold := sub_le_sub_right slopeBound.le _
  have count := cap_left_rotation_bound_squared leftNegative (s α) N persists
  have square := pow_le_pow_left₀ above.le leGap 2
  exact (not_lt_of_ge (count.trans square)) tooLarge

/-- The certified upper-left route also ends within that common bound. -/
theorem upper_left_descent_ends_near {n : ℕ} (ms : Fin n → Mirror) (P : Fin n)
    {p q H K a : ℝ} (leftNegative : p<0) {s : ℝ → CapState}
    (affine : CapState.IsAffine s) (down : 0<(s a).velocity.2) :
    ∃ N : ℕ, HoldsNear a (fun α =>
      ∃ k≤N, ¬UpperLeftDescentFits ms P p q H K (leftReturns p K k (s α))) := by
  obtain ⟨N,near⟩ := cap_left_rotation_bound_near (H:=K) leftNegative affine down
  exact ⟨N,near.imp (fun _ ⟨k,bound,turn⟩ => ⟨k,bound,fun fits => turn fits.1⟩)⟩

#print axioms slope_above_return_threshold
#print axioms cap_left_rotation_bound
#print axioms cap_left_rotation_bound_squared
#print axioms cap_left_rotation_bound_near
#print axioms upper_left_descent_ends_near
#print axioms no_infinite_cap_left_reflections
#print axioms upper_left_descent_eventually_fails
#print axioms no_infinite_single_tilt_returns

end OMA.S_mo_286155.ObtuseCapRotationBound
