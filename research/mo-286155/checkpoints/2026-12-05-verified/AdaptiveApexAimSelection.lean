import AdaptiveApexFirstPair

namespace OMA.S_mo_286155.AdaptiveApex

/-- Use the first pair past the vertical axis, or the pair immediately
before it if the overshoot is large. Both choices preserve the direction
needed at the apex and keep the unfolded chord close to a quarter turn. -/
theorem choose_apex_approach {k x y : ℝ} (large : 35≤k)
    (xLo : -y≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1) :
    let orbit := turnSteps (pairCos k) (pairSin k) (k+x,y-1)
    ∃ n : ℕ, 2≤n ∧
      (∀ j : ℕ, 0<j → j<n → 0<(orbit j).1 ∧ 0<(orbit j).2) ∧
      -(1+pairSin k)≤(orbit n).1 ∧ (orbit n).1≤1 ∧
      0<(orbit n).2 ∧ (orbit n).2≤k+1 ∧ k*(orbit n).1≤(orbit n).2 := by
  let c := pairCos k
  let s := pairSin k
  let v : Point := (k+x,y-1)
  let orbit := turnSteps c s v
  change ∃ n : ℕ, 2≤n ∧
      (∀ j : ℕ, 0<j → j<n → 0<(orbit j).1 ∧ 0<(orbit j).2) ∧
      -(1+s)≤(orbit n).1 ∧ (orbit n).1≤1 ∧
      0<(orbit n).2 ∧ (orbit n).2≤k+1 ∧ k*(orbit n).1≤(orbit n).2
  have kPos : 0<k := by linarith only [large]
  have sq : 1225≤k*k := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr large) (show 0≤k+35 by linarith only [large])]
  have denom := AcuteCapRates.denom_pos k
  have cPos : 0<c := div_pos (by linarith only [sq]) denom
  have sPos : 0<s := div_pos (by linarith only [large]) denom
  have ks : 1<k*s := by
    change 1<k*(2*k/(1+k*k))
    rw [←mul_div_assoc]
    exact (lt_div_iff₀ denom).mpr (by nlinarith only [sq])
  have relation : k*s-c=1 := by
    dsimp [c,s,pairCos,pairSin]
    field_simp [denom.ne']
    ring
  have yCap (i : ℕ) : (orbit i).2≤k+1 := by
    have norm := turns_preserve_squared_radius (pair_unit k) v i
    have low := (source_squared_radius_bounds large xLo xHi yLo yHi).2
    change dot v v≤(k+1)^2 at low
    have bound := norm.le.trans low
    change (orbit i).1*(orbit i).1+(orbit i).2*(orbit i).2≤(k+1)^2 at bound
    by_contra! big
    nlinarith only [bound,sq_nonneg (orbit i).1,
      mul_pos (sub_pos.mpr big) (show 0<(orbit i).2+(k+1) by linarith only [big,large])]
  obtain ⟨m, earlier, crossed, _, _, _⟩ := large_tilt_approach large xLo xHi yLo yHi
  change ∀ j≤m, 0<(orbit (j+1)).1 ∧ 0<(orbit (j+1)).2 at earlier
  change k≤k-(orbit (m+2)).1 at crossed
  let w := orbit (m+1)
  have wx : 0<w.1 := (earlier m le_rfl).1
  have wy : 0<w.2 := (earlier m le_rfl).2
  have yStep : 0<(orbit (m+2)).2 := add_pos (mul_pos sPos wx) (mul_pos cPos wy)
  have allPrevious (j : ℕ) (jPos : 0<j) (bound : j<m+2) :
      0<(orbit j).1 ∧ 0<(orbit j).2 := by
    obtain ⟨l,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt jPos)
    rw [eq] at bound ⊢
    exact earlier l (by omega)
  by_cases over : (orbit (m+2)).1 < -(1+s)
  · change c*w.1-s*w.2< -(1+s) at over
    have wBound : w.1≤1 := by
      have cap := mul_le_mul_of_nonneg_left (yCap (m+1)) sPos.le
      change s*w.2≤s*(k+1) at cap
      by_contra! bad
      have left := mul_lt_mul_of_pos_left bad cPos
      nlinarith only [left,cap,over,relation]
    have mPos : 0<m := by
      by_contra! zero
      have eq : m=0 := by omega
      change (orbit (m+1)).1≤1 at wBound
      rw [eq] at wBound
      have low := (first_pair_bounds large xLo xHi yLo yHi).1
      change k-2≤(orbit 1).1 at low
      linarith only [low,wBound,large]
    have side : k*w.1≤w.2 := by
      have scaled := mul_lt_mul_of_pos_right over kPos
      have shift := congrArg (fun z : ℝ => z*w.2) relation
      have cap := yCap (m+1)
      change w.2≤k+1 at cap
      by_contra! beyond
      nlinarith only [scaled,shift,cap,ks,mul_pos cPos (sub_pos.mpr beyond)]
    exact ⟨m+1,by omega,fun j hp hj => allPrevious j hp (by omega),
      (show -(1+s)≤w.1 by linarith only [wx,sPos]),wBound,wy,yCap _,side⟩
  · refine ⟨m+2,by omega,allPrevious,le_of_not_gt over,by linarith only [crossed],
      yStep,yCap _,?_⟩
    exact (mul_nonpos_of_nonneg_of_nonpos kPos.le (by linarith only [crossed])).trans yStep.le

#print axioms choose_apex_approach

end OMA.S_mo_286155.AdaptiveApex
