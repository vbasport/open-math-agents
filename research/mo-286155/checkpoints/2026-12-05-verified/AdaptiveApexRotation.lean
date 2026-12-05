import AdaptiveApexChord

namespace OMA.S_mo_286155.AdaptiveApex


noncomputable def turn (c s : ℝ) (v : Point) : Point :=
  (c*v.1-s*v.2,s*v.1+c*v.2)

noncomputable def turnSteps (c s : ℝ) (v : Point) : ℕ → Point
  | 0 => v
  | n+1 => turn c s (turnSteps c s v n)

theorem turn_preserves_squared_radius {c s : ℝ} (unit : c*c+s*s=1) (v : Point) :
    dot (turn c s v) (turn c s v)=dot v v := by
  calc
    _ = (c*c+s*s)*dot v v := by dsimp [turn,dot]; ring
    _ = _ := by rw [unit,one_mul]

theorem turns_preserve_squared_radius {c s : ℝ} (unit : c*c+s*s=1) (v : Point) (n : ℕ) :
    dot (turnSteps c s v n) (turnSteps c s v n)=dot v v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turnSteps,turn_preserves_squared_radius unit,ih]

/-- A planar rotation with positive sine and cosine leaves the first quadrant after
finitely many steps. At its first exit, the vertical coordinate remains positive
and the horizontal overshoot is bounded by the sine times the radius. -/
theorem first_quarter_turn {c s R : ℝ} {v : Point}
    (cPos : 0<c) (sPos : 0<s) (unit : c*c+s*s=1)
    (vX : 0<v.1) (vY : 0<v.2) (rPos : 0≤R) (radius : dot v v≤R*R) :
    ∃ n : ℕ,
      (∀ j≤n, 0<(turnSteps c s v j).1 ∧ 0<(turnSteps c s v j).2) ∧
      (turnSteps c s v (n+1)).1≤0 ∧
      0<(turnSteps c s v (n+1)).2 ∧
      -(s*R)≤(turnSteps c s v (n+1)).1 := by
  have cLe : c≤1 := by
    by_contra! tooLarge
    nlinarith only [unit,sq_nonneg s,mul_pos (sub_pos.mpr tooLarge) (show 0<c+1 by linarith)]
  have nextY {w : Point} (x : 0<w.1) (y : 0<w.2) : 0<(turn c s w).2 :=
    add_pos (mul_pos sPos x) (mul_pos cPos y)
  have decrease {w : Point} (x : 0<w.1) (y : 0<w.2) :
      (turn c s w).1+s*w.2≤w.1 := by
    change c*w.1-s*w.2+s*w.2≤w.1
    nlinarith only [mul_le_mul_of_nonneg_right cLe x.le]
  have increase {w : Point} (x : 0<w.1) (y : 0<w.2) (nextX : 0<(turn c s w).1) :
      w.2≤(turn c s w).2 := by
    let z := turn c s w
    have zY : 0<z.2 := nextY x y
    have lower : z.1≤w.1 := by
      linarith only [decrease x y, mul_pos sPos y]
    have xSq : z.1*z.1≤w.1*w.1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lower) (add_nonneg x.le nextX.le)]
    have same := turn_preserves_squared_radius unit w
    change dot z z=dot w w at same
    by_contra! wrong
    have desc := mul_pos (sub_pos.mpr wrong) (add_pos y zY)
    dsimp [dot] at same
    nlinarith only [same,desc,xSq]
  have ends : ∃ n : ℕ, (turnSteps c s v n).1≤0 := by
    by_contra! always
    have bounds (n : ℕ) :
        v.2≤(turnSteps c s v n).2 ∧ (turnSteps c s v n).1+(n:ℝ)*(s*v.2)≤v.1 := by
      induction n with
      | zero => simp [turnSteps]
      | succ n ih =>
        have y : 0<(turnSteps c s v n).2 := vY.trans_le ih.1
        have rise := increase (always n) y (always (n+1))
        have fall := decrease (always n) y
        have rate := mul_le_mul_of_nonneg_left ih.1 sPos.le
        refine ⟨ih.1.trans rise,?_⟩
        rw [Nat.cast_succ]
        change (turn c s (turnSteps c s v n)).1+((n:ℝ)+1)*(s*v.2)≤v.1
        nlinarith only [fall,rate,ih.2]
    obtain ⟨n,large⟩ := exists_nat_gt (v.1/(s*v.2))
    have clash := (div_lt_iff₀ (mul_pos sPos vY)).mp large
    linarith only [(bounds n).2,always n,clash]
  let first := Nat.find ends
  have crossed : (turnSteps c s v first).1≤0 := Nat.find_spec ends
  have earlier {j : ℕ} (jLt : j<first) : 0<(turnSteps c s v j).1 :=
    lt_of_not_ge (Nat.find_min ends jLt)
  have firstPos : 0<first := by
    by_contra! zero
    have h : first=0 := by omega
    rw [h,turnSteps] at crossed
    exact (not_le_of_gt vX) crossed
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt firstPos)
  rw [hn] at crossed earlier
  have previous (j : ℕ) (hj : j≤n) :
      0<(turnSteps c s v j).1 ∧ 0<(turnSteps c s v j).2 := by
    induction j with
    | zero => exact ⟨vX,vY⟩
    | succ j ih =>
      have last := ih (by omega)
      exact ⟨earlier (by omega),nextY last.1 last.2⟩
  let w := turnSteps c s v n
  have wy : 0<w.2 := (previous n le_rfl).2
  have wx : 0<w.1 := (previous n le_rfl).1
  have wNorm := (turns_preserve_squared_radius unit v n).le.trans radius
  change w.1*w.1+w.2*w.2≤R*R at wNorm
  have cap : w.2≤R := by
    by_contra! wrong
    nlinarith only [wNorm,sq_nonneg w.1,mul_pos (sub_pos.mpr wrong) (add_pos_of_pos_of_nonneg wy rPos)]
  refine ⟨n,previous,crossed,nextY wx wy,?_⟩
  change -(s*R)≤c*w.1-s*w.2
  linarith only [mul_le_mul_of_nonneg_left cap sPos.le,mul_pos cPos wx]

noncomputable def pairCos (k : ℝ) : ℝ := (k*k-1)/(1+k*k)

noncomputable def pairSin (k : ℝ) : ℝ := 2*k/(1+k*k)

theorem pair_unit (k : ℝ) : pairCos k*pairCos k+pairSin k*pairSin k=1 := by
  have denom : 0<1+k*k := by nlinarith only [sq_nonneg k]
  unfold pairCos pairSin
  field_simp [denom.ne']
  ring

theorem source_squared_radius_bounds {k x y : ℝ} (large : 35≤k)
    (xLo : -y≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1) :
    (k+min x 0)^2≤dot (k+x,y-1) (k+x,y-1) ∧
      dot (k+x,y-1) (k+x,y-1)≤(k+1)^2 := by
  have minimum : -1≤min x 0 := le_min (by linarith only [xLo,yHi]) (by norm_num)
  have horizontalLow := mul_nonneg (sub_nonneg.mpr (min_le_left x 0))
    (show 0≤(k+x)+(k+min x 0) by linarith only [large,xLo,yHi,minimum])
  have horizontalHigh := mul_nonneg (sub_nonneg.mpr xHi.le)
    (show 0≤(k+y)+(k+x) by linarith only [large,xLo,yLo])
  have headroom := mul_nonneg (sub_nonneg.mpr yHi.le)
    (show 0≤2*(k+y) by linarith only [large,yLo])
  dsimp [dot]
  constructor
  · nlinarith only [horizontalLow,sq_nonneg (y-1)]
  · nlinarith only [horizontalHigh,headroom]

theorem turns_from_first (c s : ℝ) (v : Point) (j : ℕ) :
    turnSteps c s (turn c s v) j=turnSteps c s v (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change turn c s (turnSteps c s (turn c s v) j)=turn c s (turnSteps c s v (j+1))
    rw [ih]

/-- For the unfolded source, there is a first reflection pair completing a
quarter turn. Its coordinates give the approach margins at the apex. -/
theorem large_tilt_approach {k x y : ℝ} (large : 35≤k)
    (xLo : -y≤x) (xHi : x<y)
    (yLo : 0<y) (yHi : y<1) :
    let v : Point := (k+x,y-1)
    let orbit := turnSteps (pairCos k) (pairSin k) v
    ∃ n : ℕ, (∀ j≤n, 0<(orbit (j+1)).1 ∧ 0<(orbit (j+1)).2) ∧
      k≤k-(orbit (n+2)).1 ∧ 0<1+(orbit (n+2)).2 ∧
      1+(orbit (n+2)).2≤k+2 ∧
      -(pairSin k*(k+1))≤(orbit (n+2)).1 := by
  dsimp only
  let v : Point := (k+x,y-1)
  let c := pairCos k
  let s := pairSin k
  let w := turn c s v
  let R := (k+1)
  change ∃ n : ℕ, (∀ j≤n, 0<(turnSteps c s v (j+1)).1 ∧ 0<(turnSteps c s v (j+1)).2) ∧
    k≤k-(turnSteps c s v (n+2)).1 ∧ 0<1+(turnSteps c s v (n+2)).2 ∧
    1+(turnSteps c s v (n+2)).2≤k+2 ∧ -(s*R)≤(turnSteps c s v (n+2)).1
  have kPos : 0<k := by linarith only [large]
  have square : 1<k*k := by
    nlinarith only [mul_nonneg kPos.le (sub_nonneg.mpr large),large]
  have denom : 0<1+k*k := by linarith only [square]
  have cPos : 0<c := div_pos (sub_pos.mpr square) denom
  have sPos : 0<s := div_pos (by linarith only [kPos]) denom
  have cLe : c≤1 := (div_le_iff₀ denom).mpr (by nlinarith)
  have sk : 999/500≤s*k := by
    change 999/500≤(2*k/(1+k*k))*k
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ denom).mpr
    nlinarith only [mul_nonneg kPos.le (sub_nonneg.mpr large),large]
  have sMax : s≤3/50 := (div_le_iff₀ denom).mpr
    (by nlinarith only [mul_nonneg kPos.le (sub_nonneg.mpr large)])
  have vX : 0<v.1 := by dsimp [v]; linarith only [large,xLo,yHi]
  have vY : v.2<0 := by dsimp [v]; linarith only [yHi]
  have wX : 0<w.1 := sub_pos.mpr ((mul_neg_of_pos_of_neg sPos vY).trans (mul_pos cPos vX))
  have wY : 0<w.2 := by
    have h := mul_le_mul_of_nonneg_left (show -1≤x by linarith only [xLo,yHi]) sPos.le
    have useful := mul_le_mul_of_nonpos_right cLe vY.le
    change 0<s*(k+x)+c*(y-1)
    have lower : y-1≤c*(y-1) := by simpa only [one_mul,v] using useful
    nlinarith only [h,lower,yLo,sk,sMax]
  have Rnonneg : 0≤R := by dsimp [R]; linarith only [large]
  have Rnorm : dot v v≤R*R := by
    simpa [v,R,pow_two] using (source_squared_radius_bounds large xLo xHi yLo yHi).2
  have norm : dot w w≤R*R := (turn_preserves_squared_radius (pair_unit k) v).le.trans Rnorm
  obtain ⟨n, before, crossed, above, overshoot⟩ :=
    first_quarter_turn cPos sPos (pair_unit k) wX wY Rnonneg norm
  simp only [w,turns_from_first] at before crossed above overshoot
  let stop := turnSteps c s v (n+2)
  change stop.1≤0 at crossed
  change 0<stop.2 at above
  change -(s*R)≤stop.1 at overshoot
  have cap : stop.2≤R := by
    have last := (turns_preserve_squared_radius (pair_unit k) v (n+2)).le.trans Rnorm
    change stop.1*stop.1+stop.2*stop.2≤R*R at last
    by_contra! wrong
    nlinarith only [last,sq_nonneg stop.1,mul_pos (sub_pos.mpr wrong)
      (add_pos_of_pos_of_nonneg above Rnonneg)]
  change stop.2≤k+1 at cap
  exact ⟨n,before,by linarith only [crossed],by linarith only [above],
    by linarith only [cap],overshoot⟩

#print axioms first_quarter_turn
#print axioms large_tilt_approach

end OMA.S_mo_286155.AdaptiveApex
