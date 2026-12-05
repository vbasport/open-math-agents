import AdaptiveApexLandings

namespace OMA.S_mo_286155.AdaptiveApex

theorem undo_turn {c s : ℝ} (unit : c*c+s*s=1) (v : Point) :
    turn c s (turn c (-s) v)=v := by
  apply Prod.ext
  · change c*(c*v.1-(-s)*v.2)-s*((-s)*v.1+c*v.2)=v.1
    nlinarith only [congrArg (fun z : ℝ => z*v.1) unit]
  · change s*(c*v.1-(-s)*v.2)+c*((-s)*v.1+c*v.2)=v.2
    nlinarith only [congrArg (fun z : ℝ => z*v.2) unit]

theorem undo_turns {c s : ℝ} (unit : c*c+s*s=1) (v : Point) (n : ℕ) :
    turnSteps c s (turnSteps c (-s) v n) n=v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [←turns_from_first c (-s) v n]
    change turn c s (turnSteps c s (turnSteps c (-s) (turn c (-s) v) n) n)=v
    rw [ih,undo_turn unit]

theorem dot_turns {c s : ℝ} (unit : c*c+s*s=1) (u v : Point) (n : ℕ) :
    dot (turnSteps c s u n) (turnSteps c s v n)=dot u v := by
  have step (a b : Point) : dot (turn c s a) (turn c s b)=dot a b := by
    calc
      _ = (c*c+s*s)*dot a b := by dsimp [turn,dot]; ring
      _ = _ := by rw [unit,one_mul]
  induction n with
  | zero => rfl
  | succ n ih => rw [turnSteps,turnSteps,step,ih]

theorem first_pair_bounds {k x y : ℝ} (large : 35≤k)
    (xLo : -y≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1) :
    let w := turn (pairCos k) (pairSin k) (k+x,y-1)
    k-2≤w.1 ∧ w.1≤k+x+3/50 ∧ y+93/100≤w.2 ∧ w.2≤3 := by
  let c := pairCos k
  let s := pairSin k
  let w := turn c s (k+x,y-1)
  change k-2≤w.1 ∧ w.1≤k+x+3/50 ∧ y+93/100≤w.2 ∧ w.2≤3
  have kPos : 0<k := by linarith only [large]
  have sq : 1225≤k*k := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr large) (show 0≤k+35 by linarith only [large])]
  have den := AcuteCapRates.denom_pos k
  have cLo : 0≤c := (le_div_iff₀ den).mpr (by nlinarith only [sq])
  have cHi : c≤1 := (div_le_iff₀ den).mpr (by linarith)
  have sLo : 0≤s := div_nonneg (by linarith only [large]) den.le
  have sHi : s≤3/50 := (div_le_iff₀ den).mpr (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr large) kPos.le])
  have cTimes : k-3/50≤c*k := by
    change k-3/50≤((k*k-1)/(1+k*k))*k
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ den).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr large) kPos.le]
  have sTimes : 999/500≤s*k ∧ s*k≤2 := by
    change 999/500≤(2*k/(1+k*k))*k ∧ (2*k/(1+k*k))*k≤2
    rw [div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ den).mpr (by nlinarith only [sq]),(div_le_iff₀ den).mpr (by linarith)⟩
  have rise : 0≤1-y := by linarith only [yHi]
  have xCap : x≤1 := (xHi.trans yHi).le
  have xMin : -1≤x := by linarith only [xLo,yHi]
  have cxLo : -1≤c*x := by
    have h := mul_le_mul_of_nonneg_left xMin cLo
    nlinarith only [cHi,h]
  have cxHi := mul_le_mul_of_nonneg_right cHi (show 0≤k+x by linarith only [large,xLo,yHi])
  have fallHi := (mul_le_mul_of_nonneg_right sHi rise).trans
    (mul_le_mul_of_nonneg_left (show 1-y≤1 by linarith only [yLo]) (by norm_num))
  have fallNonneg := mul_nonneg sLo rise
  have cyLo := mul_le_mul_of_nonpos_right cHi (show y-1≤0 by linarith only [rise])
  have cyHi := mul_nonpos_of_nonneg_of_nonpos cLo (show y-1≤0 by linarith only [rise])
  have sxBound := (mul_le_mul_of_nonneg_left xCap sLo).trans
    (by simpa only [mul_one] using sHi)
  have sxMin : -(3:ℝ)/50≤s*x := by
    have h := mul_le_mul_of_nonneg_left xMin sLo
    nlinarith only [h,sHi]
  change k-2≤c*(k+x)-s*(y-1) ∧ c*(k+x)-s*(y-1)≤k+x+3/50 ∧
    y+93/100≤s*(k+x)+c*(y-1) ∧ s*(k+x)+c*(y-1)≤3
  exact ⟨by nlinarith only [cTimes,cxLo,fallNonneg],
    by nlinarith only [cxHi,fallHi],
    by nlinarith only [sTimes.1,sxMin,cyLo],
    by nlinarith only [sTimes.2,sxBound,cyHi]⟩

/-- The inverse-rotated apex is low and well left of the first near edge. -/
theorem first_pair_target_bounds {k : ℝ} {apex src : Point}
    (large : 35≤k) (norm : dot apex apex=k*k+1) (against : dot apex src≤0)
    (ordered : 0<orientedArea apex src)
    (srcX : k-2≤src.1) (srcY : 0<src.2) (srcYMax : src.2≤3) :
    apex.1≤4 ∧ -(k+1)≤apex.2 ∧ apex.2≤0 := by
  have apexY : -(k+1)≤apex.2 := by
    by_contra! low
    dsimp [dot] at norm
    nlinarith only [norm,sq_nonneg apex.1,
      mul_pos (sub_pos.mpr low) (show 0< -apex.2+(k+1) by linarith only [low,large]),large]
  have srcPos : 0<src.1 := by linarith only [large,srcX]
  have apexDown : apex.2≤0 := by
    by_contra! up
    have area := mul_pos up srcPos
    dsimp [orientedArea] at ordered
    have apexPos := pos_of_mul_pos_left (show 0<apex.1*src.2 by linarith only [area,ordered]) srcY.le
    dsimp [dot] at against
    linarith only [against,mul_pos apexPos srcPos,mul_pos up srcY]
  refine ⟨?_,apexY,apexDown⟩
  by_contra! big
  have xTerm : 4*(k-2)<apex.1*src.1 := by
    nlinarith only [mul_pos (sub_pos.mpr big) srcPos,
      mul_le_mul_of_nonneg_left srcX (by norm_num : (0:ℝ)≤4)]
  have yTerm : -(k+1)*3≤apex.2*src.2 :=
    (mul_le_mul_of_nonpos_left srcYMax (show -(k+1)≤0 by linarith only [large])).trans
      (mul_le_mul_of_nonneg_right apexY srcY.le)
  dsimp [dot] at against
  nlinarith only [xTerm,yTerm,against,large]

#print axioms undo_turns
#print axioms first_pair_bounds
#print axioms first_pair_target_bounds

end OMA.S_mo_286155.AdaptiveApex
