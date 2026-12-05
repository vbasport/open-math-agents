import AdaptiveApexEdgeOrder

namespace OMA.S_mo_286155.AdaptiveApex

private noncomputable def quarterFrame (z : Point) : Point := (z.2,-z.1)

private theorem quarter_frame_turns (c s : ℝ) (z : Point) (n : ℕ) :
    turnSteps c s (quarterFrame z) n = quarterFrame (turnSteps c s z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turnSteps,turnSteps,ih]
    apply Prod.ext <;> simp [turn,quarterFrame] <;> ring

private theorem coordinate_bounds {z : Point} {r : ℝ} (rPos : 0≤r)
    (radius : dot z z≤r*r) : -r≤z.1 ∧ z.1≤r ∧ -r≤z.2 ∧ z.2≤r := by
  change z.1*z.1+z.2*z.2≤r*r at radius
  refine ⟨?_,?_,?_,?_⟩ <;> by_contra! out
  · have product := mul_pos (show 0 < -z.1-r by linarith only [out])
      (show 0 < -z.1+r by linarith only [out,rPos])
    nlinarith only [radius,product,sq_nonneg z.2]
  · have product := mul_pos (sub_pos.mpr out) (show 0 < z.1+r by linarith only [out,rPos])
    nlinarith only [radius,product,sq_nonneg z.2]
  · have product := mul_pos (show 0 < -z.2-r by linarith only [out])
      (show 0 < -z.2+r by linarith only [out,rPos])
    nlinarith only [radius,product,sq_nonneg z.1]
  · have product := mul_pos (sub_pos.mpr out) (show 0 < z.2+r by linarith only [out,rPos])
    nlinarith only [radius,product,sq_nonneg z.1]

private theorem wide_source_radius {k x y : ℝ} (large : 24≤k)
    (xLo : -1≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1) :
    (k+x)^2≤dot (k+x,y-1) (k+x,y-1) ∧
      dot (k+x,y-1) (k+x,y-1)≤(k+6)*(k+6) := by
  change (k+x)^2≤(k+x)*(k+x)+(y-1)*(y-1) ∧
    (k+x)*(k+x)+(y-1)*(y-1)≤(k+6)*(k+6)
  have kPos : 0≤k := by linarith only [large]
  have high := mul_le_mul_of_nonneg_left (show 3/10≤6-x by linarith only [xHi])
    (show 0≤2*k+x+6 by linarith only [large,xLo])
  have ySq := mul_nonneg (show 0≤1-y by linarith only [yHi])
    (show 0≤y by linarith only [yLo])
  exact ⟨by nlinarith only [sq_nonneg (y-1)],by nlinarith only [high,ySq,yLo,large,xLo]⟩

/-- Select a reflection count just before the unfolded source approaches
the negative horizontal axis. The intermediate copies remain strictly
above the apex ray, and the final copy retains a vertical margin. -/
theorem near_half_turn_approach_of_radius {k x y phase : ℝ} (large : 24≤k)
    (sector : k+6≤k*phase) (phaseHi : phase≤9*k/50)
    (xLo : -1≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1)
    (radial : (19*k/20)^2+(phase+14/5)^2≤(k+x)^2) :
    let orbit := turnSteps (pairCos k) (pairSin k) (k+x,y-1)
    ∃ n : ℕ, 2≤n ∧
      (∀ j, 0<j → j≤n → 0<(orbit j).2 ∧ 0<orientedArea (k,-1) (orbit j)) ∧
      -(k+6)≤(orbit n).1 ∧ (orbit n).1≤-19*k/20 ∧
      phase+3/20≤(orbit n).2 ∧ (orbit n).2≤phase+14/5 := by
  dsimp only
  let c := pairCos k
  let s := pairSin k
  let v : Point := (k+x,y-1)
  let R := k+6
  let U := turnSteps c s v
  have kPos : 0<k := by linarith only [large]
  have phaseLo : 1≤phase := by
    apply le_of_mul_le_mul_left _ kPos
    linarith only [sector]
  have rPos : 0≤R := by dsimp [R]; linarith only [large]
  have den := AcuteCapRates.denom_pos k
  have largeProduct := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have unit : c*c+s*s=1 := pair_unit k
  have cPos : 0<c := div_pos (by nlinarith only [largeProduct,large]) den
  have cLe : c≤1 := (div_le_iff₀ den).mpr (by linarith)
  have sPos : 0<s := div_pos (by linarith only [kPos]) den
  have sk : 199/100≤s*k := by
    dsimp [s,pairSin]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ den).mpr (by nlinarith only [largeProduct,large])
  have sHi : s≤1/12 := (div_le_iff₀ den).mpr (by nlinarith only [largeProduct])
  have stepBound : ((1-c)+s)*R≤53/20 := by
    have formula : ((1-c)+s)*R=(2+2*k)*(k+6)/(1+k*k) := by
      dsimp [c,s,R,pairCos,pairSin]
      field_simp [den.ne']
      ring
    rw [formula]
    exact (div_le_iff₀ den).mpr (by nlinarith only [largeProduct,large])
  have overshootBound : s*R≤3 := by
    nlinarith only [stepBound,mul_nonneg (sub_nonneg.mpr cLe) rPos]
  obtain ⟨normLo,normHi⟩ := wide_source_radius large xLo xHi yLo yHi
  have norms (n : ℕ) : (k+x)^2≤dot (U n) (U n) ∧ dot (U n) (U n)≤R*R := by
    rw [turns_preserve_squared_radius unit v n]
    exact ⟨normLo,normHi⟩
  have coords (n : ℕ) := coordinate_bounds rPos (norms n).2
  have firstX : 0<(U 1).1 := by
    change 0<c*(k+x)-s*(y-1)
    exact sub_pos_of_lt ((mul_neg_of_pos_of_neg sPos (sub_neg.mpr yHi)).trans
      (mul_pos cPos (by linarith only [large,xLo])))
  have firstY : 0<(U 1).2 := by
    change 0<s*(k+x)+c*(y-1)
    have hold := mul_le_mul_of_nonpos_right cLe (sub_nonpos.mpr yHi.le)
    have low := mul_le_mul_of_nonneg_left xLo sPos.le
    nlinarith only [hold,sk,low,sHi,yLo]
  obtain ⟨m,before,xCross,yCross,overshoot⟩ :=
    first_quarter_turn cPos sPos unit firstX firstY rPos (norms 1).2
  have copyFirst (j : ℕ) : turnSteps c s (U 1) j=U (j+1) :=
    turns_from_first c s v j
  simp only [copyFirst] at before xCross yCross overshoot
  let start := m+2
  have qx : (U start).1≤0 := xCross
  have qy : 0<(U start).2 := yCross
  have qfloor : k/2<(U start).2 := by
    have xfloor : -3≤(U start).1 := by linarith only [overshoot,overshootBound]
    have xSq := mul_nonneg (show 0≤3+(U start).1 by linarith only [xfloor])
      (show 0≤3-(U start).1 by linarith only [qx])
    have norm := (norms start).1
    change (k+x)^2≤(U start).1*(U start).1+(U start).2*(U start).2 at norm
    by_contra! tooLow
    have ySq := mul_nonneg (sub_nonneg.mpr tooLow) (show 0≤k/2+(U start).2 by linarith only [kPos,qy])
    have source := mul_nonneg (show 0≤x+1 by linarith only [xLo])
      (show 0≤2*k+x-1 by linarith only [large,xLo])
    nlinarith only [norm,xSq,ySq,largeProduct,large,source]
  let begin := start+1
  have bx : (U begin).1<0 := by
    change c*(U start).1-s*(U start).2<0
    exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos cPos.le qx).trans_lt (mul_pos sPos qy))
  have loss (j : ℕ) : (U j).2-53/20≤(U (j+1)).2 := by
    change (U j).2-53/20≤s*(U j).1+c*(U j).2
    have low := mul_le_mul_of_nonneg_left (coords j).1 sPos.le
    have high := mul_le_mul_of_nonneg_left (coords j).2.2.2 (sub_nonneg.mpr cLe)
    nlinarith only [low,high,stepBound]
  have byHigh : phase+14/5<(U begin).2 := by
    linarith only [qfloor,loss start,large,phaseHi]
  have byPos : 0<(U begin).2 := by linarith only [byHigh,phaseLo]
  let W := quarterFrame (U begin)
  have wX : 0<W.1 := byPos
  have wY : 0<W.2 := neg_pos.mpr bx
  have wNorm : dot W W≤R*R := by
    simpa [W,quarterFrame,dot,add_comm] using (norms begin).2
  obtain ⟨l,_,crossed,_,_⟩ := first_quarter_turn cPos sPos unit wX wY rPos wNorm
  have W_steps (i : ℕ) : turnSteps c s W i=quarterFrame (U (begin+i)) := by
    rw [quarter_frame_turns, turns_add]
  have hit : ∃ i : ℕ, (U (begin+i)).2≤phase+14/5 := by
    refine ⟨l+1,?_⟩
    rw [W_steps] at crossed
    exact crossed.trans (by linarith only [kPos,phaseLo])
  let i := Nat.find hit
  have finalHigh : (U (begin+i)).2≤phase+14/5 := Nat.find_spec hit
  have interim {j : ℕ} (h : j<i) : phase+14/5<(U (begin+j)).2 :=
    lt_of_not_ge (Nat.find_min hit h)
  have iPos : 0<i := by
    by_contra! impossible
    have zero : i=0 := by omega
    rw [zero,Nat.add_zero] at finalHigh
    exact (not_le_of_gt byHigh) finalHigh
  have finalFloor : phase+3/20≤(U (begin+i)).2 := by
    have pred := interim (show i-1<i by omega)
    have carry := loss (begin+(i-1))
    rw [show begin+(i-1)+1=begin+i by omega] at carry
    linarith only [pred,carry,large]
  have secondX (j : ℕ) (h : j≤i) : (U (begin+j)).1<0 := by
    induction j with
    | zero => simpa using bx
    | succ j ih =>
      have oldX := ih (by omega)
      have oldY : 0<(U (begin+j)).2 := by
        linarith only [interim (show j<i by omega),phaseLo]
      rw [Nat.add_succ]
      change c*(U (begin+j)).1-s*(U (begin+j)).2<0
      exact sub_neg.mpr ((mul_neg_of_pos_of_neg cPos oldX).trans (mul_pos sPos oldY))
  let n := begin+i
  have finalX : (U n).1≤-19*k/20 := by
    have neg := secondX i le_rfl
    have norm := (norms n).1
    change (k+x)^2≤(U n).1*(U n).1+(U n).2*(U n).2 at norm
    by_contra! tooFar
    have xSq := mul_neg_of_pos_of_neg (show 0<(U n).1+19*k/20 by linarith only [tooFar])
      (show (U n).1-19*k/20<0 by linarith only [neg,kPos])
    have cap : (U n).2≤phase+14/5 := finalHigh
    have ySq := mul_nonneg (sub_nonneg.mpr cap)
      (show 0≤phase+14/5+(U n).2 by linarith only [finalFloor,phaseLo])
    nlinarith only [norm,xSq,ySq,radial]
  change ∃ n : ℕ, 2≤n ∧
      (∀ j, 0<j → j≤n → 0<(U j).2 ∧ 0<orientedArea (k,-1) (U j)) ∧
      -R≤(U n).1 ∧ (U n).1≤-19*k/20 ∧ phase+3/20≤(U n).2 ∧ (U n).2≤phase+14/5
  refine ⟨n,by dsimp [n,begin,start]; omega,?_,(coords n).1,finalX,finalFloor,finalHigh⟩
  intro j jPos jLe
  by_cases early : j<start
  · have positive := before (j-1) (by dsimp [start] at early; omega)
    rw [show j-1+1=j by omega] at positive
    exact ⟨positive.2,by simpa [orientedArea] using add_pos (mul_pos kPos positive.2) positive.1⟩
  have above : phase+3/20≤(U j).2 := by
    by_cases same : j=start
    · rw [same]
      linarith only [qfloor,phaseHi,large]
    have jEq : begin+(j-begin)=j := by dsimp [begin]; omega
    have bound : j-begin≤i := by dsimp [n] at jLe; omega
    rcases eq_or_lt_of_le bound with last|earlier
    · rw [←jEq,last]
      exact finalFloor
    · rw [←jEq]
      linarith only [interim earlier]
  have margin := mul_le_mul_of_nonneg_left above kPos.le
  refine ⟨by linarith only [above,phaseLo],?_⟩
  simp only [orientedArea,neg_mul,one_mul,sub_neg_eq_add]
  dsimp [R] at coords
  have strict := mul_pos kPos (by norm_num : 0<(3/20:ℝ))
  nlinarith only [margin,(coords j).1,sector,strict]

theorem near_half_turn_radius_of_narrow_source {k x phase : ℝ} (large : 24≤k)
    (sector : k+6≤k*phase) (phaseHi : phase≤9*k/50) (xLo : -(1/16)≤x) :
    (19*k/20)^2+(phase+14/5)^2≤(k+x)^2 := by
  have kPos : 0<k := by linarith only [large]
  have phasePos : 0≤phase := by
    apply le_of_mul_le_mul_left _ kPos
    linarith only [sector,large]
  have cap : phase+14/5≤3*k/10 := by linarith only [phaseHi,large]
  have phaseSq := mul_nonneg (sub_nonneg.mpr cap)
    (show 0≤3*k/10+(phase+14/5) by linarith only [phasePos,kPos])
  have srcSq := mul_nonneg (show 0≤x+1/16 by linarith only [xLo])
    (show 0≤2*k+x-1/16 by linarith only [xLo,large])
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  nlinarith only [phaseSq,srcSq,growth,large]

theorem near_half_turn_approach_in_sector {k x y phase : ℝ} (large : 24≤k)
    (sector : k+6≤k*phase) (phaseHi : phase≤9*k/50)
    (xLo : -(1/16)≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1) :
    let orbit := turnSteps (pairCos k) (pairSin k) (k+x,y-1)
    ∃ n : ℕ, 2≤n ∧
      (∀ j, 0<j → j≤n → 0<(orbit j).2 ∧ 0<orientedArea (k,-1) (orbit j)) ∧
      -(k+6)≤(orbit n).1 ∧ (orbit n).1≤-19*k/20 ∧
      phase+3/20≤(orbit n).2 ∧ (orbit n).2≤phase+14/5 := by
  exact near_half_turn_approach_of_radius large sector phaseHi
    (by linarith only [xLo]) xHi yLo yHi
    (near_half_turn_radius_of_narrow_source large sector phaseHi xLo)

theorem near_half_turn_approach_at_phase {k x y phase : ℝ} (large : 24≤k)
    (phaseLo : 4≤phase) (phaseHi : phase≤9*k/50)
    (xLo : 0≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1) :
    let orbit := turnSteps (pairCos k) (pairSin k) (k+x,y-1)
    ∃ n : ℕ, 2≤n ∧
      (∀ j, 0<j → j≤n → 0<(orbit j).2 ∧ 0<orientedArea (k,-1) (orbit j)) ∧
      -(k+6)≤(orbit n).1 ∧ (orbit n).1≤-19*k/20 ∧
      phase+3/20≤(orbit n).2 ∧ (orbit n).2≤phase+14/5 := by
  have bound := mul_le_mul_of_nonneg_left phaseLo (show 0≤k by linarith only [large])
  exact near_half_turn_approach_in_sector large (by linarith only [bound,large])
    phaseHi (by linarith only [xLo]) xHi yLo yHi

theorem near_half_turn_approach {k x y : ℝ} (large : 24≤k)
    (xLo : 0≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1) :
    let orbit := turnSteps (pairCos k) (pairSin k) (k+x,y-1)
    ∃ n : ℕ, 2≤n ∧
      (∀ j, 0<j → j≤n → 0<(orbit j).2 ∧ 0<orientedArea (k,-1) (orbit j)) ∧
      -(k+6)≤(orbit n).1 ∧ (orbit n).1≤-19*k/20 ∧
      9*k/50+3/20≤(orbit n).2 ∧ (orbit n).2≤9*k/50+14/5 :=
  near_half_turn_approach_at_phase large (by linarith only [large]) le_rfl xLo xHi yLo yHi

#print axioms near_half_turn_approach_of_radius
#print axioms near_half_turn_radius_of_narrow_source
#print axioms near_half_turn_approach_in_sector
#print axioms near_half_turn_approach_at_phase
#print axioms near_half_turn_approach

end OMA.S_mo_286155.AdaptiveApex
