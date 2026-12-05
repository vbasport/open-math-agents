import AdaptiveApexFold

namespace OMA.S_mo_286155.AdaptiveApex

noncomputable def radialAmount (u v e : Point) : ℝ :=
  orientedArea u v/(orientedArea u e+orientedArea e v)

theorem area_scale_left (a : ℝ) (u v : Point) :
    orientedArea (scalePoint a u) v=a*orientedArea u v := by
  dsimp [orientedArea,scalePoint]
  ring

theorem area_scale_right (a : ℝ) (u v : Point) :
    orientedArea u (scalePoint a v)=a*orientedArea u v := by
  dsimp [orientedArea,scalePoint]
  ring

private theorem dot_scale (a : ℝ) (u : Point) :
    dot (scalePoint a u) (scalePoint a u)=a*a*dot u u := by
  dsimp [dot,scalePoint]
  ring

/-- Moving the target out along its radius increases every intermediate
radius by at most the same factor. -/
theorem radial_amount_scale {factor : ℝ} {u v e : Point} (large : 1≤factor)
    (uv : 0<orientedArea u v) (ue : 0<orientedArea u e) (ev : 0<orientedArea e v) :
    radialAmount u v e≤radialAmount (scalePoint factor u) v e ∧
      radialAmount (scalePoint factor u) v e≤factor*radialAmount u v e := by
  let a := orientedArea u e
  let b := orientedArea e v
  let d := orientedArea u v
  have factorPos : 0<factor := by linarith only [large]
  have old : 0<a+b := add_pos ue ev
  have new : 0<factor*a+b := add_pos (mul_pos factorPos ue) ev
  simp only [radialAmount,area_scale_left]
  change d/(a+b)≤factor*d/(factor*a+b) ∧ factor*d/(factor*a+b)≤factor*(d/(a+b))
  constructor
  · apply (div_le_div_iff₀ old new).mpr
    have nonnegative := mul_nonneg (sub_nonneg.mpr large) (mul_nonneg uv.le ev.le)
    nlinarith only [nonnegative]
  · rw [←mul_div_assoc]
    apply (div_le_div_iff₀ new old).mpr
    have nonnegative := mul_nonneg (sub_nonneg.mpr large) (mul_nonneg factorPos.le (mul_nonneg uv.le ue.le))
    nlinarith only [nonnegative]

private theorem finite_margin {n : ℕ} (a : ℕ → ℝ) (cap : ℝ)
    (room : ∀ i<n, 0<a i ∧ a i<cap) :
    ∃ δ>0, ∀ i<n, (1+δ)*a i<cap := by
  induction n with
  | zero =>
    exact ⟨1,one_pos,fun i impossible => False.elim (Nat.not_lt_zero i impossible)⟩
  | succ n ih =>
    obtain ⟨η,ηPos,earlier⟩ := ih (fun i h => room i (by omega))
    obtain ⟨lastPos,lastRoom⟩ := room n (by omega)
    let d := (cap-a n)/(2*a n)
    have dPos : 0<d := div_pos (sub_pos.mpr lastRoom) (by linarith only [lastPos])
    have atLast : (1+d)*a n<cap := by
      have identity : d*(2*a n)=cap-a n :=
        div_mul_cancel₀ _ (show 2*a n≠0 by positivity)
      nlinarith only [identity,lastRoom]
    refine ⟨min η d,lt_min ηPos dPos,?_⟩
    intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
    · subst i
      exact (mul_le_mul_of_nonneg_right (add_le_add (le_rfl : (1:ℝ)≤1) (min_le_right η d)) lastPos.le).trans_lt atLast
    · exact (mul_le_mul_of_nonneg_right (add_le_add (le_rfl : (1:ℝ)≤1) (min_le_left η d))
        (room i hi).1.le).trans_lt (earlier i lt)

theorem scale_crossing_bounds {k x : ℝ} {A z : Point} {n : ℕ}
    (floorPos : 0<nearRadiusFloor k x) (capPos : 0<k-1/3)
    (sector : CrossingSector k A z n) (landings : CrossingBounds k x A z n) :
    ∃ δ>0, ∀ factor, 1≤factor → factor<1+δ → CrossingBounds k x (scalePoint factor A) z n := by
  let C := turnSteps (pairCos k) (pairSin k) (1,0)
  let P := turnSteps (pairCos k) (pairSin k) (k,1)
  let CAmount (i : ℕ) := radialAmount A z (C i)
  let PAmount (i : ℕ) := radialAmount A z (P i)
  obtain ⟨az,angles⟩ := sector
  have unit := pair_unit k
  have normC (i : ℕ) : dot (C i) (C i)=1 :=
    (turns_preserve_squared_radius unit (1,0) i).trans (by norm_num [dot])
  have normP (i : ℕ) : dot (P i) (P i)=k*k+1 :=
    (turns_preserve_squared_radius unit (k,1) i).trans (by simp [dot])
  have cRoom (i : ℕ) (hi : i<n) : nearRadiusFloor k x<CAmount i ∧ CAmount i<k-1/3 := by
    obtain ⟨aC,Cz,_,_,_,_⟩ := angles i hi
    obtain ⟨_,_,positive,point⟩ := radial_crossing az aC Cz
    change 0<CAmount i at positive
    change blend A z (crossingParameter A z (C i))=scalePoint (CAmount i) (C i) at point
    have lo := (landings i hi).2.2.2.2.2.2.1
    have hi' := (landings i hi).2.2.2.2.2.2.2.1
    change (nearRadiusFloor k x)^2<dot (blend A z (crossingParameter A z (C i)))
      (blend A z (crossingParameter A z (C i))) at lo
    change dot (blend A z (crossingParameter A z (C i)))
      (blend A z (crossingParameter A z (C i)))<(k-1/3)^2 at hi'
    rw [point,dot_scale,normC,mul_one] at lo hi'
    constructor
    · by_contra! short
      nlinarith only [lo,mul_nonneg (sub_nonneg.mpr short) (add_nonneg floorPos.le positive.le)]
    · by_contra! high
      nlinarith only [hi',mul_nonneg (sub_nonneg.mpr high) (add_nonneg positive.le capPos.le)]
  have pRoom (i : ℕ) (hi : i<n) : 0<PAmount i ∧ PAmount i<1 := by
    obtain ⟨_,_,aP,Pz,_,_⟩ := angles i hi
    obtain ⟨_,_,positive,point⟩ := radial_crossing az aP Pz
    change 0<PAmount i at positive
    change blend A z (crossingParameter A z (P i))=scalePoint (PAmount i) (P i) at point
    have high := (landings i hi).2.2.2.2.2.2.2.2
    change dot (blend A z (crossingParameter A z (P i)))
      (blend A z (crossingParameter A z (P i)))<k*k+1 at high
    rw [point,dot_scale,normP] at high
    refine ⟨positive,?_⟩
    by_contra! large
    have many : 0≤PAmount i*PAmount i-1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr large) (show 0≤PAmount i+1 by linarith only [positive])]
    nlinarith only [high,mul_nonneg many (show 0≤k*k+1 by nlinarith only [sq_nonneg k])]
  obtain ⟨η,ηPos,withinC⟩ := finite_margin CAmount (k-1/3)
    (fun i hi => ⟨floorPos.trans (cRoom i hi).1,(cRoom i hi).2⟩)
  obtain ⟨ε,εPos,withinP⟩ := finite_margin PAmount 1 pRoom
  let δ := min η ε
  refine ⟨δ,lt_min ηPos εPos,?_⟩
  intro factor factorLo factorHi
  let a := scalePoint factor A
  have factorPos : 0<factor := by linarith only [factorLo]
  have av : 0<orientedArea a z := by rw [show orientedArea a z=factor*orientedArea A z from area_scale_left factor A z]; exact mul_pos factorPos az
  have newAngle {e : Point} (old : 0<orientedArea A e) : 0<orientedArea a e := by
    change 0<orientedArea (scalePoint factor A) e
    rw [area_scale_left]
    exact mul_pos factorPos old
  intro i hi
  obtain ⟨aC,Cz,aP,Pz,cp,pc⟩ := angles i hi
  obtain ⟨tPos,_,caPos,caEq⟩ := radial_crossing av (newAngle aC) Cz
  obtain ⟨_,wHi,paPos,paEq⟩ := radial_crossing av (newAngle aP) Pz
  have cCompare := radial_amount_scale factorLo az aC Cz
  have pCompare := radial_amount_scale factorLo az aP Pz
  change CAmount i≤radialAmount a z (C i) ∧ radialAmount a z (C i)≤factor*CAmount i at cCompare
  change PAmount i≤radialAmount a z (P i) ∧ radialAmount a z (P i)≤factor*PAmount i at pCompare
  let ca := radialAmount a z (C i)
  let pa := radialAmount a z (P i)
  change 0<ca at caPos
  change 0<pa at paPos
  have cLow : nearRadiusFloor k x<ca := (cRoom i hi).1.trans_le cCompare.1
  have cHigh : ca<k-1/3 := cCompare.2.trans_lt
    ((mul_le_mul_of_nonneg_right (factorHi.le.trans (add_le_add (le_rfl : (1:ℝ)≤1) (min_le_left η ε)))
      (floorPos.trans (cRoom i hi).1).le).trans_lt (withinC i hi))
  have pHigh : pa<1 := pCompare.2.trans_lt
    ((mul_le_mul_of_nonneg_right (factorHi.le.trans (add_le_add (le_rfl : (1:ℝ)≤1) (min_le_right η ε)))
      (pRoom i hi).1.le).trans_lt (withinP i hi))
  have caSquare : dot (blend a z (crossingParameter a z (C i)))
      (blend a z (crossingParameter a z (C i)))=ca*ca := by
    rw [show blend a z (crossingParameter a z (C i))=scalePoint ca (C i) from caEq,dot_scale,normC,mul_one]
  have paSquare : dot (blend a z (crossingParameter a z (P i)))
      (blend a z (crossingParameter a z (P i)))=pa*pa*(k*k+1) := by
    rw [show blend a z (crossingParameter a z (P i))=scalePoint pa (P i) from paEq,dot_scale,normP]
  refine ⟨tPos,radial_crossing_order av cp (newAngle aC) Cz (newAngle aP) Pz,wHi,?_,
    ⟨ca,caPos,caEq⟩,⟨pa,paPos,paEq⟩,?_,?_,?_⟩
  · intro next
    obtain ⟨aD,Dz,_,_,_,_⟩ := angles (i+1) next
    exact radial_crossing_order av pc (newAngle aP) Pz (newAngle aD) Dz
  · rw [caSquare]
    nlinarith only [mul_pos (sub_pos.mpr cLow) (add_pos caPos floorPos)]
  · rw [caSquare]
    nlinarith only [mul_pos (sub_pos.mpr cHigh) (add_pos capPos caPos)]
  · rw [paSquare]
    have unitGap : 0<1-pa*pa := by
      nlinarith only [mul_pos (sub_pos.mpr pHigh) (show 0<1+pa by linarith only [paPos])]
    nlinarith only [mul_pos unitGap (show 0<k*k+1 by nlinarith only [sq_nonneg k])]

#print axioms radial_amount_scale
#print axioms scale_crossing_bounds

end OMA.S_mo_286155.AdaptiveApex
