import AdaptiveApexCrossing
import AdaptiveApexAimSelection

namespace OMA.S_mo_286155.AdaptiveApex

private theorem area_turn {c s : ℝ} (unit : c*c+s*s=1) (u v : Point) :
    orientedArea (turn c s u) (turn c s v)=orientedArea u v := by
  calc
    _ = (c*c+s*s)*orientedArea u v := by dsimp [turn,orientedArea]; ring
    _ = _ := by rw [unit,one_mul]

theorem area_turns {c s : ℝ} (unit : c*c+s*s=1) (u v : Point) (n : ℕ) :
    orientedArea (turnSteps c s u n) (turnSteps c s v n)=orientedArea u v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turnSteps,turnSteps,area_turn unit,ih]

theorem turns_add (c s : ℝ) (v : Point) (a b : ℕ) :
    turnSteps c s (turnSteps c s v a) b=turnSteps c s v (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    change turn c s (turnSteps c s (turnSteps c s v a) b)=turn c s (turnSteps c s v (a+b))
    rw [ih]

/-- The positive side of a line is closed under taking intermediate
rays of an oriented angle of width less than a half turn. -/
theorem area_between {a u v edge : Point}
    (uv : 0<orientedArea u v)
    (ue : 0<orientedArea u edge) (ev : 0<orientedArea edge v)
    (au : 0<orientedArea a u) (av : 0<orientedArea a v) : 0<orientedArea a edge := by
  have area :
      orientedArea a edge*orientedArea u v=
        orientedArea a u*orientedArea edge v+orientedArea a v*orientedArea u edge := by
    dsimp [orientedArea]
    ring
  exact pos_of_mul_pos_left (area.symm ▸ add_pos (mul_pos au ev) (mul_pos av ue)) uv.le

theorem pair_identities (k : ℝ) :
    k*pairSin k-pairCos k=1 ∧ k*pairCos k+pairSin k=k := by
  have den := (AcuteCapRates.denom_pos k).ne'
  constructor <;> unfold pairCos pairSin <;> field_simp [den] <;> ring

/-- Read in reverse from the apex, the near and left boundary rays alternate.
Every one lies strictly between the target and the unfolded source. -/
theorem large_tilt_edge_sector {k x y : ℝ} (large : 35≤k)
    (xLo : -y≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1) :
    let c := pairCos k
    let s := pairSin k
    let A : Point := (k,-1)
    let U := turnSteps c s (k+x,y-1)
    let C := turnSteps c s (1,0)
    let P := turnSteps c s (k,1)
    ∃ n : ℕ, 2≤n ∧ 0<orientedArea A (U n) ∧
      (U n).1≤1 ∧ 0<(U n).2 ∧ (U n).2≤k+1 ∧
      -(1+s)≤(U n).1 ∧ k*(U n).1≤(U n).2 ∧
      (∀ i<n,
        0<orientedArea A (C i) ∧ 0<orientedArea (C i) (U n) ∧
        0<orientedArea A (P i) ∧ 0<orientedArea (P i) (U n) ∧
        0<orientedArea (C i) (P i) ∧ 0<orientedArea (P i) (C (i+1))) := by
  dsimp only
  let c := pairCos k
  let s := pairSin k
  let v : Point := (k+x,y-1)
  let A : Point := (k,-1)
  let U := turnSteps c s v
  let C := turnSteps c s (1,0)
  let P := turnSteps c s (k,1)
  change ∃ n : ℕ, 2≤n ∧ 0<orientedArea A (U n) ∧
      (U n).1≤1 ∧ 0<(U n).2 ∧ (U n).2≤k+1 ∧
      -(1+s)≤(U n).1 ∧ k*(U n).1≤(U n).2 ∧
      (∀ i<n,
        0<orientedArea A (C i) ∧ 0<orientedArea (C i) (U n) ∧
        0<orientedArea A (P i) ∧ 0<orientedArea (P i) (U n) ∧
        0<orientedArea (C i) (P i) ∧ 0<orientedArea (P i) (C (i+1)))
  have unit : c*c+s*s=1 := pair_unit k
  have kPos : 0<k := by linarith only [large]
  have kSq : 3<k*k := by
    nlinarith only [mul_nonneg kPos.le (sub_nonneg.mpr large),large]
  have den : 0<1+k*k := AcuteCapRates.denom_pos k
  have cPos : 0<c := div_pos (by linarith only [kSq]) den
  have sPos : 0<s := div_pos (by linarith only [kPos]) den
  obtain ⟨firstID, secondID⟩ := pair_identities k
  change k*s-c=1 at firstID
  change k*c+s=k at secondID
  have lastCoeff : 0<k*c-s := by
    have formula : k*c-s=k*(k*k-3)/(1+k*k) := by
      dsimp [c,s,pairCos,pairSin]
      field_simp [den.ne']
      ring
    rw [formula]
    exact div_pos (mul_pos kPos (sub_pos.mpr kSq)) den
  have yPos : 0<y := by linarith only [yLo]
  have startX : 0<v.1 := by dsimp [v]; linarith only [large,xLo,yHi]
  have startY : v.2<0 := by dsimp [v]; linarith only [yHi]
  have startArea : 0<v.1+k*v.2 := by
    change 0<k+x+k*(y-1)
    nlinarith only [xLo,mul_pos (show 0<k-1 by linarith only [large]) yPos]
  have firstC : 0<orientedArea v (1,0) := by
    dsimp [orientedArea]
    linarith only [startY]
  have firstP : 0<orientedArea v (k,1) := by
    change 0<(k+x)*1-(y-1)*k
    nlinarith only [startX,mul_neg_of_neg_of_pos startY kPos]
  have secondP {j : ℕ} (positive : 0<(U j).1+k*(U j).2) :
      0<orientedArea (k,1) (U (j+1)) := by
    change 0<k*(s*(U j).1+c*(U j).2)-1*(c*(U j).1-s*(U j).2)
    nlinarith only [positive,congrArg (fun z : ℝ => z*(U j).1) firstID,
      congrArg (fun z : ℝ => z*(U j).2) secondID]
  obtain ⟨n, two, before, xLoFinal, xHiFinal, lastY, yHiFinal, finalDot⟩ :=
    choose_apex_approach large xLo xHi yLo yHi
  change ∀ j : ℕ, 0<j → j<n → 0<(U j).1 ∧ 0<(U j).2 at before
  have lastArea : 0<orientedArea A (U n) := by
    have prior := before (n-1) (by omega) (by omega)
    have split : n-1+1=n := by omega
    rw [←split]
    change 0<k*(s*(U (n-1)).1+c*(U (n-1)).2)-
      (-1)*(c*(U (n-1)).1-s*(U (n-1)).2)
    have positive := add_pos (mul_pos (add_pos (mul_pos kPos sPos) cPos) prior.1)
      (mul_pos lastCoeff prior.2)
    nlinarith only [positive]
  have areas (j : ℕ) (hj : j≤n) : 0<orientedArea A (U j) := by
    rcases eq_or_lt_of_le hj with eq|lt
    · simpa only [eq] using lastArea
    cases j with
    | zero =>
      change 0<k*v.2-(-1)*v.1
      linarith only [startArea]
    | succ j =>
      have h := before (j+1) (by omega) lt
      change 0<k*(U (j+1)).2-(-1)*(U (j+1)).1
      linarith only [h.1,mul_pos kPos h.2]
  have Y (j : ℕ) (pos : 0<j) (hj : j≤n) : 0<(U j).2 := by
    rcases eq_or_lt_of_le hj with eq|lt
    · simpa only [eq] using lastY
    exact (before j pos lt).2
  have prevSum (j : ℕ) (hj : j<n) : 0<(U j).1+k*(U j).2 := by
    cases j with
    | zero => exact startArea
    | succ j =>
      have h := before (j+1) (by omega) hj
      exact add_pos h.1 (mul_pos kPos h.2)
  have firstStep : 0<orientedArea v (U 1) := by
    change 0<v.1*(s*v.1+c*v.2)-v.2*(c*v.1-s*v.2)
    have nonnegative : 0≤s*(v.2*v.2) := mul_nonneg sPos.le (mul_self_nonneg _)
    nlinarith only [mul_pos sPos (mul_pos startX startX),nonnegative]
  have firstNext : 0<orientedArea (1,0) (U 1) := by
    change 0<1*(U 1).2-0*(U 1).1
    simpa using (before 1 (by omega) (by omega)).2
  have basis {edge : Point} (ve : 0<orientedArea v edge) (ev : 0<orientedArea edge (U 1))
      {i : ℕ} (hi : i<n) : 0<orientedArea A (turnSteps c s edge i) := by
    have nextEq : turnSteps c s (U 1) i=U (i+1) := by
      simpa only [U, Nat.add_comm 1 i] using turns_add c s v 1 i
    apply area_between (u:=U i) (v:=U (i+1))
    · rw [←nextEq,area_turns unit]; exact firstStep
    · exact (area_turns unit v edge i).symm ▸ ve
    · rw [←nextEq,area_turns unit]; exact ev
    · exact areas i hi.le
    · exact areas (i+1) (by omega)
  refine ⟨n,two,lastArea,xHiFinal,lastY,yHiFinal,xLoFinal,finalDot,?_⟩
  intro i hi
  have jPos : 0<n-i := by omega
  have finalEq : turnSteps c s (U (n-i)) i=U n := by
    simpa only [U,show n-i+i=n by omega] using turns_add c s v (n-i) i
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt jPos)
  have leftArea : 0<orientedArea (k,1) (U (n-i)) := by
    rw [eq]
    exact secondP (prevSum j (by omega))
  have nearArea : 0<orientedArea (1,0) (U (n-i)) := by
    have y := Y (n-i) jPos (by omega)
    simpa [orientedArea] using y
  refine ⟨basis firstC firstNext hi,?_,basis firstP (secondP startArea) hi,?_,?_,?_⟩
  · dsimp only [C]
    rw [←finalEq,area_turns unit]; exact nearArea
  · dsimp only [P]
    rw [←finalEq,area_turns unit]; exact leftArea
  · dsimp only [C,P]
    rw [area_turns unit]
    norm_num [orientedArea]
  · have nextEq : turnSteps c s (turn c s (1,0)) i=C (i+1) := turns_from_first c s (1,0) i
    rw [←nextEq]
    dsimp only [P]
    rw [area_turns unit]
    change 0<k*(s*1+c*0)-1*(c*1-s*0)
    linarith only [firstID]

#print axioms large_tilt_edge_sector

end OMA.S_mo_286155.AdaptiveApex
