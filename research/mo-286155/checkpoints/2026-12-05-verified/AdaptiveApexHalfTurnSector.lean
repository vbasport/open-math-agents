import AdaptiveApexLargeChord
import AdaptiveApexHalfTurn

namespace OMA.S_mo_286155.AdaptiveApex

/-- An orbit staying within the apex half-plane crosses the near and left
rays in alternating order in the unfolded frame. -/
theorem sector_of_orbit_in_wedge {k x y : ℝ} {n : ℕ}
    (large : 24≤k) (west : 0<x+k*y) (yHi : y<1) (two : 2≤n)
    (positive : ∀ j, 0<j → j≤n →
      let U := turnSteps (pairCos k) (pairSin k) (k+x,y-1)
      0<(U j).2 ∧ 0<orientedArea (k,-1) (U j)) :
    CrossingSector k (k,-1) (turnSteps (pairCos k) (pairSin k) (k+x,y-1) n) n := by
  let c := pairCos k
  let s := pairSin k
  let v : Point := (k+x,y-1)
  let A : Point := (k,-1)
  let U := turnSteps c s v
  let C := turnSteps c s (1,0)
  let P := turnSteps c s (k,1)
  have unit : c*c+s*s=1 := pair_unit k
  have kPos : 0<k := by linarith only [large]
  have kSq : 1<k*k := by
    nlinarith only [mul_nonneg kPos.le (sub_nonneg.mpr large),large]
  have den : 0<1+k*k := AcuteCapRates.denom_pos k
  have cPos : 0<c := div_pos (by linarith only [kSq]) den
  have sPos : 0<s := div_pos (by linarith only [kPos]) den
  obtain ⟨firstID, secondID⟩ := pair_identities k
  change k*s-c=1 at firstID
  change k*c+s=k at secondID
  have startX : 0<v.1 := by
    dsimp [v]
    linarith only [west,mul_lt_mul_of_pos_left yHi kPos]
  have startY : v.2<0 := by dsimp [v]; linarith only [yHi]
  have startArea : 0<v.1+k*v.2 := by
    change 0<k+x+k*(y-1)
    nlinarith only [west]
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
  have lastArea : 0<orientedArea A (U n) := (positive n (by omega) le_rfl).2
  have areas (j : ℕ) (hj : j≤n) : 0<orientedArea A (U j) := by
    cases j with
    | zero =>
      change 0<k*v.2-(-1)*v.1
      linarith only [startArea]
    | succ j => exact (positive (j+1) (by omega) hj).2
  have prevSum (j : ℕ) (hj : j<n) : 0<(U j).1+k*(U j).2 := by
    have area := areas j hj.le
    dsimp only [A,orientedArea] at area
    linarith only [area]
  have firstStep : 0<orientedArea v (U 1) := by
    change 0<v.1*(s*v.1+c*v.2)-v.2*(c*v.1-s*v.2)
    have nonnegative : 0≤s*(v.2*v.2) := mul_nonneg sPos.le (mul_self_nonneg _)
    nlinarith only [mul_pos sPos (mul_pos startX startX),nonnegative]
  have firstNext : 0<orientedArea (1,0) (U 1) := by
    change 0<1*(U 1).2-0*(U 1).1
    simpa using (positive 1 (by omega) (by omega)).1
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
  refine ⟨lastArea,?_⟩
  intro i hi
  have jPos : 0<n-i := by omega
  have finalEq : turnSteps c s (U (n-i)) i=U n := by
    simpa only [U,show n-i+i=n by omega] using turns_add c s v (n-i) i
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt jPos)
  have leftArea : 0<orientedArea (k,1) (U (n-i)) := by
    rw [eq]
    exact secondP (prevSum j (by omega))
  have nearArea : 0<orientedArea (1,0) (U (n-i)) := by
    have y := (positive (n-i) jPos (by omega)).1
    simpa [orientedArea] using y
  refine ⟨basis firstC firstNext hi,?_,basis firstP (secondP startArea) hi,?_,?_,?_⟩
  · change 0<orientedArea (C i) (U n)
    dsimp only [C]
    rw [←finalEq,area_turns unit]; exact nearArea
  · change 0<orientedArea (P i) (U n)
    dsimp only [P]
    rw [←finalEq,area_turns unit]; exact leftArea
  · change 0<orientedArea (C i) (P i)
    dsimp only [C,P]
    rw [area_turns unit]
    norm_num [orientedArea]
  · have nextEq : turnSteps c s (turn c s (1,0)) i=C (i+1) := turns_from_first c s (1,0) i
    change 0<orientedArea (P i) (C (i+1))
    rw [←nextEq]
    dsimp only [P]
    rw [area_turns unit]
    change 0<k*(s*1+c*0)-1*(c*1-s*0)
    linarith only [firstID]

theorem sector_of_positive_orbit {k x y : ℝ} {n : ℕ}
    (large : 24≤k) (xLo : 0≤x) (yLo : 0<y) (yHi : y<1) (two : 2≤n)
    (positive : ∀ j, 0<j → j≤n →
      let U := turnSteps (pairCos k) (pairSin k) (k+x,y-1)
      0<(U j).2 ∧ 0<orientedArea (k,-1) (U j)) :
    CrossingSector k (k,-1) (turnSteps (pairCos k) (pairSin k) (k+x,y-1) n) n := by
  have h := mul_pos (show 0<k by linarith only [large]) yLo
  exact sector_of_orbit_in_wedge large (by linarith only [xLo,h]) yHi two positive

#print axioms sector_of_orbit_in_wedge
#print axioms sector_of_positive_orbit

end OMA.S_mo_286155.AdaptiveApex
