import AdaptiveApexLargeChord
import AdaptiveApexUnfold

namespace OMA.S_mo_286155.AdaptiveApex

open TrapezoidBase

noncomputable def scalePoint (a : ℝ) (v : Point) : Point := (a*v.1,a*v.2)

noncomputable def flipHeight (v : Point) : Point := (v.1,-v.2)

noncomputable def foldVector (k : ℝ) (n : ℕ) (afterNear : Bool) (v : Point) : Point :=
  let w := turnSteps (pairCos k) (-pairSin k) v n
  if afterNear then flipHeight w else w

noncomputable def foldPoint (k : ℝ) (n : ℕ) (afterNear : Bool) (v : Point) : Point :=
  let w := foldVector k n afterNear v
  (w.1-k,w.2+1)

noncomputable def foldedRay (k : ℝ) (n : ℕ) (afterNear : Bool) (apex source : Point) (t : ℝ) : Ray :=
  ⟨foldPoint k n afterNear (blend apex source t),
    foldVector k n afterNear (RaySegmentTest.toward source apex)⟩

private theorem turnSteps_scale (c s : ℝ) (n : ℕ) (a : ℝ) (v : Point) :
    turnSteps c s (scalePoint a v) n=scalePoint a (turnSteps c s v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turnSteps,turnSteps,ih]
    apply Prod.ext <;> dsimp [turn,scalePoint] <;> ring

theorem turnSteps_advance (c s : ℝ) (n : ℕ) (u v : Point) (t : ℝ) :
    turnSteps c s (advance u v t) n=advance (turnSteps c s u n) (turnSteps c s v n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turnSteps,turnSteps,turnSteps,ih]
    apply Prod.ext <;> dsimp [turn,advance] <;> ring

theorem advance_foldedRay (k : ℝ) (n : ℕ) (h : Bool) (u v : Point) (a b : ℝ) :
    advance (foldedRay k n h u v b).origin (foldedRay k n h u v b).direction (b-a)=
      (foldedRay k n h u v a).origin := by
  have clock : blend u v a=advance (blend u v b) (RaySegmentTest.toward v u) (b-a) := by
    apply Prod.ext <;> dsimp [blend,advance,RaySegmentTest.toward] <;> ring
  change advance (foldPoint k n h (blend u v b))
    (foldVector k n h (RaySegmentTest.toward v u)) (b-a)=foldPoint k n h (blend u v a)
  rw [clock]
  simp only [foldPoint,foldVector,turnSteps_advance]
  cases h <;> simp [flipHeight,advance] <;> constructor <;> ring

private theorem inverse_unit (k : ℝ) :
    pairCos k*pairCos k+(-pairSin k)*(-pairSin k)=1 := by
  nlinarith only [pair_unit k]

private theorem undo_pairs (k : ℝ) (v : Point) (n : ℕ) :
    turnSteps (pairCos k) (-pairSin k) (turnSteps (pairCos k) (pairSin k) v n) n=v := by
  simpa only [neg_neg] using undo_turns (inverse_unit k) v n

theorem fold_scaled_near (k a : ℝ) (n : ℕ) (h : Bool) :
    foldPoint k n h (scalePoint a (turnSteps (pairCos k) (pairSin k) (1,0) n))=(a-k,1) := by
  unfold foldPoint foldVector
  rw [turnSteps_scale,undo_pairs k]
  cases h <;> simp [flipHeight,scalePoint]

theorem fold_scaled_left (k b : ℝ) (n : ℕ) :
    foldPoint k n true (scalePoint b (turnSteps (pairCos k) (pairSin k) (k,1) n))=
      (-k*(1-b),1-b) := by
  unfold foldPoint foldVector
  rw [turnSteps_scale,undo_pairs k]
  dsimp [flipHeight,scalePoint]
  apply Prod.ext <;> dsimp <;> ring

theorem fold_scaled_left_next (k b : ℝ) (n : ℕ) :
    foldPoint k (n+1) false (scalePoint b (turnSteps (pairCos k) (pairSin k) (k,1) n))=
      (-k*(1-b),1-b) := by
  have edge : turn (pairCos k) (pairSin k) (k,-1)=(k,1) := by
    apply Prod.ext <;> dsimp [turn,pairCos,pairSin] <;>
      field_simp [(AcuteCapRates.denom_pos k).ne'] <;> ring
  unfold foldPoint foldVector
  rw [←edge,turns_from_first,turnSteps_scale,undo_pairs k]
  dsimp [scalePoint]
  apply Prod.ext <;> dsimp <;> ring

theorem fold_near_reflection {m : Mirror} (line : base m 1) (k : ℝ) (n : ℕ) (v : Point) :
    reflected m (foldVector k n true v)=foldVector k n false v := by
  cases h : turnSteps (pairCos k) (-pairSin k) v n with
  | mk a b =>
    simp [foldVector,h,flipHeight,reflected_base line]

theorem fold_left_reflection {m : Mirror} {k : ℝ} (line : side m (-k) 0)
    (n : ℕ) (v : Point) :
    reflected m (foldVector k (n+1) false v)=foldVector k n true v := by
  let w := turnSteps (pairCos k) (-pairSin k) v n
  have inverse : reflected m (turn (pairCos k) (-pairSin k) w)=flipHeight w := by
    rw [←Prod.eta (turn (pairCos k) (-pairSin k) w),AcuteCapRates.reflection line]
    have den := (AcuteCapRates.denom_pos k).ne'
    apply Prod.ext <;>
      dsimp [AcuteCapRates.turn,AcuteCapRates.kick,flipHeight,turn,pairCos,pairSin] <;>
      field_simp [den,neg_mul_neg] <;> ring
  exact inverse

theorem fold_source {k x y : ℝ} (n : ℕ) :
    foldPoint k n false (turnSteps (pairCos k) (pairSin k) (k+x,y-1) n)=(x,y) := by
  unfold foldPoint foldVector
  rw [undo_pairs k]
  dsimp
  apply Prod.ext <;> dsimp <;> ring

#print axioms advance_foldedRay
#print axioms fold_left_reflection
#print axioms fold_source

end OMA.S_mo_286155.AdaptiveApex
