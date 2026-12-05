import AdaptiveApexRotation

namespace OMA.S_mo_286155.AdaptiveApex

open TrapezoidBase

noncomputable def centered (k : ℝ) (z : Point) : Point := (z.1+k,z.2-1)

private theorem near_image {m : Mirror} (line : base m 1) (z : Point) :
    ObtuseTwoGlue.image m z=(z.1,2-z.2) := by
  unfold ObtuseTwoGlue.image RaySegmentTest.toward
  rw [reflected_base line]
  apply Prod.ext <;> dsimp [advance]
  · ring
  · rw [line.1]
    ring

private theorem left_image_at_origin {m : Mirror} {k : ℝ}
    (line : side m (-k) 0) (z : Point) :
    ObtuseTwoGlue.image m z=AcuteCapRates.turn (-k) z.1 z.2 := by
  have form : ObtuseTwoGlue.image m z=reflected m z :=
    ObtuseTipProjectionPair.image_eq_reflected_of_support line z
  rw [form,←Prod.eta z]
  exact AcuteCapRates.reflection line z.1 z.2

/-- Backward unfolding across the left and near supports rotates the
virtual source around their intersection by the checked pair matrix. -/
theorem unfolded_pair {left near : Mirror} {k : ℝ}
    (leftLine : side left (-k) 0) (nearLine : base near 1) (z : Point) :
    centered k (ObtuseTwoGlue.image near (ObtuseTwoGlue.image left z))=
      turn (pairCos k) (pairSin k) (centered k z) := by
  rw [near_image nearLine,left_image_at_origin leftLine]
  have nonzero : 1+k*k≠0 := (AcuteCapRates.denom_pos k).ne'
  apply Prod.ext <;> dsimp [centered,turn,pairCos,pairSin,AcuteCapRates.turn,AcuteCapRates.kick] <;>
    field_simp [nonzero,neg_mul_neg] <;> ring

noncomputable def imagePairs (left near : Mirror) (z : Point) : ℕ → Point
  | 0 => z
  | n+1 => ObtuseTwoGlue.image near (ObtuseTwoGlue.image left (imagePairs left near z n))

theorem unfolded_pairs {left near : Mirror} {k : ℝ}
    (leftLine : side left (-k) 0) (nearLine : base near 1) (z : Point) (n : ℕ) :
    centered k (imagePairs left near z n)=
      turnSteps (pairCos k) (pairSin k) (centered k z) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [imagePairs,unfolded_pair leftLine nearLine,ih,turnSteps]

/-- The source reflected backwards through some number of pairs aims at
the apex with enough horizontal velocity to escape after an apex hit. -/
theorem some_unfolded_approach_reflects_outward {left near : Mirror} {k x y : ℝ}
    (leftLine : side left (-k) 0) (nearLine : base near 1) (large : 35≤k)
    (xLo : -y≤x) (xHi : x<y)
    (yLo : 0<y) (yHi : y<1) :
    ∃ n : ℕ, 2≤n ∧
      let aim := RaySegmentTest.toward (imagePairs left near (x,y) n) (0,0)
      |(reflected left aim).2|<(reflected left aim).1 := by
  obtain ⟨n, _, aMin, bPos, bMax, _⟩ := large_tilt_approach large xLo xHi yLo yHi
  let source := imagePairs left near (x,y) (n+2)
  let a := -source.1
  let b := source.2
  have equality : (source.1+k,source.2-1)=
      turnSteps (pairCos k) (pairSin k) (k+x,y-1) (n+2) := by
    simpa only [centered,Prod.fst,Prod.snd,add_comm x k,source] using
      unfolded_pairs leftLine nearLine (x,y) (n+2)
  rw [←equality] at aMin bPos bMax
  have good := outgoing_dominates leftLine large
    (show k-1≤a by dsimp [a] at ⊢; dsimp at aMin; linarith only [aMin])
    (show 0<b by dsimp [b] at ⊢; dsimp at bPos; linarith only [bPos])
    (show b≤k+2 by dsimp [b] at ⊢; dsimp at bMax; linarith only [bMax])
  refine ⟨n+2,by omega,?_⟩
  change |(reflected left (0-source.1,0-source.2)).2|<
    (reflected left (0-source.1,0-source.2)).1
  simpa only [zero_sub,a,b] using good

#print axioms unfolded_pairs
#print axioms some_unfolded_approach_reflects_outward

end OMA.S_mo_286155.AdaptiveApex
