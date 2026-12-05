import ObtuseRightExtentCertificate

namespace OMA.S_mo_286155.ObtuseDirectApexEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseRightExtentCertificate

/-- A ray aimed from inside the wedge at the apex reflects there.
If the reflected direction lies on or beyond the right support, and
both horizontal segments lie strictly inside that support, the ray escapes. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (yPos : 0<y) (below : y<H) (levels : H<K)
    (left : p*y<x) (right : x<q*y) (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0)∈(ms P).closedSegment)
    (interior : ∀ z, z∈(ms C).closedSegment ∨ z∈(ms D).closedSegment → sideValue q z<0)
    (outward : 0≤sideValue q (reflected (ms P) (-x,-y))) :
    EscapesWithReflectingTips ms ⟨(x,y),(-x,-y)⟩ := by
  let r : Ray := ⟨(x,y),(-x,-y)⟩
  let w := reflected (ms P) r.direction
  have reaches : advance r.origin r.direction 1=(0,0) := by
    dsimp [r,advance]
    ring_nf
  have pRate : sideValue p r.direction≠0 := by
    dsimp [r,sideValue]
    linarith
  have first : ClosedFirst ms r P 1 := by
    refine ⟨⟨zero_lt_one,reaches.symm ▸ apex,transverse_to_tilt pLine pRate⟩,?_⟩
    intro i s early hit
    let z := advance r.origin r.direction s
    have pSide : sideValue p z=(1-s)*(x-p*y) := by dsimp [z,r,sideValue,advance]; ring
    have qSide : sideValue q z=(1-s)*(x-q*y) := by dsimp [z,r,sideValue,advance]; ring
    have low : z.2<y := by
      change y+s*(-y)<y
      nlinarith only [mul_pos hit.1 yPos]
    rcases complete i with rfl | rfl | rfl | rfl
    · exact (mul_pos (sub_pos.mpr early) (sub_pos.mpr left)).ne'
        (pSide.symm.trans (side_at_closed_point pLine hit.2.1))
    · exact (mul_neg_of_pos_of_neg (sub_pos.mpr early) (sub_neg.mpr right)).ne
        (qSide.symm.trans (side_at_closed_point qLine hit.2.1))
    · exact (low.trans below).ne (level_at_closed_point nearLine hit.2.1)
    · exact (low.trans (below.trans levels)).ne (level_at_closed_point farLine hit.2.1)
  have after : afterHit r (ms P) 1=(⟨(0,0),w⟩ : Ray) := by
    change (⟨advance r.origin r.direction 1,w⟩ : Ray)=_
    rw [reaches]
  have moving : w≠(0,0) := by
    intro stopped
    have twice := MirrorWordUnfold.mirror_involution (ms P) r.direction
    change reflected (ms P) w=r.direction at twice
    rw [stopped] at twice
    have vZero : reflected (ms P) ((0,0) : Point)=(0,0) := by simp [reflected,dot]
    have yZero := congrArg Prod.snd (vZero.symm.trans twice)
    change 0 = -y at yZero
    linarith
  have tiltClear {m : Mirror} {s a : ℝ} (line : side m s 0) :
      ¬ClosedContact (⟨(0,0),w⟩ : Ray) m a := by
    intro hit
    obtain ⟨candidate,_,_⟩ := (contact_iff line rfl rfl).mp hit
    have crossing := candidate.2.1
    have scale : sideValue s (advance (0,0) w a)=a*sideValue s w := by
      dsimp [sideValue,advance]; ring
    rw [show sideValue s (advance (0,0) w a)=a*sideValue s w from scale] at crossing
    exact (mul_ne_zero hit.1.ne' candidate.2.2) crossing
  have tail : EscapesWithReflectingTips ms (afterHit r (ms P) 1) := by
    rw [after]
    refine ⟨[],_,.nil _,moving,?_⟩
    intro i a hit
    have qSide : 0≤sideValue q (advance (0,0) w a) := by
      have scale : sideValue q (advance (0,0) w a)=a*sideValue q w := by
        dsimp [sideValue,advance]; ring
      rw [scale]
      exact mul_nonneg hit.1.le outward
    rcases complete i with rfl | rfl | rfl | rfl
    · exact tiltClear pLine hit
    · exact tiltClear qLine hit
    · exact (not_lt_of_ge qSide) (interior _ (Or.inl hit.2.1))
    · exact (not_lt_of_ge qSide) (interior _ (Or.inr hit.2.1))
  exact ObtuseDirectTipEscape.reflect_and_escape first tail

/-- A polynomial test on the source position gives the condition for
the one-reflection escape, independently of the four segment lengths. -/
theorem outward_of_source_inequality {m : Mirror} {p q x y : ℝ}
    (line : side m p 0)
    (condition : 0≤(1-p*p+2*p*q)*x+(-2*p-q*(p*p-1))*y) :
    0≤sideValue q (reflected m (-x,-y)) := by
  obtain ⟨horizontal,vertical⟩ := ObtuseDirectTipEscape.reflection_coordinates line (-x,-y)
  apply nonneg_of_mul_nonneg_right _ (show 0<1+p*p by linarith only [mul_self_nonneg p])
  rw [mul_comm]
  unfold sideValue
  calc
    ((reflected m (-x,-y)).1-q*(reflected m (-x,-y)).2)*(1+p*p) =
        (reflected m (-x,-y)).1*(1+p*p)-q*((reflected m (-x,-y)).2*(1+p*p)) := by ring
    _ = (1-p*p+2*p*q)*x+(-2*p-q*(p*p-1))*y := by
      rw [horizontal,vertical]
      dsimp only [Prod.fst,Prod.snd]
      ring
    _ ≥ 0 := condition

#print axioms escape
#print axioms outward_of_source_inequality

end OMA.S_mo_286155.ObtuseDirectApexEscape
