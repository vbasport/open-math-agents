import VerifiedReflectingExpandedHeight

namespace OMA.S_mo_286155.ObtuseRightExtentCertificate

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseDirectTipEscape ReflectingBranchCertificate

/-- A transverse positive-time contact with the supporting line. -/
def RightCandidate (q : ℝ) (r : Ray) (t : ℝ) : Prop :=
  0<t ∧ sideValue q (advance r.origin r.direction t)=0 ∧ sideValue q r.direction≠0

private theorem height_range {m : Mirror} {z : Point} (mem : z∈m.closedSegment) :
    min m.startPoint.2 m.endPoint.2≤z.2 ∧ z.2≤max m.startPoint.2 m.endPoint.2 := by
  obtain ⟨s,lo,hi,same⟩ := mem
  have y : z.2=(1-s)*m.startPoint.2+s*m.endPoint.2 := by
    rw [same]
    dsimp [advance,Mirror.tangent]
    ring
  have rem : 0≤1-s := sub_nonneg.mpr hi
  constructor
  · have a := mul_le_mul_of_nonneg_left (min_le_left m.startPoint.2 m.endPoint.2) rem
    have b := mul_le_mul_of_nonneg_left (min_le_right m.startPoint.2 m.endPoint.2) lo
    nlinarith only [y,a,b]
  · have a := mul_le_mul_of_nonneg_left (le_max_left m.startPoint.2 m.endPoint.2) rem
    have b := mul_le_mul_of_nonneg_left (le_max_right m.startPoint.2 m.endPoint.2) lo
    nlinarith only [y,a,b]

/-- The endpoint heights determine which supporting-line contacts reflect. -/
theorem contact_iff {m : Mirror} {q L U : ℝ} {r : Ray} {t : ℝ}
    (line : side m q 0) (low : min m.startPoint.2 m.endPoint.2=L)
    (high : max m.startPoint.2 m.endPoint.2=U) :
    ClosedContact r m t ↔ RightCandidate q r t ∧
      L≤(advance r.origin r.direction t).2 ∧ (advance r.origin r.direction t).2≤U := by
  constructor
  · intro hit
    have rate : sideValue q r.direction≠0 := by
      intro zero
      apply hit.2.2
      have tangent : m.tangent.1=q*m.tangent.2 := by
        dsimp [Mirror.tangent]
        rw [line.1,line.2]
        ring
      calc
        _ = sideValue q r.direction*m.tangent.2 := by
          unfold Mirror.sideRate sideValue
          rw [tangent]
          ring
        _ = 0 := by rw [zero,zero_mul]
    obtain ⟨under,over⟩ := height_range hit.2.1
    exact ⟨⟨hit.1,side_at_closed_point line hit.2.1,rate⟩,low ▸ under,high ▸ over⟩
  · rintro ⟨⟨pos,onLine,rate⟩,lower,upper⟩
    let z := advance r.origin r.direction t
    have represented : z=(q*z.2,z.2) := Prod.ext (sub_eq_zero.mp onLine) rfl
    refine ⟨pos,?_,transverse_to_tilt line rate⟩
    change z∈m.closedSegment
    rw [represented]
    exact tilted_closed line (low.symm ▸ lower) (high.symm ▸ upper)

/-- The endpoint tests needed for a fixed word to persist across a cell of
right-mirror spans. The reference trajectory fixes the full ray states. -/
inductive ExtentTrace {N : ℕ} (ref : Fin N → Mirror) (Q : Fin N) (q : ℝ) (cell : Set (ℝ × ℝ)) :
    List (Fin N) → Ray → Ray → Prop
  | nil (r) : ExtentTrace ref Q q cell [] r r
  | hit {i : Fin N} {t : ℝ} {w : List (Fin N)} {r a : Ray}
      (first : ClosedFirst ref r i t)
      (keep : i=Q → ∀ bounds∈cell, (advance r.origin r.direction t).2∈Set.Icc bounds.1 bounds.2)
      (earlier : ∀ s<t, RightCandidate q r s →
        ∀ bounds∈cell, (advance r.origin r.direction s).2∉Set.Icc bounds.1 bounds.2)
      (tail : ExtentTrace ref Q q cell w (afterHit r (ref i) t) a) :
      ExtentTrace ref Q q cell (i::w) r a

/-- A certificate transfers an actual prefix to every endpoint pair in its cell. -/
theorem ExtentTrace.transfer {N : ℕ} {ref ms : Fin N → Mirror} {Q : Fin N}
    {q L U : ℝ} {cell : Set (ℝ × ℝ)} {w : List (Fin N)} {r a : Ray}
    (path : ExtentTrace ref Q q cell w r a) (within : (L,U)∈cell)
    (fixed : ∀ i, i≠Q → ms i=ref i) (refLine : side (ref Q) q 0)
    (line : side (ms Q) q 0) (low : min (ms Q).startPoint.2 (ms Q).endPoint.2=L)
    (high : max (ms Q).startPoint.2 (ms Q).endPoint.2=U) : ClosedFollows ms w r a := by
  induction path with
  | nil r => exact .nil r
  | @hit i t w r a first keep earlier tail ih =>
    have preserved : ClosedContact r (ms i) t := by
      by_cases selected : i=Q
      · subst i
        have before := (contact_iff refLine rfl rfl).mp first.1
        exact (contact_iff line low high).mpr ⟨before.1,keep rfl (L,U) within⟩
      · rw [fixed i selected]
        exact first.1
    have firstNew : ClosedFirst ms r i t := by
      refine ⟨preserved,?_⟩
      intro j s early hit
      by_cases onRight : j=Q
      · subst j
        obtain ⟨can,span⟩ := (contact_iff line low high).mp hit
        exact earlier s early can (L,U) within span
      · exact first.2 j s early (fixed j onRight ▸ hit)
    have same : afterHit r (ms i) t=afterHit r (ref i) t := by
      by_cases selected : i=Q
      · subst i
        dsimp [afterHit]
        rw [AcuteCapRates.reflection line,AcuteCapRates.reflection refLine]
      · rw [fixed i selected]
    exact .hit firstNew (same.symm ▸ ih)

/-- A complete trace and the last-flight tests certify escape on the whole cell. -/
theorem escape_in_cell {N : ℕ} {ref ms : Fin N → Mirror} {Q : Fin N}
    {q L U : ℝ} {cell : Set (ℝ × ℝ)} {w : List (Fin N)} {r a : Ray}
    (path : ExtentTrace ref Q q cell w r a) (within : (L,U)∈cell)
    (fixed : ∀ i, i≠Q → ms i=ref i) (refLine : side (ref Q) q 0)
    (line : side (ms Q) q 0) (low : min (ms Q).startPoint.2 (ms Q).endPoint.2=L)
    (high : max (ms Q).startPoint.2 (ms Q).endPoint.2=U)
    (moving : a.direction≠(0,0))
    (fixedClear : ∀ i, i≠Q → ∀ t, ¬ClosedContact a (ref i) t)
    (rightClear : ∀ t, RightCandidate q a t →
      ∀ bounds∈cell, (advance a.origin a.direction t).2∉Set.Icc bounds.1 bounds.2) :
    EscapesWithReflectingTips ms r := by
  refine ⟨w,a,path.transfer within fixed refLine line low high,moving,?_⟩
  intro i t contact
  by_cases onRight : i=Q
  · subst i
    obtain ⟨can,span⟩ := (contact_iff line low high).mp contact
    exact rightClear t can (L,U) within span
  · exact fixedClear i onRight t (fixed i onRight ▸ contact)

/-- A strict sign of a quadratic persists if the absolute bounds on the
linear and quadratic terms are smaller than the center margin. -/
theorem quadratic_positive_of_margin {a b c u : ℝ} (unit : |u|≤1)
    (margin : |u| * (|b| + |c|)<a) : 0<a+b*u+c*u*u := by
  have line : -(|b| * |u|)≤b*u := by simpa only [abs_mul] using neg_abs_le (b*u)
  have magnitude : |c*u*u|≤ |c| * |u| := by
    rw [abs_mul,abs_mul]
    have step := mul_le_mul_of_nonneg_left unit (mul_nonneg (abs_nonneg c) (abs_nonneg u))
    rwa [mul_one] at step
  have square : -(|c| * |u|)≤c*u*u := (neg_le_neg magnitude).trans (neg_abs_le _)
  nlinarith only [margin,line,square]

/-- The signed difference used to compare two projected contact coordinates
is quadratic whenever their numerators and denominators are affine. -/
theorem affine_cross_difference (a b c d e f g h u : ℝ) :
    (a+b*u)*(g+h*u)-(e+f*u)*(c+d*u)=
      (a*g-e*c)+(a*h+b*g-e*d-f*c)*u+(b*h-f*d)*u*u := by ring

/-- After orienting the denominator signs, the same margin test decides the
strict order of two projected contact coordinates or times. -/
theorem projection_before_of_margin {leftN leftD rightN rightD a b c u : ℝ}
    (leftPos : 0<leftD) (rightPos : 0<rightD)
    (gap : rightN*leftD-leftN*rightD=a+b*u+c*u*u)
    (unit : |u|≤1) (margin : |u| * (|b| + |c|)<a) :
    leftN/leftD<rightN/rightD := by
  apply (div_lt_div_iff₀ leftPos rightPos).mpr
  apply sub_pos.mp
  rw [gap]
  exact quadratic_positive_of_margin unit margin

#print axioms projection_before_of_margin

/-- Changing the slope of a tilted support by δ changes its reflection
of a vector by at most 2δ times the original Euclidean length. -/
theorem tilted_turn_change_sq (p q x y : ℝ) :
    let a := AcuteCapRates.turn p x y
    let b := AcuteCapRates.turn q x y
    (a.1-b.1)^2+(a.2-b.2)^2 ≤ 4*(p-q)^2*(x^2+y^2) := by
  intro a b
  have exactSq : ((a.1-b.1)^2+(a.2-b.2)^2)*(1+p*p)*(1+q*q) =
      4*(p-q)^2*(x^2+y^2) := by
    dsimp [a,b,AcuteCapRates.turn,AcuteCapRates.kick]
    field_simp [(AcuteCapRates.denom_pos p).ne',(AcuteCapRates.denom_pos q).ne']
    ring
  have left : 1≤1+p*p := by nlinarith only [mul_self_nonneg p]
  have right : 1≤1+q*q := by nlinarith only [mul_self_nonneg q]
  have nonnegative : 0≤(a.1-b.1)^2+(a.2-b.2)^2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ((a.1-b.1)^2+(a.2-b.2)^2)*(1+p*p) := le_mul_of_one_le_right nonnegative left
    _ ≤ ((a.1-b.1)^2+(a.2-b.2)^2)*(1+p*p)*(1+q*q) :=
      le_mul_of_one_le_right (mul_nonneg nonnegative (AcuteCapRates.denom_pos p).le) right
    _ = _ := exactSq

/-- Exact interval error for a contact ratio when both numerator and
signed support rate can change. -/
theorem contact_ratio_error {n d dn dd en ed : ℝ}
    (rate : 0 < |d| - ed) (nBound : |dn|≤en) (dBound : |dd|≤ed) :
    |(n+dn)/(d+dd)-n/d|≤(en+ |n/d| * ed)/(|d| - ed) := by
  have edNonnegative : 0≤ed := (abs_nonneg dd).trans dBound
  have dNe : d≠0 := by
    intro zero
    simp only [zero,abs_zero,zero_sub] at rate
    exact (not_lt_of_ge edNonnegative) (neg_pos.mp rate)
  have reverseTriangle : |d| - ed≤ |d+dd| := by
    have triangle := abs_add_le (d+dd) (-dd)
    rw [add_neg_cancel_right,abs_neg] at triangle
    linarith only [triangle,dBound]
  have changedPos : 0 < |d+dd| := rate.trans_le reverseTriangle
  have changedNe : d+dd≠0 := abs_pos.mp changedPos
  have identity : (n+dn)/(d+dd)-n/d=(dn-(n/d)*dd)/(d+dd) := by
    field_simp [dNe,changedNe]
    ring
  rw [identity,abs_div]
  have numerator : |dn-(n/d)*dd|≤en+ |n/d| * ed := by
    calc
      _ = |dn+ -((n/d)*dd)| := by rw [sub_eq_add_neg]
      _ ≤ |dn|+ |-((n/d)*dd)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg,abs_mul]
        exact add_le_add nBound (mul_le_mul_of_nonneg_left dBound (abs_nonneg _))
  exact (div_le_div_of_nonneg_right numerator changedPos.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans numerator) rate reverseTriangle)

#print axioms tilted_turn_change_sq
#print axioms contact_ratio_error

def shortLaunch : QRay := ⟨(-3,18/25),(-2808750927035625,-588148345042628)⟩

private def shortConfig (j : Fin 4) : ContactRange :=
  match j.val with
  | 0 => ⟨.tilt (-6),⟨some (-3),some 3⟩,none⟩
  | 1 => ⟨.tilt (19/20),⟨some (1/200),some (5/4)⟩,none⟩
  | 2 => ⟨.flat 1,⟨some (-4),some (9/10)⟩,none⟩
  | _ => ⟨.flat 2,⟨some (-1199/100),some (189/100)⟩,none⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private theorem short_certificate : check shortConfig 17 shortLaunch=true := by decide +kernel

private theorem short_range_fits {f : Face} {lo hi : ℚ} {m : Mirror} (line : f.fits m)
    (bound : ∀ z∈m.closedSegment, f.coordReal z∈Set.Icc (lo:ℝ) (hi:ℝ)) :
    (ContactRange.mk f ⟨some lo,some hi⟩ none).Fits m := by
  refine ⟨line,?_,?_⟩
  · intro z mem
    obtain ⟨lower,upper⟩ := bound z mem
    constructor
    · intro x eq
      obtain rfl : lo=x := Option.some.inj eq
      exact lower
    · intro x eq
      obtain rfl : hi=x := Option.some.inj eq
      exact upper
  · intro lo hi impossible
    cases impossible

/-- At this source and these supports, all four segments can shrink within
the stated bounds. The same launch passes the checker with a budget of 17 reflections. -/
theorem short_right_escapes (ms : Fin 4 → Mirror)
    (pLine : side (ms 0) (-6) 0) (qLine : side (ms 1) (19/20) 0)
    (nearLine : base (ms 2) 1) (farLine : base (ms 3) 2)
    (pBounds : ∀ z∈(ms 0).closedSegment, z.2∈Set.Icc (-3:ℝ) 3)
    (qBounds : ∀ z∈(ms 1).closedSegment, z.2∈Set.Icc (1/200:ℝ) (5/4))
    (nearBounds : ∀ z∈(ms 2).closedSegment, z.1∈Set.Icc (-4:ℝ) (9/10))
    (farBounds : ∀ z∈(ms 3).closedSegment, z.1∈Set.Icc (-1199/100:ℝ) (189/100)) :
    EscapesWithReflectingTips ms shortLaunch.real := by
  apply escapes_of_check ms shortConfig id (fun i => ⟨i,rfl⟩) _ 17 shortLaunch short_certificate
  intro j
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
    have which : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
    rcases which with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases cases with rfl | rfl | rfl | rfl
  · apply short_range_fits
    · norm_num [Face.fits,pLine]
    · norm_num [Face.coordReal]
      intro x y mem
      simpa only [Set.mem_Icc,neg_div] using pBounds (x,y) mem
  · apply short_range_fits
    · norm_num [Face.fits,qLine]
    · norm_num [Face.coordReal]
      intro x y mem
      simpa only [Set.mem_Icc,neg_div] using qBounds (x,y) mem
  · apply short_range_fits
    · norm_num [Face.fits,nearLine]
    · norm_num [Face.coordReal]
      intro x y mem
      simpa only [Set.mem_Icc,neg_div] using nearBounds (x,y) mem
  · apply short_range_fits
    · norm_num [Face.fits,farLine]
    · norm_num [Face.coordReal]
      intro x y mem
      simpa only [Set.mem_Icc,neg_div] using farBounds (x,y) mem

#print axioms short_right_escapes

#print axioms escape_in_cell

end OMA.S_mo_286155.ObtuseRightExtentCertificate
