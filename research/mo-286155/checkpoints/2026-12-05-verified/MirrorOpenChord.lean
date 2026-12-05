import ObtuseProjectionTrimming

namespace OMA.S_mo_286155.MirrorOpenChord

open MirrorSeparation RaySegmentTest

/-- The open flight between two positions has no transverse contact
with the relative interior of any mirror. -/
def ClearOpenChord {n : ℕ} (ms : Fin n → Mirror) (a b : Point) : Prop :=
  ∀ i t, t<1 → ¬Hit ⟨a,toward a b⟩ (ms i) t

private theorem clear_open_chord_of_no_earlier_hit {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    {T : ℝ} (timePos : 0<T) (clear : ∀ j t, t<T → ¬Hit r (ms j) t) :
    ClearOpenChord ms r.origin (advance r.origin r.direction T) := by
  intro j t hi hit
  have early : t*T<T := by nlinarith only [mul_lt_mul_of_pos_right hi timePos]
  apply clear j (t*T) early
  refine ⟨mul_pos hit.1 timePos,?_,?_⟩
  · have point : advance r.origin (toward r.origin (advance r.origin r.direction T)) t=
        advance r.origin r.direction (t*T) := by
      apply Prod.ext <;> dsimp [advance,toward] <;> ring
    exact point ▸ hit.2.1
  · intro parallel
    apply hit.2.2
    have scaled := congrArg (fun z : ℝ => T*z) parallel
    dsimp [advance,toward]
    nlinarith only [scaled]

theorem clear_open_chord_of_first {n : ℕ} {ms : Fin n → Mirror} {r : Ray} {i : Fin n}
    {T : ℝ} (first : ObtuseWedgePhase.First ms r i T) :
    ClearOpenChord ms r.origin (advance r.origin r.direction T) :=
  clear_open_chord_of_no_earlier_hit first.1.1 first.2

theorem clear_open_chord_of_closed_first {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    {i : Fin n} {T : ℝ} (first : MirrorTipConventions.ClosedFirst ms r i T) :
    ClearOpenChord ms r.origin (advance r.origin r.direction T) :=
  clear_open_chord_of_no_earlier_hit first.1.1
    (fun j t early hit => first.2 j t early (MirrorTipConventions.closed_contact_of_hit hit))

private theorem chord_crossing_iff (a b : Point) (m : Mirror) :
    (∃ t, t<1 ∧ Hit ⟨a,toward a b⟩ m t) ↔
    orient a b m.startPoint * orient a b m.endPoint < 0 ∧
      orient a m.startPoint m.endPoint * orient b m.startPoint m.endPoint < 0 := by
  let p := orient a b m.startPoint
  let q := orient a b m.endPoint
  let N := orient a m.startPoint m.endPoint
  let D := q-p
  have far : orient b m.startPoint m.endPoint=N-D := by
    dsimp [N,D,p,q,orient]
    ring
  have sign {t : ℝ} (hit : Hit ⟨a,toward a b⟩ m t) (pq : p*q<0) :
      t*D=N := by
    have nonzero : D≠0 := by
      intro zero
      have same : q=p := sub_eq_zero.mp zero
      rw [same] at pq
      exact pq.not_ge (mul_self_nonneg _)
    exact ((div_eq_iff nonzero).mp (hit_time a b m t hit).symm).symm
  rw [far]
  change _ ↔ p*q<0 ∧ N*(N-D)<0
  constructor
  · rintro ⟨t,small,hit⟩
    have pq : p*q<0 := ((crossing_iff a b m).mp ⟨t,hit⟩).1
    have time := sign hit pq
    have positive := hit.1
    have Dne : D≠0 := by
      intro zero
      have same : q=p := sub_eq_zero.mp zero
      rw [same] at pq
      exact pq.not_ge (mul_self_nonneg _)
    refine ⟨pq,?_⟩
    rw [←time]
    have neg := mul_neg_of_pos_of_neg positive (sub_neg.mpr small)
    have step := mul_neg_of_neg_of_pos neg (mul_self_pos.mpr Dne)
    nlinarith only [step]
  · rintro ⟨pq,across⟩
    have nd : 0<N*D := by nlinarith only [across,sq_nonneg N]
    have dq : 0<D*q := by dsimp [D]; nlinarith only [pq,sq_nonneg q]
    have nqD : 0<(N*q)*(D*D) := by
      calc
        _ = (N*D)*(D*q) := by ring
        _ > 0 := mul_pos nd dq
    have nq : 0<N*q := by
      by_contra! no
      exact nqD.not_ge (mul_nonpos_of_nonpos_of_nonneg no (mul_self_nonneg _))
    obtain ⟨t,hit⟩ := (crossing_iff a b m).mpr ⟨pq,nq⟩
    refine ⟨t,?_,hit⟩
    have time := sign hit pq
    by_contra! late
    have product := mul_nonneg (mul_nonneg hit.1.le (sub_nonneg.mpr late)) (mul_self_nonneg D)
    rw [←time] at across
    nlinarith only [across,product]

private theorem sub_coordinate_bound (a b c : ℝ) : |a-c|≤|b-c|+|a-b| := by
  linarith only [abs_sub_le a b c]

private theorem orient_perturbation_bound (a b c A B : Point) :
    |orient A B c-orient a b c|≤
      (distance b c+distance B b)*distance A a+distance a c*distance B b := by
  have formula : orient A B c-orient a b c =
      ((A.1-a.1)*(B.2-c.2)-(A.2-a.2)*(B.1-c.1))+
      ((B.1-b.1)*(c.2-a.2)-(B.2-b.2)*(c.1-a.1)) := by
    dsimp [orient]
    ring
  have first : |(A.1-a.1)*(B.2-c.2)-(A.2-a.2)*(B.1-c.1)|≤distance B c*distance A a := by
    have bound := abs_sub_le ((A.1-a.1)*(B.2-c.2)) 0 ((A.2-a.2)*(B.1-c.1))
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_mul] at bound
    dsimp [distance]
    nlinarith only [bound,mul_nonneg (abs_nonneg (B.1-c.1)) (abs_nonneg (A.1-a.1)),
      mul_nonneg (abs_nonneg (B.2-c.2)) (abs_nonneg (A.2-a.2))]
  have second : |(B.1-b.1)*(c.2-a.2)-(B.2-b.2)*(c.1-a.1)|≤distance a c*distance B b := by
    have bound := abs_sub_le ((B.1-b.1)*(c.2-a.2)) 0 ((B.2-b.2)*(c.1-a.1))
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_mul,abs_sub_comm c.2 a.2,abs_sub_comm c.1 a.1] at bound
    dsimp [distance]
    nlinarith only [bound,mul_nonneg (abs_nonneg (a.1-c.1)) (abs_nonneg (B.1-b.1)),
      mul_nonneg (abs_nonneg (a.2-c.2)) (abs_nonneg (B.2-b.2))]
  have near : distance B c≤distance b c+distance B b := by
    dsimp [distance]
    linarith only [sub_coordinate_bound B.1 b.1 c.1,sub_coordinate_bound B.2 b.2 c.2]
  rw [formula]
  exact (abs_add_le _ _).trans (add_le_add
    (first.trans (mul_le_mul_of_nonneg_right near (by dsimp [distance]; positivity))) second)

private theorem orient_same_sign_near (a b c : Point) (nonzero : orient a b c≠0) :
    ∃ ε>0, ∀ A B, distance A a<ε → distance B b<ε →
      0<orient a b c * orient A B c := by
  let C := distance b c+1+distance a c
  have positive : 0<C := by dsimp [C,distance]; positivity
  let ε := min 1 (|orient a b c|/C)
  have absPos := abs_pos.mpr nonzero
  refine ⟨ε,lt_min zero_lt_one (div_pos absPos positive),fun A B nearA nearB => ?_⟩
  have closeB : distance B b≤1 := nearB.le.trans (min_le_left _ _)
  have coefNonneg : 0≤distance b c+1 := by dsimp [distance]; positivity
  have near := (orient_perturbation_bound a b c A B).trans
    (add_le_add (mul_le_mul_of_nonneg_right (add_le_add (le_refl (distance b c)) closeB)
      (by dsimp [distance]; positivity)) (le_refl _))
  have cap : (distance b c+1)*distance A a+distance a c*distance B b<C*ε := by
    have first := mul_lt_mul_of_pos_left nearA (by dsimp [distance]; positivity : 0<distance b c+1)
    have second := mul_le_mul_of_nonneg_left nearB.le (by dsimp [distance]; positivity : 0≤distance a c)
    dsimp [C]
    linarith only [first,second]
  have εbound : C*ε≤|orient a b c| :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) positive.le).trans_eq
      (by rw [mul_comm C,div_mul_cancel₀ _ positive.ne'])
  have close := abs_lt.mp (near.trans_lt (cap.trans_le εbound))
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · rw [abs_of_neg neg] at close
    exact mul_pos_of_neg_of_neg neg (by linarith only [close.2])
  · rw [abs_of_pos pos] at close
    exact mul_pos pos (by linarith only [close.1])

private theorem preserve_negative_product {a b A B : ℝ}
    (initial : a*b<0) (first : 0<a*A) (second : 0<b*B) : A*B<0 := by
  have positive : 0<(a*b)*(A*B) := by
    calc
      _ = (a*A)*(b*B) := by ring
      _ > 0 := mul_pos first second
  by_contra! wrong
  exact positive.not_ge (mul_nonpos_of_nonpos_of_nonneg initial.le wrong)

/-- A transverse interior blocker persists when both endpoints of
the open chord are perturbed slightly. -/
theorem open_chord_hit_persists {a b : Point} {m : Mirror} {t : ℝ} (early : t<1)
    (hit : Hit ⟨a,toward a b⟩ m t) :
    ∃ ε>0, ∀ A B, distance A a<ε → distance B b<ε →
      ∃ τ, τ<1 ∧ Hit ⟨A,toward A B⟩ m τ := by
  obtain ⟨first,second⟩ := (chord_crossing_iff a b m).mp ⟨t,early,hit⟩
  have nonzero {x y : ℝ} (neg : x*y<0) : x≠0 ∧ y≠0 := by
    constructor <;> intro zero <;> simp [zero] at neg
  obtain ⟨ε₁,p₁,stable₁⟩ := orient_same_sign_near a b m.startPoint (nonzero first).1
  obtain ⟨ε₂,p₂,stable₂⟩ := orient_same_sign_near a b m.endPoint (nonzero first).2
  obtain ⟨ε₃,p₃,stable₃⟩ := orient_same_sign_near a m.startPoint m.endPoint (nonzero second).1
  obtain ⟨ε₄,p₄,stable₄⟩ := orient_same_sign_near b m.startPoint m.endPoint (nonzero second).2
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄),lt_min (lt_min p₁ p₂) (lt_min p₃ p₄),?_⟩
  intro A B nearA nearB
  have m₁ := (min_le_left (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_left ε₁ ε₂)
  have m₂ := (min_le_left (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_right ε₁ ε₂)
  have m₃ := (min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_left ε₃ ε₄)
  have m₄ := (min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_right ε₃ ε₄)
  exact (chord_crossing_iff A B m).mpr
    ⟨preserve_negative_product first (stable₁ A B (nearA.trans_le m₁) (nearB.trans_le m₁))
        (stable₂ A B (nearA.trans_le m₂) (nearB.trans_le m₂)),
      preserve_negative_product second
        (stable₃ A _ (nearA.trans_le m₃) (by simpa [distance] using p₃))
        (stable₄ B _ (nearB.trans_le m₄) (by simpa [distance] using p₄))⟩

/-- Clear open chords retain their interior-clearance property at
a common limit of their endpoints. -/
theorem clear_open_chord_of_approximation {n : ℕ} {ms : Fin n → Mirror} {a b : Point}
    (near : ∀ ε>0, ∃ A B, distance A a<ε ∧ distance B b<ε ∧ ClearOpenChord ms A B) :
    ClearOpenChord ms a b := by
  intro j t early hit
  obtain ⟨ε,pos,stable⟩ := open_chord_hit_persists early hit
  obtain ⟨A,B,aNear,bNear,clear⟩ := near ε pos
  obtain ⟨s,before,blocked⟩ := stable A B aNear bNear
  exact clear j s before blocked

private theorem orient_from_segment (s : Mirror) (t : ℝ) (c d : Point) :
    orient (advance s.startPoint s.tangent t) c d=
      (1-t)*orient s.startPoint c d+t*orient s.endPoint c d := by
  dsimp [orient,advance,Mirror.tangent]
  ring

private theorem chord_shadow_signs {m : Mirror} {a b : Point}
    (hit : ∃ t, t<1 ∧ Hit ⟨a,toward a b⟩ m t) :
    let Ω := orient b m.startPoint m.endPoint
    0<orient a b m.startPoint*Ω ∧ orient a b m.endPoint*Ω<0 ∧
      orient a m.startPoint m.endPoint*Ω<0 := by
  dsimp only
  let Ω := orient b m.startPoint m.endPoint
  let p := orient a b m.startPoint
  let q := orient a b m.endPoint
  let N := orient a m.startPoint m.endPoint
  obtain ⟨pq,across⟩ := (chord_crossing_iff a b m).mp hit
  obtain ⟨t,_,contact⟩ := hit
  have forward : 0<N*q := ((crossing_iff a b m).mp ⟨t,contact⟩).2
  have Ωne : Ω≠0 := by
    intro zero
    change N*Ω<0 at across
    simp [zero] at across
  have qSide : q*Ω<0 := preserve_negative_product across forward (mul_self_pos.mpr Ωne)
  have mixed : 0<(p*Ω)*(q*q) := by
    calc
      _ = (p*q)*(q*Ω) := by ring
      _ > 0 := mul_pos_of_neg_of_neg pq qSide
  have pSide : 0<p*Ω := by
    by_contra! wrong
    exact mixed.not_ge (mul_nonpos_of_nonpos_of_nonneg wrong (mul_self_nonneg q))
  exact ⟨pSide,qSide,across⟩

private theorem chord_of_shadow_signs {m : Mirror} {a b : Point}
    (first : 0<orient a b m.startPoint*orient b m.startPoint m.endPoint)
    (second : orient a b m.endPoint*orient b m.startPoint m.endPoint<0)
    (across : orient a m.startPoint m.endPoint*orient b m.startPoint m.endPoint<0) :
    ∃ t, t<1 ∧ Hit ⟨a,toward a b⟩ m t := by
  let Ω := orient b m.startPoint m.endPoint
  let p := orient a b m.startPoint
  let q := orient a b m.endPoint
  have mixed : (p*q)*(Ω*Ω)<0 := by
    calc
      _ = (p*Ω)*(q*Ω) := by ring
      _ < 0 := mul_neg_of_pos_of_neg first second
  have pq : p*q<0 := by
    by_contra! wrong
    exact mixed.not_ge (mul_nonneg wrong (mul_self_nonneg Ω))
  exact (chord_crossing_iff a b m).mpr ⟨pq,across⟩

/-- If the open chords from both endpoints to a fixed destination
cross a blocker, so does the chord from every point of the segment. -/
theorem blocker_shadows_segment_to_point {sender blocker : Mirror} {b : Point}
    (startHit : ∃ t, t<1 ∧ Hit ⟨sender.startPoint,toward sender.startPoint b⟩ blocker t)
    (endHit : ∃ t, t<1 ∧ Hit ⟨sender.endPoint,toward sender.endPoint b⟩ blocker t)
    {a : Point} (onSender : a∈sender.closedSegment) :
    ∃ t, t<1 ∧ Hit ⟨a,toward a b⟩ blocker t := by
  obtain ⟨r,rLo,rHi,rfl⟩ := onSender
  let Ω := orient b blocker.startPoint blocker.endPoint
  have combine (c d : Point) :
      orient (advance sender.startPoint sender.tangent r) c d*Ω =
        (1-r)*(orient sender.startPoint c d*Ω)+r*(orient sender.endPoint c d*Ω) := by
    rw [orient_from_segment]
    ring
  obtain ⟨sFirst,sSecond,sAcross⟩ := chord_shadow_signs startHit
  obtain ⟨eFirst,eSecond,eAcross⟩ := chord_shadow_signs endHit
  rcases lt_or_eq_of_le rHi with beforeEnd | atEnd
  · have leftWeight : 0<1-r := sub_pos.mpr beforeEnd
    apply chord_of_shadow_signs
    · rw [combine b blocker.startPoint]
      exact add_pos_of_pos_of_nonneg (mul_pos leftWeight sFirst) (mul_nonneg rLo eFirst.le)
    · rw [combine b blocker.endPoint]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg leftWeight sSecond)
        (mul_nonpos_of_nonneg_of_nonpos rLo eSecond.le)
    · rw [combine blocker.startPoint blocker.endPoint]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg leftWeight sAcross)
        (mul_nonpos_of_nonneg_of_nonpos rLo eAcross.le)
  · rw [atEnd,show advance sender.startPoint sender.tangent 1=sender.endPoint by
      apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring]
    exact endHit

theorem open_chord_crossing_reverse {a b : Point} {m : Mirror}
    (hit : ∃ t, t<1 ∧ Hit ⟨a,toward a b⟩ m t) :
    ∃ t, t<1 ∧ Hit ⟨b,toward b a⟩ m t := by
  obtain ⟨side,across⟩ := (chord_crossing_iff a b m).mp hit
  have invert (c : Point) : orient b a c= -orient a b c := by
    dsimp [orient]
    ring
  apply (chord_crossing_iff b a m).mpr
  rw [invert, invert, neg_mul_neg, mul_comm (orient b m.startPoint m.endPoint)]
  exact ⟨side,across⟩

#print axioms blocker_shadows_segment_to_point
#print axioms open_chord_crossing_reverse

#print axioms clear_open_chord_of_first
#print axioms clear_open_chord_of_closed_first
#print axioms open_chord_hit_persists
#print axioms clear_open_chord_of_approximation

end OMA.S_mo_286155.MirrorOpenChord
