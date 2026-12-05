import ObtuseDirectApexEscape
import MirrorProjectionBounds

namespace OMA.S_mo_286155.MirrorInteriorLeg

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim

/-- The triangle below the near mirror. -/
def InTriangle (p q H : ℝ) (z : Point) : Prop :=
  0≤sideValue p z ∧ sideValue q z≤0 ∧ z.2≤H

/-- The normalized geometry used by a path through the tilted left
support and the near horizontal support. -/
structure Layout (ms : Fin 4 → Mirror) (p q H K : ℝ) : Prop where
  left : side (ms 0) p 0
  right : side (ms 1) q 0
  near : base (ms 2) H
  far : base (ms 3) K
  heights : H<K

theorem index_values (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases values with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem weighted_positive {T u a b : ℝ} (uPos : 0<u) (early : u<T)
    (aNonneg : 0≤a) (bNonneg : 0≤b) (strict : 0<a ∨ 0<b) :
    0<(T-u)*a+u*b := by
  rcases strict with ha | hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr early) ha) (mul_nonneg uPos.le bNonneg)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr early.le) aNonneg) (mul_pos uPos hb)

theorem gap_on_leg {r : Ray} {T u a b c : ℝ} (uPos : 0<u) (early : u<T)
    (start : 0≤a*r.origin.1+b*r.origin.2+c)
    (stop : let z := advance r.origin r.direction T; 0≤a*z.1+b*z.2+c)
    (strict : 0<a*r.origin.1+b*r.origin.2+c ∨
      (let z := advance r.origin r.direction T; 0<a*z.1+b*z.2+c)) :
    let z := advance r.origin r.direction u; 0<a*z.1+b*z.2+c := by
  let s := advance r.origin r.direction u
  let t := advance r.origin r.direction T
  have relation : T*(a*s.1+b*s.2+c) =
      (T-u)*(a*r.origin.1+b*r.origin.2+c)+u*(a*t.1+b*t.2+c) := by
    dsimp [s,t,advance]
    ring
  have positive := weighted_positive uPos early start stop strict
  exact pos_of_mul_pos_right (relation ▸ positive) (uPos.trans early).le

/-- Between two points in the triangle, an open segment clears all
three sides if its endpoints do not share a side. -/
private theorem strict_inside_leg {p q H : ℝ} {r : Ray} {T u : ℝ}
    (uPos : 0<u) (early : u<T)
    (start : InTriangle p q H r.origin) (stop : InTriangle p q H (advance r.origin r.direction T))
    (leftStrict : 0<sideValue p r.origin ∨
      0<sideValue p (advance r.origin r.direction T))
    (rightStrict : sideValue q r.origin<0 ∨
      sideValue q (advance r.origin r.direction T)<0)
    (heightStrict : r.origin.2<H ∨ (advance r.origin r.direction T).2<H) :
    let z := advance r.origin r.direction u
    0<sideValue p z ∧ sideValue q z<0 ∧ z.2<H := by
  let z := advance r.origin r.direction u
  have pPos : 0<sideValue p z := by
    have convert {w : Point} : (1:ℝ)*w.1+(-p)*w.2+0=sideValue p w := by
      simp [sideValue,sub_eq_add_neg]
    have positive := gap_on_leg (r := r) (a := 1) (b := -p) (c := 0) uPos early
      (by rw [convert]; exact start.1)
      (by dsimp only; rw [convert]; exact stop.1)
      (by dsimp only; simp only [convert]; exact leftStrict)
    dsimp only at positive
    rw [convert] at positive
    exact positive
  have qNeg : sideValue q z<0 := by
    have convert {w : Point} : (-1:ℝ)*w.1+q*w.2+0= -sideValue q w := by
      unfold sideValue
      ring
    have positive := gap_on_leg (r := r) (a := -1) (b := q) (c := 0) uPos early
      (by rw [convert]; exact neg_nonneg.mpr start.2.1)
      (by dsimp only; rw [convert]; exact neg_nonneg.mpr stop.2.1)
      (by dsimp only; simp only [convert,neg_pos]; exact rightStrict)
    dsimp only at positive
    rw [convert] at positive
    exact neg_pos.mp positive
  have under : z.2<H := by
    have convert {w : Point} : (0:ℝ)*w.1+(-1)*w.2+H=H-w.2 := by ring
    have positive := gap_on_leg (r := r) (a := 0) (b := -1) (c := H) uPos early
      (by rw [convert]; exact sub_nonneg.mpr start.2.2)
      (by dsimp only; rw [convert]; exact sub_nonneg.mpr stop.2.2)
      (by dsimp only; simp only [convert,sub_pos]; exact heightStrict)
    dsimp only at positive
    rw [convert] at positive
    exact sub_pos.mp positive
  exact ⟨pPos,qNeg,under⟩

/-- An open leg whose endpoints lie in the triangle stays strictly in
its interior if the endpoints do not both belong to any one face. -/
theorem first_of_leg {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (layout : Layout ms p q H K) {r : Ray} {T : ℝ} {i : Fin 4}
    (contact : ClosedContact r (ms i) T)
    (start : InTriangle p q H r.origin) (stop : InTriangle p q H (advance r.origin r.direction T))
    (leftStrict : 0<sideValue p r.origin ∨
      0<sideValue p (advance r.origin r.direction T))
    (rightStrict : sideValue q r.origin<0 ∨
      sideValue q (advance r.origin r.direction T)<0)
    (heightStrict : r.origin.2<H ∨ (advance r.origin r.direction T).2<H) :
    ClosedFirst ms r i T := by
  refine ⟨contact,?_⟩
  intro j u early hit
  obtain ⟨pPos,qNeg,under⟩ := strict_inside_leg hit.1 early start stop
    leftStrict rightStrict heightStrict
  rcases index_values j with rfl | rfl | rfl | rfl
  · exact pPos.ne' (side_at_closed_point layout.left hit.2.1)
  · exact qNeg.ne (side_at_closed_point layout.right hit.2.1)
  · exact under.ne (level_at_closed_point layout.near hit.2.1)
  · exact (under.trans layout.heights).ne (level_at_closed_point layout.far hit.2.1)

/-- For legs inside the larger triangle, the near mirror is the only
support that needs an additional check. -/
theorem first_of_leg_below_far {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (layout : Layout ms p q H K) {r : Ray} {T : ℝ} {i : Fin 4}
    (contact : ClosedContact r (ms i) T)
    (start : InTriangle p q K r.origin) (stop : InTriangle p q K (advance r.origin r.direction T))
    (leftStrict : 0<sideValue p r.origin ∨
      0<sideValue p (advance r.origin r.direction T))
    (rightStrict : sideValue q r.origin<0 ∨
      sideValue q (advance r.origin r.direction T)<0)
    (heightStrict : r.origin.2<K ∨ (advance r.origin r.direction T).2<K)
    (clearNear : ∀ u, u<T → ¬ClosedContact r (ms 2) u) :
    ClosedFirst ms r i T := by
  refine ⟨contact,?_⟩
  intro j u early hit
  obtain ⟨pPos,qNeg,under⟩ := strict_inside_leg hit.1 early start stop
    leftStrict rightStrict heightStrict
  rcases index_values j with rfl | rfl | rfl | rfl
  · exact pPos.ne' (side_at_closed_point layout.left hit.2.1)
  · exact qNeg.ne (side_at_closed_point layout.right hit.2.1)
  · exact clearNear u early hit
  · exact under.ne (level_at_closed_point layout.far hit.2.1)

/-- A ray leaving the apex outward has no future contact. Parallel
travel on the right supporting line also has no transverse contact. -/
theorem escape_from_apex {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (layout : Layout ms p q H K) {w : Point} (moving : w≠(0,0))
    (outward : 0≤sideValue q w)
    (inside : ∀ z, z∈(ms 2).closedSegment ∨ z∈(ms 3).closedSegment → sideValue q z<0) :
    EscapesWithReflectingTips ms ⟨(0,0),w⟩ := by
  refine ⟨[],_,.nil _,moving,?_⟩
  have factor (s a : ℝ) : sideValue s (advance (0,0) w a)=a*sideValue s w := by
    dsimp [sideValue,advance]; ring
  have noTilt {m : Mirror} {s a : ℝ} (line : side m s 0) :
      ¬ClosedContact (⟨(0,0),w⟩ : Ray) m a := by
    intro hit
    obtain ⟨candidate,_,_⟩ := (ObtuseRightExtentCertificate.contact_iff line rfl rfl).mp hit
    have on : a*sideValue s w=0 := (factor s a).symm.trans candidate.2.1
    exact (mul_ne_zero hit.1.ne' candidate.2.2) on
  intro i a hit
  have outside : 0≤sideValue q (advance (0,0) w a) := by
    rw [factor]
    exact mul_nonneg hit.1.le outward
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact noTilt layout.left hit
  · exact noTilt layout.right hit
  · exact (not_lt_of_ge outside) (inside _ (Or.inl hit.2.1))
  · exact (not_lt_of_ge outside) (inside _ (Or.inr hit.2.1))

#print axioms first_of_leg
#print axioms escape_from_apex

end OMA.S_mo_286155.MirrorInteriorLeg
