import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Three mirror orientations and two parallel supports

NonobtuseEscape.necessary requires an obtuse exterior triangle with a mirror reflecting at its apex.
ThreeOrientationLocation.necessary localizes every possible trapped source in the apex frame.
TrapezoidStrip.escape_in_frame treats all sources in the closed strip, at any angle.
SmallAngleEscape.escape_thirty treats all source positions under a slope bound.
EndpointRayTest.direct_iff_orientation_test tests for direct escape from endpoint signs.
ParallelSliceRegion.horizontal_clear_iff describes the two possible horizontal rays.

Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `lake env lean ThreeOrientationProof.lean` in a project using these dependencies.
Definitions and source attribution for MO-286155 appear immediately below.
-/

/- statements/mo-286155 -/

/-!
# Trapping light rays with segment mirrors

Joseph O'Rourke asks whether a finite family of disjoint mirrors can trap
every direction from a point source. We state the conjectured negative
answer. The source specifies open reflecting segments with disjoint closures.
Here their endpoints are transparent. A ray travelling along a mirror keeps
its direction. Both faces obey the same specular reflection law.

Source (Joseph O'Rourke, CC BY-SA): https://mathoverflow.net/questions/286155
Related formulation: https://topp.openproblem.net/p31
Credit: @vbasport
-/

namespace OMA.S_mo_286155

abbrev Point := ℝ × ℝ

structure Mirror where
  startPoint : Point
  endPoint : Point
  nondegenerate : startPoint ≠ endPoint

structure Ray where
  origin : Point
  direction : Point

noncomputable def advance (p v : Point) (t : ℝ) : Point :=
  (p.1 + t * v.1, p.2 + t * v.2)

noncomputable def Mirror.tangent (m : Mirror) : Point :=
  (m.endPoint.1 - m.startPoint.1, m.endPoint.2 - m.startPoint.2)

def Mirror.closedSegment (m : Mirror) : Set Point :=
  {p | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ p = advance m.startPoint m.tangent s}

def Mirror.reflectingSegment (m : Mirror) : Set Point :=
  {p | ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p = advance m.startPoint m.tangent s}

noncomputable def dot (u v : Point) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Twice the projection onto the mirror tangent minus the incoming vector. -/
noncomputable def reflected (m : Mirror) (v : Point) : Point :=
  let e := m.tangent
  let k := 2 * dot v e / dot e e
  (k * e.1 - v.1, k * e.2 - v.2)

/-- A transverse meeting with the relative interior of a mirror at positive time. -/
def Hit (r : Ray) (m : Mirror) (t : ℝ) : Prop :=
  0 < t ∧ advance r.origin r.direction t ∈ m.reflectingSegment ∧
    r.direction.1 * m.tangent.2 ≠ r.direction.2 * m.tangent.1

/-- A finite sequence of first-hit reflections followed by an unobstructed
nonzero half-line. Since all mirrors are bounded, this last leg goes to
infinity. Positive hit times exclude the contact just left by the ray. -/
inductive Escapes {n : ℕ} (mirrors : Fin n → Mirror) : Ray → Prop where
  | free (r : Ray) (moving : r.direction ≠ (0, 0))
      (clear : ∀ i t, ¬ Hit r (mirrors i) t) : Escapes mirrors r
  | bounce (r : Ray) (i : Fin n) (t : ℝ) (hit : Hit r (mirrors i) t)
      (firstHit : ∀ j u, u < t → ¬ Hit r (mirrors j) u)
      (outgoing : Escapes mirrors
        ⟨advance r.origin r.direction t, reflected (mirrors i) r.direction⟩) :
      Escapes mirrors r

end OMA.S_mo_286155

/- TrapezoidCorner -/

namespace OMA.S_mo_286155.TrapezoidCorner

/-- Both endpoints lie on the indicated horizontal line. -/
def Horizontal (m : Mirror) (y : ℝ) : Prop := m.startPoint.2 = y ∧ m.endPoint.2 = y

/-- Both endpoints lie on the indicated oblique line. -/
def Lateral (m : Mirror) (k c : ℝ) : Prop :=
  m.startPoint.1 = k*m.startPoint.2+c ∧ m.endPoint.1 = k*m.endPoint.2+c

private theorem horizontal_point {m : Mirror} {y : ℝ} (line : Horizontal m y)
    {z : Point} (inSeg : z ∈ m.reflectingSegment) : z.2 = y := by
  obtain ⟨t,_,_,rfl⟩ := inSeg
  rcases line with ⟨hs,he⟩
  dsimp [advance,Mirror.tangent]
  rw [hs,he]
  grind

private theorem lateral_point {m : Mirror} {k c : ℝ} (line : Lateral m k c)
    {z : Point} (inSeg : z ∈ m.reflectingSegment) : z.1 = k*z.2+c := by
  obtain ⟨t,_,_,rfl⟩ := inSeg
  rcases line with ⟨hs,he⟩
  dsimp [advance,Mirror.tangent]
  rw [hs,he]
  grind

/-- Aim at the origin from (a,b), strictly between two oblique supports.
The far horizontal support may pass through the source. The near horizontal
and the left lateral support are the only possible contacts, both at time one. -/
theorem aim {n : ℕ} (ms : Fin n → Mirror) (a b p q r h : ℝ)
    (height : 0 < b) (below : b ≤ h)
    (left : p*b < a) (ahead : q*b ≤ a) (right : a < q*b+r)
    (cover : ∀ i, Horizontal (ms i) 0 ∨ Horizontal (ms i) h ∨
      Lateral (ms i) p 0 ∨ Lateral (ms i) q r)
    (continuation : ∀ i, (Horizontal (ms i) 0 ∨ Lateral (ms i) p 0) →
        Escapes ms ⟨(0,0),reflected (ms i) (-a,-b)⟩) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  let ray : Ray := ⟨(a,b),(-a,-b)⟩
  have arrival : advance ray.origin ray.direction 1 = (0,0) := by
    apply Prod.ext <;> dsimp [ray,advance] <;> grind
  have moving : ray.direction ≠ (0,0) := by
    intro z
    have := congrArg Prod.snd z
    change -b = 0 at this
    grind
  have only {i : Fin n} {t : ℝ} (hit : Hit ray (ms i) t) :
      t = 1 ∧ (Horizontal (ms i) 0 ∨ Lateral (ms i) p 0) := by
    rcases cover i with H | H | H | H
    · have eq := horizontal_point H hit.2.1
      change b+t*(-b)=0 at eq
      have prod : (t-1)*b=0 := by grind
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right height.ne'),.inl H⟩
    · have eq := horizontal_point H hit.2.1
      change b+t*(-b)=h at eq
      have := mul_pos hit.1 height
      grind
    · have eq := lateral_point H hit.2.1
      change a+t*(-a) = p*(b+t*(-b))+0 at eq
      have prod : (t-1)*(a-p*b) = 0 := by grind
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr left.ne')),.inr H⟩
    · have eq := lateral_point H hit.2.1
      change a+t*(-a) = q*(b+t*(-b))+r at eq
      have := mul_nonneg hit.1.le (sub_nonneg.mpr ahead)
      grind
  refine ⟨ray.direction,moving,?_⟩
  change Escapes ms ray
  by_cases contact : ∃ i, Hit ray (ms i) 1
  · obtain ⟨i,hit⟩ := contact
    refine .bounce ray i 1 hit (fun _ _ early h => early.ne (only h).1) ?_
    rw [arrival]
    exact continuation i (only hit).2
  · refine .free ray moving ?_
    intro i t hit
    exact contact ⟨i,(only hit).1 ▸ hit⟩

end OMA.S_mo_286155.TrapezoidCorner

/- TrapezoidBase -/

namespace OMA.S_mo_286155.TrapezoidBase

/-- A horizontal supporting line. -/
def base (m : Mirror) (y : ℝ) : Prop := m.startPoint.2=y ∧ m.endPoint.2=y

/-- A lateral supporting line written as x = k y + c. -/
def side (m : Mirror) (k c : ℝ) : Prop :=
  m.startPoint.1=k*m.startPoint.2+c ∧ m.endPoint.1=k*m.endPoint.2+c

theorem reflected_base {m : Mirror} {y : ℝ} (line : base m y) (dx dy : ℝ) :
    reflected m (dx,dy)=(dx,-dy) := by
  have flat : m.tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
  have nz : m.tangent.1≠0 := by
    intro hz
    apply m.nondegenerate
    exact Prod.ext (sub_eq_zero.mp hz).symm (line.1.trans line.2.symm)
  let e := m.tangent.1
  have square : e*e≠0 := mul_ne_zero nz nz
  have factor : (2*(dx*e)/(e*e))*e = 2*dx := by
    apply mul_right_cancel₀ nz
    change (2*(dx*e)/(e*e))*e*e = 2*dx*e
    rw [mul_assoc,div_mul_cancel₀ _ square]; grind
  apply Prod.ext <;> simp [reflected,dot,flat,e] at factor ⊢ <;> grind

theorem base_hit {m : Mirror} {y t : ℝ} {r : Ray} (line : base m y) (hit : Hit r m t) :
    (advance r.origin r.direction t).2=y := by
  obtain ⟨s,_,_,eq⟩ := hit.2.1
  rw [eq]; simp [advance,Mirror.tangent,line.1,line.2]

theorem side_hit {m : Mirror} {k c t : ℝ} {r : Ray} (line : side m k c) (hit : Hit r m t) :
    (advance r.origin r.direction t).1=k*(advance r.origin r.direction t).2+c := by
  obtain ⟨s,_,_,eq⟩ := hit.2.1
  rw [eq]; dsimp [advance,Mirror.tangent]; rw [line.1,line.2]; grind

private theorem finite_lower {n : ℕ} (f : Fin n → ℝ) : ∃ z, ∀ i, z≤f i := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih (fun i => f i.succ)
    exact ⟨min z (f 0), Fin.cases (min_le_right _ _) (fun i => (min_le_left _ _).trans (h i))⟩

private theorem hit_lower {n : ℕ} (ms : Fin n → Mirror) : ∃ z : ℝ,
    ∀ {r : Ray} {i : Fin n} {t : ℝ}, Hit r (ms i) t → z≤(advance r.origin r.direction t).1 := by
  obtain ⟨z,bound⟩ := finite_lower fun i => min (ms i).startPoint.1 (ms i).endPoint.1
  refine ⟨z, ?_⟩
  intro r i t hit
  obtain ⟨s,hs,hs',eq⟩ := hit.2.1
  have h₁ := (bound i).trans (min_le_left _ _)
  have h₂ := (bound i).trans (min_le_right _ _)
  have left := mul_le_mul_of_nonneg_left h₁ (show 0≤1-s by grind)
  have right := mul_le_mul_of_nonneg_left h₂ hs.le
  rw [eq]; dsimp [advance, Mirror.tangent]; grind

/-- The outgoing ray from a horizontal reflection outruns both lateral
supports. Any remaining reflections alternate between the two bases. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (h p q r a b : ℝ) (hh : 0<h)
    (hr : 0<r) (hb : 0<b) (hp : |q|≤p) (ha : p*b<a)
    (supports : ∀ i, base (ms i) 0 ∨ base (ms i) h ∨ side (ms i) p 0 ∨ side (ms i) q r) :
    Escapes ms ⟨(0,0),(-a,b)⟩ := by
  let Y (j : Bool) : ℝ := if j then h else 0
  let vy (j : Bool) : ℝ := if j then -b else b
  let T := h/b
  have ht : 0<T := div_pos hh hb
  have across : T*b=h := div_mul_cancel₀ _ hb.ne'
  have pnn : 0≤p := (abs_nonneg q).trans hp
  have apos : 0<a := (mul_nonneg pnn hb.le).trans_lt ha
  have dec (k : ℝ) (lo : -p≤k) (hi : k≤p) (j : Bool) : -a<k*vy j := by
    cases j
    · have := mul_le_mul_of_nonneg_right lo hb.le
      change -a<k*b
      grind
    · have := mul_le_mul_of_nonneg_right hi hb.le
      change -a<k*(-b)
      grind
  have advance_guard (j : Bool) (z : Point) (k c : ℝ) (bound : -a<k*vy j)
      (safe : z.1≤k*z.2+c) (t : ℝ) (pos : 0<t) :
      (advance z (-a,vy j) t).1 < k*(advance z (-a,vy j) t).2+c := by
    have := mul_lt_mul_of_pos_left bound pos
    dsimp [advance]; grind
  have left := dec p (show -p≤p by grind) (le_refl _)
  have right := dec q (abs_le.mp hp).1 (abs_le.mp hp).2
  obtain ⟨B, lower⟩ := hit_lower ms
  have step := mul_pos ht apos
  obtain ⟨N,hN⟩ := exists_nat_gt ((0-B)/(T*a))
  have mag := (div_lt_iff₀ step).mp hN
  have run (N : ℕ) (j : Bool) (z : Point) (level : z.2=Y j) (ls : z.1≤p*z.2+0)
      (rs : z.1≤q*z.2+r) (last : z.1-(N:ℝ)*(T*a)<B) : Escapes ms ⟨z,(-a,vy j)⟩ := by
    induction N generalizing j z with
    | zero =>
      simp at last
      refine Escapes.free _ (fun hz => ?_) ?_
      · have eq : -a=0 := congrArg Prod.fst hz
        grind
      · intro i t hit
        have bound := lower hit
        change B≤z.1+t*(-a) at bound
        have fall := mul_pos hit.1 apos
        grind
    | succ n ih =>
      let ray : Ray := ⟨z,(-a,vy j)⟩
      have only {i : Fin _} {t : ℝ} (hit : Hit ray (ms i) t) :
          t=T ∧ reflected (ms i) (-a,vy j)=(-a,vy (!j)) := by
        have base_case {y : ℝ} (which : y=0 ∨ y=h) (line : base (ms i) y) :
            t=T ∧ reflected (ms i) (-a,vy j)=(-a,vy (!j)) := by
          have meet := base_hit line hit
          change z.2+t*vy j=y at meet
          rw [level] at meet
          constructor
          · apply mul_right_cancel₀ hb.ne'
            have prod := mul_pos hit.1 hb
            rcases which with rfl | rfl <;> cases j <;> dsimp [Y,vy] at meet <;> grind
          · rw [reflected_base line]; cases j <;> simp [vy]
        rcases supports i with line | line | line | line
        · exact base_case (Or.inl rfl) line
        · exact base_case (Or.inr rfl) line
        · exact False.elim ((advance_guard j z p 0 (left j) ls t hit.1).ne (side_hit line hit))
        · exact False.elim ((advance_guard j z q r (right j) rs t hit.1).ne (side_hit line hit))
      by_cases contact : ∃ i, Hit ray (ms i) T
      · obtain ⟨i,hit⟩ := contact
        refine Escapes.bounce ray i T hit (fun k u early e => (ne_of_lt early) (only e).1) ?_
        change Escapes ms ⟨advance z (-a,vy j) T, reflected (ms i) (-a,vy j)⟩
        rw [(only hit).2]
        apply ih
        · change z.2+T*vy j=Y (!j)
          rw [level]; cases j <;> dsimp [Y,vy] <;> grind
        · exact (advance_guard j z p 0 (left j) ls T ht).le
        · exact (advance_guard j z q r (right j) rs T ht).le
        · rw [Nat.cast_succ] at last
          dsimp [advance]; grind
      · exact Escapes.free ray (fun eq => by
          have h : -a=0 := congrArg Prod.fst eq
          grind) fun i t hit => contact ⟨i,(only hit).1 ▸ hit⟩
  exact run N false (0,0) rfl (by simp) (by simp [hr.le]) (by dsimp; grind)

end OMA.S_mo_286155.TrapezoidBase

/- ParallelogramReflection -/

namespace OMA.S_mo_286155.ParallelogramReflection

noncomputable def lin (u v : Point) (p q : ℝ) : Point :=
  (p*u.1+q*v.1, p*u.2+q*v.2)

noncomputable def place (o u v : Point) (p q : ℝ) : Point :=
  (o.1+(lin u v p q).1, o.2+(lin u v p q).2)

noncomputable def correction (u v : Point) (q : ℝ) : ℝ :=
  2*q*dot u v / dot u u

theorem dot_lin (h u v : Point) (p q : ℝ) :
    dot h (lin u v p q) = p*dot h u + q*dot h v := by
  dsimp [dot, lin]; grind

theorem advance_place (o u v : Point) (a b p q t : ℝ) :
    advance (place o u v a b) (lin u v p q) t = place o u v (a+t*p) (b+t*q) := by
  apply Prod.ext <;> dsimp [advance, place, lin] <;> grind

theorem place_zero (o u v : Point) : place o u v 0 0 = o := by
  apply Prod.ext <;> simp [place, lin]

theorem lin_coefficients {u v : Point} {a b p q : ℝ}
    (ind : u.1*v.2-u.2*v.1 ≠ 0) (eq : lin u v a b = lin u v p q) :
    a = p ∧ b = q := by
  have x : a*u.1+b*v.1 = p*u.1+q*v.1 := congrArg Prod.fst eq
  have y : a*u.2+b*v.2 = p*u.2+q*v.2 := congrArg Prod.snd eq
  constructor
  · apply mul_right_cancel₀ ind
    calc
      a*(u.1*v.2-u.2*v.1) = (a*u.1+b*v.1)*v.2-(a*u.2+b*v.2)*v.1 := by grind
      _ = p*(u.1*v.2-u.2*v.1) := by rw [x, y]; grind
  · apply mul_right_cancel₀ ind
    calc
      b*(u.1*v.2-u.2*v.1) = (a*u.2+b*v.2)*u.1-(a*u.1+b*v.1)*u.2 := by grind
      _ = q*(u.1*v.2-u.2*v.1) := by rw [x, y]; grind

theorem correction_cancel (u v : Point) (q : ℝ) (hu : 0 < dot u u) :
    correction u v q * dot u u = 2*q*dot u v := div_mul_cancel₀ _ (ne_of_gt hu)

theorem correction_nonneg (u v : Point) (q : ℝ) (hu : 0 < dot u u)
    (acute : 0 ≤ dot u v) (hq : 0 ≤ q) : 0 ≤ correction u v q :=
  div_nonneg (mul_nonneg (mul_nonneg (by grind) hq) acute) hu.le

theorem correction_neg (u v : Point) (q : ℝ) (hu : 0 < dot u u) :
    correction u v (-q) = -correction u v q := by
  apply mul_right_cancel₀ (ne_of_gt hu)
  rw [correction_cancel _ _ _ hu, neg_mul, correction_cancel _ _ _ hu]
  grind

/-- A supporting line can be given by any nonzero multiple of u.
Reflection changes the transverse coefficient's sign and applies a shear
to the tangential coefficient. -/
theorem reflected_lin (m : Mirror) (u v : Point) (p q k : ℝ)
    (hk : k ≠ 0) (tangent : m.tangent = (k*u.1,k*u.2)) (hu : 0 < dot u u) :
    reflected m (lin u v p q) = lin u v (p+correction u v q) (-q) := by
  let e := m.tangent
  let w := lin u v p q
  let scale := 2*dot w e / dot e e
  have denom : dot e e = k*k*dot u u := by
    dsimp only [e]; rw [tangent]; dsimp [dot]; grind
  have cross : dot w e = k*(p*dot u u+q*dot u v) := by
    dsimp only [e, w]; rw [tangent]; dsimp [lin, dot]; grind
  have positive : 0 < dot e e := denom ▸ mul_pos (mul_self_pos.mpr hk) hu
  have coefficient : scale * dot e e = 2*dot w e := div_mul_cancel₀ _ (ne_of_gt positive)
  rw [denom, cross] at coefficient
  have factor : scale*k = 2*p+correction u v q := by
    apply mul_right_cancel₀ (ne_of_gt hu)
    calc
      scale*k*dot u u = 2*(p*dot u u+q*dot u v) := by
        apply mul_left_cancel₀ hk
        grind
      _ = (2*p+correction u v q)*dot u u := by
        rw [add_mul, correction_cancel _ _ _ hu]
        grind
  have pair : reflected m w =
      ((scale*k)*u.1-w.1, (scale*k)*u.2-w.2) := by
    change (scale*e.1-w.1,scale*e.2-w.2) = _
    have he : e = (k*u.1,k*u.2) := tangent
    rw [he]
    apply Prod.ext <;> dsimp only <;> grind
  change reflected m w = _
  rw [pair, factor]
  apply Prod.ext <;> dsimp [w,lin] <;> grind

/-- Starting from an acute vertex, every reflection on a line parallel to u
alternates exactly these two velocities. This remains true even when the
different mirrors along those lines have different lengths or orientations. -/
theorem alternate_pair (m : Mirror) (u v : Point) (b c k : ℝ) (hk : k ≠ 0)
    (tangent : m.tangent = (k*u.1,k*u.2)) (hu : 0 < dot u u) :
    reflected m (lin u v (-b) (-c)) = lin u v (-b-correction u v c) c ∧
    reflected m (lin u v (-b-correction u v c) c) = lin u v (-b) (-c) := by
  constructor
  · rw [reflected_lin m u v _ _ k hk tangent hu, correction_neg _ _ _ hu, neg_neg]
    rfl
  · rw [reflected_lin m u v _ _ k hk tangent hu, sub_add_cancel]

theorem negative_rates (u v : Point) (b c : ℝ) (hu : 0 < dot u u)
    (acute : 0 ≤ dot u v) (hb : 0<b) (hc : 0<c) :
    -b-correction u v c ≤ -b ∧ -b < 0 := by
  have := correction_nonneg u v c hu acute hc.le
  exact ⟨by grind, neg_neg_of_pos hb⟩

/-- Reflection preserves ordinary squared speed for any incoming direction. -/
theorem reflected_speed (m : Mirror) (w : Point) (he : 0 < dot m.tangent m.tangent) :
    dot (reflected m w) (reflected m w) = dot w w := by
  let e := m.tangent
  let k := 2*dot w e / dot e e
  have scale : k*dot e e = 2*dot w e := div_mul_cancel₀ _ (ne_of_gt he)
  calc
    dot (reflected m w) (reflected m w) = dot w w + k*(k*dot e e-2*dot w e) := by
      change (k*e.1-w.1)*(k*e.1-w.1) + (k*e.2-w.2)*(k*e.2-w.2) = _
      dsimp only [dot]; grind
    _ = dot w w := by rw [scale]; simp

/-- A full crossing between the two u-parallel supports consumes one unit
of transverse coordinate. Both possible velocities decrease the other
coordinate by at least b/c during that crossing. -/
theorem full_crossing_drift (b c alpha beta t : ℝ) (hc : 0<c)
    (rate : alpha ≤ -b) (heading : beta = c ∨ beta = -c) (ht : 0<t)
    (full : t*beta = 1 ∨ t*beta = -1) :
    t*c = 1 ∧ t*alpha ≤ -(b/c) := by
  have pos := mul_pos ht hc
  have length : t*c = 1 := by rcases heading with rfl | rfl <;> grind
  refine ⟨length, ?_⟩
  have gain := mul_le_mul_of_nonneg_left rate ht.le
  have mag : t*b = b/c := by
    apply mul_right_cancel₀ (ne_of_gt hc)
    rw [div_mul_cancel₀ _ (ne_of_gt hc)]
    calc t*b*c = (t*c)*b := by grind
         _ = b := by rw [length, one_mul]
  grind

end OMA.S_mo_286155.ParallelogramReflection

/- TrapezoidWedge -/

namespace OMA.S_mo_286155.TrapezoidWedge

noncomputable def side (s : ℝ) (v : Point) : ℝ := v.1-s*v.2

def wall (s a : ℝ) (m : Mirror) : Prop :=
  side s m.startPoint = a ∧ side s m.endPoint = a

def above (m : Mirror) : Prop := 0 ≤ m.startPoint.2 ∧ 0 ≤ m.endPoint.2

theorem side_advance (s : ℝ) (o w : Point) (t : ℝ) :
    side s (advance o w t) = side s o+t*side s w := by dsimp [side,advance]; grind

private theorem tangent_eq {s a : ℝ} {m : Mirror} (h : wall s a m) :
    m.tangent.1 = s*m.tangent.2 := by
  obtain ⟨e,f⟩ := h
  dsimp [side] at e f
  dsimp [Mirror.tangent]; grind

theorem side_hit {s a t : ℝ} {m : Mirror} {r : Ray} (line : wall s a m) (hit : Hit r m t) :
    side s (advance r.origin r.direction t) = a := by
  obtain ⟨u,_,_,meet⟩ := hit.2.1
  have eq := tangent_eq line
  have hz : side s m.tangent=0 := by dsimp [side]; grind
  rw [meet,side_advance,line.1,hz]; simp

theorem side_rate_ne {s a t : ℝ} {m : Mirror} {r : Ray} (line : wall s a m) (hit : Hit r m t) :
    side s r.direction ≠ 0 := by
  intro hz
  have eq := tangent_eq line
  dsimp [side] at hz
  apply hit.2.2
  grind

private theorem above_hit {m : Mirror} {r : Ray} {B t : ℝ}
    (lo : B≤m.startPoint.2 ∧ B≤m.endPoint.2) (hit : Hit r m t) :
    B ≤ (advance r.origin r.direction t).2 := by
  obtain ⟨u,hu,hv,meet⟩ := hit.2.1
  rw [meet]
  have e := mul_le_mul_of_nonneg_left lo.1 (show 0≤1-u by grind)
  have f := mul_le_mul_of_nonneg_left lo.2 hu.le
  dsimp [advance,Mirror.tangent]; grind

private theorem finite_floor {n : ℕ} (f : Fin n → ℝ) : ∃ b, ∀ i, b≤f i := by
  induction n with
  | zero => exact ⟨0,fun i=>Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih fun i=>f i.succ
    exact ⟨min b (f 0),Fin.cases (min_le_right _ _) (fun i => (min_le_left _ _).trans (h i))⟩

private theorem reflection {s a : ℝ} {m : Mirror} (line : wall s a m) (w : Point) :
    ∃ k : ℝ, k*(1+s*s)=2*side s w ∧
      reflected m w=(w.1-k,w.2+s*k) ∧ dot (reflected m w) (reflected m w) = dot w w := by
  let e := m.tangent
  let c := 2*dot w e / dot e e
  let k := w.1-(c*e.1-w.1)
  have he : e.1=s*e.2 := tangent_eq line
  have nz : e.2 ≠ 0 := by
    intro hz
    have z : e.1 = 0 := by rw [he,hz,mul_zero]
    exact m.nondegenerate (Prod.ext (sub_eq_zero.mp z).symm (sub_eq_zero.mp hz).symm)
  have ee : 0 < dot e e := add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr nz)
  have hc : c*dot e e=2*dot w e := div_mul_cancel₀ _ ee.ne'
  dsimp [dot] at hc
  rw [he] at hc
  have hc' : c*e.2*(1+s*s)=2*(w.1*s+w.2) := by
    apply mul_right_cancel₀ nz
    grind
  have id : c*e.2 - w.2=w.2+s*k := by dsimp [k]; rw [he]; grind
  refine ⟨k,?_,?_, ParallelogramReflection.reflected_speed m w ee⟩
  · dsimp [k,side]; rw [he]; grind
  · exact Prod.ext (by change c*e.1-w.1 = w.1-k; dsimp [k]; grind) id

private def kinetic (p X Y : ℝ) (w : Point) : Prop :=
  dot w w = X*X+Y*Y ∧ p*X+Y ≤ -p*w.1-w.2

private theorem reflect_kinetic {s a p X Y : ℝ} {m : Mirror} {w : Point}
    (line : wall s a m) (h : kinetic p X Y w)
    (gain : s=p ∨ (s≤p ∧ 0<side s w)) :
    kinetic p X Y (reflected m w) := by
  obtain ⟨k,ke,kp,spd⟩ := reflection line w
  refine ⟨spd.trans h.1,?_⟩
  have e := h.2
  rw [kp]
  dsimp only
  rcases gain with rfl | ⟨hs,hr⟩
  · grind
  · have den : 0<1+s*s := by have := mul_self_nonneg s; grind
    have pos : 0<k*(1+s*s) := by rw [ke]; grind
    have kpos := (mul_pos_iff_of_pos_right den).mp pos
    have := mul_nonneg (sub_nonneg.mpr hs) kpos.le
    grind

private theorem vertical {p X Y : ℝ} {w : Point} (hp : 0≤p) (hy : 0<Y) (hx : p*Y<X)
    (h : kinetic p X Y w) : w.2 ≤ -(Y/2) := by
  obtain ⟨hs,hv⟩ := h
  dsimp [dot] at hs
  by_contra! bad
  have xp : 0 < X := (mul_nonneg hp hy.le).trans_lt hx
  have kpos : 0≤2*p*X+Y := by have := mul_nonneg hp xp.le; grind
  have klt : 2*p*X+Y < -(2*p*w.1) := by grind
  have sq := mul_self_lt_mul_self kpos klt
  have one := mul_nonneg (mul_self_nonneg p) (mul_self_nonneg w.2)
  have two := mul_nonneg (mul_nonneg hp hy.le) (sub_nonneg.mpr hx.le)
  have three := mul_self_pos.mpr hy.ne'
  have eq := congrArg (fun z : ℝ => 4*p*p*z) hs
  change 4*p*p*(w.1*w.1+w.2*w.2) = 4*p*p*(X*X+Y*Y) at eq
  grind

private theorem speed_bound {p X Y : ℝ} {w : Point} (hp : 0≤p) (hy : 0<Y) (hx : p*Y<X)
    (h : kinetic p X Y w) (s : ℝ) :
    |side s w| ≤ (1+|s|)*(X+Y) := by
  have xp : 0 < X := (mul_nonneg hp hy.le).trans_lt hx
  have bd : X*X+Y*Y ≤ (X+Y)*(X+Y) := by have := mul_nonneg xp.le hy.le; grind
  have eq := h.1
  dsimp [dot] at eq
  have bx : |w.1|≤X+Y := by
    by_contra! small
    have := mul_self_lt_mul_self (add_nonneg xp.le hy.le) small
    rw [abs_mul_abs_self] at this
    have := mul_self_nonneg w.2
    grind
  have by' : |w.2|≤X+Y := by
    by_contra! small
    have := mul_self_lt_mul_self (add_nonneg xp.le hy.le) small
    rw [abs_mul_abs_self] at this
    have := mul_self_nonneg w.1
    grind
  calc
    |side s w| ≤ |w.1| + |s*w.2| := abs_sub _ _
    _ ≤ (1+|s|)*(X+Y) := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left by' (abs_nonneg s)
      grind


private theorem same_impossible {s a t : ℝ} {m : Mirror} {o w : Point}
    (start : side s o=a) (line : wall s a m) (hit : Hit ⟨o,w⟩ m t) : False := by
  have eq := side_hit line hit
  change side s (advance o w t)=a at eq
  rw [side_advance,start] at eq
  have nz := mul_ne_zero hit.1.ne' (side_rate_ne line hit)
  exact nz (by simpa using eq)

/-- A lower bound on the time needed to cross a gap. -/
private theorem duration {a t K z : ℝ} (size : a ≤ t*|z|) (ht : 0<t)
    (pos : 0<K) (bd : |z|≤ K) : a/K ≤ t := by
  apply (div_le_iff₀ pos).mpr
  exact size.trans (mul_le_mul_of_nonneg_left bd ht.le)

private theorem same_time {s a t u : ℝ} {m m' : Mirror} {o w : Point}
    (line : wall s a m) (line' : wall s a m') (ht : Hit ⟨o,w⟩ m t) (hu : Hit ⟨o,w⟩ m' u) :
    t=u := by
  have t' := side_hit line ht
  have u' := side_hit line' hu
  change side s (advance o w t)=a at t'
  change side s (advance o w u)=a at u'
  rw [side_advance] at t' u'
  apply mul_right_cancel₀ (side_rate_ne line ht)
  grind

private theorem wedge_tail {n : ℕ} (ms : Fin n → Mirror) (l r p q X Y : ℝ)
    (width : l<r) (order : q≤p) (hp : 0≤p) (hy : 0<Y) (hx : p*Y<X)
    (cover : ∀ i, wall p l (ms i) ∨ wall q r (ms i) ∨ above (ms i))
    (o w : Point) (on : side p o=l ∨ side q o=r) (below : o.2≤0) (energy : kinetic p X Y w) :
    Escapes ms ⟨o,w⟩ := by
  have xp : 0<X := (mul_nonneg hp hy.le).trans_lt hx
  let K := (1+max |p| |q|)*(X+Y)
  have Kpos : 0<K := by
    have := (abs_nonneg p).trans (le_max_left |p| |q|)
    exact mul_pos (by grind) (add_pos xp hy)
  let tau := (r-l)/K
  let step := tau*(Y/2)
  have tauPos : 0<tau := div_pos (sub_pos.mpr width) Kpos
  have stepPos : 0<step := mul_pos tauPos (by grind)
  obtain ⟨B,floor⟩ := finite_floor fun i => min (ms i).startPoint.2 (ms i).endPoint.2
  have bounds (i : Fin n) : B≤(ms i).startPoint.2 ∧ B≤(ms i).endPoint.2 :=
    ⟨(floor i).trans (min_le_left _ _),(floor i).trans (min_le_right _ _)⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((o.2-B)/step)
  have b0 := (div_lt_iff₀ stepPos).mp hN
  have budget : o.2 < B+(N:ℝ)*step := by grind
  clear b0 hN
  induction N generalizing o w with
  | zero =>
    simp at budget
    have dy := vertical hp hy hx energy
    apply Escapes.free
    · intro z
      have zz : w.2=0 := congrArg Prod.snd z
      grind
    · intro i t hit
      have e := above_hit (bounds i) hit
      change B ≤ o.2+t*w.2 at e
      have := mul_nonpos_of_nonneg_of_nonpos hit.1.le (show w.2≤0 by grind)
      grind
  | succ n ih =>
    have dy := vertical hp hy hx energy
    have moving : w≠(0,0) := by
      intro z; have zz : w.2=0 := congrArg Prod.snd z; grind
    have ordering : side q o ≤ side p o := by
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr order) below
      dsimp [side]; grind
    have noAbove {i t} (a : above (ms i)) (hit : Hit ⟨o,w⟩ (ms i) t) : False := by
      have e := above_hit a hit
      change 0 ≤ o.2+t*w.2 at e
      have := mul_neg_of_pos_of_neg hit.1 (show w.2<0 by grind)
      grind
    have rate (s : ℝ) (h : s=p ∨ s=q) : |side s w|≤K := by
      apply (speed_bound hp hy hx energy s).trans
      apply mul_le_mul_of_nonneg_right _ (add_nonneg xp.le hy.le)
      rcases h with h | h
      · rw [h]; exact add_le_add_right (le_max_left _ _) 1
      · rw [h]; exact add_le_add_right (le_max_right _ _) 1
    let ray : Ray := ⟨o,w⟩
    by_cases hitExists : ∃ i t, Hit ray (ms i) t
    · obtain ⟨i,t,hit⟩ := hitExists
      have go {s a : ℝ} (line : wall s a (ms i)) (target : side s (advance o w t)=a →
            side p (advance o w t)=l ∨ side q (advance o w t)=r)
          (gain : s=p ∨ s≤p ∧ 0<side s w) (time : tau≤t)
          (only : ∀ j u, Hit ray (ms j) u → wall s a (ms j)) : Escapes ms ray := by
        apply Escapes.bounce ray i t hit
        · intro j u early contact
          exact early.ne (same_time (only j u contact) line contact hit)
        · apply ih
          · exact target (side_hit line hit)
          · change o.2+t*w.2≤0
            have := mul_nonpos_of_nonneg_of_nonpos hit.1.le (show w.2≤0 by grind)
            grind
          · exact reflect_kinetic line energy gain
          · change o.2+t*w.2 < B+(n:ℝ)*step
            rw [Nat.cast_succ] at budget
            have gainY := mul_le_mul_of_nonneg_left dy hit.1.le
            have gainT := mul_le_mul_of_nonneg_right time (show 0≤Y/2 by grind)
            dsimp [step] at budget ⊢
            grind
      rcases on with src | src
      · have only (j u) (h : Hit ray (ms j) u) : wall q r (ms j) := by
          rcases cover j with left | right | high
          · exact (same_impossible src left h).elim
          · exact right
          · exact (noAbove high h).elim
        have line := only i t hit
        have e := side_hit line hit
        change side q (advance o w t)=r at e
        rw [side_advance] at e
        have prod : 0<t*side q w := by grind
        have pos := (mul_pos_iff_of_pos_left hit.1).mp prod
        apply go line Or.inr (.inr ⟨order,pos⟩) _ only
        apply duration _ hit.1 Kpos (rate q (.inr rfl))
        rw [abs_of_pos pos]; grind
      · have only (j u) (h : Hit ray (ms j) u) : wall p l (ms j) := by
          rcases cover j with left | right | high
          · exact left
          · exact (same_impossible src right h).elim
          · exact (noAbove high h).elim
        have line := only i t hit
        have e := side_hit line hit
        change side p (advance o w t)=l at e
        rw [side_advance] at e
        have prod : t*side p w<0 := by grind
        have neg : side p w<0 := by
          by_contra! nn
          exact prod.not_ge (mul_nonneg hit.1.le nn)
        apply go line Or.inl (.inl rfl) _ only
        apply duration _ hit.1 Kpos (rate p (.inl rfl))
        rw [abs_of_neg neg]; grind
    · exact Escapes.free ray moving fun i t h => hitExists ⟨i,t,h⟩

/-- A ray aimed down-left at the left corner cannot be trapped by a
reflection into the widening wedge underneath the lowest horizontal mirror. -/
theorem after_left {n : ℕ} (ms : Fin n → Mirror) (l r p q X Y : ℝ)
    (hwidth : l<r) (horder : q≤p) (hp : 0≤p) (hy : 0<Y) (hx : p*Y<X)
    (cover : ∀ i, wall p l (ms i) ∨ wall q r (ms i) ∨ above (ms i))
    (m : Mirror) (left : wall p l m) : Escapes ms ⟨(l,0),reflected m (-X,-Y)⟩ := by
  apply wedge_tail ms l r p q X Y hwidth horder hp hy hx cover
  · exact Or.inl (by simp [side])
  · exact le_refl _
  · apply reflect_kinetic left _ (Or.inl rfl)
    constructor <;> dsimp [dot] <;> grind

end OMA.S_mo_286155.TrapezoidWedge

/- TrapezoidEscape -/

namespace OMA.S_mo_286155.Trapezoid
open TrapezoidCorner

private theorem wedge_line {m : Mirror} {k c : ℝ} (line : Lateral m k c) :
    TrapezoidWedge.wall k c m := by
  rcases line with ⟨hs,he⟩
  dsimp [TrapezoidWedge.wall,TrapezoidWedge.side]
  grind

/-- Choose the wide base of the cell as y=0, its other parallel as y=h,
and the corner on the more tilted lateral support as the origin. A ray escapes
from every source (a,b) inside the cell. The inequality at the far horizontal
is allowed to be an equality. No assumption on the extension of mirrors beyond
the corners is needed, nor on the order of the inclined lines at height h. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (a b h p q r : ℝ)
    (width : 0 < r) (tilt : |q| ≤ p) (height : 0 < b) (below : b ≤ h)
    (left : p*b < a) (right : a < q*b+r)
    (cover : ∀ i, Horizontal (ms i) 0 ∨ Horizontal (ms i) h ∨
      Lateral (ms i) p 0 ∨ Lateral (ms i) q r) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  have order : q ≤ p := (le_abs_self q).trans tilt
  have ppos := (abs_nonneg q).trans tilt
  have hh := height.trans_le below
  have ahead := (mul_le_mul_of_nonneg_right order height.le).trans left.le
  apply TrapezoidCorner.aim ms a b p q r h height below left ahead right cover
  intro i incident
  rcases incident with base | side
  · rw [TrapezoidBase.reflected_base base,neg_neg]
    exact TrapezoidBase.escape ms h p q r a b hh width height tilt left cover
  · apply TrapezoidWedge.after_left ms 0 r p q a b width order ppos height left _ (ms i) (wedge_line side)
    intro j
    rcases cover j with zero | cap | first | second
    · exact .inr (.inr ⟨zero.1.ge,zero.2.ge⟩)
    · exact .inr (.inr ⟨cap.1.symm ▸ hh.le,cap.2.symm ▸ hh.le⟩)
    · exact .inl (wedge_line first)
    · exact .inr (.inl (wedge_line second))

/-- At the wide base, follow the left wall's outward direction from the
source. The right wall recedes and all horizontal mirrors stay behind. -/
theorem wide_base {n : ℕ} (ms : Fin n → Mirror) (a h p q r : ℝ)
    (left : 0 < a) (right : a < r) (far : 0 ≤ h) (order : q ≤ p)
    (cover : ∀ i, Horizontal (ms i) 0 ∨ Horizontal (ms i) h ∨
      Lateral (ms i) p 0 ∨ Lateral (ms i) q r) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,0),d⟩ := by
  have move : (-p,(-1:ℝ)) ≠ (0,0) := by
    intro z
    have bad := congrArg Prod.snd z
    change (-1:ℝ)=0 at bad
    grind
  refine ⟨_,move,.free _ move ?_⟩
  intro i t hit
  have pos := hit.1
  rcases cover i with hz | hh | hp | hq
  · have meet := TrapezoidBase.base_hit hz hit
    change 0+t*(-1)=0 at meet
    grind
  · have meet := TrapezoidBase.base_hit hh hit
    change 0+t*(-1)=h at meet
    grind
  · have meet := TrapezoidBase.side_hit hp hit
    change a+t*(-p)=p*(0+t*(-1))+0 at meet
    grind
  · have meet := TrapezoidBase.side_hit hq hit
    change a+t*(-p)=q*(0+t*(-1))+r at meet
    have := mul_nonneg pos.le (sub_nonneg.mpr order)
    grind

end OMA.S_mo_286155.Trapezoid

/- MirrorFrame -/

namespace OMA.S_mo_286155.MirrorFrame

/-- An origin change and a Euclidean similarity. The nonzero axis is sent
to positive horizontal. A sign of -1 reverses orientation. -/
structure Frame where
  origin : Point
  target : Point
  axis : Point
  axis_ne : axis ≠ (0,0)
  sign : ℝ
  sign_sq : sign*sign = 1

def aligned (o u : Point) (nonzero : u ≠ (0,0)) : Frame :=
  ⟨o,(0,0),u,nonzero,1,one_mul 1⟩

noncomputable def Frame.scaleSq (F : Frame) : ℝ := dot F.axis F.axis
noncomputable def Frame.vector (F : Frame) (v : Point) : Point :=
  (F.axis.1*v.1+F.axis.2*v.2, F.sign*(F.axis.1*v.2-F.axis.2*v.1))
noncomputable def Frame.point (F : Frame) (p : Point) : Point :=
  let v := F.vector (p.1-F.origin.1,p.2-F.origin.2)
  (F.target.1+v.1,F.target.2+v.2)

theorem scale_pos (F : Frame) : 0 < F.scaleSq := by
  by_cases h : F.axis.1 = 0
  · have hy : F.axis.2 ≠ 0 := fun e => F.axis_ne (Prod.ext h e)
    simpa [Frame.scaleSq,dot,h] using mul_self_pos.mpr hy
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

theorem map_origin (F : Frame) : F.point F.origin = F.target := by
  apply Prod.ext <;> simp [Frame.point,Frame.vector]

theorem map_axis (F : Frame) : F.vector F.axis = (F.scaleSq,0) := by
  apply Prod.ext
  · rfl
  · dsimp [Frame.vector]; grind

theorem vector_dot (F : Frame) (u v : Point) :
    dot (F.vector u) (F.vector v) = F.scaleSq*dot u v := by
  let X := F.axis.1
  let Y := F.axis.2
  calc
    _ = (X*u.1+Y*u.2)*(X*v.1+Y*v.2) +
        (F.sign*F.sign)*((X*u.2-Y*u.1)*(X*v.2-Y*v.1)) := by
      dsimp [Frame.vector,dot,X,Y]; grind
    _ = _ := by rw [F.sign_sq]; dsimp [X,Y,Frame.scaleSq,dot]; grind

theorem vector_det (F : Frame) (u v : Point) :
    (F.vector u).1*(F.vector v).2 - (F.vector u).2*(F.vector v).1 =
      (F.sign*F.scaleSq)*(u.1*v.2-u.2*v.1) := by
  dsimp [Frame.vector,Frame.scaleSq,dot]; grind

theorem vector_zero (F : Frame) : F.vector (0,0) = (0,0) := by simp [Frame.vector]

/-- Inverse linear transformation, including orientation reversal. -/
noncomputable def Frame.unvector (F : Frame) (w : Point) : Point :=
  ((F.axis.1*w.1-F.sign*F.axis.2*w.2)/F.scaleSq,
   (F.axis.2*w.1+F.sign*F.axis.1*w.2)/F.scaleSq)

theorem unvector_vector (F : Frame) (v : Point) : F.unvector (F.vector v) = v := by
  let A := F.axis.1
  let B := F.axis.2
  have nonzero := ne_of_gt (scale_pos F)
  apply Prod.ext
  · apply (div_eq_iff nonzero).mpr
    calc
      _ = A*(A*v.1+B*v.2) -(F.sign*F.sign)*(B*(A*v.2-B*v.1)) := by
        dsimp [Frame.vector,A,B]; grind
      _ = _ := by rw [F.sign_sq]; dsimp [Frame.scaleSq,dot,A,B]; grind
  · apply (div_eq_iff nonzero).mpr
    calc
      _ = B*(A*v.1+B*v.2) +(F.sign*F.sign)*(A*(A*v.2-B*v.1)) := by
        dsimp [Frame.vector,A,B]; grind
      _ = _ := by rw [F.sign_sq]; dsimp [Frame.scaleSq,dot,A,B]; grind

theorem vector_unvector (F : Frame) (w : Point) : F.vector (F.unvector w) = w := by
  let v := F.unvector w
  let A := F.axis.1
  let B := F.axis.2
  have nz := ne_of_gt (scale_pos F)
  have x : v.1 * F.scaleSq = A*w.1-F.sign*B*w.2 := div_mul_cancel₀ _ nz
  have y : v.2 * F.scaleSq = B*w.1+F.sign*A*w.2 := div_mul_cancel₀ _ nz
  apply Prod.ext
  · apply mul_right_cancel₀ nz
    calc
      _ = A*(v.1*F.scaleSq)+B*(v.2*F.scaleSq) := by change (A*v.1+B*v.2)*_ = _; grind
      _ = _ := by rw [x,y]; dsimp [Frame.scaleSq,dot,A,B]; grind
  · apply mul_right_cancel₀ nz
    calc
      _ = F.sign*(A*(v.2*F.scaleSq)-B*(v.1*F.scaleSq)) := by
        change (F.sign*(A*v.2-B*v.1))*_ = _; grind
      _ = (F.sign*F.sign)*((A*A+B*B)*w.2) := by rw [x,y]; grind
      _ = _ := by rw [F.sign_sq]; dsimp [Frame.scaleSq,dot,A,B]; grind

theorem vector_inj (F : Frame) : Function.Injective F.vector :=
  fun x y eq => (unvector_vector F x).symm.trans ((congrArg F.unvector eq).trans (unvector_vector F y))

theorem vector_surj (F : Frame) : Function.Surjective F.vector :=
  fun w => ⟨F.unvector w,vector_unvector F w⟩

theorem vector_ne_zero_iff (F : Frame) (v : Point) : F.vector v ≠ (0,0) ↔ v ≠ (0,0) := by
  exact ⟨fun h z => h (z ▸ vector_zero F), fun h z => h (vector_inj F (z.trans (vector_zero F).symm))⟩

private theorem point_difference (F : Frame) (p q : Point) :
    ((F.point p).1-(F.point q).1,(F.point p).2-(F.point q).2) =
      F.vector (p.1-q.1,p.2-q.2) := by
  apply Prod.ext <;> dsimp [Frame.point,Frame.vector] <;> grind

theorem point_inj (F : Frame) : Function.Injective F.point := by
  intro p q eq
  have diff := (point_difference F p q).symm
  rw [eq,sub_self,sub_self,← vector_zero F] at diff
  have hv := vector_inj F diff
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hv)) (sub_eq_zero.mp (congrArg Prod.snd hv))

theorem point_surj (F : Frame) : Function.Surjective F.point := by
  intro p
  let w : Point := (p.1-F.target.1,p.2-F.target.2)
  let v := F.unvector w
  let q : Point := (F.origin.1+v.1,F.origin.2+v.2)
  have dq : (q.1-F.origin.1,q.2-F.origin.2) = v := by apply Prod.ext <;> dsimp only [q] <;> grind
  refine ⟨q,?_⟩
  unfold Frame.point
  rw [dq,show F.vector v = w from vector_unvector F _]
  apply Prod.ext <;> dsimp [w] <;> grind

noncomputable def Frame.mirror (F : Frame) (m : Mirror) : Mirror :=
  ⟨F.point m.startPoint,F.point m.endPoint, fun eq => m.nondegenerate (point_inj F eq)⟩

noncomputable def Frame.ray (F : Frame) (r : Ray) : Ray := ⟨F.point r.origin,F.vector r.direction⟩

theorem map_tangent (F : Frame) (m : Mirror) : (F.mirror m).tangent = F.vector m.tangent :=
  point_difference F m.endPoint m.startPoint

theorem map_advance (F : Frame) (p v : Point) (t : ℝ) :
    F.point (advance p v t) = advance (F.point p) (F.vector v) t := by
  apply Prod.ext <;> dsimp [Frame.point, Frame.vector, advance] <;> grind

theorem map_reflectingSegment (F : Frame) (p : Point) (m : Mirror) :
    F.point p ∈ (F.mirror m).reflectingSegment ↔ p ∈ m.reflectingSegment := by
  constructor
  · rintro ⟨k,lo,hi,eq⟩
    rw [map_tangent] at eq
    change F.point p = advance (F.point m.startPoint) (F.vector m.tangent) k at eq
    rw [← map_advance] at eq
    exact ⟨k,lo,hi,point_inj F eq⟩
  · rintro ⟨k,lo,hi,rfl⟩
    exact ⟨k,lo,hi,by rw [map_tangent]; exact map_advance F _ _ _⟩

theorem map_closedSegment (F : Frame) (p : Point) (m : Mirror) :
    F.point p ∈ (F.mirror m).closedSegment ↔ p ∈ m.closedSegment := by
  constructor
  · rintro ⟨k,lo,hi,eq⟩
    rw [map_tangent] at eq
    change F.point p = advance (F.point m.startPoint) (F.vector m.tangent) k at eq
    rw [← map_advance] at eq
    exact ⟨k,lo,hi,point_inj F eq⟩
  · rintro ⟨k,lo,hi,rfl⟩
    exact ⟨k,lo,hi,by rw [map_tangent]; exact map_advance F _ _ _⟩

theorem map_transverse (F : Frame) (u v : Point) :
    (F.vector u).1*(F.vector v).2 ≠ (F.vector u).2*(F.vector v).1 ↔ u.1*v.2 ≠ u.2*v.1 := by
  have ns : F.sign ≠ 0 := by intro eq; have h := F.sign_sq; rw [eq,zero_mul] at h; exact zero_ne_one h
  have factor := mul_ne_zero ns (ne_of_gt (scale_pos F))
  rw [← sub_ne_zero, vector_det, ← sub_ne_zero (a := u.1*v.2)]
  exact ⟨fun h z => h (by rw [z,mul_zero]), mul_ne_zero factor⟩

theorem map_hit_iff (F : Frame) (r : Ray) (m : Mirror) (t : ℝ) :
    Hit (F.ray r) (F.mirror m) t ↔ Hit r m t := by
  unfold Hit
  dsimp only [Frame.ray]
  rw [← map_advance, map_reflectingSegment, map_tangent, map_transverse]

theorem map_reflected (F : Frame) (m : Mirror) (w : Point) :
    F.vector (reflected m w) = reflected (F.mirror m) (F.vector w) := by
  let e := m.tangent
  let k := 2*dot w e / dot e e
  have projection : 2*dot (F.vector w) (F.vector e) / dot (F.vector e) (F.vector e) = k := by
    rw [vector_dot,vector_dot,show 2*(F.scaleSq*dot w e)=F.scaleSq*(2*dot w e) by grind]
    exact mul_div_mul_left _ _ (ne_of_gt (scale_pos F))
  unfold reflected
  rw [map_tangent]
  change F.vector (k*e.1-w.1,k*e.2-w.2) =
    ((2*dot (F.vector w) (F.vector e) / dot (F.vector e) (F.vector e))*
      (F.vector e).1-(F.vector w).1,
     (2*dot (F.vector w) (F.vector e) / dot (F.vector e) (F.vector e))*
      (F.vector e).2-(F.vector w).2)
  rw [projection]
  apply Prod.ext <;> dsimp [Frame.vector] <;> grind

private theorem map_outgoing (F : Frame) (r : Ray) (m : Mirror) (t : ℝ) :
    F.ray ⟨advance r.origin r.direction t,reflected m r.direction⟩ =
      ⟨advance (F.ray r).origin (F.ray r).direction t,
       reflected (F.mirror m) (F.ray r).direction⟩ := by
  dsimp only [Frame.ray]
  rw [map_advance,map_reflected]

/-- Every finite first-hit reflection path transfers in both directions,
with the identical mirror indices and time parameters. -/
theorem map_escapes_iff {n : ℕ} (F : Frame) (M : Fin n → Mirror) (r : Ray) :
    Escapes (fun i => F.mirror (M i)) (F.ray r) ↔ Escapes M r := by
  constructor
  · intro path
    have pull {s : Ray} (h : Escapes (fun i => F.mirror (M i)) s) :
        ∀ original : Ray, s = F.ray original → Escapes M original := by
      induction h with
      | free s moving clear =>
        rintro original rfl
        refine .free _ ((vector_ne_zero_iff F _).mp moving) ?_
        exact fun i t hit => clear i t ((map_hit_iff F original (M i) t).mpr hit)
      | bounce s i t hit first _ ih =>
        rintro original rfl
        refine .bounce _ i t ((map_hit_iff F _ _ _).mp hit) ?_ ?_
        · exact fun j u early h => first j u early ((map_hit_iff F original (M j) u).mpr h)
        · exact ih _ (map_outgoing F _ _ _).symm
    exact pull path r rfl
  · intro path
    induction path with
    | free r moving clear =>
      refine .free _ ((vector_ne_zero_iff F _).mpr moving) ?_
      exact fun i t hit => clear i t ((map_hit_iff F r (M i) t).mp hit)
    | bounce r i t hit first _ ih =>
      apply Escapes.bounce _ i t ((map_hit_iff F _ _ _).mpr hit)
      · exact fun j u early h => first j u early ((map_hit_iff F r (M j) u).mp h)
      · rwa [← map_outgoing]

/-- An arbitrary source has an escaping direction in one frame exactly
when its image has one in the other. Surjectivity includes directions
that were not supplied as images in advance. -/
theorem map_source_escape_iff {n : ℕ} (F : Frame) (M : Fin n → Mirror) (s : Point) :
    (∃ v : Point, v ≠ (0,0) ∧ Escapes (fun i => F.mirror (M i)) ⟨F.point s,v⟩) ↔
    (∃ u : Point, u ≠ (0,0) ∧ Escapes M ⟨s,u⟩) := by
  constructor
  · rintro ⟨v,moving,path⟩
    obtain ⟨u,rfl⟩ := vector_surj F v
    exact ⟨u,(vector_ne_zero_iff F _).mp moving,(map_escapes_iff F M ⟨s,u⟩).mp path⟩
  · rintro ⟨u,moving,path⟩
    exact ⟨_,(vector_ne_zero_iff F _).mpr moving,(map_escapes_iff F M ⟨s,u⟩).mpr path⟩

theorem map_disjoint (F : Frame) (m l : Mirror) :
    Disjoint (F.mirror m).closedSegment (F.mirror l).closedSegment ↔
    Disjoint m.closedSegment l.closedSegment := by
  rw [Set.disjoint_left,Set.disjoint_left]
  constructor
  · intro h p hm hl
    exact h ((map_closedSegment F p m).mpr hm) ((map_closedSegment F p l).mpr hl)
  · intro h q hm hl
    obtain ⟨p,rfl⟩ := point_surj F q
    exact h ((map_closedSegment F p m).mp hm) ((map_closedSegment F p l).mp hl)

/-- Translate the source origin and independently reverse either coordinate
axis. Both reflections and the identity are included. -/
noncomputable def axisSigns (o : Point) (ex ey : ℝ) (hx : ex*ex = 1) (hy : ey*ey = 1) : Frame where
  origin := o
  target := (0,0)
  axis := (ex,0)
  axis_ne := by
    intro e
    have h : ex = 0 := congrArg Prod.fst e
    rw [h,zero_mul] at hx
    exact zero_ne_one hx
  sign := ex*ey
  sign_sq := by calc
    (ex*ey)*(ex*ey) = (ex*ex)*(ey*ey) := by grind
    _ = 1 := by rw [hx,hy,one_mul]

theorem axisSigns_vector (o : Point) (ex ey : ℝ) (hx : ex*ex=1) (hy : ey*ey=1) (v : Point) :
    (axisSigns o ex ey hx hy).vector v = (ex*v.1,ey*v.2) := by
  apply Prod.ext
  · simp [Frame.vector,axisSigns]
  · change ex*ey*(ex*v.2-0*v.1) = ey*v.2
    calc _ = (ex*ex)*(ey*v.2) := by grind
         _ = _ := by rw [hx,one_mul]

theorem axisSigns_point (o : Point) (ex ey : ℝ) (hx : ex*ex=1) (hy : ey*ey=1) (p : Point) :
    (axisSigns o ex ey hx hy).point p = (ex*(p.1-o.1),ey*(p.2-o.2)) := by
  unfold Frame.point
  rw [axisSigns_vector]
  simp [axisSigns]

end OMA.S_mo_286155.MirrorFrame

/- TrapezoidNormalize -/

namespace OMA.S_mo_286155.TrapezoidNormalize

open MirrorFrame TrapezoidCorner

/-- The signed-coordinate frame puts the source and the four supporting
lines in the form required by the corner escape theorem. -/
def Normalized {n : ℕ} (ms : Fin n → Mirror) (a b h : ℝ) : Prop :=
  ∃ F : Frame, ∃ a' b' p q r : ℝ, F.point (a,b)=(a',b') ∧
    0<r ∧ |q|≤p ∧ 0≤b' ∧ b'≤h ∧ p*b'<a' ∧ a'<q*b'+r ∧
    ∀ i, Horizontal (F.mirror (ms i)) 0 ∨ Horizontal (F.mirror (ms i)) h ∨
      Lateral (F.mirror (ms i)) p 0 ∨ Lateral (F.mirror (ms i)) q r

private theorem signed_line (ex ey ox oy k c x y : ℝ) (hy : ey*ey=1) :
    ex*(x-ox)-(ex*ey*k)*(ey*(y-oy))-ex*(k*oy+c-ox) = ex*(x-(k*y+c)) := by
  calc
    _ = ex*(x-ox)-ex*k*(ey*ey)*(y-oy)-ex*(k*oy+c-ox) := by grind
    _ = _ := by rw [hy]; grind

private theorem steep {n : ℕ} (ms : Fin n → Mirror) (a b h k c l d : ℝ)
    (hb : 0≤b) (bh : b≤h) (steeper : |l|≤|k|)
    (inside : (k*b+c<a ∧ a<l*b+d) ∨ (l*b+d<a ∧ a<k*b+c))
    (cover : ∀ i, Horizontal (ms i) 0 ∨ Horizontal (ms i) h ∨
      Lateral (ms i) k c ∨ Lateral (ms i) l d) : Normalized ms a b h := by
  obtain ⟨ex,xe,ls,rs⟩ : ∃ ex : ℝ, (ex=1 ∨ ex= -1) ∧
      0<ex*(a-(k*b+c)) ∧ ex*(a-(l*b+d))<0 := by
    rcases inside with left | right
    · exact ⟨1, Or.inl rfl, by grind, by grind⟩
    · exact ⟨-1, Or.inr rfl, by grind, by grind⟩
  obtain ⟨ey,oy,posY,tilt⟩ : ∃ ey oy : ℝ,
      ((ey=1 ∧ oy=0) ∨ (ey= -1 ∧ oy=h)) ∧ ex*ey*k=|k| := by
    rcases xe with rfl | rfl
    · by_cases pos : 0≤k
      · exact ⟨1,0,Or.inl ⟨rfl,rfl⟩,by simp [abs_of_nonneg pos]⟩
      · exact ⟨-1,h,Or.inr ⟨rfl,rfl⟩,by simp [abs_of_neg (lt_of_not_ge pos)]⟩
    · by_cases pos : 0≤k
      · exact ⟨-1,h,Or.inr ⟨rfl,rfl⟩,by simp [abs_of_nonneg pos]⟩
      · exact ⟨1,0,Or.inl ⟨rfl,rfl⟩,by simp [abs_of_neg (lt_of_not_ge pos)]⟩
  have xx : ex*ex=1 := by rcases xe with rfl | rfl <;> simp
  have yy : ey*ey=1 := by rcases posY with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  let ox := k*oy+c
  let F := axisSigns (ox,oy) ex ey xx yy
  let p := ex*ey*k
  let q := ex*ey*l
  let r := ex*(l*oy+d-ox)
  let a' := ex*(a-ox)
  let b' := ey*(b-oy)
  have magnitude : |q|=|l| := by
    dsimp only [q]
    rcases xe with rfl | rfl <;> rcases posY with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  have inclination : |q|≤p := by
    change |q|≤ex*ey*k
    rw [magnitude, tilt]; exact steeper
  have heights : 0≤b' ∧ b'≤h := by
    dsimp only [b']; rcases posY with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> grind
  have left : p*b'<a' := by
    have eq := signed_line ex ey ox oy k c a b yy
    have zero : ex*(k*oy+c-ox)=0 := by simp [ox]
    change ex*ey*k*(ey*(b-oy))<ex*(a-ox)
    rw [zero] at eq
    grind
  have right : a'<q*b'+r := by
    have eq := signed_line ex ey ox oy l d a b yy
    change ex*(a-ox)<ex*ey*l*(ey*(b-oy))+ex*(l*oy+d-ox)
    grind
  have width : 0<r := by
    have le := mul_le_mul_of_nonneg_right ((le_abs_self q).trans inclination) heights.1
    grind
  have point (z : Point) : F.point z = (ex*(z.1-ox),ey*(z.2-oy)) :=
    axisSigns_point (ox,oy) ex ey xx yy z
  refine ⟨F,a',b',p,q,r, point (a,b), width,inclination,heights.1,heights.2,left,right,?_⟩
  have base_line (m : Mirror) (y : ℝ) (atBase : y=0 ∨ y=h) (line : Horizontal m y) :
      Horizontal (F.mirror m) 0 ∨ Horizontal (F.mirror m) h := by
    have changeLine : Horizontal (F.mirror m) (ey*(y-oy)) := by
      change (F.point m.startPoint).2=_ ∧ (F.point m.endPoint).2=_
      rw [point,point]; simp [line.1,line.2]
    have z : ey*(y-oy)=0 ∨ ey*(y-oy)=h := by
      rcases posY with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases atBase with rfl | rfl <;> simp
    exact z.elim (fun e => Or.inl (e ▸ changeLine)) (fun e => Or.inr (e ▸ changeLine))
  have lateral_line (m : Mirror) (s t : ℝ) (line : Lateral m s t) :
      Lateral (F.mirror m) (ex*ey*s) (ex*(s*oy+t-ox)) := by
    have endpoint (z : Point) (orig : z.1=s*z.2+t) :
        (F.point z).1=ex*ey*s*(F.point z).2+ex*(s*oy+t-ox) := by
      rw [point]
      have eq := signed_line ex ey ox oy s t z.1 z.2 yy
      rw [orig,sub_self,mul_zero] at eq
      dsimp; rw [orig]; grind
    exact ⟨endpoint m.startPoint line.1, endpoint m.endPoint line.2⟩
  intro i
  rcases cover i with line | line | line | line
  · rcases base_line (ms i) 0 (Or.inl rfl) line with hz | hh
    · exact Or.inl hz
    · exact Or.inr (Or.inl hh)
  · rcases base_line (ms i) h (Or.inr rfl) line with hz | hh
    · exact Or.inl hz
    · exact Or.inr (Or.inl hh)
  · have on := lateral_line (ms i) k c line
    have zero : ex*(k*oy+c-ox)=0 := by simp [ox]
    rw [zero] at on
    exact Or.inr (Or.inr (Or.inl on))
  · exact Or.inr (Or.inr (Or.inr (lateral_line (ms i) l d line)))

/-- The source lies in the closed strip between the parallel supports and strictly
between the lateral supports at its height. Either lateral support may lie
on the left and either may have the larger absolute inclination. -/
theorem normalize {n : ℕ} (ms : Fin n → Mirror) (a b h k₀ c₀ k₁ c₁ : ℝ)
    (height : 0≤b) (below : b≤h)
    (inside : (k₀*b+c₀<a ∧ a<k₁*b+c₁) ∨ (k₁*b+c₁<a ∧ a<k₀*b+c₀))
    (cover : ∀ i, Horizontal (ms i) 0 ∨ Horizontal (ms i) h ∨
      Lateral (ms i) k₀ c₀ ∨ Lateral (ms i) k₁ c₁) : Normalized ms a b h := by
  rcases le_total |k₁| |k₀| with first | second
  · exact steep ms a b h k₀ c₀ k₁ c₁ height below first inside cover
  · apply steep ms a b h k₁ c₁ k₀ c₀ height below second inside.symm
    intro i
    rcases cover i with zero | high | left | right
    · exact Or.inl zero
    · exact Or.inr (Or.inl high)
    · exact Or.inr (Or.inr (Or.inr left))
    · exact Or.inr (Or.inr (Or.inl right))

end OMA.S_mo_286155.TrapezoidNormalize

/- TrapezoidStrip -/

namespace OMA.S_mo_286155.TrapezoidStrip
open TrapezoidCorner

private theorem clear_sides {n : ℕ} (ms : Fin n → Mirror) (a b h k₀ c₀ k₁ c₁ dx : ℝ)
    (nonzero : dx ≠ 0)
    (aw₀ : ∀ t : ℝ, 0<t → a+t*dx ≠ k₀*b+c₀)
    (aw₁ : ∀ t : ℝ, 0<t → a+t*dx ≠ k₁*b+c₁)
    (cover : ∀ i, Horizontal (ms i) 0 ∨ Horizontal (ms i) h ∨
      Lateral (ms i) k₀ c₀ ∨ Lateral (ms i) k₁ c₁) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  have moving : (dx,(0:ℝ)) ≠ (0,0) := fun eq => nonzero (congrArg Prod.fst eq)
  refine ⟨_,moving,.free _ moving ?_⟩
  intro i t hit
  have no_base {y : ℝ} (line : Horizontal (ms i) y) : False := by
    apply hit.2.2
    dsimp [Mirror.tangent]
    rw [line.1,line.2]
    grind
  rcases cover i with base | base | side | side
  · exact no_base base
  · exact no_base base
  · exact aw₀ t hit.1 (by simpa [advance] using TrapezoidBase.side_hit side hit)
  · exact aw₁ t hit.1 (by simpa [advance] using TrapezoidBase.side_hit side hit)

/-- In the closed strip between the parallel supports, every point source
has an escaping ray, for any positions and slopes of the two other lines.
Mirrors are allowed to extend past any of the intersections. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (a b h k₀ c₀ k₁ c₁ : ℝ)
    (height : 0 ≤ b) (below : b ≤ h)
    (cover : ∀ i, Horizontal (ms i) 0 ∨ Horizontal (ms i) h ∨
      Lateral (ms i) k₀ c₀ ∨ Lateral (ms i) k₁ c₁) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  by_cases inner : (k₀*b+c₀<a ∧ a<k₁*b+c₁) ∨ (k₁*b+c₁<a ∧ a<k₀*b+c₀)
  · obtain ⟨F,x,y,p,q,r,source,width,tilt,pos,high,left,right,sides⟩ :=
      TrapezoidNormalize.normalize ms a b h k₀ c₀ k₁ c₁ height below inner cover
    apply (MirrorFrame.map_source_escape_iff F ms (a,b)).mp
    rw [source]
    rcases pos.eq_or_lt with eq | positive
    · subst y
      apply Trapezoid.wide_base _ x h p q r _ _ high ((le_abs_self q).trans tilt) sides
      · simpa using left
      · simpa using right
    · exact Trapezoid.escape _ x y h p q r width tilt positive high left right sides
  · by_cases lo : a ≤ k₀*b+c₀ ∧ a ≤ k₁*b+c₁
    · exact clear_sides ms a b h k₀ c₀ k₁ c₁ (-1) (by grind)
        (fun t ht => by grind) (fun t ht => by grind) cover
    · have hi : k₀*b+c₀ ≤ a ∧ k₁*b+c₁ ≤ a := by grind
      exact clear_sides ms a b h k₀ c₀ k₁ c₁ 1 one_ne_zero
        (fun t ht => by grind) (fun t ht => by grind) cover

/-- The strip theorem in any Euclidean similarity frame. -/
theorem escape_in_frame {n : ℕ} (F : MirrorFrame.Frame) (ms : Fin n → Mirror)
    (s : Point) (h k₀ c₀ k₁ c₁ : ℝ)
    (height : 0 ≤ (F.point s).2) (below : (F.point s).2 ≤ h)
    (cover : ∀ i, Horizontal (F.mirror (ms i)) 0 ∨ Horizontal (F.mirror (ms i)) h ∨
      Lateral (F.mirror (ms i)) k₀ c₀ ∨ Lateral (F.mirror (ms i)) k₁ c₁) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨s,d⟩ :=
  (MirrorFrame.map_source_escape_iff F ms s).mp
    (escape (fun i => F.mirror (ms i)) (F.point s).1 (F.point s).2 h k₀ c₀ k₁ c₁
      height below cover)

end OMA.S_mo_286155.TrapezoidStrip

/- Recession -/

namespace OMA.S_mo_286155

/-- Signed change of side of a supporting line per unit of ray parameter. -/
noncomputable def Mirror.sideRate (m : Mirror) (v : Point) : ℝ :=
  v.1*m.tangent.2 - v.2*m.tangent.1

/-- Signed side of the supporting line. Reversing the mirror endpoints
reverses this sign and the sign of sideRate together. -/
noncomputable def Mirror.signedSide (m : Mirror) (p : Point) : ℝ :=
  (p.1-m.startPoint.1)*m.tangent.2 - (p.2-m.startPoint.2)*m.tangent.1

theorem Mirror.signedSide_advance (m : Mirror) (s v : Point) (t : ℝ) :
    m.signedSide (advance s v t) = m.signedSide s + t * m.sideRate v := by
  dsimp [Mirror.signedSide, Mirror.sideRate, advance]
  grind

theorem Mirror.signedSide_of_segment (m : Mirror) {p : Point}
    (hp : p ∈ m.reflectingSegment) : m.signedSide p = 0 := by
  obtain ⟨s, _, _, rfl⟩ := hp
  dsimp [Mirror.signedSide, advance]
  grind

/-- The oriented ray intersects the entire supporting line transversely at
a positive time exactly when the signed side and its rate have opposite signs.
Starting on the line is allowed: an isolated contact at time zero is excluded. -/
theorem transverse_support_iff (m : Mirror) (source direction : Point) :
    (∃ t : ℝ, 0 < t ∧ m.sideRate direction ≠ 0 ∧
      m.signedSide (advance source direction t) = 0) ↔
      m.signedSide source * m.sideRate direction < 0 := by
  let a := m.signedSide source
  let b := m.sideRate direction
  constructor
  · rintro ⟨t, ht, hb, hz⟩
    rw [Mirror.signedSide_advance] at hz
    change a+t*b = 0 at hz
    change b ≠ 0 at hb
    change a*b < 0
    have pos : 0 < t*(b*b) := mul_pos ht (mul_self_pos.mpr hb)
    have eq : a*b = -(t*(b*b)) := by grind
    rw [eq]
    exact neg_lt_zero.mpr pos
  · intro h
    change a*b < 0 at h
    have hb : b ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at h
      exact (lt_irrefl _) h
    have pos : 0 < b*b := mul_self_pos.mpr hb
    let t := -(a*b)/(b*b)
    have ht : 0 < t := div_pos (neg_pos.mpr h) pos
    have eq : t*(b*b) = -(a*b) := div_mul_cancel₀ _ (ne_of_gt pos)
    have z : (a+t*b)*b = 0 := by grind
    refine ⟨t, ht, hb, ?_⟩
    rw [Mirror.signedSide_advance]
    exact (mul_eq_zero.mp z).resolve_right hb

/-- A nonnegative product for each supporting line certifies a direct
escape, even when the source lies on one or several of the lines. -/
theorem recession_clear {n : ℕ} (mirrors : Fin n → Mirror) (source direction : Point)
    (away : ∀ i, 0 ≤ (mirrors i).signedSide source * (mirrors i).sideRate direction) :
    ∀ i t, ¬ Hit ⟨source, direction⟩ (mirrors i) t := by
  intro i t hit
  have transverse : (mirrors i).sideRate direction ≠ 0 := sub_ne_zero.mpr hit.2.2
  have zero := (mirrors i).signedSide_of_segment hit.2.1
  exact (not_lt_of_ge (away i))
    ((transverse_support_iff _ _ _).mp ⟨t, hit.1, transverse, zero⟩)

theorem recession_escape {n : ℕ} (mirrors : Fin n → Mirror) (source direction : Point)
    (moving : direction ≠ (0, 0))
    (away : ∀ i, 0 ≤ (mirrors i).signedSide source * (mirrors i).sideRate direction) :
    Escapes mirrors ⟨source, direction⟩ :=
  .free _ moving (recession_clear mirrors source direction away)

end OMA.S_mo_286155

/- OneBounce -/

namespace OMA.S_mo_286155

/-- An explicit bound on the chosen escape trajectory. The second constructor
requires an unobstructed outgoing half-line immediately after the first hit. -/
inductive EscapesWithinOne {n : ℕ} (mirrors : Fin n → Mirror) : Ray → Prop where
  | free (r : Ray) (moving : r.direction ≠ (0, 0))
      (clear : ∀ i t, ¬ Hit r (mirrors i) t) : EscapesWithinOne mirrors r
  | bounce (r : Ray) (i : Fin n) (t : ℝ) (hit : Hit r (mirrors i) t)
      (firstHit : ∀ j u, u < t → ¬ Hit r (mirrors j) u)
      (movingOutgoing : reflected (mirrors i) r.direction ≠ (0, 0))
      (clearOutgoing : ∀ j u, ¬ Hit
        ⟨advance r.origin r.direction t, reflected (mirrors i) r.direction⟩ (mirrors j) u) :
      EscapesWithinOne mirrors r

theorem EscapesWithinOne.escapes {n : ℕ} {mirrors : Fin n → Mirror} {r : Ray}
    (h : EscapesWithinOne mirrors r) : Escapes mirrors r := by
  cases h with
  | free moving clear => exact .free _ moving clear
  | bounce i t hit firstHit moving clear =>
    exact .bounce _ i t hit firstHit (.free _ moving clear)

end OMA.S_mo_286155

/- CapApex -/

namespace OMA.S_mo_286155.CapApex

open TrapezoidBase

/-- The apex is the origin. Positive second coordinate points toward the
parallel bases, which are all at levels at least H. -/
def Covers {n : ℕ} (ms : Fin n → Mirror) (H : ℝ) : Prop :=
  ∀ i, (∃ z : ℝ, H ≤ z ∧ base (ms i) z) ∨ (∃ q : ℝ, side (ms i) q 0)

noncomputable def incoming (b p : ℝ) : Ray := ⟨(b*p,p),(-b,-1)⟩

private theorem aim (b p : ℝ) : advance (incoming b p).origin (incoming b p).direction p=(0,0) := by
  apply Prod.ext <;> dsimp [incoming,advance] <;> grind

private theorem incident {m : Mirror} {q : ℝ} (line : side m q 0) :
    m.signedSide (0,0)=0 := by
  obtain ⟨a,b⟩ := line
  dsimp [Mirror.signedSide,Mirror.tangent]
  rw [a,b]
  grind

/-- The reflected downward speed, with its positive denominator cleared.
The formula does not depend on segment length or endpoint order. -/
theorem reflected_height (m : Mirror) (q b : ℝ) (line : side m q 0) :
    (reflected m (-b,-1)).2 * (1+q*q) = q*q-1-2*q*b := by
  have hx : m.tangent.1=q*m.tangent.2 := by
    dsimp [Mirror.tangent]
    rw [line.1,line.2]
    grind
  let e := m.tangent.2
  have he : e ≠ 0 := by
    intro ze
    have sameY : m.endPoint.2=m.startPoint.2 := sub_eq_zero.mp ze
    apply m.nondegenerate
    apply Prod.ext _ sameY.symm
    rw [line.1,line.2,sameY]
  have den : (1+q*q)*e*e ≠ 0 := by
    have pos : 0<1+q*q := by have := mul_self_nonneg q; grind
    exact mul_ne_zero (mul_ne_zero (ne_of_gt pos) he) he
  have norm : dot m.tangent m.tangent = (1+q*q)*e*e := by
    dsimp [dot,e]
    rw [hx]
    grind
  have proj : dot (-b,-1) m.tangent = -(b*q+1)*e := by
    dsimp [dot,e]
    rw [hx]
    grind
  let k := 2*dot (-b,-1) m.tangent / dot m.tangent m.tangent
  have eq : k*dot m.tangent m.tangent = 2*dot (-b,-1) m.tangent :=
    div_mul_cancel₀ _ (norm ▸ den)
  rw [norm,proj] at eq
  change (k*e-(-1))*(1+q*q) = q*q-1-2*q*b
  apply mul_right_cancel₀ he
  grind

private theorem only {n : ℕ} {ms : Fin n → Mirror} {H b p : ℝ} (near : p<H)
    (cover : Covers ms H) {i : Fin n} {t : ℝ} (hit : Hit (incoming b p) (ms i) t) :
    t=p ∧ ∃ q : ℝ, side (ms i) q 0 := by
  rcases cover i with ⟨z,hz,line⟩ | ⟨q,line⟩
  · have h := base_hit line hit
    change p+t*(-1)=z at h
    have pos := hit.1
    grind
  · have h := (ms i).signedSide_of_segment hit.2.1
    have ref : (ms i).signedSide (advance (incoming b p).origin (incoming b p).direction p)=0 := by
      rw [aim,incident line]
    change (ms i).signedSide (advance (incoming b p).origin (incoming b p).direction t)=0 at h
    rw [Mirror.signedSide_advance] at h ref
    have mult : (t-p)*(ms i).sideRate (incoming b p).direction=0 := by grind
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp mult).resolve_right (sub_ne_zero.mpr hit.2.2)),q,line⟩

/-- If no open reflecting segment contains the apex, the aimed shot
escapes directly, including when the apex is a transparent endpoint. -/
theorem direct {n : ℕ} (ms : Fin n → Mirror) (H b p : ℝ) (near : p<H)
    (cover : Covers ms H) (gap : ∀ i, ((0,0):Point) ∉ (ms i).reflectingSegment) :
    ∀ i t, ¬ Hit (incoming b p) (ms i) t := by
  intro i t hit
  have eq := (only near cover hit).1
  subst t
  exact gap i (by simpa only [aim] using hit.2.1)

/-- Aim from (bp,p) at the origin. Only a mirror whose relative interior
contains the apex can impose the angle test. If closures are disjoint, at
most one mirror has to be tested. A zero rate after reflection is allowed. -/
theorem within_one {n : ℕ} (ms : Fin n → Mirror) (H b p : ℝ) (hp : 0<p) (near : p<H)
    (cover : Covers ms H) (angle : ∀ i q, side (ms i) q 0 →
      ((0,0):Point) ∈ (ms i).reflectingSegment → q*q-1-2*q*b ≤ 0) :
    EscapesWithinOne ms (incoming b p) := by
  by_cases contact : ∃ i, Hit (incoming b p) (ms i) p
  · obtain ⟨i,hit⟩ := contact
    obtain ⟨q,line⟩ := (only near cover hit).2
    have present : ((0,0):Point) ∈ (ms i).reflectingSegment := by simpa only [aim] using hit.2.1
    have rate : (reflected (ms i) (incoming b p).direction).2 ≤ 0 := by
      have val := reflected_height (ms i) q b line
      have prod := val.trans_le (angle i q line present)
      exact nonpos_of_mul_nonpos_left prod (by have := mul_self_nonneg q; grind)
    have flipped : (ms i).sideRate (reflected (ms i) (incoming b p).direction) =
        -(ms i).sideRate (incoming b p).direction := by dsimp only [Mirror.sideRate,reflected]; grind
    refine .bounce _ i p hit (fun j t early h => (ne_of_lt early) (only near cover h).1) ?_ ?_
    · intro zero
      rw [zero] at flipped
      simp [Mirror.sideRate] at flipped
      exact hit.2.2 (by grind)
    · rw [aim]
      intro j u h
      rcases cover j with ⟨z,hz,l⟩ | ⟨s,l⟩
      · have hbase := base_hit l h
        change 0+u*(reflected (ms i) (incoming b p).direction).2=z at hbase
        have down := mul_nonpos_of_nonneg_of_nonpos h.1.le rate
        grind
      · have cross := (ms j).signedSide_of_segment h.2.1
        change (ms j).signedSide (advance (0,0) (reflected (ms i) (incoming b p).direction) u)=0 at cross
        rw [Mirror.signedSide_advance,incident l,zero_add] at cross
        exact (mul_ne_zero h.1.ne' (sub_ne_zero.mpr h.2.2)) cross
  · apply EscapesWithinOne.free
    · intro zero
      have bad : (-1:ℝ)=0 := congrArg Prod.snd zero
      grind
    · intro i t hit
      exact contact ⟨i,(only near cover hit).1 ▸ hit⟩

end OMA.S_mo_286155.CapApex

/- ExteriorStrip -/

namespace OMA.S_mo_286155.ExteriorStrip

open TrapezoidCorner

private theorem unique_slope {m : Mirror} {k s : ℝ} (h : Lateral m k 0) (j : Lateral m s 0) :
    k=s := by
  have nz : m.endPoint.2-m.startPoint.2 ≠ 0 := by
    intro e
    have y := sub_eq_zero.mp e
    apply m.nondegenerate (Prod.ext _ y.symm)
    rw [h.1,h.2,y]
  apply mul_right_cancel₀ nz
  have a := h.1
  have b := h.2
  have c := j.1
  have d := j.2
  grind

private theorem incompatible {m : Mirror} {h k : ℝ} (horizontal : Horizontal m h)
    (lateral : Lateral m k 0) : False := by
  have y := horizontal.1.trans horizontal.2.symm
  exact m.nondegenerate (Prod.ext (by rw [lateral.1,lateral.2,y]) y)

private theorem angle_between {s u v : ℝ} (h : s≤u ∧ u≤v ∨ v≤u ∧ u≤s)
    (a : s*s ≤ 1+2*s*v) : s*s-1-2*s*u≤0 := by
  have ss := mul_self_nonneg s
  rcases h with ⟨su,uv⟩ | ⟨vu,us⟩
  · rcases le_total 0 s with pos | neg
    · have := mul_le_mul_of_nonneg_left su pos; grind
    · have := mul_le_mul_of_nonpos_left uv neg; grind
  · rcases le_total 0 s with pos | neg
    · have := mul_le_mul_of_nonneg_left vu pos; grind
    · have := mul_le_mul_of_nonpos_left us neg; grind

private def supported {n : ℕ} (ms : Fin n → Mirror) (h₀ h₁ p q : ℝ) : Prop :=
  ∀ i, Horizontal (ms i) h₀ ∨ Horizontal (ms i) h₁ ∨
    Lateral (ms i) p 0 ∨ Lateral (ms i) q 0

/-- The strict interior of a bounded triangular cell outside both cap levels. -/
def BoundaryTriangle (a b h₀ h₁ p q : ℝ) : Prop :=
  ((p*b<a ∧ a<q*b) ∨ (q*b<a ∧ a<p*b)) ∧
    ((0<b ∧ b<h₀ ∧ b<h₁) ∨ (h₀<b ∧ h₁<b ∧ b<0))

private theorem below {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (lo : b<h₀ ∧ b<h₁) (condition : BoundaryTriangle a b h₀ h₁ p q → (p*p≤1+2*p*q ∧ q*q≤1+2*p*q) ∨
      ∀ i, ((0,0):Point) ∉ (ms i).reflectingSegment)
    (cover : supported ms h₀ h₁ p q) : ∃ d : Point, d≠(0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  by_cases inside : (p*b<a ∧ a<q*b) ∨ (q*b<a ∧ a<p*b)
  · by_cases pos : 0<b
    · let u := a/b
      have source : u*b=a := div_mul_cancel₀ _ pos.ne'
      have between : p≤u ∧ u≤q ∨ q≤u ∧ u≤p := by
        rcases inside with ⟨e,f⟩ | ⟨e,f⟩
        · exact Or.inl ⟨(le_div_iff₀ pos).mpr e.le,(div_le_iff₀ pos).mpr f.le⟩
        · exact Or.inr ⟨(le_div_iff₀ pos).mpr e.le,(div_le_iff₀ pos).mpr f.le⟩
      have cov : CapApex.Covers ms (min h₀ h₁) := by
        intro i
        rcases cover i with h | h | h | h
        · exact Or.inl ⟨_,min_le_left _ _,h⟩
        · exact Or.inl ⟨_,min_le_right _ _,h⟩
        · exact Or.inr ⟨_,h⟩
        · exact Or.inr ⟨_,h⟩
      have apex := CapApex.within_one ms (min h₀ h₁) u b pos (lt_min lo.1 lo.2) cov (by
        intro i k line contact
        obtain ⟨angleP,angleQ⟩ | gap := condition ⟨inside,Or.inl ⟨pos,lo⟩⟩
        · rcases cover i with h | h | h | h
          · exact (incompatible h line).elim
          · exact (incompatible h line).elim
          · rw [unique_slope line h]
            exact angle_between between angleP
          · rw [unique_slope line h]
            exact angle_between (v := p) between.symm (by grind)
        · exact (gap i contact).elim)
      refine ⟨(-u,-1),fun eq => ?_,?_⟩
      · have bad : (-1:ℝ)=0 := congrArg Prod.snd eq
        grind
      · simpa only [CapApex.incoming,source] using apex.escapes
    · have nz : b ≠ 0 := by intro z; rw [z] at inside; simp at inside; grind
      have moving : (a,b) ≠ (0,0) := fun e => nz (congrArg Prod.snd e)
      refine ⟨_,moving,.free _ moving ?_⟩
      intro i t hit
      have noBase {z : ℝ} (high : b<z) (line : Horizontal (ms i) z) : False := by
        have eq := TrapezoidBase.base_hit line hit
        change b+t*b=z at eq
        have := mul_nonpos_of_nonneg_of_nonpos hit.1.le (le_of_not_gt pos)
        grind
      have noSide {s : ℝ} (diff : a≠s*b) (line : Lateral (ms i) s 0) : False := by
        have eq := TrapezoidBase.side_hit line hit
        change a+t*a=s*(b+t*b)+0 at eq
        have z : (1+t)*(a-s*b)=0 := by grind
        have tt := hit.1
        exact (mul_ne_zero (show 1+t≠0 by grind) (sub_ne_zero.mpr diff)) z
      rcases cover i with h | h | h | h
      · exact noBase lo.1 h
      · exact noBase lo.2 h
      · exact noSide (by grind) h
      · exact noSide (by grind) h
  · have horizontal (dx : ℝ) (ne : dx≠0)
        (out : ∀ t : ℝ, 0<t → a+t*dx≠p*b ∧ a+t*dx≠q*b) :
        ∃ d : Point, d≠(0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
      have moving : (dx,(0:ℝ))≠(0,0) := fun e => ne (congrArg Prod.fst e)
      refine ⟨_,moving,.free _ moving ?_⟩
      intro i t hit
      have noBase {z : ℝ} (high : b<z) (line : Horizontal (ms i) z) : False := by
        have eq := TrapezoidBase.base_hit line hit
        change b+t*0=z at eq
        grind
      have noSide {s : ℝ} (diff : a+t*dx≠s*b) (line : Lateral (ms i) s 0) : False := by
        have eq := TrapezoidBase.side_hit line hit
        change a+t*dx=s*(b+t*0)+0 at eq
        grind
      rcases cover i with h | h | h | h
      · exact noBase lo.1 h
      · exact noBase lo.2 h
      · exact noSide (out t hit.1).1 h
      · exact noSide (out t hit.1).2 h
    by_cases left : a≤p*b ∧ a≤q*b
    · exact horizontal (-1) (by grind) (by intro t ht; grind)
    · exact horizontal 1 one_ne_zero (by intro t ht; grind)

/-- Outside the two horizontal levels, the angular inequalities control
the possible reflection at the meeting point of the two oblique lines.
They allow zero vertical speed after that reflection. -/
theorem escape_when {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (exterior : (b<h₀ ∧ b<h₁) ∨ (h₀<b ∧ h₁<b))
    (condition : BoundaryTriangle a b h₀ h₁ p q → (p*p≤1+2*p*q ∧ q*q≤1+2*p*q) ∨
      ∀ i, ((0,0):Point) ∉ (ms i).reflectingSegment)
    (cover : ∀ i, Horizontal (ms i) h₀ ∨ Horizontal (ms i) h₁ ∨
      Lateral (ms i) p 0 ∨ Lateral (ms i) q 0) :
    ∃ d : Point, d≠(0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  rcases exterior with low | high
  · exact below ms a b h₀ h₁ p q low condition cover
  · let F := MirrorFrame.axisSigns (0,0) (-1) (-1) (by simp) (by simp)
    have point (z : Point) : F.point z=(-z.1,-z.2) := by
      rw [MirrorFrame.axisSigns_point]; simp
    apply (MirrorFrame.map_source_escape_iff F ms (a,b)).mp
    rw [point]
    apply below _ (-a) (-b) (-h₀) (-h₁) p q (by grind)
    · intro flipped
      have src : BoundaryTriangle a b h₀ h₁ p q := by
        dsimp [BoundaryTriangle] at flipped ⊢
        grind
      rcases condition src with angles | gap
      · exact Or.inl angles
      · apply Or.inr
        intro i contact
        apply gap i ((MirrorFrame.map_reflectingSegment F (0,0) (ms i)).mp _)
        simpa [point] using contact
    have base {m : Mirror} {h : ℝ} (line : Horizontal m h) : Horizontal (F.mirror m) (-h) := by
      change (F.point m.startPoint).2= -h ∧ (F.point m.endPoint).2= -h
      rw [point, point]; simp [line.1,line.2]
    have side {m : Mirror} {s : ℝ} (line : Lateral m s 0) : Lateral (F.mirror m) s 0 := by
      change (F.point m.startPoint).1=s*(F.point m.startPoint).2+0 ∧
        (F.point m.endPoint).1=s*(F.point m.endPoint).2+0
      rw [point, point]; dsimp; rw [line.1,line.2]; grind
    intro i
    rcases cover i with h | h | h | h
    · exact Or.inl (base h)
    · exact Or.inr (Or.inl (base h))
    · exact Or.inr (Or.inr (Or.inl (side h)))
    · exact Or.inr (Or.inr (Or.inr (side h)))

theorem escape_or_gap {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (exterior : (b<h₀ ∧ b<h₁) ∨ (h₀<b ∧ h₁<b))
    (condition : (p*p≤1+2*p*q ∧ q*q≤1+2*p*q) ∨
      ∀ i, ((0,0):Point) ∉ (ms i).reflectingSegment)
    (cover : ∀ i, Horizontal (ms i) h₀ ∨ Horizontal (ms i) h₁ ∨
      Lateral (ms i) p 0 ∨ Lateral (ms i) q 0) :
    ∃ d : Point, d≠(0,0) ∧ Escapes ms ⟨(a,b),d⟩ :=
  escape_when ms a b h₀ h₁ p q exterior (fun _ => condition) cover

/-- Outside the slab, only a source strictly inside the triangle bounded
by the apex and the nearer parallel support may need an angle or gap test. -/
theorem escape_outside_triangle {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (exterior : (b<h₀ ∧ b<h₁) ∨ (h₀<b ∧ h₁<b))
    (outside : ¬ BoundaryTriangle a b h₀ h₁ p q)
    (cover : ∀ i, Horizontal (ms i) h₀ ∨ Horizontal (ms i) h₁ ∨
      Lateral (ms i) p 0 ∨ Lateral (ms i) q 0) :
    ∃ d : Point, d≠(0,0) ∧ Escapes ms ⟨(a,b),d⟩ :=
  escape_when ms a b h₀ h₁ p q exterior (fun h => (outside h).elim) cover

/-- The global inclination test suffices at either oblique wall. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (exterior : (b<h₀ ∧ b<h₁) ∨ (h₀<b ∧ h₁<b))
    (angleP : p*p ≤ 1+2*p*q) (angleQ : q*q ≤ 1+2*p*q)
    (cover : ∀ i, Horizontal (ms i) h₀ ∨ Horizontal (ms i) h₁ ∨
      Lateral (ms i) p 0 ∨ Lateral (ms i) q 0) :
    ∃ d : Point, d≠(0,0) ∧ Escapes ms ⟨(a,b),d⟩ :=
  escape_or_gap ms a b h₀ h₁ p q exterior (Or.inl ⟨angleP,angleQ⟩) cover

/-- A missing apex gives exterior escape for arbitrary oblique inclinations. -/
theorem escape_of_apex_gap {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (exterior : (b<h₀ ∧ b<h₁) ∨ (h₀<b ∧ h₁<b))
    (gap : ∀ i, ((0,0):Point) ∉ (ms i).reflectingSegment)
    (cover : ∀ i, Horizontal (ms i) h₀ ∨ Horizontal (ms i) h₁ ∨
      Lateral (ms i) p 0 ∨ Lateral (ms i) q 0) :
    ∃ d : Point, d≠(0,0) ∧ Escapes ms ⟨(a,b),d⟩ :=
  escape_or_gap ms a b h₀ h₁ p q exterior (Or.inr gap) cover

end OMA.S_mo_286155.ExteriorStrip

/- SmallAngleEscape -/

namespace OMA.S_mo_286155.SmallAngleEscape

open TrapezoidCorner

/-- Two horizontal bases and two lines through the origin. Slopes describe
horizontal run per unit vertical rise; the relevant angle is with the normal
to the parallel bases. -/
def Supports {n : ℕ} (ms : Fin n → Mirror) (h₀ h₁ p q : ℝ) : Prop :=
  ∀ i, Horizontal (ms i) h₀ ∨ Horizontal (ms i) h₁ ∨
    Lateral (ms i) p 0 ∨ Lateral (ms i) q 0

private noncomputable def translateY (k : ℝ) : MirrorFrame.Frame :=
  MirrorFrame.axisSigns (0,k) 1 1 (one_mul 1) (one_mul 1)

private theorem translateY_point (k : ℝ) (x : Point) :
    (translateY k).point x = (x.1,x.2-k) := by
  unfold translateY
  rw [MirrorFrame.axisSigns_point]
  simp

private theorem translate_horizontal (k h : ℝ) (m : Mirror) (on : Horizontal m h) :
    Horizontal ((translateY k).mirror m) (h-k) := by
  rcases on with ⟨s,e⟩
  change ((translateY k).point m.startPoint).2 = h-k ∧
    ((translateY k).point m.endPoint).2 = h-k
  rw [translateY_point,translateY_point,s,e]
  exact ⟨rfl,rfl⟩

private theorem translate_lateral (k p : ℝ) (m : Mirror) (on : Lateral m p 0) :
    Lateral ((translateY k).mirror m) p (p*k) := by
  rcases on with ⟨s,e⟩
  change ((translateY k).point m.startPoint).1 = p*((translateY k).point m.startPoint).2+p*k ∧
    ((translateY k).point m.endPoint).1 = p*((translateY k).point m.endPoint).2+p*k
  rw [translateY_point,translateY_point]
  constructor <;> dsimp only <;> grind

private theorem between_bases {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (lo : h₀ ≤ b) (hi : b ≤ h₁) (cover : Supports ms h₀ h₁ p q) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  let F := translateY h₀
  apply (MirrorFrame.map_source_escape_iff F ms (a,b)).mp
  rw [show F.point (a,b) = (a,b-h₀) from translateY_point _ _]
  apply TrapezoidStrip.escape _ _ _ (h₁-h₀) p (p*h₀) q (q*h₀) (by grind) (by grind)
  intro i
  rcases cover i with base | base | side | side
  · exact .inl (by simpa only [sub_self,F] using translate_horizontal h₀ h₀ _ base)
  · exact .inr (.inl (translate_horizontal _ _ _ base))
  · exact .inr (.inr (.inl (translate_lateral _ _ _ side)))
  · exact .inr (.inr (.inr (translate_lateral _ _ _ side)))

theorem all_heights {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (distinct : h₀ ≠ h₁) (cover : Supports ms h₀ h₁ p q)
    (external : ((b<h₀ ∧ b<h₁) ∨ (h₀<b ∧ h₁<b)) →
      ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  by_cases outside : (b<h₀ ∧ b<h₁) ∨ (h₀<b ∧ h₁<b)
  · exact external outside
  rcases lt_or_gt_of_ne distinct with ascending | descending
  · exact between_bases ms a b h₀ h₁ p q (by grind) (by grind) cover
  · apply between_bases ms a b h₁ h₀ p q (by grind) (by grind)
    intro i
    rcases cover i with base | base | side
    · exact .inr (.inl base)
    · exact .inl base
    · exact .inr (.inr side)

/-- In the apex frame, the two slope inequalities guarantee escape from an
arbitrary point, including either base and the intersection of the laterals. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (distinct : h₀ ≠ h₁)
    (angleP : 0 ≤ 1-p*p+2*p*q) (angleQ : 0 ≤ 1-q*q+2*p*q)
    (cover : Supports ms h₀ h₁ p q) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  apply all_heights ms a b h₀ h₁ p q distinct cover
  intro outside
  exact ExteriorStrip.escape ms a b h₀ h₁ p q outside (by grind) (by grind) cover

/-- With a transparent apex, the strip and exterior arguments cover every
height without a restriction on either lateral slope. -/
theorem escape_of_apex_gap {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (distinct : h₀ ≠ h₁) (gap : ∀ i, ((0,0):Point) ∉ (ms i).reflectingSegment)
    (cover : Supports ms h₀ h₁ p q) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  apply all_heights ms a b h₀ h₁ p q distinct cover
  intro outside
  exact ExteriorStrip.escape_of_apex_gap ms a b h₀ h₁ p q outside gap cover

/-- Slopes of magnitude at most 1/√3, equivalently at most 30 degrees on
either side of the base normal, satisfy the two slope conditions. -/
theorem thirty_angle_conditions (p q : ℝ) (hp : 3*p*p ≤ 1) (hq : 3*q*q ≤ 1) :
    0 ≤ 1-p*p+2*p*q ∧ 0 ≤ 1-q*q+2*p*q := by
  have nonneg := mul_self_nonneg (p+q)
  constructor <;> grind

theorem escape_thirty {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (distinct : h₀ ≠ h₁) (hp : 3*p*p ≤ 1) (hq : 3*q*q ≤ 1)
    (cover : Supports ms h₀ h₁ p q) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩ := by
  obtain ⟨ap,aq⟩ := thirty_angle_conditions p q hp hq
  exact escape ms a b h₀ h₁ p q distinct ap aq cover

/-- The same statement holds when the apex coordinates are supplied by any
verified Euclidean similarity frame for the original physical configuration. -/
theorem escape_in_frame {n : ℕ} (F : MirrorFrame.Frame) (ms : Fin n → Mirror)
    (s : Point) (h₀ h₁ p q : ℝ) (distinct : h₀ ≠ h₁)
    (angleP : 0 ≤ 1-p*p+2*p*q) (angleQ : 0 ≤ 1-q*q+2*p*q)
    (cover : Supports (fun i => F.mirror (ms i)) h₀ h₁ p q) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨s,d⟩ := by
  apply (MirrorFrame.map_source_escape_iff F ms s).mp
  exact escape _ _ _ _ _ _ _ distinct angleP angleQ cover

/-- Cartesian version allowing both oblique lines to have arbitrary
intercepts. Their intersection is moved to the apex frame. -/
theorem escape_with_intercepts {n : ℕ} (ms : Fin n → Mirror) (s : Point)
    (h₀ h₁ p c₀ q c₁ : ℝ) (levels : h₀ ≠ h₁) (slopes : p ≠ q)
    (angleP : 0 ≤ 1-p*p+2*p*q) (angleQ : 0 ≤ 1-q*q+2*p*q)
    (cover : ∀ i, Horizontal (ms i) h₀ ∨ Horizontal (ms i) h₁ ∨
      Lateral (ms i) p c₀ ∨ Lateral (ms i) q c₁) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨s,d⟩ := by
  let y := (c₁-c₀)/(p-q)
  let x := p*y+c₀
  have diff : y*(p-q) = c₁-c₀ := div_mul_cancel₀ _ (sub_ne_zero.mpr slopes)
  have on_q : x = q*y+c₁ := by dsimp only [x]; grind
  let F := MirrorFrame.axisSigns (x,y) 1 1 (one_mul 1) (one_mul 1)
  have coords (z : Point) : F.point z = (z.1-x,z.2-y) := by
    dsimp only [F]
    rw [MirrorFrame.axisSigns_point]; simp
  have horiz (m : Mirror) (h : ℝ) (on : Horizontal m h) :
      Horizontal (F.mirror m) (h-y) := by
    change (F.point m.startPoint).2=h-y ∧ (F.point m.endPoint).2=h-y
    rw [coords,coords,on.1,on.2]
    exact ⟨rfl,rfl⟩
  have lat (m : Mirror) (r c : ℝ) (origin : x = r*y+c) (on : Lateral m r c) :
      Lateral (F.mirror m) r 0 := by
    change (F.point m.startPoint).1=r*(F.point m.startPoint).2+0 ∧
      (F.point m.endPoint).1=r*(F.point m.endPoint).2+0
    rw [coords,coords]
    rcases on with ⟨start,finish⟩
    constructor <;> dsimp only <;> grind
  apply escape_in_frame F ms s (h₀-y) (h₁-y) p q (by grind) angleP angleQ
  intro i
  rcases cover i with base | base | side | side
  · exact .inl (horiz _ _ base)
  · exact .inr (.inl (horiz _ _ base))
  · exact .inr (.inr (.inl (lat _ _ _ rfl side)))
  · exact .inr (.inr (.inr (lat _ _ _ on_q side)))

end OMA.S_mo_286155.SmallAngleEscape

/- ThreeOrientationLocation -/

namespace OMA.S_mo_286155.ThreeOrientationLocation

/-- In the frame where the two inclined supports meet at the origin, three
necessary conditions for trapping every ray. The source must be in the open
triangle exterior to the horizontal strip, a mirror must reflect at the apex,
and the angular sufficient condition must fail for at least one side. -/
theorem necessary {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (distinct : h₀ ≠ h₁) (cover : SmallAngleEscape.Supports ms h₀ h₁ p q)
    (trapped : ¬ ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩) :
    ExteriorStrip.BoundaryTriangle a b h₀ h₁ p q ∧
    (∃ i, ((0,0):Point) ∈ (ms i).reflectingSegment) ∧
    (1+2*p*q < p*p ∨ 1+2*p*q < q*q) := by
  classical
  refine ⟨?_,?_,?_⟩
  · by_contra outside
    apply trapped
    apply SmallAngleEscape.all_heights ms a b h₀ h₁ p q distinct cover
    intro exterior
    exact ExteriorStrip.escape_outside_triangle ms a b h₀ h₁ p q exterior outside cover
  · by_contra gap
    apply trapped
    exact SmallAngleEscape.escape_of_apex_gap ms a b h₀ h₁ p q distinct
      (fun i member => gap ⟨i,member⟩) cover
  · by_contra bad
    apply trapped
    exact SmallAngleEscape.escape ms a b h₀ h₁ p q distinct (by grind) (by grind) cover

end OMA.S_mo_286155.ThreeOrientationLocation

/- AcuteCapHorizontal -/

namespace OMA.S_mo_286155.AcuteCapHorizontal

open TrapezoidBase

private theorem hit_unique {r : Ray} {m : Mirror} {t u : ℝ} (ht : Hit r m t) (hu : Hit r m u) : t=u := by
  have h := m.signedSide_of_segment ht.2.1
  have j := m.signedSide_of_segment hu.2.1
  rw [Mirror.signedSide_advance] at h j
  apply mul_right_cancel₀ (show m.sideRate r.direction ≠ 0 from sub_ne_zero.mpr ht.2.2)
  grind

private theorem first {n : ℕ} (r : Ray) (ms : Fin n → Mirror) :
    (∀ i t, ¬ Hit r (ms i) t) ∨
    ∃ i t, Hit r (ms i) t ∧ ∀ j u, u<t → ¬ Hit r (ms j) u := by
  induction n with
  | zero => exact Or.inl (fun i => Fin.elim0 i)
  | succ n ih =>
    rcases ih (fun i => ms i.succ) with clear | ⟨i,t,hit,early⟩
    · by_cases existsHead : ∃ u, Hit r (ms 0) u
      · obtain ⟨u,head⟩ := existsHead
        refine Or.inr ⟨0,u,head,Fin.cases ?_ (fun j a _ => clear j a)⟩
        intro a lt ha
        exact lt.ne (hit_unique ha head)
      · exact Or.inl (Fin.cases (fun u h => existsHead ⟨u,h⟩) clear)
    · by_cases earlier : ∃ u, u<t ∧ Hit r (ms 0) u
      · obtain ⟨u,before,head⟩ := earlier
        refine Or.inr ⟨0,u,head,Fin.cases ?_ (fun j a ha => early j a (ha.trans before))⟩
        intro a lt ha
        exact lt.ne (hit_unique ha head)
      · exact Or.inr ⟨i.succ,t,hit,Fin.cases (fun u hu e => earlier ⟨u,hu,e⟩) early⟩

private theorem continue_on_hit {n : ℕ} (ms : Fin n → Mirror) (r : Ray)
    (moving : r.direction ≠ (0,0)) (next : ∀ i t, Hit r (ms i) t →
      Escapes ms ⟨advance r.origin r.direction t,reflected (ms i) r.direction⟩) : Escapes ms r := by
  rcases first r ms with clear | ⟨i,t,hit,early⟩
  · exact .free _ moving clear
  · exact .bounce _ i t hit early (next i t hit)

private theorem finite_upper {n : ℕ} (f : Fin n → ℝ) : ∃ B, ∀ i, f i≤B := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih (fun i => f i.succ)
    exact ⟨max (f 0) B,Fin.cases (le_max_left _ _) (fun i => (h i).trans (le_max_right _ _))⟩

private theorem hit_upper {n : ℕ} (ms : Fin n → Mirror) : ∃ B : ℝ,
    ∀ {r : Ray} {i : Fin n} {t : ℝ}, Hit r (ms i) t → (advance r.origin r.direction t).1≤B := by
  obtain ⟨B,bound⟩ := finite_upper fun i => max (ms i).startPoint.1 (ms i).endPoint.1
  refine ⟨B,?_⟩
  intro r i t hit
  obtain ⟨u,hu,hu',eq⟩ := hit.2.1
  have a := (le_max_left _ _).trans (bound i)
  have b := (le_max_right _ _).trans (bound i)
  have l := mul_le_mul_of_nonneg_left a (show 0≤1-u by grind)
  have h := mul_le_mul_of_nonneg_left b hu.le
  rw [eq]; dsimp [advance,Mirror.tangent]; grind

private theorem forward (p : Point) (X Y s t : ℝ) (sep : s*Y<X)
    (safe : s*p.2≤p.1) (pos : 0<t) : s*(advance p (X,Y) t).2 < (advance p (X,Y) t).1 := by
  have h := mul_lt_mul_of_pos_left sep pos
  dsimp [advance]; grind

/-- Follow all horizontal reflections of a descending ray. A return to the
inclined side occurs above the apex with upward velocity and strict incidence.
Each flight between distinct bases advances the abscissa by a fixed amount. -/
theorem down {n : ℕ} (ms : Fin n → Mirror) (h0 h1 k s X Y : ℝ)
    (gap : h0<h1) (low : h1≤0) (hk : 0<k) (hx : 0<X) (hy : 0<Y)
    (upGuard : s*Y<X) (downGuard : s*(-Y)<X)
    (cover : ∀ i, base (ms i) h0 ∨ base (ms i) h1 ∨ side (ms i) k 0 ∨ side (ms i) s 0)
    (atHigh : ∀ (i : Fin n) (z : Point), side (ms i) k 0 → 0<z.2 → z.1=k*z.2 →
      s*z.2<z.1 → X<k*Y → Escapes ms ⟨z,reflected (ms i) (X,Y)⟩)
    (p : Point) (px : 0≤p.1) (sSafe : s*p.2≤p.1) (kSafe : k*p.2≤p.1) :
    Escapes ms ⟨p,(X,-Y)⟩ := by
  let T := (h1-h0)/Y
  have ht : 0<T := div_pos (sub_pos.mpr gap) hy
  have cross : T*Y=h1-h0 := div_mul_cancel₀ _ hy.ne'
  have kDown : k*(-Y)<X := (mul_neg_of_pos_of_neg hk (neg_neg_of_pos hy)).trans hx
  have moving (v : ℝ) : (X,v) ≠ ((0,0) : Point) := fun e => hx.ne' (congrArg Prod.fst e)
  have vx (o : Point) (v t : ℝ) (xpos : 0≤o.1) (pos : 0<t) : 0<(advance o (X,v) t).1 :=
    add_pos_of_nonneg_of_pos xpos (mul_pos pos hx)
  obtain ⟨B,upper⟩ := hit_upper ms
  have run (N : ℕ) (o : Point) (v : ℝ) (onBase : o.2=h0 ∨ o.2=h1) (xpos : 0<o.1)
      (safe : s*o.2≤o.1) (velocity : v=Y ∨ v= -Y) (last : B<o.1+(N:ℝ)*(T*X)) :
      Escapes ms ⟨o,(X,v)⟩ := by
    induction N generalizing o v with
    | zero =>
      simp at last
      refine .free _ (moving v) ?_
      intro i t hit
      have bound := upper hit
      change o.1+t*X≤B at bound
      have gain := mul_pos hit.1 hx
      grind
    | succ N ih =>
      let ray : Ray := ⟨o,(X,v)⟩
      apply continue_on_hit ms ray (moving v)
      intro i t hit
      let z := advance o (X,v) t
      have xz : 0<z.1 := vx o v t xpos.le hit.1
      have sz : s*z.2<z.1 := forward o X v s t (velocity.elim (fun e => e ▸ upGuard)
        (fun e => e ▸ downGuard)) safe hit.1
      have baseCase (h : ℝ) (which : h=h0 ∨ h=h1) (wall : base (ms i) h) :
          Escapes ms ⟨z,reflected (ms i) (X,v)⟩ := by
        have yz : z.2=h := base_hit wall hit
        have range : t=T := by
          change o.2+t*v=h at yz
          apply mul_right_cancel₀ hy.ne'
          have travel := mul_pos hit.1 hy
          rcases velocity with rfl | rfl <;> rcases onBase with e | e <;>
            rcases which with rfl | rfl <;> grind
        rw [reflected_base wall]
        apply ih z (-v) (which.elim (fun a => Or.inl (yz.trans a)) (fun a => Or.inr (yz.trans a))) xz sz.le
        · rcases velocity with rfl | rfl <;> simp
        · rw [Nat.cast_succ] at last
          change B<o.1+t*X+(N:ℝ)*(T*X)
          rw [range]; grind
      rcases cover i with w | w | w | w
      · exact baseCase h0 (Or.inl rfl) w
      · exact baseCase h1 (Or.inr rfl) w
      · have line : z.1=k*z.2+0 := side_hit w hit
        have kz : z.1=k*z.2 := by simpa using line
        have high : 0<z.2 := pos_of_mul_pos_right (kz ▸ xz) hk.le
        have start : o.2≤0 := onBase.elim (fun e => e ▸ gap.le.trans low) (fun e => e ▸ low)
        have initial : k*o.2<o.1 := (mul_nonpos_of_nonneg_of_nonpos hk.le start).trans_lt xpos
        have inc : v=Y := by
          rcases velocity with yes | neg
          · exact yes
          · have gone := forward o X v k t (neg ▸ kDown) initial.le hit.1
            exact False.elim (gone.ne kz.symm)
        have slope : X<k*v := by
          by_contra contr
          have slack := mul_le_mul_of_nonneg_left (le_of_not_gt contr) hit.1.le
          change o.1+t*X=k*(o.2+t*v) at kz
          grind
        change Escapes ms ⟨z,reflected (ms i) (X,v)⟩
        rw [inc] at slope ⊢
        exact atHigh i z w high kz sz slope
      · have line : z.1=s*z.2+0 := side_hit w hit
        exact False.elim (sz.ne (by simpa using line.symm))
  have restart (o : Point) (v : ℝ) (onBase : o.2=h0 ∨ o.2=h1) (xpos : 0<o.1)
      (safe : s*o.2≤o.1) (velocity : v=Y ∨ v= -Y) : Escapes ms ⟨o,(X,v)⟩ := by
    have step := mul_pos ht hx
    obtain ⟨N,hn⟩ := exists_nat_gt ((B-o.1)/(T*X))
    have bound := (div_lt_iff₀ step).mp hn
    exact run N o v onBase xpos safe velocity (by grind)
  let ray : Ray := ⟨p,(X,-Y)⟩
  apply continue_on_hit ms ray (moving (-Y))
  intro i t hit
  let z := advance p (X,-Y) t
  have xz : 0<z.1 := vx p (-Y) t px hit.1
  have sz : s*z.2<z.1 := forward p X (-Y) s t downGuard sSafe hit.1
  have bounce (h : ℝ) (which : h=h0 ∨ h=h1) (line : base (ms i) h) :
      Escapes ms ⟨z,reflected (ms i) (X,-Y)⟩ := by
    have yz : z.2=h := base_hit line hit
    rw [reflected_base line,neg_neg]
    exact restart z Y (which.elim (fun e => Or.inl (yz.trans e)) (fun e => Or.inr (yz.trans e))) xz sz.le (Or.inl rfl)
  rcases cover i with w | w | w | w
  · exact bounce h0 (Or.inl rfl) w
  · exact bounce h1 (Or.inr rfl) w
  · have line : z.1=k*z.2+0 := side_hit w hit
    exact False.elim ((forward p X (-Y) k t kDown kSafe hit.1).ne (by simpa using line.symm))
  · have line : z.1=s*z.2+0 := side_hit w hit
    exact False.elim (sz.ne (by simpa using line.symm))

end OMA.S_mo_286155.AcuteCapHorizontal

/- AcuteCapRates -/

namespace OMA.S_mo_286155.AcuteCapRates

/-- The change in horizontal velocity on reflecting from x=k*y+c. -/
noncomputable def kick (k X Y : ℝ) : ℝ := 2*(k*Y-X)/(1+k*k)

noncomputable def turn (k X Y : ℝ) : Point :=
  (X+kick k X Y, Y-k*kick k X Y)

theorem denom_pos (k : ℝ) : 0<1+k*k := add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg _)

theorem kick_eq (k X Y : ℝ) : kick k X Y*(1+k*k)=2*(k*Y-X) :=
  div_mul_cancel₀ _ (denom_pos k).ne'

/-- This formula also applies to a downward incoming velocity and to a
mirror anywhere on the indicated line. -/
theorem reflection {m : Mirror} {k c : ℝ} (line : TrapezoidCorner.Lateral m k c) (X Y : ℝ) :
    reflected m (X,Y)=turn k X Y := by
  let e := m.tangent
  let w : Point := (X,Y)
  let coeff := 2*dot w e / dot e e
  have he : e.1=k*e.2 := by
    dsimp [e, Mirror.tangent]; rw [line.1,line.2]; grind
  have nz : e.2≠0 := by
    intro hz
    have he₁ : e.1=0 := by rw [he,hz,mul_zero]
    exact m.nondegenerate (Prod.ext (sub_eq_zero.mp he₁).symm (sub_eq_zero.mp hz).symm)
  have sq : 0<dot e e := add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr nz)
  have coeffEq : coeff*dot e e=2*dot w e := div_mul_cancel₀ _ sq.ne'
  change coeff*(e.1*e.1+e.2*e.2)=2*(X*e.1+Y*e.2) at coeffEq
  rw [he] at coeffEq
  have val : coeff*e.2*(1+k*k)=2*(X*k+Y) := by
    apply mul_right_cancel₀ nz
    grind
  have prod := kick_eq k X Y
  apply Prod.ext
  · change coeff*e.1-X=X+kick k X Y
    rw [he]; apply mul_right_cancel₀ (denom_pos k).ne'
    calc
      _ = k*(coeff*e.2*(1+k*k))-X*(1+k*k) := by grind
      _ = X*(1+k*k)+kick k X Y*(1+k*k) := by rw [val,prod]; grind
      _ = _ := by grind
  · change coeff*e.2-Y=Y-k*kick k X Y
    apply mul_right_cancel₀ (denom_pos k).ne'
    calc
      _ = coeff*e.2*(1+k*k)-Y*(1+k*k) := by grind
      _ = Y*(1+k*k)-k*(kick k X Y*(1+k*k)) := by rw [val,prod]; grind
      _ = _ := by grind

/-- A return to the apex mirror increases horizontal speed and preserves
separation from the other oblique support. If the result points downwards,
its downward speed has decreased by a uniformly positive amount. -/
theorem turn_rates (k s X Y : ℝ) (hk : 0<k) (hx : 0<X) (hy : 0<Y) (entry : X<k*Y)
    (aperture : 0≤1+s*k) (sideUp : 0<X-s*Y) (_sideDown : 0<X+s*Y) :
    X < (turn k X Y).1 ∧ 0 < (turn k X Y).1-k*(turn k X Y).2 ∧
    0 < (turn k X Y).1-s*(turn k X Y).2 ∧
    ((turn k X Y).2≤0 → 0 < (turn k X Y).1+s*(turn k X Y).2 ∧
      -(turn k X Y).2 ≤ Y-2*k*X/(1+k*k)) := by
  let I := kick k X Y
  let D := 1+k*k
  have den : 0<D := denom_pos k
  have jump : 0<I := div_pos (mul_pos (by grind) (sub_pos.mpr entry)) den
  have prod : I*D=2*(k*Y-X) := kick_eq k X Y
  have gap : 0<2*k*X/D := div_pos (mul_pos (mul_pos (by grind) hk) hx) den
  have drift : 2*k*X/D ≤ Y+(Y-k*I) := by
    apply (div_le_iff₀ den).mpr
    calc
      2*k*X ≤ 2*Y+2*k*X := by grind
      _ = 2*Y*D-k*(I*D) := by rw [prod]; dsimp [D]; grind
      _ = (Y+(Y-k*I))*D := by grind
  change X<X+I ∧ 0<X+I-k*(Y-k*I) ∧ 0<X+I-s*(Y-k*I) ∧
    (Y-k*I≤0 → 0<X+I+s*(Y-k*I) ∧ -(Y-k*I)≤Y-2*k*X/D)
  have normal : X+I-k*(Y-k*I) = k*Y-X := by
    calc
      _ = X-k*Y+I*D := by dsimp [D]; grind
      _ = k*Y-X := by rw [prod]; grind
  have other : X+I-s*(Y-k*I) = X-s*Y+I*(1+s*k) := by grind
  have away := mul_nonneg jump.le aperture
  refine ⟨by grind, normal ▸ sub_pos.mpr entry, other ▸ by grind, ?_⟩
  intro down
  constructor
  · by_cases sign : 0≤s
    · have len : -Y≤Y-k*I := by grind
      have weak := mul_le_mul_of_nonneg_left len sign
      grind
    · have weak := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge sign) down
      grind
  · grind

end OMA.S_mo_286155.AcuteCapRates

/- AcuteCapStart -/

namespace OMA.S_mo_286155.AcuteCapStart

open TrapezoidBase

private theorem first_rates {k s X Y I : ℝ} (aperture : 0≤1+k*s)
    (up : 0<Y) (low : s*Y<X) (high : X<k*Y)
    (size : I*(1+k*k)=2*(k*Y-X)) :
    0 < (X+I)-k*(Y-k*I) ∧ 0 < (X+I)-s*(Y-k*I) ∧
    (Y-k*I < 0 → 0<k ∧ 0<X+I ∧ 0<(X+I)+s*(Y-k*I)) := by
  have den : 0<1+k*k := by have h := mul_self_nonneg k; grind
  have step : 0<I := (mul_pos_iff_of_pos_right den).mp (by rw [size]; grind)
  have away : (X+I)-k*(Y-k*I)=k*Y-X := by grind
  have separate : (X+I)-s*(Y-k*I)=(X-s*Y)+(1+k*s)*I := by grind
  refine ⟨away ▸ sub_pos.mpr high, separate ▸ add_pos_of_pos_of_nonneg (sub_pos.mpr low)
    (mul_nonneg aperture step.le), ?_⟩
  intro descending
  have forward : 0<k*I := by grind
  have kp : 0<k := (mul_pos_iff_of_pos_right step).mp forward
  have projected : 0<k*X+Y := by
    have h₁ := mul_lt_mul_of_pos_left low kp
    have h₂ := mul_nonneg aperture up.le
    grind
  have momentum : k*(X+I)+(Y-k*I)=k*X+Y := by grind
  have transient : 0<k*(X+I) := by grind
  have horizontal := (mul_pos_iff_of_pos_left kp).mp transient
  have sum : ((Y-k*I)+Y)*(1+k*k)=2*(k*X+Y) := by
    calc
      _ = 2*Y*(1+k*k)-k*(I*(1+k*k)) := by grind
      _ = _ := by rw [size]; grind
  have magnitude : 0<(Y-k*I)+Y :=
    (mul_pos_iff_of_pos_right den).mp (by rw [sum]; grind)
  refine ⟨kp,horizontal,?_⟩
  rcases le_total s 0 with hs | hs
  · exact add_pos_of_pos_of_nonneg horizontal (mul_nonneg_of_nonpos_of_nonpos hs descending.le)
  · have drift := mul_nonneg hs magnitude.le
    grind

/-- After the first reflection the ray moves towards the exterior of both
apex supports. If it heads down, both vertical signs keep the ray clear
of the shallower support. The right-angle endpoint is included. -/
theorem apex_rates {k s X Y : ℝ} {m : Mirror} (line : side m k 0)
    (_order : s<k) (aperture : 0≤1+k*s) (up : 0<Y) (low : s*Y<X) (high : X<k*Y) :
    let d := reflected m (X,Y)
    0<d.1-k*d.2 ∧ 0<d.1-s*d.2 ∧ (d.2<0 → 0<k ∧ 0<d.1 ∧ 0<d.1+s*d.2) := by
  dsimp only
  rw [AcuteCapRates.reflection line X Y]
  exact first_rates aperture up low high (AcuteCapRates.kick_eq k X Y)

end OMA.S_mo_286155.AcuteCapStart

/- AcuteCapReturn -/

namespace OMA.S_mo_286155.AcuteCapReturn

open TrapezoidBase

private theorem upwards {n : ℕ} (ms : Fin n → Mirror) (h0 h1 k s : ℝ)
    (gap : h0<h1) (low : h1≤0) (cover : ∀ i, base (ms i) h0 ∨ base (ms i) h1 ∨
      side (ms i) k 0 ∨ side (ms i) s 0) (z v : Point) (above : 0≤z.2)
    (rise : 0≤v.2) (outerK : k*z.2≤z.1) (outerS : s*z.2≤z.1)
    (kRate : 0<v.1-k*v.2) (sRate : 0<v.1-s*v.2) : Escapes ms ⟨z,v⟩ := by
  apply Escapes.free
  · intro eq
    change v=(0,0) at eq
    rw [eq] at kRate; simp at kRate
  · intro i t hit
    have ht := hit.1
    have noBase (y : ℝ) (under : y≤0) (line : base (ms i) y) : False := by
      have meet := base_hit line hit
      change z.2+t*v.2=y at meet
      by_cases flat : v.2=0
      · have mir : (ms i).tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
        apply hit.2.2
        change v.1*(ms i).tangent.2=v.2*(ms i).tangent.1
        rw [flat,mir,mul_zero,zero_mul]
      · have inc := mul_pos ht (lt_of_le_of_ne rise (Ne.symm flat))
        grind
    have noSide (c : ℝ) (initial : c*z.2≤z.1) (rate : 0<v.1-c*v.2)
        (line : side (ms i) c 0) : False := by
      have meet := side_hit line hit
      change z.1+t*v.1=c*(z.2+t*v.2)+0 at meet
      have strict := mul_pos ht rate
      grind
    rcases cover i with l | l | l | l
    · exact noBase h0 (gap.le.trans low) l
    · exact noBase h1 low l
    · exact noSide k outerK kRate l
    · exact noSide s outerS sRate l

private theorem descend {n : ℕ} (ms : Fin n → Mirror) (h0 h1 k s X₀ : ℝ)
    (gap : h0<h1) (low : h1≤0) (hk : 0<k) (hx₀ : 0<X₀) (aperture : 0≤1+s*k)
    (cover : ∀ i, base (ms i) h0 ∨ base (ms i) h1 ∨ side (ms i) k 0 ∨ side (ms i) s 0)
    (X Y : ℝ) (minSpeed : X₀≤X) (hy : 0<Y) (plus : s*Y<X) (minus : s*(-Y)<X)
    (p : Point) (px : 0≤p.1) (sSafe : s*p.2≤p.1) (kSafe : k*p.2≤p.1) :
    Escapes ms ⟨p,(X,-Y)⟩ := by
  let δ := 2*k*X₀/(1+k*k)
  have num : 0<2*k := mul_pos (by grind) hk
  have pos : 0<δ := div_pos (mul_pos num hx₀) (AcuteCapRates.denom_pos k)
  obtain ⟨N,hN⟩ := exists_nat_gt (Y/δ)
  have bound : Y<(N:ℝ)*δ := (div_lt_iff₀ pos).mp hN
  clear hN
  induction N generalizing X Y p with
  | zero => simp at bound; grind
  | succ n ih =>
    have hx := hx₀.trans_le minSpeed
    refine AcuteCapHorizontal.down ms h0 h1 k s X Y gap low hk hx hy plus minus cover ?_ p px sSafe kSafe
    intro i z line high origin outside entry
    let w := AcuteCapRates.turn k X Y
    have changeDir : reflected (ms i) (X,Y)=w := AcuteCapRates.reflection line X Y
    rw [changeDir]
    obtain ⟨gain,kOut,sOut,ifDown⟩ := AcuteCapRates.turn_rates k s X Y hk hx hy entry aperture
      (by grind) (by grind)
    change X<w.1 at gain
    change 0<w.1-k*w.2 at kOut
    change 0<w.1-s*w.2 at sOut
    have zpos : 0<z.1 := origin ▸ mul_pos hk high
    by_cases down : w.2<0
    · obtain ⟨alternate,drop⟩ := ifDown down.le
      have portion : δ ≤ 2*k*X/(1+k*k) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left minSpeed num.le) (AcuteCapRates.denom_pos k).le
      have lower : -w.2<(n:ℝ)*δ := by
        change -w.2≤Y-2*k*X/(1+k*k) at drop
        rw [Nat.cast_succ] at bound
        grind
      have next := ih w.1 (-w.2) (minSpeed.trans gain.le) (neg_pos.mpr down)
        (by change 0<w.1+s*w.2 at alternate; grind)
        (by grind) z zpos.le outside.le (le_of_eq origin.symm) lower
      simpa only [neg_neg] using next
    · exact upwards ms h0 h1 k s gap low cover z w high.le (le_of_not_gt down)
        (le_of_eq origin.symm) outside.le kOut sOut

/-- A ray aimed at an apex outside the two parallel bases has just reflected
on the incident line x = k y. A nonobtuse angle between the two incident
lines guarantees escape, including when the first reflection points back
toward the bases. -/
theorem after_apex {n : ℕ} (ms : Fin n → Mirror) (h0 h1 k s X Y : ℝ) (gap : h0<h1)
    (low : h1≤0) (order : s<k) (aperture : 0≤1+k*s) (up : 0<Y)
    (lo : s*Y<X) (hi : X<k*Y)
    (cover : ∀ i, base (ms i) h0 ∨ base (ms i) h1 ∨ side (ms i) k 0 ∨ side (ms i) s 0)
    (m : Mirror) (onM : side m k 0) : Escapes ms ⟨(0,0),reflected m (X,Y)⟩ := by
  let w := reflected m (X,Y)
  obtain ⟨kOut,sOut,ifDown⟩ := AcuteCapStart.apex_rates onM order aperture up lo hi
  change 0<w.1-k*w.2 at kOut
  change 0<w.1-s*w.2 at sOut
  change Escapes ms ⟨(0,0),w⟩
  by_cases down : w.2<0
  · obtain ⟨hk,hx,alt⟩ := ifDown down
    have final := descend ms h0 h1 k s w.1 gap low hk hx (by grind) cover
      w.1 (-w.2) (le_refl _) (neg_pos.mpr down)
      (by change 0<w.1+s*w.2 at alt; grind) (by grind) (0,0) (le_refl _) (by simp) (by simp)
    simpa only [neg_neg] using final
  · exact upwards ms h0 h1 k s gap low cover (0,0) w (le_refl _) (le_of_not_gt down)
      (by simp) (by simp) kOut sOut

end OMA.S_mo_286155.AcuteCapReturn

/- NonobtuseEscape -/

namespace OMA.S_mo_286155.NonobtuseEscape
open TrapezoidCorner

private noncomputable def flip (ey : ℝ) (square : ey*ey=1) : MirrorFrame.Frame :=
  MirrorFrame.axisSigns (0,0) (-1) ey (by simp) square

private theorem flip_point (ey : ℝ) (square : ey*ey=1) (z : Point) :
    (flip ey square).point z = (-z.1,ey*z.2) := by
  unfold flip
  rw [MirrorFrame.axisSigns_point]
  simp

private theorem flip_lateral {m : Mirror} {s ey : ℝ} (square : ey*ey=1) (line : Lateral m s 0) :
    Lateral ((flip ey square).mirror m) (-ey*s) 0 := by
  have pt (z : Point) (onLine : z.1=s*z.2+0) :
      ((flip ey square).point z).1 = -ey*s*((flip ey square).point z).2+0 := by
    rw [flip_point]
    change -z.1 = -ey*s*(ey*z.2)+0
    grind
  exact ⟨pt _ line.1,pt _ line.2⟩

private theorem flip_cover {n : ℕ} {ms : Fin n → Mirror} {h₀ h₁ k s ey : ℝ}
    (square : ey*ey=1) (cover : SmallAngleEscape.Supports ms h₀ h₁ k s) :
    SmallAngleEscape.Supports (fun i => (flip ey square).mirror (ms i))
      (ey*h₀) (ey*h₁) (-ey*k) (-ey*s) := by
  have base {m : Mirror} {c : ℝ} (line : Horizontal m c) :
      Horizontal ((flip ey square).mirror m) (ey*c) := by
    change ((flip ey square).point m.startPoint).2=_ ∧ ((flip ey square).point m.endPoint).2=_
    rw [flip_point,flip_point]
    simp [line.1,line.2]
  intro i
  rcases cover i with h | h | h | h
  · exact .inl (base h)
  · exact .inr (.inl (base h))
  · exact .inr (.inr (.inl (flip_lateral square h)))
  · exact .inr (.inr (.inr (flip_lateral square h)))

private theorem swap_caps {n : ℕ} {ms : Fin n → Mirror} {h₀ h₁ k s : ℝ}
    (cover : SmallAngleEscape.Supports ms h₀ h₁ k s) :
    SmallAngleEscape.Supports ms h₁ h₀ k s := by
  intro i
  rcases cover i with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

private theorem swap_sides {n : ℕ} {ms : Fin n → Mirror} {h₀ h₁ k s : ℝ}
    (cover : SmallAngleEscape.Supports ms h₀ h₁ k s) :
    SmallAngleEscape.Supports ms h₀ h₁ s k := by
  intro i
  rcases cover i with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h.symm)

private theorem post {n : ℕ} (ms : Fin n → Mirror)
    (h₀ h₁ k s X Y : ℝ) (order : h₀<h₁) (low : h₁≤0) (angle : 0≤1+k*s)
    (up : 0<Y) (between : (s*Y<X ∧ X<k*Y) ∨ (k*Y<X ∧ X<s*Y))
    (cover : SmallAngleEscape.Supports ms h₀ h₁ k s) (m : Mirror) (onM : Lateral m k 0) :
    Escapes ms ⟨(0,0),reflected m (X,Y)⟩ := by
  rcases between with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact AcuteCapReturn.after_apex ms h₀ h₁ k s X Y order low ((mul_lt_mul_iff_of_pos_right up).mp (lo.trans hi))
      angle up lo hi cover m onM
  · let F := flip 1 (one_mul 1)
    have point (z : Point) : F.point z=(-z.1,z.2) := by simp [F,flip_point]
    have vec (v : Point) : F.vector v=(-v.1,v.2) := by
      dsimp [F,flip]
      rw [MirrorFrame.axisSigns_vector]
      simp
    have converted : SmallAngleEscape.Supports (fun i => F.mirror (ms i)) h₀ h₁ (-k) (-s) := by
      simpa [F] using flip_cover (one_mul 1) cover
    have mirror : Lateral (F.mirror m) (-k) 0 := by simpa [F] using flip_lateral (one_mul 1) onM
    apply (MirrorFrame.map_escapes_iff F ms _).mp
    change Escapes _ ⟨F.point (0,0),F.vector (reflected m (X,Y))⟩
    rw [point, MirrorFrame.map_reflected,vec]
    simp only [neg_zero]
    have ks : k<s := (mul_lt_mul_iff_of_pos_right up).mp (lo.trans hi)
    exact AcuteCapReturn.after_apex _ h₀ h₁ (-k) (-s) (-X) Y order low (by grind) (by grind) up
      (by grind) (by grind) converted _ mirror

private theorem upper {n : ℕ} (ms : Fin n → Mirror)
    (a b h₀ h₁ p q : ℝ) (ord : h₀<h₁) (caps : h₁<b) (neg : b<0)
    (angle : 0≤1+p*q) (between : (p*b<a ∧ a<q*b) ∨ (q*b<a ∧ a<p*b))
    (cover : SmallAngleEscape.Supports ms h₀ h₁ p q) :
    ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(a,b),v⟩ := by
  let r : Ray := ⟨(a,b),(-a,-b)⟩
  have aim : advance r.origin r.direction 1 = (0,0) := by
    apply Prod.ext <;> dsimp [r,advance] <;> grind
  have move : r.direction ≠ (0,0) := by
    intro eq
    have h := congrArg Prod.snd eq
    change -b=0 at h
    grind
  have only {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t) :
      t=1 ∧ (Lateral (ms i) p 0 ∨ Lateral (ms i) q 0) := by
    have no_base {c : ℝ} (below : c<b) (line : Horizontal (ms i) c) : False := by
      have z := TrapezoidBase.base_hit line hit
      change b+t*(-b)=c at z
      have := mul_pos hit.1 (neg_pos.mpr neg)
      grind
    have side_time {k : ℝ} (diff : a≠k*b) (line : Lateral (ms i) k 0) : t=1 := by
      have z := TrapezoidBase.side_hit line hit
      change a+t*(-a)=k*(b+t*(-b))+0 at z
      have prod : (t-1)*(a-k*b)=0 := by grind
      exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr diff))
    rcases cover i with h | h | h | h
    · exact (no_base (ord.trans caps) h).elim
    · exact (no_base caps h).elim
    · exact ⟨side_time (by grind) h,.inl h⟩
    · exact ⟨side_time (by grind) h,.inr h⟩
  refine ⟨_,move,?_⟩
  change Escapes ms r
  by_cases contact : ∃ i, Hit r (ms i) 1
  · obtain ⟨i,hit⟩ := contact
    refine .bounce r i 1 hit (fun _ _ early h => early.ne (only h).1) ?_
    rw [aim]
    rcases (only hit).2 with line | line
    · exact post ms h₀ h₁ p q (-a) (-b) ord (caps.trans neg).le angle
        (neg_pos.mpr neg) (by grind) cover _ line
    · exact post ms h₀ h₁ q p (-a) (-b) ord (caps.trans neg).le (by grind)
        (neg_pos.mpr neg) (by grind) (swap_sides cover) _ line
  · exact .free r move (fun i t hit => contact ⟨i,(only hit).1 ▸ hit⟩)

private theorem upper_any_order {n : ℕ} (ms : Fin n → Mirror)
    (a b h₀ h₁ p q : ℝ) (distinct : h₀≠h₁) (high : h₀<b ∧ h₁<b) (neg : b<0)
    (angle : 0≤1+p*q) (between : (p*b<a ∧ a<q*b) ∨ (q*b<a ∧ a<p*b))
    (cover : SmallAngleEscape.Supports ms h₀ h₁ p q) :
    ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(a,b),v⟩ := by
  rcases lt_or_gt_of_ne distinct with h | h
  · exact upper ms a b h₀ h₁ p q h high.2 neg angle between cover
  · exact upper ms a b h₁ h₀ p q h high.1 neg angle between (swap_caps cover)

/-- The dot product of the two lateral rays emanating into the triangle
equals 1+p*q. A nonnegative value means its angle at their intersection
is acute or right. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror)
    (a b h₀ h₁ p q : ℝ) (distinct : h₀≠h₁) (angle : 0≤1+p*q)
    (cover : SmallAngleEscape.Supports ms h₀ h₁ p q) :
    ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(a,b),v⟩ := by
  by_contra failed
  obtain ⟨⟨between,cap⟩,_,_⟩ := ThreeOrientationLocation.necessary ms a b h₀ h₁ p q distinct cover failed
  apply failed
  rcases cap with ⟨pos,hh,hh'⟩ | ⟨hh,hh',neg⟩
  · let F := flip (-1) (by simp)
    have point (z : Point) : F.point z=(-z.1,-z.2) := by simp [F,flip_point]
    apply (MirrorFrame.map_source_escape_iff F ms (a,b)).mp
    rw [point]
    have mapped : SmallAngleEscape.Supports (fun i => F.mirror (ms i)) (-h₀) (-h₁) p q := by
      simpa [F] using flip_cover (ey := -1) (by simp) cover
    exact upper_any_order _ (-a) (-b) (-h₀) (-h₁) p q (by grind) (by grind)
      (by grind) angle (by grind) mapped
  · exact upper_any_order ms a b h₀ h₁ p q distinct ⟨hh,hh'⟩ neg angle between cover

/-- In any Euclidean similarity frame aligned with the two parallel
lines, a nonobtuse apex suffices for escape from every source. -/
theorem escape_in_frame {n : ℕ} (F : MirrorFrame.Frame) (ms : Fin n → Mirror)
    (source : Point) (h₀ h₁ p q : ℝ) (distinct : h₀≠h₁) (angle : 0≤1+p*q)
    (cover : SmallAngleEscape.Supports (fun i => F.mirror (ms i)) h₀ h₁ p q) :
    ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨source,v⟩ :=
  (MirrorFrame.map_source_escape_iff F ms source).mp
    (escape (fun i => F.mirror (ms i)) (F.point source).1 (F.point source).2
      h₀ h₁ p q distinct angle cover)

/-- Every putative trap in this family must have its source inside the open
exterior triangle, a reflecting segment at its apex, and an obtuse apex angle. -/
theorem necessary {n : ℕ} (ms : Fin n → Mirror) (a b h₀ h₁ p q : ℝ)
    (distinct : h₀≠h₁) (cover : SmallAngleEscape.Supports ms h₀ h₁ p q)
    (trapped : ¬ ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨(a,b),d⟩) :
    ExteriorStrip.BoundaryTriangle a b h₀ h₁ p q ∧
    (∃ i, ((0,0):Point) ∈ (ms i).reflectingSegment) ∧ 1+p*q < 0 := by
  obtain ⟨triangle,reflector,_⟩ :=
    ThreeOrientationLocation.necessary ms a b h₀ h₁ p q distinct cover trapped
  exact ⟨triangle,reflector,lt_of_not_ge (fun ok => trapped (escape ms a b h₀ h₁ p q distinct ok cover))⟩

end OMA.S_mo_286155.NonobtuseEscape

/- RaySegmentTest -/

namespace OMA.S_mo_286155.RaySegmentTest

/-- The signed doubled area of the oriented triangle with origin s. -/
noncomputable def orient (s a b : Point) : ℝ :=
  (a.1-s.1)*(b.2-s.2) - (a.2-s.2)*(b.1-s.1)

noncomputable def toward (s e : Point) : Point := (e.1-s.1,e.2-s.2)

/-- Eliminating the two intersection parameters gives linear equations
with common determinant q-p. Here t measures progress along the ray,
and u measures progress from the first segment endpoint to the second. -/
private theorem intersection_iff (s e : Point) (m : Mirror) (t u : ℝ) :
    let p := orient s e m.startPoint
    let q := orient s e m.endPoint
    let n := orient s m.startPoint m.endPoint
    q-p ≠ 0 →
    (advance s (toward s e) t = advance m.startPoint m.tangent u ↔
      t*(q-p) = n ∧ u*(q-p) = -p) := by
  dsimp only
  let p := orient s e m.startPoint
  let q := orient s e m.endPoint
  let n := orient s m.startPoint m.endPoint
  let D := q-p
  change D ≠ 0 → (_ ↔ t*D=n ∧ u*D= -p)
  intro nz
  let d := toward s e
  let g := m.tangent
  have det : D = d.1*g.2 - d.2*g.1 := by
    dsimp [D,p,q,orient,d,toward,g,Mirror.tangent]
    grind
  have pval : p = d.1*(m.startPoint.2-s.2) - d.2*(m.startPoint.1-s.1) := rfl
  have nval : n = (m.startPoint.1-s.1)*g.2 - (m.startPoint.2-s.2)*g.1 := by
    dsimp [n,orient,g,Mirror.tangent]
    grind
  constructor
  · intro eq
    have x : s.1+t*d.1 = m.startPoint.1+u*g.1 := congrArg Prod.fst eq
    have y : s.2+t*d.2 = m.startPoint.2+u*g.2 := congrArg Prod.snd eq
    have hx : t*d.1 = m.startPoint.1-s.1+u*g.1 := by grind
    have hy : t*d.2 = m.startPoint.2-s.2+u*g.2 := by grind
    constructor
    · calc
        t*D = (t*d.1)*g.2-(t*d.2)*g.1 := by rw [det]; grind
        _ = n := by rw [hx,hy,nval]; grind
    · calc
        u*D = d.1*(u*g.2)-d.2*(u*g.1) := by rw [det]; grind
        _ = -p := by
          rw [show u*g.1 = s.1+t*d.1-m.startPoint.1 by grind,
            show u*g.2 = s.2+t*d.2-m.startPoint.2 by grind,pval]
          grind
  · rintro ⟨ht,hu⟩
    apply Prod.ext
    · change s.1+t*d.1 = m.startPoint.1+u*g.1
      apply mul_right_cancel₀ nz
      calc
        (s.1+t*d.1)*D = s.1*D + (t*D)*d.1 := by grind
        _ = m.startPoint.1*D + (u*D)*g.1 := by rw [ht,hu,det,nval,pval]; grind
        _ = (m.startPoint.1+u*g.1)*D := by grind
    · change s.2+t*d.2 = m.startPoint.2+u*g.2
      apply mul_right_cancel₀ nz
      calc
        (s.2+t*d.2)*D = s.2*D + (t*D)*d.2 := by grind
        _ = m.startPoint.2*D + (u*D)*g.2 := by rw [ht,hu,det,nval,pval]; grind
        _ = (m.startPoint.2+u*g.2)*D := by grind

/-- A strict intersection of the ray through e and the mirror interior
is decided by three triangle orientations. All vanishings corresponding
to tangencies, endpoint contacts, or zero ray time are excluded. -/
theorem crossing_iff (s e : Point) (m : Mirror) :
    (∃ t : ℝ, Hit ⟨s,toward s e⟩ m t) ↔
    orient s e m.startPoint * orient s e m.endPoint < 0 ∧
      0 < orient s m.startPoint m.endPoint * orient s e m.endPoint := by
  let p := orient s e m.startPoint
  let q := orient s e m.endPoint
  let n := orient s m.startPoint m.endPoint
  let D := q-p
  have det : D = (toward s e).1*m.tangent.2 - (toward s e).2*m.tangent.1 := by
    dsimp [D,p,q,orient,toward,Mirror.tangent]
    grind
  change _ ↔ p*q < 0 ∧ 0 < n*q
  constructor
  · rintro ⟨t,ht,⟨u,ul,uh,eq⟩,transverse⟩
    have nz : D ≠ 0 := det ▸ sub_ne_zero.mpr transverse
    obtain ⟨te,ue⟩ := (intersection_iff s e m t u nz).mp eq
    change t*D = n at te
    change u*D = -p at ue
    have pv : p = -u*D := by grind
    have dv : D = q-p := rfl
    have qv : q = (1-u)*D := by grind
    have square := mul_self_pos.mpr nz
    have pu := mul_pos (mul_pos ul (sub_pos.mpr uh)) square
    have pt := mul_pos (mul_pos ht (sub_pos.mpr uh)) square
    constructor
    · rw [pv,qv]; grind
    · rw [← te,qv]; grind
  · rintro ⟨pq,nq⟩
    have dy : 0 < D*q := by
      have sq := mul_self_nonneg q
      dsimp [D]
      grind
    have nz : D ≠ 0 := by intro z; rw [z,zero_mul] at dy; exact (lt_irrefl _) dy
    have qnz : q ≠ 0 := by intro z; rw [z,mul_zero] at dy; exact (lt_irrefl _) dy
    let t := (n*q)/(D*q)
    let u := -(p*q)/(D*q)
    have ht : 0 < t := div_pos nq dy
    have ul : 0 < u := div_pos (neg_pos.mpr pq) dy
    have uh : u < 1 := by
      apply (div_lt_iff₀ dy).mpr
      have sq := mul_self_pos.mpr qnz
      dsimp [D]
      grind
    have te : t*(D*q) = n*q := div_mul_cancel₀ _ (ne_of_gt dy)
    have ue : u*(D*q) = -(p*q) := div_mul_cancel₀ _ (ne_of_gt dy)
    refine ⟨t,ht,⟨u,ul,uh,?_⟩, sub_ne_zero.mp (det ▸ nz)⟩
    apply (intersection_iff s e m t u nz).mpr
    constructor
    · apply mul_right_cancel₀ qnz
      change t*D*q = n*q
      rwa [mul_assoc]
    · apply mul_right_cancel₀ qnz
      change u*D*q = (-p)*q
      rw [mul_assoc,ue,neg_mul]

/-- When a hit exists its time is uniquely determined by the same three
orientations, with time one marking the target point e. -/
theorem hit_time (s e : Point) (m : Mirror) (t : ℝ) (hit : Hit ⟨s,toward s e⟩ m t) :
    t = orient s m.startPoint m.endPoint /
      (orient s e m.endPoint - orient s e m.startPoint) := by
  let D := orient s e m.endPoint - orient s e m.startPoint
  have nz : D ≠ 0 := by
    have eq : D = (toward s e).1*m.tangent.2 - (toward s e).2*m.tangent.1 := by
      dsimp [D,orient,toward,Mirror.tangent]
      grind
    exact eq ▸ sub_ne_zero.mpr hit.2.2
  obtain ⟨u,_,_,eq⟩ := hit.2.1
  exact (eq_div_iff nz).mpr ((intersection_iff s e m t u nz).mp eq).1

end OMA.S_mo_286155.RaySegmentTest

/- EndpointRayTest -/

namespace OMA.S_mo_286155.EndpointRayTest

open RaySegmentTest

/-- Duplicates in the list do not change the finite direction test. -/
def endpoints {n : ℕ} (ms : Fin n → Mirror) : List Point :=
  (List.ofFn fun i => (ms i).startPoint) ++ (List.ofFn fun i => (ms i).endPoint)

private theorem start_mem {n : ℕ} (ms : Fin n → Mirror) (i : Fin n) :
    (ms i).startPoint ∈ endpoints ms := by
  apply List.mem_append_left
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem end_mem {n : ℕ} (ms : Fin n → Mirror) (i : Fin n) :
    (ms i).endPoint ∈ endpoints ms := by
  apply List.mem_append_right
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem finite_best (pts : List Point) (P : Point → Prop) (f : Point → ℝ)
    (has : ∃ z ∈ pts, P z) : ∃ e ∈ pts, P e ∧ ∀ z ∈ pts, P z → f z ≤ f e := by
  induction pts with
  | nil => simp at has
  | cons a rest ih =>
    by_cases tail : ∃ z ∈ rest, P z
    · obtain ⟨e,mem,ok,best⟩ := ih tail
      by_cases bigger : P a ∧ f e < f a
      · refine ⟨a,List.mem_cons_self,bigger.1,?_⟩
        intro z member good
        rcases List.mem_cons.mp member with rfl | h
        · exact le_refl _
        · exact le_trans (best z h good) bigger.2.le
      · refine ⟨e,List.mem_cons_of_mem _ mem,ok,?_⟩
        intro z member good
        rcases List.mem_cons.mp member with rfl | h
        · exact le_of_not_gt (fun h => bigger ⟨good,h⟩)
        · exact best z h good
    · obtain ⟨z,m,hz⟩ := has
      rcases List.mem_cons.mp m with rfl | m
      · refine ⟨z,List.mem_cons_self,hz,?_⟩
        intro p mem pos
        rcases List.mem_cons.mp mem with rfl | m
        · exact le_refl _
        · exact (tail ⟨p,m,pos⟩).elim
      · exact (tail ⟨z,m,hz⟩).elim

private noncomputable def det (u v : Point) : ℝ := u.1*v.2-u.2*v.1

private theorem plucker (a b c d : Point) :
    det a b * det c d = det a c * det b d - det a d * det b c := by
  dsimp [det]; grind

private theorem dot_cross (w a b : Point) :
    dot w w * det a b = dot w a * det w b - dot w b * det w a := by
  dsimp [det,dot]; grind

private theorem positive_norm (w : Point) (moving : w ≠ (0,0)) : 0 < dot w w := by
  by_cases h : w.1 = 0
  · have ne : w.2 ≠ 0 := fun z => moving (Prod.ext h z)
    simpa [dot,h] using mul_self_pos.mpr ne
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg w.2)

private theorem on_axis (w v : Point) (hw : w ≠ (0,0))
    (along : det w v = 0) (positive : 0 < dot w v) :
    ∃ k : ℝ, 0 < k ∧ v = (k*w.1,k*w.2) := by
  have hn := positive_norm w hw
  let k := dot w v / dot w w
  have eq : k*dot w w = dot w v := div_mul_cancel₀ _ (ne_of_gt hn)
  refine ⟨k,div_pos positive hn,?_⟩
  have ident₁ : v.1 * dot w w = dot w v * w.1 := by
    have eq := congrArg (fun z : ℝ => z*w.2) along
    dsimp [det,dot] at eq ⊢
    grind
  have ident₂ : v.2 * dot w w = dot w v * w.2 := by
    have eq := congrArg (fun z : ℝ => z*w.1) along
    dsimp [det,dot] at eq ⊢
    grind
  apply Prod.ext
  · change v.1=k*w.1
    apply mul_right_cancel₀ (ne_of_gt hn)
    rw [ident₁,←eq]
    grind
  · change v.2=k*w.2
    apply mul_right_cancel₀ (ne_of_gt hn)
    rw [ident₂,←eq]
    grind

private theorem clear_scale {n : ℕ} (ms : Fin n → Mirror) (s w : Point)
    (clear : ∀ i t, ¬ Hit ⟨s,w⟩ (ms i) t) (k : ℝ) (hk : 0 < k) :
    ∀ i t, ¬ Hit ⟨s,(k*w.1,k*w.2)⟩ (ms i) t := by
  intro i t hit
  have pos := mul_pos hit.1 hk
  have eq : advance s w (t*k) = advance s (k*w.1,k*w.2) t := by
    apply Prod.ext <;> dsimp [advance] <;> grind
  apply clear i (t*k) ⟨pos,eq ▸ hit.2.1,?_⟩
  intro flat
  apply hit.2.2
  change k*w.1*(ms i).tangent.2 = k*w.2*(ms i).tangent.1
  change w.1*(ms i).tangent.2 = w.2*(ms i).tangent.1 at flat
  grind

private theorem sign_cross (p q a b d e : ℝ) (de : 0 < e) (sub : a < 0)
    (bp : p < 0) (same : 0 < d*b) (opp : a*b < 0)
    (rel : e*d = p*b-q*a) : 0 < q ∧ 0 < d*q := by
  have hb : 0 < b := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sub.le h)) opp
  have hd : 0 < d := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hb.le)) same
  have ed := mul_pos de hd
  have pb := mul_neg_of_neg_of_pos bp hb
  have hq : 0 < q := by
    by_contra! h
    have := mul_nonneg_of_nonpos_of_nonpos h sub.le
    grind
  exact ⟨hq,mul_pos hd hq⟩

private theorem signed_hit (s E : Point) (m : Mirror) (k : ℝ) (sgn : k=1 ∨ k= -1) :
    (∃ t : ℝ, Hit ⟨s,toward s E⟩ m t) ↔
    (k*orient s E m.startPoint)*(k*orient s E m.endPoint)<0 ∧
    0<(k*orient s m.startPoint m.endPoint)*(k*orient s E m.endPoint) := by
  rw [crossing_iff]
  rcases sgn with rfl | rfl <;> constructor <;> intro h <;> grind

/-- Choose the first endpoint of a nonempty open half-plane encountered when
rotating away from an unobstructed reference direction. An obstructing mirror
would either cross the reference ray or have a closer endpoint. -/
private theorem upper_endpoint {n : ℕ} (ms : Fin n → Mirror) (s W : Point)
    (moving : toward s W ≠ (0,0)) (clear : ∀ i t, ¬ Hit ⟨s,toward s W⟩ (ms i) t)
    (k : ℝ) (sgn : k=1 ∨ k= -1)
    (upper : ∃ p ∈ endpoints ms, 0 < k*orient s W p) :
    ∃ p ∈ endpoints ms, ∀ i t, ¬ Hit ⟨s,toward s p⟩ (ms i) t := by
  let w := toward s W
  let o := fun a b => k*orient s a b
  let b := o W
  let a := fun p => dot w (toward s p)
  have norm := positive_norm w moving
  have identity (p q : Point) : dot w w * o p q = a p*b q - a q*b p := by
    have id := congrArg (fun z : ℝ => k*z) (dot_cross w (toward s p) (toward s q))
    change k*(dot w w * orient s p q) =
      k*(a p*orient s W q-a q*orient s W p) at id
    dsimp only [o,b]
    grind
  have rel (e p q : Point) : b e * o p q = b p * o e q - b q * o e p := by
    have id := congrArg (fun z : ℝ => k*k*z) (plucker w (toward s e) (toward s p) (toward s q))
    change k*k*(orient s W e * orient s p q) =
      k*k*(orient s W p*orient s e q-orient s W q*orient s e p) at id
    dsimp only [o,b]
    grind
  by_cases free : ∃ p ∈ endpoints ms, ∀ i t, ¬ Hit ⟨s,toward s p⟩ (ms i) t
  · exact free
  have axis (p : Point) (mem : p ∈ endpoints ms) (zero : b p=0) : a p ≤ 0 := by
    by_contra! hp
    have nz : k ≠ 0 := by rcases sgn with rfl | rfl <;> grind
    have along : det w (toward s p) = 0 := (mul_eq_zero.mp zero).resolve_left nz
    obtain ⟨c,pos,eq⟩ := on_axis w (toward s p) moving along hp
    apply free
    exact ⟨p,mem,eq ▸ clear_scale ms s w clear c pos⟩
  obtain ⟨E,mem,ePos,best⟩ := finite_best (endpoints ms) (fun p => 0 < b p) (fun p => a p/b p) upper
  have lower (p : Point) (member : p ∈ endpoints ms) (right : o E p < 0) : b p < 0 := by
    have neg := mul_neg_of_pos_of_neg norm right
    have id := identity E p
    by_contra! nonneg
    rcases eq_or_lt_of_le nonneg with zero | pos
    · have nonpos := axis p member zero.symm
      have prod := mul_nonpos_of_nonpos_of_nonneg nonpos ePos.le
      rw [←zero,mul_zero] at id
      grind
    · have compared := (div_le_div_iff₀ pos ePos).mp (best p member pos)
      grind
  refine ⟨E,mem,?_⟩
  intro i t hit
  let p := (ms i).startPoint
  let q := (ms i).endPoint
  have block := (signed_hit s E (ms i) k sgn).mp ⟨t,hit⟩
  change o E p*o E q < 0 ∧ 0 < o p q*o E q at block
  have flip : o q p = -o p q := by dsimp [o,orient]; grind
  have crosses : b p*b q < 0 ∧ 0 < o p q*b q := by
    rcases lt_or_ge (o E p) 0 with first | other
    · have below := lower p (start_mem ms i) first
      obtain ⟨up,forward⟩ := sign_cross _ _ _ _ _ _ ePos first below block.2 block.1 (rel E p q)
      exact ⟨mul_neg_of_neg_of_pos below up,forward⟩
    · have second : o E q < 0 := by
        by_contra! nonneg
        exact (not_lt_of_ge (mul_nonneg other nonneg)) block.1
      have dneg : o p q < 0 := by
        by_contra! nonneg
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos nonneg second.le)) block.2
      have startpos : 0 < o E p := by
        by_contra! nonpos
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos nonpos second.le)) block.1
      have nx : 0 < o q p := by rw [flip]; exact neg_pos.mpr dneg
      have below := lower q (end_mem ms i) second
      obtain ⟨up,_⟩ := sign_cross _ _ _ _ _ _ ePos second below (mul_pos nx startpos)
        (mul_neg_of_neg_of_pos second startpos) (rel E q p)
      exact ⟨mul_neg_of_pos_of_neg up below,mul_pos_of_neg_of_neg dneg below⟩
  obtain ⟨u,h⟩ := (signed_hit s W (ms i) k sgn).mpr crosses
  exact clear i u h

/-- For a nonempty finite mirror family and a source away from the endpoints,
a direct escape exists exactly when some endpoint-directed ray escapes directly.
Endpoint directions may repeat. No general-position assumption is needed. -/
theorem direct_iff_endpoint {n : ℕ} (ms : Fin n → Mirror) (s : Point) (nonempty : 0 < n)
    (distinct : ∀ p ∈ endpoints ms, p ≠ s) :
    (∃ v : Point, v ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨s,v⟩ (ms i) t) ↔
    ∃ p ∈ endpoints ms, ∀ i t, ¬ Hit ⟨s,toward s p⟩ (ms i) t := by
  constructor
  · rintro ⟨v,moving,clear⟩
    let W := advance s v 1
    have repeatDir : toward s W = v := by apply Prod.ext <;> dsimp [toward,W,advance] <;> grind
    have cm : toward s W ≠ (0,0) := repeatDir ▸ moving
    have cf : ∀ i t, ¬ Hit ⟨s,toward s W⟩ (ms i) t := repeatDir ▸ clear
    by_cases up : ∃ p ∈ endpoints ms, 0 < orient s W p
    · apply upper_endpoint ms s W cm cf 1 (Or.inl rfl)
      simpa using up
    by_cases down : ∃ p ∈ endpoints ms, orient s W p < 0
    · apply upper_endpoint ms s W cm cf (-1) (Or.inr rfl)
      obtain ⟨p,member,h⟩ := down
      exact ⟨p,member,by grind⟩
    have flat (p : Point) (hp : p ∈ endpoints ms) : orient s W p = 0 := by
      by_contra! h
      rcases lt_or_gt_of_ne h with neg | pos
      · exact down ⟨p,hp,neg⟩
      · exact up ⟨p,hp,pos⟩
    let i₀ : Fin n := ⟨0,nonempty⟩
    refine ⟨(ms i₀).startPoint,start_mem ms i₀,?_⟩
    intro i t hit
    have norm := positive_norm (toward s W) cm
    have a := flat _ (start_mem ms i)
    have b := flat _ (end_mem ms i)
    have id := dot_cross (toward s W) (toward s (ms i).startPoint) (toward s (ms i).endPoint)
    change dot (toward s W) (toward s W)*orient s (ms i).startPoint (ms i).endPoint =
      _*orient s W (ms i).endPoint - _*orient s W (ms i).startPoint at id
    rw [a,b,mul_zero,mul_zero,sub_zero] at id
    have col := (mul_eq_zero.mp id).resolve_left (ne_of_gt norm)
    have nh := ((crossing_iff s (ms i₀).startPoint (ms i)).mp ⟨t,hit⟩).2
    rw [col,zero_mul] at nh
    exact (lt_irrefl _) nh
  · rintro ⟨p,hp,clear⟩
    refine ⟨toward s p,?_,clear⟩
    intro z
    have x : p.1-s.1=0 := congrArg Prod.fst z
    have y : p.2-s.2=0 := congrArg Prod.snd z
    exact distinct p hp (Prod.ext (sub_eq_zero.mp x) (sub_eq_zero.mp y))

/-- The finite, coordinate-only test for a direct escape uses only signs of
triangle orientations for the source and pairs of segment endpoints. -/
theorem direct_iff_orientation_test {n : ℕ} (ms : Fin n → Mirror) (s : Point) (nonempty : 0 < n)
    (distinct : ∀ p ∈ endpoints ms, p ≠ s) :
    (∃ v : Point, v ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨s,v⟩ (ms i) t) ↔
    ∃ e ∈ endpoints ms, ∀ i, ¬ (orient s e (ms i).startPoint * orient s e (ms i).endPoint < 0 ∧
      0 < orient s (ms i).startPoint (ms i).endPoint * orient s e (ms i).endPoint) := by
  rw [direct_iff_endpoint ms s nonempty distinct]
  constructor
  · rintro ⟨e,member,clear⟩
    refine ⟨e,member,?_⟩
    intro i block
    obtain ⟨t,hit⟩ := (crossing_iff s e (ms i)).mpr block
    exact clear i t hit
  · rintro ⟨e,member,test⟩
    exact ⟨e,member,fun i t hit => test i ((crossing_iff s e (ms i)).mp ⟨t,hit⟩)⟩

/-- As a function of the source, the orientation vanishes on the line through
the two endpoints, and is identically zero when the endpoints coincide. -/
theorem orient_affine (s a b : Point) :
    orient s a b = a.1*b.2-a.2*b.1 + s.1*(a.2-b.2) + s.2*(b.1-a.1) := by
  dsimp [orient]
  grind

/-- The direct-escape answer is constant on each sign cell of the arrangement
of lines through pairs of endpoints, including lower-dimensional cells. -/
theorem direct_same_cell {n : ℕ} (ms : Fin n → Mirror) (s r : Point) (nonempty : 0 < n)
    (awayS : ∀ p ∈ endpoints ms, p ≠ s) (awayR : ∀ p ∈ endpoints ms, p ≠ r)
    (cell : ∀ a ∈ endpoints ms, ∀ b ∈ endpoints ms,
      (orient s a b < 0 ↔ orient r a b < 0) ∧ (0 < orient s a b ↔ 0 < orient r a b)) :
    (∃ v : Point, v ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨s,v⟩ (ms i) t) ↔
    (∃ v : Point, v ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨r,v⟩ (ms i) t) := by
  rw [direct_iff_orientation_test ms s nonempty awayS, direct_iff_orientation_test ms r nonempty awayR]
  have same (e : Point) (he : e ∈ endpoints ms) (i : Fin n) :
      (orient s e (ms i).startPoint * orient s e (ms i).endPoint < 0 ∧
        0 < orient s (ms i).startPoint (ms i).endPoint * orient s e (ms i).endPoint) ↔
      (orient r e (ms i).startPoint * orient r e (ms i).endPoint < 0 ∧
        0 < orient r (ms i).startPoint (ms i).endPoint * orient r e (ms i).endPoint) := by
    obtain ⟨a,b⟩ := cell e he _ (start_mem ms i)
    obtain ⟨c,d⟩ := cell e he _ (end_mem ms i)
    obtain ⟨f,g⟩ := cell _ (start_mem ms i) _ (end_mem ms i)
    simp only [mul_neg_iff,mul_pos_iff]
    grind
  constructor
  · rintro ⟨e,he,clear⟩
    exact ⟨e,he,fun i blocked => clear i ((same e he i).mpr blocked)⟩
  · rintro ⟨e,he,clear⟩
    exact ⟨e,he,fun i blocked => clear i ((same e he i).mp blocked)⟩

end OMA.S_mo_286155.EndpointRayTest

/- ParallelSlice -/

namespace OMA.S_mo_286155.ParallelSlice

noncomputable def reverseDir (u : Point) : Point := (-u.1, -u.2)

/-- The point at signed parameter t on the full source line is an interior,
transverse contact. Endpoints and coincident supporting lines do not count. -/
def Cuts (s u : Point) (m : Mirror) (t : ℝ) : Prop :=
  advance s u t ∈ m.reflectingSegment ∧ m.sideRate u ≠ 0

def ForwardCut (s u : Point) (m : Mirror) : Prop := ∃ t, 0<t ∧ Cuts s u m t
def BackwardCut (s u : Point) (m : Mirror) : Prop := ∃ t, t<0 ∧ Cuts s u m t

def Straddles (s u : Point) (m l : Mirror) : Prop :=
  (BackwardCut s u m ∧ ForwardCut s u l) ∨ (ForwardCut s u m ∧ BackwardCut s u l)

def SliceClear {n : ℕ} (M : Fin n → Mirror) (s u : Point) : Prop :=
  (∀ i t, ¬ Hit ⟨s,u⟩ (M i) t) ∨ (∀ i t, ¬ Hit ⟨s,reverseDir u⟩ (M i) t)

theorem cut_unique {s u : Point} {m : Mirror} {a b : ℝ}
    (ha : Cuts s u m a) (hb : Cuts s u m b) : a = b := by
  have zeroA := m.signedSide_of_segment ha.1
  have zeroB := m.signedSide_of_segment hb.1
  rw [Mirror.signedSide_advance] at zeroA zeroB
  apply mul_right_cancel₀ ha.2
  grind

private theorem backwards (s u : Point) (t : ℝ) :
    advance s (reverseDir u) t = advance s u (-t) := by
  apply Prod.ext <;> dsimp [advance, reverseDir] <;> grind

private theorem rate_reverse (m : Mirror) (u : Point) :
    m.sideRate (reverseDir u) = -m.sideRate u := by dsimp [Mirror.sideRate,reverseDir]; grind

theorem forward_cut_iff (s u : Point) (m : Mirror) :
    ForwardCut s u m ↔ ∃ t, Hit ⟨s,u⟩ m t := by
  constructor
  · rintro ⟨t,pos,inside,trans⟩
    exact ⟨t,pos,inside,sub_ne_zero.mp trans⟩
  · rintro ⟨t,pos,inside,trans⟩
    exact ⟨t,pos,inside,sub_ne_zero.mpr trans⟩

theorem backward_cut_iff (s u : Point) (m : Mirror) :
    BackwardCut s u m ↔ ∃ t, Hit ⟨s,reverseDir u⟩ m t := by
  rw [← forward_cut_iff]
  constructor
  · rintro ⟨t,neg,inside,trans⟩
    exact ⟨-t,neg_pos.mpr neg,by simpa only [backwards, neg_neg] using inside,
      by rw [rate_reverse]; exact neg_ne_zero.mpr trans⟩
  · rintro ⟨t,pos,inside,trans⟩
    exact ⟨-t,neg_lt_zero.mpr pos,by simpa only [backwards] using inside,
      by rw [rate_reverse] at trans; exact neg_ne_zero.mp trans⟩

private theorem separate_indices {n : ℕ} {M : Fin n → Mirror} {s u : Point} {i j : Fin n}
    (back : BackwardCut s u (M i)) (front : ForwardCut s u (M j)) : i ≠ j := by
  obtain ⟨a,neg,ha⟩ := back
  obtain ⟨b,pos,hb⟩ := front
  rintro rfl
  have eq := cut_unique ha hb
  grind

/-- Obstruction in both opposite directions requires two distinct mirrors,
because a transverse intersection fixes a unique signed parameter. -/
theorem both_obstructed_iff {n : ℕ} (M : Fin n → Mirror) (s u : Point) :
    ¬ SliceClear M s u ↔
      ∃ i j, i ≠ j ∧ BackwardCut s u (M i) ∧ ForwardCut s u (M j) := by
  classical
  constructor
  · intro obstruction
    have front : ∃ j, ForwardCut s u (M j) := by
      by_contra none
      exact obstruction (.inl fun j t hit => none ⟨j,(forward_cut_iff _ _ _).mpr ⟨t,hit⟩⟩)
    have back : ∃ i, BackwardCut s u (M i) := by
      by_contra none
      exact obstruction (.inr fun i t hit => none ⟨i,(backward_cut_iff _ _ _).mpr ⟨t,hit⟩⟩)
    obtain ⟨i,hi⟩ := back
    obtain ⟨j,hj⟩ := front
    exact ⟨i,j,separate_indices hi hj,hi,hj⟩
  · rintro ⟨i,j,_,back,front⟩ (plus | minus)
    · obtain ⟨t,hit⟩ := (forward_cut_iff _ _ _).mp front
      exact plus j t hit
    · obtain ⟨t,hit⟩ := (backward_cut_iff _ _ _).mp back
      exact minus i t hit

/-- If only two named mirrors can cross the axis transversely, one of the
two axis rays is free exactly when their interiors fail to straddle the
source. The two designated indices are allowed to coincide. -/
theorem direct_iff_not_straddled {n : ℕ} (M : Fin n → Mirror) (s u : Point) (i j : Fin n)
    (rest : ∀ k, k = i ∨ k = j ∨ (M k).sideRate u = 0) :
    SliceClear M s u ↔ ¬ Straddles s u (M i) (M j) := by
  classical
  constructor
  · intro clear h
    rcases h with ⟨back,front⟩ | ⟨front,back⟩
    · exact ((both_obstructed_iff M s u).mpr ⟨i,j,separate_indices back front,back,front⟩) clear
    · exact ((both_obstructed_iff M s u).mpr ⟨j,i,separate_indices back front,back,front⟩) clear
  · intro absent
    by_contra blind
    obtain ⟨k,l,ne,back,front⟩ := (both_obstructed_iff M s u).mp blind
    obtain ⟨a,na,ha⟩ := back
    obtain ⟨b,pb,hb⟩ := front
    have whereK : k = i ∨ k = j := (rest k).elim Or.inl
      (fun c => c.elim Or.inr (fun z => False.elim (ha.2 z)))
    have whereL : l = i ∨ l = j := (rest l).elim Or.inl
      (fun c => c.elim Or.inr (fun z => False.elim (hb.2 z)))
    rcases whereK with rfl | rfl <;> rcases whereL with rfl | rfl
    · exact ne rfl
    · exact absent (.inl ⟨⟨a,na,ha⟩,⟨b,pb,hb⟩⟩)
    · exact absent (.inr ⟨⟨b,pb,hb⟩,⟨a,na,ha⟩⟩)
    · exact ne rfl

theorem SliceClear.escape {n : ℕ} {M : Fin n → Mirror} {s u : Point}
    (clear : SliceClear M s u) (moving : u ≠ (0,0)) :
    ∃ v, (v = u ∨ v = reverseDir u) ∧ v ≠ (0,0) ∧ Escapes M ⟨s,v⟩ := by
  rcases clear with forward | backward
  · exact ⟨u,.inl rfl,moving,.free _ moving forward⟩
  · have ne : reverseDir u ≠ (0,0) := by
      intro h
      exact moving (Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h)))
    exact ⟨_,.inr rfl,ne,.free _ ne backward⟩

theorem straddled_of_all_trapped {n : ℕ} (M : Fin n → Mirror) (s u : Point) (i j : Fin n)
    (rest : ∀ k, k = i ∨ k = j ∨ (M k).sideRate u = 0) (moving : u ≠ (0,0))
    (trapped : ∀ v : Point, v ≠ (0,0) → ¬ Escapes M ⟨s,v⟩) :
    Straddles s u (M i) (M j) := by
  by_contra absent
  obtain ⟨v,_,hv,path⟩ := ((direct_iff_not_straddled M s u i j rest).mpr absent).escape moving
  exact trapped v hv path

end OMA.S_mo_286155.ParallelSlice

/- ParallelSliceRegion -/

namespace OMA.S_mo_286155.ParallelSliceRegion
open ParallelSlice

def Between (a x b : ℝ) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

/-- Strict height range of a blocker. Its endpoints are transparent. -/
def spansHeight (m : Mirror) (h : ℝ) : Prop := Between m.startPoint.2 h m.endPoint.2

/-- x-coordinate of the supporting line at height h, used only in its strict
height range. Within that range the denominator is necessarily nonzero. -/
noncomputable def xAt (m : Mirror) (h : ℝ) : ℝ :=
  m.startPoint.1 + (h-m.startPoint.2)/(m.endPoint.2-m.startPoint.2) *
    (m.endPoint.1-m.startPoint.1)

def InRegion (s : Point) (m l : Mirror) : Prop :=
  spansHeight m s.2 ∧ spansHeight l s.2 ∧ Between (xAt m s.2) s.1 (xAt l s.2)

private theorem parameter_bounds (a b h : ℝ) (ab : b-a ≠ 0) :
    (0 < (h-a)/(b-a) ∧ (h-a)/(b-a) < 1) ↔ Between a h b := by
  unfold Between
  rcases lt_or_gt_of_ne ab with neg | pos
  · rw [lt_div_iff_of_neg neg, div_lt_iff_of_neg neg, zero_mul, one_mul]
    grind
  · rw [lt_div_iff₀ pos, div_lt_iff₀ pos, zero_mul, one_mul]
    grind

private theorem horizontal_rate (m : Mirror) :
    m.sideRate (1,0) = m.endPoint.2-m.startPoint.2 := by simp [Mirror.sideRate,Mirror.tangent]

/-- The signed intersection parameter and the vertical domain are determined
directly by the endpoints, even for downward-oriented blockers. -/
theorem horizontal_cut_iff (s : Point) (m : Mirror) (t : ℝ) :
    Cuts s (1,0) m t ↔ spansHeight m s.2 ∧ s.1+t = xAt m s.2 := by
  constructor
  · rintro ⟨⟨k,pos,small,pt⟩,cross⟩
    rw [horizontal_rate] at cross
    have hy : s.2 = m.startPoint.2+k*(m.endPoint.2-m.startPoint.2) := by
      simpa only [advance, Mirror.tangent, mul_zero, add_zero] using congrArg Prod.snd pt
    have hx : s.1+t = m.startPoint.1+k*(m.endPoint.1-m.startPoint.1) := by
      simpa only [advance, Mirror.tangent, mul_one] using congrArg Prod.fst pt
    have kEq : k = (s.2-m.startPoint.2)/(m.endPoint.2-m.startPoint.2) :=
      (eq_div_iff cross).mpr (by grind)
    constructor
    · apply (parameter_bounds _ _ _ cross).mp
      rw [← kEq]
      exact ⟨pos,small⟩
    · simpa only [xAt,← kEq] using hx
  · rintro ⟨span,hx⟩
    have cross : m.endPoint.2-m.startPoint.2 ≠ 0 := by
      rcases span with ⟨lo,hi⟩ | ⟨lo,hi⟩ <;> grind
    obtain ⟨pos,small⟩ := (parameter_bounds _ _ _ cross).mpr span
    let k := (s.2-m.startPoint.2)/(m.endPoint.2-m.startPoint.2)
    have hy : k*(m.endPoint.2-m.startPoint.2) = s.2-m.startPoint.2 := div_mul_cancel₀ _ cross
    refine ⟨⟨k,pos,small,Prod.ext ?_ ?_⟩,by rwa [horizontal_rate]⟩
    · change s.1+t*1 = m.startPoint.1+k*(m.endPoint.1-m.startPoint.1)
      simpa only [mul_one,k,xAt] using hx
    · change s.2+t*0 = m.startPoint.2+k*(m.endPoint.2-m.startPoint.2)
      rw [hy]; grind

theorem forward_cut_iff (s : Point) (m : Mirror) :
    ForwardCut s (1,0) m ↔ spansHeight m s.2 ∧ s.1 < xAt m s.2 := by
  constructor
  · rintro ⟨t,pos,hit⟩
    obtain ⟨span,eq⟩ := (horizontal_cut_iff _ _ _).mp hit
    exact ⟨span,by grind⟩
  · rintro ⟨span,beyond⟩
    exact ⟨xAt m s.2-s.1,sub_pos.mpr beyond,(horizontal_cut_iff _ _ _).mpr ⟨span,by grind⟩⟩

theorem backward_cut_iff (s : Point) (m : Mirror) :
    BackwardCut s (1,0) m ↔ spansHeight m s.2 ∧ xAt m s.2 < s.1 := by
  constructor
  · rintro ⟨t,neg,hit⟩
    obtain ⟨span,eq⟩ := (horizontal_cut_iff _ _ _).mp hit
    exact ⟨span,by grind⟩
  · rintro ⟨span,beyond⟩
    exact ⟨xAt m s.2-s.1,sub_neg.mpr beyond,(horizontal_cut_iff _ _ _).mpr ⟨span,by grind⟩⟩

theorem straddles_iff_in_region (s : Point) (m l : Mirror) :
    Straddles s (1,0) m l ↔ InRegion s m l := by
  unfold Straddles InRegion Between
  simp only [forward_cut_iff, backward_cut_iff]
  tauto

/-- For this entire family the strict two-graph region is exactly the
obstruction to a direct horizontal escape along either orientation. -/
theorem horizontal_clear_iff {n : ℕ} (M : Fin n → Mirror) (s : Point) (i j : Fin n)
    (horizontal : ∀ k, k = i ∨ k = j ∨ (M k).startPoint.2 = (M k).endPoint.2) :
    SliceClear M s (1,0) ↔ ¬ InRegion s (M i) (M j) := by
  rw [← straddles_iff_in_region]
  apply direct_iff_not_straddled
  intro k
  rcases horizontal k with e | e | e
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (by rw [horizontal_rate, e, sub_self]))

theorem in_region_of_all_trapped {n : ℕ} (M : Fin n → Mirror) (s : Point) (i j : Fin n)
    (horizontal : ∀ k, k = i ∨ k = j ∨ (M k).startPoint.2 = (M k).endPoint.2)
    (trapped : ∀ v : Point, v ≠ (0,0) → ¬ Escapes M ⟨s,v⟩) :
    InRegion s (M i) (M j) := by
  classical
  by_contra absent
  have clear := (horizontal_clear_iff M s i j horizontal).mpr absent
  obtain ⟨d, _, moving, path⟩ := clear.escape (fun h => one_ne_zero (congrArg Prod.fst h))
  exact trapped d moving path

end OMA.S_mo_286155.ParallelSliceRegion

#print axioms OMA.S_mo_286155.NonobtuseEscape.necessary
#print axioms OMA.S_mo_286155.NonobtuseEscape.escape_in_frame
#print axioms OMA.S_mo_286155.ThreeOrientationLocation.necessary
#print axioms OMA.S_mo_286155.TrapezoidStrip.escape_in_frame
#print axioms OMA.S_mo_286155.SmallAngleEscape.escape_thirty
#print axioms OMA.S_mo_286155.SmallAngleEscape.escape_of_apex_gap
#print axioms OMA.S_mo_286155.EndpointRayTest.direct_iff_orientation_test
#print axioms OMA.S_mo_286155.ParallelSliceRegion.horizontal_clear_iff
