import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Finite angular cells for exact first-hit trajectories

MirrorSlopeCells.finite_slope_test identifies a finite partition for bounded escape.
MirrorSlopeCells.finite_word_test verifies that all slopes in one open cell share their words.

Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `lake env lean MirrorSlopeCellsProof.lean` in a project with these dependencies.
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

/- ObtuseTwoGlue -/

namespace OMA.S_mo_286155.ObtuseTwoGlue

open RaySegmentTest

/-- Reflection of the source across the infinite supporting line of the mirror. -/
noncomputable def image (m : Mirror) (s : Point) : Point :=
  advance m.startPoint (reflected m (toward m.startPoint s)) 1

theorem image_advance (m : Mirror) (s v : Point) (t : ℝ) :
    image m (advance s v t) = advance (image m s) (reflected m v) t := by
  apply Prod.ext <;> dsimp [image, toward, reflected, advance, dot] <;>
    simp only [div_eq_mul_inv] <;> grind

private theorem reflected_tangent (m : Mirror) : reflected m m.tangent = m.tangent := by
  have h : dot m.tangent m.tangent ≠ 0 := by
    intro zero
    have h₁ : m.tangent.1 = 0 := by
      by_contra nz
      exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_self_pos.mpr nz)
        (mul_self_nonneg m.tangent.2))) zero
    have h₂ : m.tangent.2 = 0 := by
      dsimp [dot] at zero
      rw [h₁] at zero
      simpa using zero
    apply m.nondegenerate
    apply Prod.ext
    · dsimp [Mirror.tangent] at h₁
      grind
    · dsimp [Mirror.tangent] at h₂
      grind
  simp [reflected, mul_div_cancel_right₀ _ h]
  apply Prod.ext <;> dsimp only <;> grind

theorem image_fixes (m : Mirror) (p : Point) (hp : p ∈ m.reflectingSegment) :
    image m p = p := by
  obtain ⟨l, _, _, rfl⟩ := hp
  rw [image_advance, reflected_tangent]
  have fixed : image m m.startPoint = m.startPoint := by
    apply Prod.ext <;> simp [image, toward, advance, reflected, dot]
  rw [fixed]

/-- The unfolded direction is the outgoing velocity scaled by the incoming flight time. -/
theorem image_line (s v : Point) (m : Mirror) (t : ℝ) (first : Hit ⟨s,v⟩ m t) :
    toward (image m s) (advance s v t) =
      (t*(reflected m v).1,t*(reflected m v).2) := by
  have fixes := image_fixes m (advance s v t) first.2.1
  rw [image_advance] at fixes
  conv_lhs => rw [← fixes]
  apply Prod.ext <;> dsimp [toward, advance] <;> grind

/-- A blocker before the proposed point of contact contradicts that contact being first. -/
theorem earlier (s v : Point) (m : Mirror) (t k : ℝ) (ht : 0<t) (hk : k<1)
    (h : Hit ⟨s,toward s (advance s v t)⟩ m k) :
    k*t<t ∧ Hit ⟨s,v⟩ m (k*t) := by
  obtain ⟨hpos,hmem,hcross⟩ := h
  have eq : advance s v (k*t) = advance s (toward s (advance s v t)) k := by
    apply Prod.ext <;> dsimp [advance,toward] <;> grind
  refine ⟨by simpa using mul_lt_mul_of_pos_right hk ht, mul_pos hpos ht, eq ▸ hmem, ?_⟩
  intro cross
  apply hcross
  dsimp [toward,advance] at *
  grind

/-- A blocker beyond the contact on the virtual ray gives a positive physical hit. -/
theorem after (s v : Point) (m j : Mirror) (t k : ℝ) (first : Hit ⟨s,v⟩ m t)
    (hk : 1<k) (h : Hit ⟨image m s,toward (image m s) (advance s v t)⟩ j k) :
    Hit ⟨advance s v t,reflected m v⟩ j ((k-1)*t) := by
  obtain ⟨_,hmem,hcross⟩ := h
  have path := image_line s v m t first
  have x := congrArg Prod.fst path
  have y := congrArg Prod.snd path
  dsimp [toward] at x y
  have eq : advance (advance s v t) (reflected m v) ((k-1)*t) =
      advance (image m s) (toward (image m s) (advance s v t)) k := by
    rw [path]
    apply Prod.ext <;> dsimp [advance] at * <;> grind
  refine ⟨mul_pos (sub_pos.mpr hk) first.1, eq ▸ hmem, ?_⟩
  intro cross
  apply hcross
  change (toward (image m s) (advance s v t)).1 * j.tangent.2 =
    (toward (image m s) (advance s v t)).2 * j.tangent.1
  rw [path]
  dsimp only at *
  grind

end OMA.S_mo_286155.ObtuseTwoGlue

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

/- MirrorSeparation -/

namespace OMA.S_mo_286155.MirrorSeparation

/-- The lines either have different directions or distinct intercepts. -/
def DistinctSupports (a b : Mirror) : Prop :=
  a.sideRate b.tangent≠0 ∨ b.signedSide a.startPoint≠0

noncomputable def distance (u v : Point) : ℝ := |u.1-v.1| + |u.2-v.2|

theorem distance_symm (u v : Point) : distance u v=distance v u := by
  unfold distance
  rw [abs_sub_comm u.1 v.1,abs_sub_comm u.2 v.2]

theorem on_support {m : Mirror} {z : Point} (h : z ∈ m.closedSegment) :
    m.signedSide z=0 := by
  obtain ⟨s,_,_,rfl⟩ := h
  dsimp [Mirror.signedSide,advance]
  grind

theorem reflecting_closed {m : Mirror} {z : Point} (h : z ∈ m.reflectingSegment) :
    z ∈ m.closedSegment := by
  obtain ⟨s,lo,hi,eq⟩ := h
  exact ⟨s,lo.le,hi.le,eq⟩

private theorem interpolate (m a : Mirror) (s : ℝ) :
    m.signedSide (advance a.startPoint a.tangent s)=
      (1-s)*m.signedSide a.startPoint+s*m.signedSide a.endPoint := by
  dsimp [Mirror.signedSide,Mirror.tangent,advance]
  ring

private theorem gap_positive (m a : Mirror)
    (start : 0<m.signedSide a.startPoint) (last : 0<m.signedSide a.endPoint) :
    ∃ δ : ℝ, 0<δ ∧ ∀ z ∈ a.closedSegment, δ≤m.signedSide z := by
  let δ := min (m.signedSide a.startPoint) (m.signedSide a.endPoint)
  refine ⟨δ,lt_min start last,?_⟩
  rintro z ⟨s,lo,hi,rfl⟩
  rw [interpolate]
  have low := mul_le_mul_of_nonneg_left (min_le_left (m.signedSide a.startPoint) (m.signedSide a.endPoint)) (sub_nonneg.mpr hi)
  have high := mul_le_mul_of_nonneg_left (min_le_right (m.signedSide a.startPoint) (m.signedSide a.endPoint)) lo
  dsimp only [δ]
  nlinarith only [low,high]

private theorem gap_negative (m a : Mirror)
    (start : m.signedSide a.startPoint<0) (last : m.signedSide a.endPoint<0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ z ∈ a.closedSegment, δ≤ -m.signedSide z := by
  let δ := min (-m.signedSide a.startPoint) (-m.signedSide a.endPoint)
  refine ⟨δ,lt_min (neg_pos.mpr start) (neg_pos.mpr last),?_⟩
  rintro z ⟨s,lo,hi,rfl⟩
  rw [interpolate]
  have low := mul_le_mul_of_nonneg_left (min_le_left (-m.signedSide a.startPoint) (-m.signedSide a.endPoint)) (sub_nonneg.mpr hi)
  have high := mul_le_mul_of_nonneg_left (min_le_right (-m.signedSide a.startPoint) (-m.signedSide a.endPoint)) lo
  dsimp only [δ]
  nlinarith only [low,high]

private def OnOneSide (m a : Mirror) : Prop :=
  ∃ ε δ : ℝ, (ε=1 ∨ ε= -1) ∧ 0<δ ∧ ∀ z ∈ a.closedSegment, δ≤ε*m.signedSide z

private theorem cross_or_gap (m a : Mirror) :
    (∃ z ∈ a.closedSegment, m.signedSide z=0) ∨
    OnOneSide m a := by
  let x := m.signedSide a.startPoint
  let y := m.signedSide a.endPoint
  rcases lt_trichotomy x 0 with lo | eq | hi
  · rcases lt_trichotomy y 0 with neg | zero | pos
    · obtain ⟨δ,positive,margin⟩ := gap_negative m a lo neg
      exact .inr ⟨-1,δ,.inr rfl,positive,fun z h => by simpa using margin z h⟩
    · left
      exact ⟨a.endPoint,⟨1,zero_le_one,le_refl _,by
        apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring⟩,zero⟩
    · have den : 0<y-x := by linarith
      let s := -x/(y-x)
      have loS : 0≤s := div_nonneg (neg_nonneg.mpr lo.le) den.le
      have hiS : s≤1 := (div_le_iff₀ den).mpr (by linarith)
      have zs : s*(y-x)= -x := div_mul_cancel₀ _ den.ne'
      left
      refine ⟨advance a.startPoint a.tangent s,⟨s,loS,hiS,rfl⟩,?_⟩
      rw [interpolate]
      change (1-s)*x+s*y=0
      nlinarith only [zs]
  · left
    exact ⟨a.startPoint,⟨0,le_refl _,zero_le_one,by simp [advance]⟩,eq⟩
  · rcases lt_trichotomy y 0 with neg | zero | pos
    · have den : 0<x-y := by linarith
      let s := x/(x-y)
      have loS : 0≤s := div_nonneg hi.le den.le
      have hiS : s≤1 := (div_le_iff₀ den).mpr (by linarith)
      have zs : s*(x-y)=x := div_mul_cancel₀ _ den.ne'
      left
      refine ⟨advance a.startPoint a.tangent s,⟨s,loS,hiS,rfl⟩,?_⟩
      rw [interpolate]
      change (1-s)*x+s*y=0
      nlinarith only [zs]
    · left
      exact ⟨a.endPoint,⟨1,zero_le_one,le_refl _,by
        apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring⟩,zero⟩
    · obtain ⟨δ,positive,margin⟩ := gap_positive m a hi pos
      exact .inr ⟨1,δ,.inl rfl,positive,fun z h => by simpa using margin z h⟩

private theorem common_unique {a b : Mirror} {z w : Point}
    (turn : a.sideRate b.tangent≠0)
    (za : a.signedSide z=0) (zb : b.signedSide z=0)
    (wa : a.signedSide w=0) (wb : b.signedSide w=0) : z=w := by
  have aDiff : (z.1-w.1)*a.tangent.2=(z.2-w.2)*a.tangent.1 := by
    dsimp [Mirror.signedSide] at za wa
    linarith only [show (z.1-w.1)*a.tangent.2-(z.2-w.2)*a.tangent.1=
      a.signedSide z-a.signedSide w by dsimp [Mirror.signedSide]; ring,
      show a.signedSide z=0 from za,show a.signedSide w=0 from wa]
  have bDiff : (z.1-w.1)*b.tangent.2=(z.2-w.2)*b.tangent.1 := by
    dsimp [Mirror.signedSide] at zb wb
    linarith only [show (z.1-w.1)*b.tangent.2-(z.2-w.2)*b.tangent.1=
      b.signedSide z-b.signedSide w by dsimp [Mirror.signedSide]; ring,
      show b.signedSide z=0 from zb,show b.signedSide w=0 from wb]
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_right turn
    calc
      (z.1-w.1)*a.sideRate b.tangent =
        b.tangent.1*((z.1-w.1)*a.tangent.2)-a.tangent.1*((z.1-w.1)*b.tangent.2) := by
          dsimp [Mirror.sideRate]; ring
      _ = 0 := by rw [aDiff,bDiff]; ring
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_right turn
    calc
      (z.2-w.2)*a.sideRate b.tangent =
        a.tangent.2*((z.2-w.2)*b.tangent.1)-b.tangent.2*((z.2-w.2)*a.tangent.1) := by
          dsimp [Mirror.sideRate]; ring
      _ = 0 := by rw [←bDiff,←aDiff]; ring

private theorem gap_distance (a b : Mirror) (e : ℝ) (pos : 0<e)
    (margin : ∀ w ∈ b.closedSegment, e≤|a.signedSide w|) :
    ∃ d : ℝ, 0<d ∧ ∀ z ∈ a.closedSegment, ∀ w ∈ b.closedSegment, d≤distance z w := by
  let C := 1+|a.tangent.1|+|a.tangent.2|
  have Cpos : 0<C := by dsimp [C]; linarith [abs_nonneg a.tangent.1,abs_nonneg a.tangent.2]
  refine ⟨e/C,div_pos pos Cpos,?_⟩
  intro z hz w hw
  apply (div_le_iff₀ Cpos).mpr
  have h := margin w hw
  have diff : a.signedSide w=(w.1-z.1)*a.tangent.2-(w.2-z.2)*a.tangent.1 := by
    rw [show (w.1-z.1)*a.tangent.2-(w.2-z.2)*a.tangent.1=a.signedSide w-a.signedSide z by
      dsimp [Mirror.signedSide]; ring, on_support hz,sub_zero]
  rw [diff] at h
  have wx : |w.1-z.1|≤distance z w := by
    unfold distance
    rw [abs_sub_comm w.1 z.1]
    linarith [abs_nonneg (z.2-w.2)]
  have wy : |w.2-z.2|≤distance z w := by
    unfold distance
    rw [abs_sub_comm w.2 z.2]
    linarith [abs_nonneg (z.1-w.1)]
  have ab := abs_sub ((w.1-z.1)*a.tangent.2) ((w.2-z.2)*a.tangent.1)
  rw [abs_mul,abs_mul] at ab
  have up := (h.trans ab).trans (add_le_add
    (mul_le_mul_of_nonneg_right wx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right wy (abs_nonneg _)))
  dsimp [C]
  have nonneg := add_nonneg (abs_nonneg (z.1-w.1)) (abs_nonneg (z.2-w.2))
  change 0≤distance z w at nonneg
  nlinarith only [up,nonneg]

private theorem separated_side (a b : Mirror) (supports : DistinctSupports a b)
    (disjoint : Disjoint a.closedSegment b.closedSegment) :
    OnOneSide a b ∨ OnOneSide b a := by
  rcases cross_or_gap a b with ⟨w,hw,bOnA⟩ | margin
  · rcases cross_or_gap b a with ⟨z,hz,aOnB⟩ | margin
    · by_cases turn : a.sideRate b.tangent=0
      · have offset := supports.resolve_left (fun h => h turn)
        have both : b.sideRate a.tangent=0 := by
          dsimp [Mirror.sideRate] at turn ⊢
          linarith only [turn]
        obtain ⟨s,_,_,point⟩ := hz
        rw [point,Mirror.signedSide_advance,both,mul_zero,add_zero] at aOnB
        exact (offset aOnB).elim
      · have same := common_unique turn (on_support hz) aOnB bOnA (on_support hw)
        exact (Set.disjoint_left.mp disjoint hz (same.symm ▸ hw)).elim
    · exact .inr margin
  · exact .inl margin

private theorem absolute_margin {a b : Mirror} (proofSide : OnOneSide a b) :
    ∃ e : ℝ, 0<e ∧ ∀ w ∈ b.closedSegment, e≤|a.signedSide w| := by
  obtain ⟨ε,e,sign,pos,inside⟩ := proofSide
  refine ⟨e,pos,?_⟩
  intro w hw
  have margin := inside w hw
  rcases sign with rfl | rfl
  · exact (by simpa using margin : e≤a.signedSide w).trans (le_abs_self _)
  · have neg := le_abs_self (-a.signedSide w)
    rw [abs_neg] at neg
    exact (by simpa using margin : e≤-a.signedSide w).trans neg

/-- Disjoint closed segments with distinct supporting lines have a positive
distance, obtained from a strict side of one of the supports. -/
theorem pair (a b : Mirror) (supports : DistinctSupports a b)
    (disjoint : Disjoint a.closedSegment b.closedSegment) :
    ∃ d : ℝ, 0<d ∧ ∀ z ∈ a.closedSegment, ∀ w ∈ b.closedSegment, d≤distance z w := by
  rcases separated_side a b supports disjoint with first | second
  · obtain ⟨e,pos,margin⟩ := absolute_margin first
    exact gap_distance a b e pos margin
  · obtain ⟨e,pos,margin⟩ := absolute_margin second
    obtain ⟨d,positive,gap⟩ := gap_distance b a e pos margin
    exact ⟨d,positive,fun z hz w hw => distance_symm w z ▸ gap w hw z hz⟩

private theorem signed_projection (a b : Mirror) (aside : OnOneSide a b) :
    ∃ (N : Point) (e : ℝ), 0<e ∧
      ∀ z ∈ a.closedSegment, ∀ w ∈ b.closedSegment, e≤dot N (w.1-z.1,w.2-z.2) := by
  obtain ⟨ε,e,_,pos,margin⟩ := aside
  refine ⟨(ε*a.tangent.2,-ε*a.tangent.1),e,pos,?_⟩
  intro z hz w hw
  have inside := margin w hw
  have eq : dot (ε*a.tangent.2,-ε*a.tangent.1) (w.1-z.1,w.2-z.2) =
      ε*(a.signedSide w-a.signedSide z) := by
    dsimp [dot,Mirror.signedSide]
    ring
  rw [eq,on_support hz,sub_zero]
  exact inside

/-- All displacements from the first mirror to the second lie in a
single strict half-plane, with a positive lower bound on their projection. -/
theorem projection (a b : Mirror) (supports : DistinctSupports a b)
    (disjoint : Disjoint a.closedSegment b.closedSegment) :
    ∃ (N : Point) (e : ℝ), 0<e ∧
      ∀ z ∈ a.closedSegment, ∀ w ∈ b.closedSegment, e≤dot N (w.1-z.1,w.2-z.2) := by
  rcases separated_side a b supports disjoint with known | reversed
  · exact signed_projection a b known
  · obtain ⟨N,e,pos,h⟩ := signed_projection b a reversed
    refine ⟨(-N.1,-N.2),e,pos,?_⟩
    intro z hz w hw
    have same : dot (-N.1,-N.2) (w.1-z.1,w.2-z.2)=dot N (z.1-w.1,z.2-w.2) := by
      dsimp [dot]
      ring
    rw [same]
    exact h w hw z hz

private theorem finite_min {n : ℕ} (f : Fin n → ℝ) (pos : ∀ i, 0<f i) :
    ∃ b : ℝ, 0<b ∧ ∀ i, b≤f i := by
  induction n with
  | zero => exact ⟨1,zero_lt_one,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,hb,below⟩ := ih (fun i => f i.succ) (fun i => pos i.succ)
    exact ⟨min (f 0) b,lt_min (pos 0) hb,
      Fin.cases (min_le_left _ _) (fun i => (min_le_right _ _).trans (below i))⟩

theorem finite {n : ℕ} (ms : Fin n → Mirror)
    (supports : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ d : ℝ, 0<d ∧ ∀ i j, i≠j → ∀ z ∈ (ms i).closedSegment,
      ∀ w ∈ (ms j).closedSegment, d≤distance z w := by
  classical
  have existsGap (i j : Fin n) :
      ∃ d : ℝ, 0<d ∧ (i≠j → ∀ z ∈ (ms i).closedSegment,
        ∀ w ∈ (ms j).closedSegment, d≤distance z w) := by
    by_cases same : i=j
    · exact ⟨1,zero_lt_one,fun e => (e same).elim⟩
    · obtain ⟨d,pos,minim⟩ := pair (ms i) (ms j) (supports i j same) (disjoint i j same)
      exact ⟨d,pos,fun _ => minim⟩
  choose gap witness using existsGap
  have rows (i : Fin n) : ∃ b : ℝ, 0<b ∧ ∀ j, b≤gap i j :=
    finite_min (gap i) (fun j => (witness i j).1)
  choose row rowSpec using rows
  obtain ⟨d,pos,minim⟩ := finite_min row (fun i => (rowSpec i).1)
  refine ⟨d,pos,?_⟩
  intro i j diff z hz w hw
  exact ((minim i).trans ((rowSpec i).2 j)).trans ((witness i j).2 diff z hz w hw)

theorem no_immediate_repeat {m : Mirror} {r : Ray} {t : ℝ}
    (here : r.origin ∈ m.reflectingSegment) : ¬Hit r m t := by
  intro hit
  have origin := m.signedSide_of_segment here
  have meet := m.signedSide_of_segment hit.2.1
  rw [Mirror.signedSide_advance,origin,zero_add] at meet
  exact hit.2.2 (sub_eq_zero.mp ((mul_eq_zero.mp meet).resolve_left hit.1.ne'))

end OMA.S_mo_286155.MirrorSeparation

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

/- ObtuseTwoCross -/

namespace OMA.S_mo_286155.ObtuseTwoCross

open RaySegmentTest

/-- For endpoints crossing the oriented ray from negative to positive, the
signed areas determine whether contact precedes or follows the target. -/
theorem forward (S z : Point) (m : Mirror) (hp : orient S z m.startPoint<0)
    (hq : 0<orient S z m.endPoint) (hn : 0<orient S m.startPoint m.endPoint) :
    ∃ t : ℝ, Hit ⟨S,toward S z⟩ m t ∧
      (orient S m.startPoint m.endPoint<orient S z m.endPoint-orient S z m.startPoint → t<1) ∧
      (orient S z m.endPoint-orient S z m.startPoint<orient S m.startPoint m.endPoint → 1<t) := by
  obtain ⟨t,hit⟩ := (crossing_iff S z m).mpr ⟨mul_neg_of_neg_of_pos hp hq,mul_pos hn hq⟩
  refine ⟨t,hit,?_,?_⟩ <;> intro order <;> rw [hit_time S z m t hit]
  · exact (div_lt_one (sub_pos.mpr (hp.trans hq))).mpr order
  · exact (one_lt_div (sub_pos.mpr (hp.trans hq))).mpr order

/-- For the reversed crossing orientation the determinant is negative and
both comparisons reverse. -/
theorem reverse (S z : Point) (m : Mirror) (hp : 0<orient S z m.startPoint)
    (hq : orient S z m.endPoint<0) (hn : orient S m.startPoint m.endPoint<0) :
    ∃ t : ℝ, Hit ⟨S,toward S z⟩ m t ∧
      (orient S z m.endPoint-orient S z m.startPoint<orient S m.startPoint m.endPoint → t<1) ∧
      (orient S m.startPoint m.endPoint<orient S z m.endPoint-orient S z m.startPoint → 1<t) := by
  obtain ⟨t,hit⟩ := (crossing_iff S z m).mpr ⟨mul_neg_of_pos_of_neg hp hq,mul_pos_of_neg_of_neg hn hq⟩
  refine ⟨t,hit,?_,?_⟩ <;> intro order <;> rw [hit_time S z m t hit]
  · apply (div_lt_iff_of_neg (sub_neg.mpr (hq.trans hp))).mpr
    rwa [one_mul]
  · apply (lt_div_iff_of_neg (sub_neg.mpr (hq.trans hp))).mpr
    rwa [one_mul]

theorem near_forward (S z : Point) (m : Mirror) (hp : orient S z m.startPoint<0)
    (hq : 0<orient S z m.endPoint) (hn : 0<orient S m.startPoint m.endPoint)
    (order : orient S m.startPoint m.endPoint<orient S z m.endPoint-orient S z m.startPoint) :
    ∃ t : ℝ, Hit ⟨S,toward S z⟩ m t ∧ t<1 := by
  obtain ⟨t,hit,near,_⟩ := forward S z m hp hq hn
  exact ⟨t,hit,near order⟩

theorem far_forward (S z : Point) (m : Mirror) (hp : orient S z m.startPoint<0)
    (hq : 0<orient S z m.endPoint) (hn : 0<orient S m.startPoint m.endPoint)
    (order : orient S z m.endPoint-orient S z m.startPoint<orient S m.startPoint m.endPoint) :
    ∃ t : ℝ, Hit ⟨S,toward S z⟩ m t ∧ 1<t := by
  obtain ⟨t,hit,_,far⟩ := forward S z m hp hq hn
  exact ⟨t,hit,far order⟩

theorem near_reverse (S z : Point) (m : Mirror) (hp : 0<orient S z m.startPoint)
    (hq : orient S z m.endPoint<0) (hn : orient S m.startPoint m.endPoint<0)
    (order : orient S z m.endPoint-orient S z m.startPoint<orient S m.startPoint m.endPoint) :
    ∃ t : ℝ, Hit ⟨S,toward S z⟩ m t ∧ t<1 := by
  obtain ⟨t,hit,near,_⟩ := reverse S z m hp hq hn
  exact ⟨t,hit,near order⟩

theorem far_reverse (S z : Point) (m : Mirror) (hp : 0<orient S z m.startPoint)
    (hq : orient S z m.endPoint<0) (hn : orient S m.startPoint m.endPoint<0)
    (order : orient S m.startPoint m.endPoint<orient S z m.endPoint-orient S z m.startPoint) :
    ∃ t : ℝ, Hit ⟨S,toward S z⟩ m t ∧ 1<t := by
  obtain ⟨t,hit,_,far⟩ := reverse S z m hp hq hn
  exact ⟨t,hit,far order⟩

private theorem unique_time {r : Ray} {m : Mirror} {t u : ℝ}
    (first : Hit r m t) (second : Hit r m u) : t=u := by
  obtain ⟨s,d⟩ := r
  let e := advance s d 1
  have direction : toward s e=d := by apply Prod.ext <;> simp [toward,e,advance]
  rw [←direction] at first second
  exact (hit_time s e m t first).trans (hit_time s e m u second).symm

/-- If a ray hits any mirror in a finite family, one of its hits is first,
and its time is at most that of the supplied hit. -/
theorem first_of_hit {n : ℕ} (ms : Fin n → Mirror) (r : Ray) {i : Fin n} {t : ℝ}
    (given : Hit r (ms i) t) :
    ∃ j u, Hit r (ms j) u ∧ u≤t ∧ ∀ k v, v<u → ¬Hit r (ms k) v := by
  have first {n : ℕ} (ms : Fin n → Mirror) : (∀ i t, ¬Hit r (ms i) t) ∨
        ∃ j u, Hit r (ms j) u ∧ ∀ i t, t<u → ¬Hit r (ms i) t := by
    induction n with
    | zero => exact Or.inl (fun i => Fin.elim0 i)
    | succ n ih =>
      rcases ih (fun i => ms i.succ) with clear | ⟨j,u,hit,early⟩
      · by_cases present : ∃ t, Hit r (ms 0) t
        · obtain ⟨t,head⟩ := present
          refine Or.inr ⟨0,t,head,Fin.cases ?_ (fun k v _ => clear k v)⟩
          exact fun v before h => before.ne (unique_time h head)
        · exact Or.inl (Fin.cases (fun t h => present ⟨t,h⟩) clear)
      · by_cases earlier : ∃ t, t<u ∧ Hit r (ms 0) t
        · obtain ⟨t,before,head⟩ := earlier
          refine Or.inr ⟨0,t,head,Fin.cases ?_ (fun k v lt => early k v (lt.trans before))⟩
          exact fun v lt h => lt.ne (unique_time h head)
        · exact Or.inr ⟨j.succ,u,hit,Fin.cases (fun t lt h => earlier ⟨t,lt,h⟩) early⟩
  rcases first ms with clear | ⟨j,u,hit,early⟩
  · exact False.elim (clear i t given)
  · exact ⟨j,u,hit,le_of_not_gt (fun lt => early i t lt given),early⟩

end OMA.S_mo_286155.ObtuseTwoCross

/- UnboundedCell -/

namespace OMA.S_mo_286155.UnboundedCell

/-- Closed half-planes containing a source off the supports describe the
closure of its cell. A supporting line containing the source imposes no
condition: a ray cannot hit that line transversely at a positive time. -/
def sameSides {n : ℕ} (mirrors : Fin n → Mirror) (s p : Point) : Prop :=
  ∀ i, 0 ≤ (mirrors i).signedSide s * (mirrors i).signedSide p

/-- In affine coordinates, the absolute displacement of an interior
segment point is bounded by the larger endpoint displacement. -/
private theorem segment_bound (a b c R u : ℝ) (lo : 0≤u) (hi : u≤1)
    (ha : |a-c| ≤ R) (hb : |b-c| ≤ R) : |a+u*(b-a)-c| ≤ R := by
  have e : a+u*(b-a)-c = (1-u)*(a-c)+u*(b-c) := by grind
  have hu : 0≤1-u := by grind
  rw [e]
  calc
    _ ≤ |(1-u)*(a-c)|+|u*(b-c)| := abs_add_le _ _
    _ = (1-u)*|a-c|+u*|b-c| := by rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg lo]
    _ ≤ R := by
      have h₁ := mul_le_mul_of_nonneg_left ha hu
      have h₂ := mul_le_mul_of_nonneg_left hb lo
      grind

private theorem finite_bound {n : ℕ} (v : Fin n → ℝ) : ∃ R : ℝ, 0≤R ∧ ∀ i, v i≤R := by
  induction n with
  | zero => exact ⟨0, le_refl _, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,pos,bnd⟩ := ih (fun i => v i.succ)
    exact ⟨max b (v 0),pos.trans (le_max_left _ _),Fin.cases (le_max_right _ _)
      (fun i => (bnd i).trans (le_max_left _ _))⟩

theorem mirror_box {n : ℕ} (mirrors : Fin n → Mirror) (s : Point) :
    ∃ R : ℝ, 0≤R ∧ ∀ i p, p∈(mirrors i).reflectingSegment →
      |p.1-s.1| ≤ R ∧ |p.2-s.2| ≤ R := by
  let V (m : Mirror) := max (max |m.startPoint.1-s.1| |m.endPoint.1-s.1|)
    (max |m.startPoint.2-s.2| |m.endPoint.2-s.2|)
  obtain ⟨R,hr,bnd⟩ := finite_bound (fun i => V (mirrors i))
  refine ⟨R,hr,?_⟩
  intro i p h
  obtain ⟨u,lo,hi,rfl⟩ := h
  have b := bnd i
  unfold V at b
  have bx := (le_max_left _ _).trans b
  have by' := (le_max_right _ _).trans b
  exact ⟨segment_bound _ _ _ _ u lo.le hi.le ((le_max_left _ _).trans bx) ((le_max_right _ _).trans bx),
    segment_bound _ _ _ _ u lo.le hi.le ((le_max_left _ _).trans by') ((le_max_right _ _).trans by')⟩

/-- The straight segment from s to p cannot cross a mirror when the two
endpoints belong to matching closed half-planes of its supporting line. -/
private theorem no_early_hit (m : Mirror) (s p d : Point) (aim : advance s d 1=p)
    (same : 0≤m.signedSide s*m.signedSide p) (t : ℝ) (early : t<1) :
    ¬ Hit ⟨s,d⟩ m t := by
  intro hit
  have eq := m.signedSide_of_segment hit.2.1
  change m.signedSide (advance s d t)=0 at eq
  rw [Mirror.signedSide_advance] at eq
  rw [←aim,Mirror.signedSide_advance,one_mul] at same
  have hrate : m.sideRate d ≠ 0 := sub_ne_zero.mpr hit.2.2
  have neg := mul_pos (mul_pos hit.1 (sub_pos.mpr early)) (mul_self_pos.mpr hrate)
  have e : m.signedSide s*(m.signedSide s + m.sideRate d) =
      -(t*(1-t)*(m.sideRate d*m.sideRate d)) := by
    have h : m.signedSide s = -(t*m.sideRate d) := by grind
    rw [h]
    grind
  rw [e] at same
  grind

/-- A witness p in the same cell beyond the mirror box supplies the
explicit direction p−s. The ray stays outside that box after reaching p. -/
theorem direct_from_far {n : ℕ} (mirrors : Fin n → Mirror) (s p : Point) (R : ℝ) (hr : 0≤R)
    (box : ∀ i q, q∈(mirrors i).reflectingSegment → |q.1-s.1| ≤ R ∧ |q.2-s.2| ≤ R)
    (same : sameSides mirrors s p) (far : R < |p.1-s.1| ∨ R < |p.2-s.2|) :
    let d : Point := (p.1-s.1,p.2-s.2)
    d ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨s,d⟩ (mirrors i) t := by
  let d : Point := (p.1-s.1,p.2-s.2)
  change d ≠ (0,0) ∧ _
  have aim : advance s d 1 = p := by apply Prod.ext <;> dsimp [advance,d] <;> grind
  have later (v t : ℝ) (ht : 1≤t) (tooFar : R < |v|) : R < |t*v| := by
    have h := mul_le_mul_of_nonneg_right ht (abs_nonneg v)
    rw [one_mul] at h
    rw [abs_mul,abs_of_nonneg (by grind : 0≤t)]
    exact lt_of_lt_of_le tooFar h
  constructor
  · intro e
    have hx : p.1-s.1=0 := congrArg Prod.fst e
    have hy : p.2-s.2=0 := congrArg Prod.snd e
    rw [hx,hy,abs_zero] at far
    rcases far with h|h <;> exact (not_lt_of_ge hr) h
  · intro i t hit
    by_cases early : t<1
    · exact no_early_hit _ _ _ d aim (same i) t early hit
    · have b := box i _ hit.2.1
      change |s.1+t*d.1-s.1| ≤ R ∧ |s.2+t*d.2-s.2| ≤ R at b
      simp only [add_sub_cancel_left] at b
      rcases far with x|y
      · exact (not_lt_of_ge b.1) (later _ t (le_of_not_gt early) x)
      · exact (not_lt_of_ge b.2) (later _ t (le_of_not_gt early) y)

/-- Unboundedness of the source's half-plane cell suffices for a
zero-reflection escape for any finite arrangement of segment mirrors. -/
theorem direct_of_unbounded {n : ℕ} (mirrors : Fin n → Mirror) (s : Point)
    (unbounded : ∀ R : ℝ, 0≤R → ∃ p : Point, sameSides mirrors s p ∧
      (R < |p.1-s.1| ∨ R < |p.2-s.2|)) :
    ∃ d : Point, d ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨s,d⟩ (mirrors i) t := by
  obtain ⟨R,hr,box⟩ := mirror_box mirrors s
  obtain ⟨p,same,far⟩ := unbounded R hr
  exact ⟨_,direct_from_far mirrors s p R hr box same far⟩

end OMA.S_mo_286155.UnboundedCell

/- ObtuseCornerDrift -/

namespace OMA.S_mo_286155.ObtuseCornerDrift
open TrapezoidBase

/-- Each mirror is on one of the two horizontal or two inclined supports. -/
def Supports {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) : Prop :=
  ∀ i, base (ms i) H ∨ base (ms i) K ∨ side (ms i) p 0 ∨ side (ms i) q 0

/-- States outside the left support with a prescribed minimum leftward speed.
After a hit on the right inclined line, the direction points away from it. -/
structure State (p q H K A B : ℝ) (z v : Point) : Prop where
  xneg : z.1<0
  left : z.1≤p*z.2
  origin : z.2=H ∨ z.2=K ∨ (z.1=q*z.2 ∧ v.1<q*v.2)
  dx : v.1≤ -A
  dy : -B≤v.2 ∧ v.2≤B

theorem turn_sq (q : ℝ) (v : Point) :
    let w := AcuteCapRates.turn q v.1 v.2
    w.1*w.1+w.2*w.2 = v.1*v.1+v.2*v.2 := by
  let j := AcuteCapRates.kick q v.1 v.2
  have h := AcuteCapRates.kick_eq q v.1 v.2
  change j*(1+q*q)=2*(q*v.2-v.1) at h
  change (v.1+j)*(v.1+j)+(v.2-q*j)*(v.2-q*j)=v.1*v.1+v.2*v.2
  calc
    _ = v.1*v.1+v.2*v.2+j*(j*(1+q*q)-2*(q*v.2-v.1)) := by ring
    _ = _ := by rw [h,sub_self,mul_zero,add_zero]

private theorem turn_right (q A B : ℝ) (v : Point)
    (apos : 0<A) (bpos : 0<B) (vx : v.1≤ -A)
    (vy : -B≤v.2 ∧ v.2≤B) (closing : q*v.2<v.1) :
    let w := AcuteCapRates.turn q v.1 v.2
    w.1≤ -A ∧ (-B≤w.2 ∧ w.2≤B) ∧ w.1<q*w.2 := by
  let j := AcuteCapRates.kick q v.1 v.2
  let w := AcuteCapRates.turn q v.1 v.2
  have neg : j<0 := div_neg_of_neg_of_pos (by nlinarith only [closing])
    (AcuteCapRates.denom_pos q)
  have identity : j*(1+q*q)=2*(q*v.2-v.1) := AcuteCapRates.kick_eq q v.1 v.2
  have more : w.1<v.1 := by change v.1+j<v.1; linarith
  have vneg : v.1<0 := by linarith
  have moreSq : v.1*v.1<w.1*w.1 := by
    have prod := mul_pos_of_neg_of_neg (sub_neg.mpr more) (show w.1+v.1<0 by linarith)
    nlinarith only [prod]
  have sqv : v.2*v.2≤B*B := by
    have prod := mul_nonneg (sub_nonneg.mpr vy.2) (show 0≤B+v.2 by linarith [vy.1])
    nlinarith only [prod]
  have energy : w.1*w.1+w.2*w.2 = v.1*v.1+v.2*v.2 := turn_sq q v
  have bound : w.2*w.2<B*B := by linarith only [energy,sqv,moreSq]
  refine ⟨more.le.trans vx,⟨?_,?_⟩,?_⟩
  · by_contra! bad
    have prod := mul_pos_of_neg_of_neg (show w.2+B<0 by linarith)
      (show w.2-B<0 by linarith)
    nlinarith only [prod,bound]
  · by_contra! bad
    have prod := mul_pos (sub_pos.mpr bad) (show 0<w.2+B by linarith)
    nlinarith only [prod,bound]
  · change v.1+j<q*(v.2-q*j)
    nlinarith only [identity,closing]

/-- Once a ray moves left faster than the left inclined supporting line, it
can only reflect on the horizontal lines or on the other incline below the
apex. The latter reflection increases its leftward speed. Successive hits
have a fixed minimum vertical separation, so the finite mirrors permit
only finitely many reflections. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (p q H K A B : ℝ)
    (pneg : p<0) (qpos : 0<q) (hpos : 0<H) (order : H<K)
    (bpos : 0<B) (dom : -p*B<A) (cover : Supports ms p q H K)
    (z v : Point) (start : State p q H K A B z v) : Escapes ms ⟨z,v⟩ := by
  let gap := min H (K-H)
  let step := (gap/B)*A
  have gap_pos : 0<gap := lt_min hpos (sub_pos.mpr order)
  have son : gap≤H := min_le_left _ _
  have sos : gap≤K-H := min_le_right _ _
  have apos : 0<A := (mul_pos (neg_pos.mpr pneg) bpos).trans dom
  have step_pos : 0<step := mul_pos (div_pos gap_pos bpos) apos
  obtain ⟨R, _, box⟩ := UnboundedCell.mirror_box ms (0,0)
  have hit_x (r : Ray) {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t) :
      -R≤(advance r.origin r.direction t).1 := by
    have b := (box i _ hit.2.1).1
    simpa only [Prod.fst_zero,sub_zero] using (abs_le.mp b).1
  have finish (N : ℕ) (z v : Point) (st : State p q H K A B z v)
      (budget : z.1-(N:ℝ)*step < -R) : Escapes ms ⟨z,v⟩ := by
    induction N generalizing z v with
    | zero =>
      have vneg : v.1<0 := by linarith [st.dx]
      refine .free _ (fun e => vneg.ne (congrArg Prod.fst e)) ?_
      intro i t hit
      have bx := hit_x _ hit
      change -R≤z.1+t*v.1 at bx
      have := mul_neg_of_pos_of_neg hit.1 vneg
      simp at budget
      linarith
    | succ N ih =>
      let r : Ray := ⟨z,v⟩
      have vneg : v.1<0 := by linarith [st.dx]
      by_cases contact : ∃ i t, Hit r (ms i) t
      · obtain ⟨i,t,hit⟩ := contact
        obtain ⟨j,u,hit,_,first⟩ := ObtuseTwoCross.first_of_hit ms r hit
        let P := advance z v u
        let w := reflected (ms j) v
        have ux : P.1=z.1+u*v.1 := rfl
        have uy : P.2=z.2+u*v.2 := rfl
        have up := hit.1
        have nx : P.1<0 := by linarith [st.xneg,mul_neg_of_pos_of_neg up vneg]
        have leftVel : v.1<p*v.2 := by
          have pv := mul_le_mul_of_nonpos_left st.dy.2 pneg.le
          linarith [st.dx]
        have pl : P.1<p*P.2 := by
          rw [ux,uy]
          calc
            _ < p*z.2+u*(p*v.2) := add_lt_add_of_le_of_lt st.left (mul_lt_mul_of_pos_left leftVel up)
            _ = _ := by ring
        have below {y : ℝ} (onBase : base (ms j) y) : v.2≠0 := by
          intro zero
          apply hit.2.2
          change v.1*(ms j).tangent.2=v.2*(ms j).tangent.1
          simp [Mirror.tangent,onBase.1,onBase.2,zero]
        have difference : (P.2=z.2 → v.2=0) := fun e =>
          (mul_eq_zero.mp (show u*v.2=0 by linarith)).resolve_left up.ne'
        have capGap {h : ℝ} (isCap : h=H ∨ h=K) (line : base (ms j) h) :
            gap≤P.2-z.2 ∨ gap≤z.2-P.2 := by
          have eq : P.2=h := base_hit line hit
          have ne : P.2≠z.2 := fun e => below line (difference e)
          rcases st.origin with atH | atK | ⟨atRight,_⟩
          · rcases isCap with rfl | rfl
            · exact (ne (eq.trans atH.symm)).elim
            · left; rw [eq,atH]; exact sos
          · rcases isCap with rfl | rfl
            · right; rw [eq,atK]; exact sos
            · exact (ne (eq.trans atK.symm)).elim
          · have zlo : z.2<0 := by
              by_contra! nonneg
              have := mul_nonneg qpos.le nonneg
              linarith [st.xneg]
            left
            have large : H≤h := isCap.elim (fun e => e.symm.le) (fun e => e ▸ order.le)
            linarith
        have capAfter {h : ℝ} (isCap : h=H ∨ h=K) (line : base (ms j) h) :
            State p q H K A B P w := by
          have eq : P.2=h := base_hit line hit
          have turn : w=(v.1,-v.2) := reflected_base line v.1 v.2
          refine ⟨nx,pl.le,?_,?_,?_⟩
          · exact isCap.elim (fun e => .inl (eq.trans e)) (fun e => .inr (.inl (eq.trans e)))
          · rw [turn]; exact st.dx
          · rw [turn]; exact ⟨by linarith [st.dy.2],by linarith [st.dy.1]⟩
        have next : (gap≤P.2-z.2 ∨ gap≤z.2-P.2) ∧ State p q H K A B P w := by
          rcases cover j with cap | cap | lateral | other
          · exact ⟨capGap (.inl rfl) cap,capAfter (.inl rfl) cap⟩
          · exact ⟨capGap (.inr rfl) cap,capAfter (.inr rfl) cap⟩
          · have eq : P.1=p*P.2+0 := side_hit lateral hit
            linarith
          · have eq : P.1=q*P.2 := by simpa using side_hit other hit
            have prior : z.2=H ∨ z.2=K := by
              rcases st.origin with c | c | ⟨e,speed⟩
              · exact .inl c
              · exact .inr c
              · exfalso
                have strict : P.1<q*P.2 := by
                  rw [ux,uy,e]
                  calc
                    _ < q*z.2+u*(q*v.2) := by linarith [mul_lt_mul_of_pos_left speed up]
                    _ = _ := by ring
                exact strict.ne eq
            have pyneg : P.2<0 := by
              by_contra! py
              have := mul_nonneg qpos.le py
              linarith
            have yz : H≤z.2 := prior.elim (fun e => e.symm.le) (fun e => e ▸ order.le)
            have zpos := hpos.trans_le yz
            have before : z.1<q*z.2 := st.xneg.trans (mul_pos qpos zpos)
            have closing : q*v.2<v.1 := by
              by_contra! no
              have strict : P.1<q*P.2 := by
                rw [ux,uy]
                calc
                  _ < q*z.2+u*(q*v.2) := add_lt_add_of_lt_of_le before
                    (mul_le_mul_of_nonneg_left no up.le)
                  _ = _ := by ring
              exact strict.ne eq
            have turn : w=AcuteCapRates.turn q v.1 v.2 := AcuteCapRates.reflection other v.1 v.2
            obtain ⟨wx,wy,leave⟩ := turn_right q A B v apos bpos st.dx st.dy closing
            refine ⟨.inr (by linarith),⟨nx,pl.le,.inr (.inr ⟨eq,?_⟩),?_,?_⟩⟩
            · rw [turn]; exact leave
            · rw [turn]; exact wx
            · rw [turn]; exact wy
        have duration : gap/B≤u := by
          apply (div_le_iff₀ bpos).mpr
          rcases next.1 with plus | minus
          · have := mul_le_mul_of_nonneg_left st.dy.2 up.le
            linarith only [uy,plus,this]
          · have := mul_le_mul_of_nonneg_left st.dy.1 up.le
            nlinarith only [uy,minus,this]
        have forward := mul_le_mul_of_nonneg_right duration apos.le
        have drift := mul_le_mul_of_nonneg_left st.dx up.le
        have decrease : P.1≤z.1-step := by dsimp [step]; nlinarith only [ux,forward,drift]
        refine .bounce r j u hit first (ih P w next.2 ?_)
        rw [Nat.cast_succ] at budget
        nlinarith only [decrease,budget]
      · exact .free r (fun e => vneg.ne (congrArg Prod.fst e)) (fun i t h => contact ⟨i,t,h⟩)
  obtain ⟨N,hN⟩ := exists_nat_gt ((z.1+R)/step)
  have enough := (div_lt_iff₀ step_pos).mp hN
  exact finish N z v start (by linarith)

end OMA.S_mo_286155.ObtuseCornerDrift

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

/- ChannelTravel -/

namespace OMA.S_mo_286155

/-- The ray immediately after a reflection in the original finite-path semantics. -/
noncomputable def afterHit (r : Ray) (m : Mirror) (t : ℝ) : Ray :=
  ⟨advance r.origin r.direction t, reflected m r.direction⟩

/-- An escape with at most the indicated number of reflections. A direct
escape is admissible with any remaining budget. -/
inductive EscapesWithin {n : ℕ} (M : Fin n → Mirror) : ℕ → Ray → Prop where
  | free (k : ℕ) (r : Ray) (moving : r.direction ≠ (0,0))
      (clear : ∀ i t, ¬ Hit r (M i) t) : EscapesWithin M k r
  | bounce (k : ℕ) (r : Ray) (i : Fin n) (t : ℝ) (hit : Hit r (M i) t)
      (firstHit : ∀ j u, u < t → ¬ Hit r (M j) u)
      (tail : EscapesWithin M k (afterHit r (M i) t)) : EscapesWithin M (k+1) r

theorem EscapesWithin.escapes {n : ℕ} {M : Fin n → Mirror} {k : ℕ} {r : Ray}
    (path : EscapesWithin M k r) : Escapes M r := by
  induction path with
  | free k r moving clear => exact .free r moving clear
  | bounce k r i t hit firstHit _ ih => exact .bounce r i t hit firstHit ih

/-- Quantifying the bound recovers exactly the original escape proposition. -/
theorem escapes_iff_exists_bound {n : ℕ} {M : Fin n → Mirror} {r : Ray} :
    Escapes M r ↔ ∃ k, EscapesWithin M k r := by
  constructor
  · intro path
    induction path with
    | free r moving clear => exact ⟨0, .free 0 r moving clear⟩
    | bounce r i t hit firstHit _ ih =>
      obtain ⟨k, tail⟩ := ih
      exact ⟨k+1, .bounce k r i t hit firstHit tail⟩
  · rintro ⟨_, path⟩
    exact path.escapes

theorem EscapesWithin.mono {n : ℕ} {M : Fin n → Mirror} {k l : ℕ} {r : Ray}
    (path : EscapesWithin M k r) (larger : k ≤ l) : EscapesWithin M l r := by
  induction path generalizing l with
  | free _ r moving clear => exact .free l r moving clear
  | bounce k r i t hit firstHit _ ih =>
    cases l with
    | zero => omega
    | succ l => exact .bounce l r i t hit firstHit (ih (by omega))

theorem escapesWithin_zero_iff {n : ℕ} {M : Fin n → Mirror} {r : Ray} :
    EscapesWithin M 0 r ↔ r.direction ≠ (0,0) ∧ ∀ i t, ¬ Hit r (M i) t := by
  constructor
  · intro path
    cases path with
    | free _ _ moving clear => exact ⟨moving, clear⟩
  · rintro ⟨moving, clear⟩
    exact .free 0 r moving clear

theorem escapesWithin_one_iff {n : ℕ} {M : Fin n → Mirror} {r : Ray} :
    EscapesWithin M 1 r ↔ EscapesWithinOne M r := by
  constructor
  · intro path
    cases path with
    | free _ _ moving clear => exact .free _ moving clear
    | bounce _ _ i t hit firstHit tail =>
      obtain ⟨moving, clear⟩ := escapesWithin_zero_iff.mp tail
      exact .bounce _ i t hit firstHit moving clear
  · intro path
    cases path with
    | free moving clear => exact .free 1 _ moving clear
    | bounce i t hit firstHit moving clear =>
      exact .bounce 0 _ i t hit firstHit (.free 0 _ moving clear)

/-- To exclude an escape with k remaining reflections, certify that each
admissible ray has a hit and each first hit preserves the condition with
one fewer remaining reflection. All first-hit choices are covered. -/
theorem no_bounded_escape_of_descent {n : ℕ} (M : Fin n → Mirror)
    (P : ℕ → Ray → Prop)
    (blocked : ∀ k r, P k r → ∃ i t, Hit r (M i) t)
    (step : ∀ k r i t, P (k+1) r → Hit r (M i) t →
      (∀ j u, u < t → ¬ Hit r (M j) u) → P k (afterHit r (M i) t))
    {k : ℕ} {r : Ray} (initial : P k r) : ¬ EscapesWithin M k r := by
  intro path
  induction path with
  | free k r moving clear =>
    obtain ⟨i,t,hit⟩ := blocked k r initial
    exact clear i t hit
  | bounce k r i t hit firstHit _ ih =>
    exact ih (step k r i t initial hit firstHit)

/-- Forward version of the invariant criterion. At the last allowed
reflection the outgoing half-line must still be obstructed. -/
theorem no_bounded_escape_of_invariant {n : ℕ} (M : Fin n → Mirror) (B : ℕ)
    (P : ℕ → Ray → Prop)
    (blocked : ∀ j r, j ≤ B → P j r → ∃ i t, Hit r (M i) t)
    (step : ∀ j r i t, j < B → P j r → Hit r (M i) t →
      (∀ l u, u < t → ¬ Hit r (M l) u) → P (j+1) (afterHit r (M i) t))
    (r : Ray) (initial : P 0 r) : ¬ EscapesWithin M B r := by
  intro path
  have excludes {k : ℕ} {ray : Ray} (h : EscapesWithin M k ray) :
      ∀ j, j+k=B → P j ray → False := by
    induction h with
    | free k ray moving clear =>
      intro j sum valid
      obtain ⟨i,t,hit⟩ := blocked j ray (by omega) valid
      exact clear i t hit
    | bounce k ray i t hit firstHit _ ih =>
      intro j sum valid
      exact ih (j+1) (by omega) (step j ray i t (by omega) valid hit firstHit)
  exact excludes path 0 (by omega) initial

end OMA.S_mo_286155

/- ObtuseWedgePhase -/

namespace OMA.S_mo_286155.ObtuseWedgePhase

open TrapezoidBase

/-- Signed horizontal separation from an inclined line through the apex. -/
noncomputable def sideValue (k : ℝ) (z : Point) : ℝ := z.1-k*z.2

theorem sideValue_advance (k : ℝ) (z v : Point) (t : ℝ) :
    sideValue k (advance z v t)=sideValue k z+t*sideValue k v := by
  dsimp [advance,sideValue]
  ring

theorem at_point {m : Mirror} {k t : ℝ} {r : Ray}
    (onLine : side m k 0) (hit : Hit r m t) :
    sideValue k (advance r.origin r.direction t)=0 := by
  unfold sideValue
  rw [side_hit onLine hit]
  ring

private theorem at_hit {m : Mirror} {k t : ℝ} {r : Ray}
    (onLine : side m k 0) (hit : Hit r m t) :
    sideValue k r.origin+t*sideValue k r.direction=0 := by
  rw [←sideValue_advance]
  exact at_point onLine hit

private theorem incline_turn {m : Mirror} {k j : ℝ} (onLine : side m k 0) (v : Point) :
    sideValue j (reflected m v)=sideValue j v+AcuteCapRates.kick k v.1 v.2*(1+j*k) := by
  have form := AcuteCapRates.reflection onLine v.1 v.2
  rw [show (v.1,v.2)=v by exact Prod.eta _] at form
  rw [form]
  dsimp [sideValue,AcuteCapRates.turn]
  ring

private theorem own_turn {m : Mirror} {k : ℝ} (onLine : side m k 0) (v : Point) :
    sideValue k (reflected m v)= -sideValue k v := by
  rw [incline_turn onLine]
  have prod := AcuteCapRates.kick_eq k v.1 v.2
  dsimp [sideValue]
  linarith only [prod]

/-- A first contact along the physical open-segment dynamics. -/
def First {n : ℕ} (ms : Fin n → Mirror) (r : Ray) (i : Fin n) (t : ℝ) : Prop :=
  Hit r (ms i) t ∧ ∀ j u, u<t → ¬Hit r (ms j) u

theorem next_contact {n : ℕ} (ms : Fin n → Mirror) (r : Ray) :
    (∃ i t, First ms r i t) ∨ (∀ i t, ¬Hit r (ms i) t) := by
  by_cases existsHit : ∃ i t, Hit r (ms i) t
  · obtain ⟨i,t,hit⟩ := existsHit
    obtain ⟨j,u,first,_,before⟩ := ObtuseTwoCross.first_of_hit ms r hit
    exact .inl ⟨j,u,first,before⟩
  · exact .inr (fun i t hit => existsHit ⟨i,t,hit⟩)

/-- A finite path until either the first horizontal reflection or escape.
The number bounds the tilted reflections before that point. -/
inductive UntilHorizontal {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) : ℕ → Ray → Prop
  | clear {k r} (moving : r.direction≠(0,0)) (gap : ∀ i t, ¬Hit r (ms i) t) :
      UntilHorizontal ms p q H K k r
  | horizontal {k r i t} (first : First ms r i t) (onBase : base (ms i) H ∨ base (ms i) K) :
      UntilHorizontal ms p q H K k r
  | inclined {k r i t} (first : First ms r i t) (onSide : side (ms i) p 0 ∨ side (ms i) q 0)
      (tail : UntilHorizontal ms p q H K k (afterHit r (ms i) t)) :
      UntilHorizontal ms p q H K (k+1) r

private theorem no_incline {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (cover : ObtuseCornerDrift.Supports ms p q H K) (r : Ray) {budget : ℕ}
    (moving : r.direction≠(0,0)) (lp : 0≤sideValue p r.origin) (lq : sideValue q r.origin≤0)
    (vp : 0<sideValue p r.direction) (vq : sideValue q r.direction<0) :
    UntilHorizontal ms p q H K budget r := by
  rcases next_contact ms r with ⟨i,t,first⟩ | clear
  · rcases cover i with h | h | h | h
    · exact .horizontal first (.inl h)
    · exact .horizontal first (.inr h)
    · have impossible := at_hit h first.1
      linarith [mul_pos first.1.1 vp]
    · have impossible := at_hit h first.1
      linarith [mul_neg_of_pos_of_neg first.1.1 vq]
  · exact .clear moving clear

private theorem moving_of_rate {p : ℝ} {v : Point} (rate : sideValue p v≠0) :
    v≠(0,0) := by
  intro h
  apply rate
  simp [h,sideValue]

/-- After leaving the left inclined line into the positive wedge, at
most one more tilted reflection can precede escape or a horizontal hit. -/
theorem after_left {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (order : p<q) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (height : 0<r.origin.2) (onLeft : sideValue p r.origin=0)
    (away : 0<sideValue p r.direction) : UntilHorizontal ms p q H K 1 r := by
  have move := moving_of_rate away.ne'
  have opposite : sideValue q r.origin<0 := by
    dsimp [sideValue] at onLeft ⊢
    linarith only [onLeft,mul_lt_mul_of_pos_right order height]
  rcases next_contact ms r with ⟨i,t,first⟩ | clear
  · rcases cover i with h | h | h | h
    · exact .horizontal first (.inl h)
    · exact .horizontal first (.inr h)
    · have impossible := at_hit h first.1
      linarith [mul_pos first.1.1 away]
    · refine .inclined first (.inr h) ?_
      let z := advance r.origin r.direction t
      let w := reflected (ms i) r.direction
      have contact := at_hit h first.1
      have incoming : 0<sideValue q r.direction := by
        by_contra! no
        linarith [mul_nonpos_of_nonneg_of_nonpos first.1.1.le no]
      have turn : sideValue q w= -sideValue q r.direction := own_turn h _
      have outRight : sideValue q w<0 := by linarith
      have negKick : AcuteCapRates.kick q r.direction.1 r.direction.2<0 := by
        unfold AcuteCapRates.kick
        dsimp [sideValue] at incoming
        exact div_neg_of_neg_of_pos (by linarith) (AcuteCapRates.denom_pos q)
      have outLeft : 0<sideValue p w := by
        change 0<sideValue p (reflected (ms i) r.direction)
        rw [incline_turn h]
        linarith [mul_nonneg_of_nonpos_of_nonpos negKick.le wide]
      have zp : 0≤sideValue p z := by
        change 0≤sideValue p (advance r.origin r.direction t)
        rw [sideValue_advance,onLeft,zero_add]
        exact (mul_pos first.1.1 away).le
      have zq : sideValue q z≤0 := by
        exact (at_point h first.1).le
      exact no_incline ms p q H K cover ⟨z,w⟩ (moving_of_rate outRight.ne) zp zq outLeft outRight
  · exact .clear move clear

/-- The corresponding bound after leaving the right inclined line. -/
theorem after_right {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (order : p<q) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (height : 0<r.origin.2) (onRight : sideValue q r.origin=0)
    (away : sideValue q r.direction<0) : UntilHorizontal ms p q H K 1 r := by
  have move := moving_of_rate away.ne
  have opposite : 0<sideValue p r.origin := by
    dsimp [sideValue] at onRight ⊢
    linarith only [onRight,mul_lt_mul_of_pos_right order height]
  rcases next_contact ms r with ⟨i,t,first⟩ | clear
  · rcases cover i with h | h | h | h
    · exact .horizontal first (.inl h)
    · exact .horizontal first (.inr h)
    · refine .inclined first (.inl h) ?_
      let z := advance r.origin r.direction t
      let w := reflected (ms i) r.direction
      have contact := at_hit h first.1
      have incoming : sideValue p r.direction<0 := by
        by_contra! no
        linarith [mul_nonneg first.1.1.le no]
      have turn : sideValue p w= -sideValue p r.direction := own_turn h _
      have outLeft : 0<sideValue p w := by linarith
      have posKick : 0<AcuteCapRates.kick p r.direction.1 r.direction.2 := by
        unfold AcuteCapRates.kick
        dsimp [sideValue] at incoming
        exact div_pos (by linarith) (AcuteCapRates.denom_pos p)
      have outRight : sideValue q w<0 := by
        change sideValue q (reflected (ms i) r.direction)<0
        rw [incline_turn h]
        have wide' : 1+q*p≤0 := by nlinarith only [wide]
        linarith [mul_nonpos_of_nonneg_of_nonpos posKick.le wide']
      have zq : sideValue q z≤0 := by
        change sideValue q (advance r.origin r.direction t)≤0
        rw [sideValue_advance,onRight,zero_add]
        exact (mul_neg_of_pos_of_neg first.1.1 away).le
      have zp : 0≤sideValue p z := (at_point h first.1).ge
      exact no_incline ms p q H K cover ⟨z,w⟩ (moving_of_rate outLeft.ne') zp zq outLeft outRight
    · have impossible := at_hit h first.1
      linarith [mul_neg_of_pos_of_neg first.1.1 away]
  · exact .clear move clear

/-- In the widening direction, at most one inclined reflection occurs
before the first horizontal reflection or escape. Horizontal launches
are included, and all tests use the actual finite mirrors. -/
theorem forward {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (high : 0<r.origin.2) (insideLeft : 0<sideValue p r.origin)
    (insideRight : sideValue q r.origin<0)
    (nonnegative : 0≤r.direction.2) (moving : r.direction≠(0,0)) :
    UntilHorizontal ms p q H K 1 r := by
  rcases next_contact ms r with ⟨i,t,first⟩ | clear
  · have positive := first.1.1
    let z := advance r.origin r.direction t
    let w := reflected (ms i) r.direction
    have y : 0<z.2 := by
      dsimp [z,advance]
      linarith [mul_nonneg positive.le nonnegative]
    rcases cover i with h | h | h | h
    · exact .horizontal first (.inl h)
    · exact .horizontal first (.inr h)
    · refine .inclined first (.inl h) ?_
      have contact := at_hit h first.1
      have incoming : sideValue p r.direction<0 := by
        by_contra! no
        linarith [mul_nonneg positive.le no]
      have rightRate : sideValue q r.direction<0 := by
        have pv := mul_le_mul_of_nonneg_right (show p≤q by linarith) nonnegative
        dsimp [sideValue] at incoming ⊢
        linarith
      have posKick : 0<AcuteCapRates.kick p r.direction.1 r.direction.2 := by
        unfold AcuteCapRates.kick
        dsimp [sideValue] at incoming
        exact div_pos (by linarith) (AcuteCapRates.denom_pos p)
      have outLeft : 0<sideValue p w := by
        change 0<sideValue p (reflected (ms i) r.direction)
        rw [own_turn h]
        linarith
      have outRight : sideValue q w<0 := by
        change sideValue q (reflected (ms i) r.direction)<0
        rw [incline_turn h]
        have wide' : 1+q*p≤0 := by nlinarith only [wide]
        linarith [mul_nonpos_of_nonneg_of_nonpos posKick.le wide']
      have zLeft : sideValue p z=0 := at_point h first.1
      have zRight : sideValue q z≤0 := by
        dsimp [sideValue] at zLeft ⊢
        linarith only [zLeft,mul_lt_mul_of_pos_right (show p<q by linarith) y]
      exact no_incline ms p q H K cover ⟨z,w⟩ (moving_of_rate outLeft.ne')
        zLeft.ge zRight outLeft outRight
    · refine .inclined first (.inr h) ?_
      have contact := at_hit h first.1
      have incoming : 0<sideValue q r.direction := by
        by_contra! no
        linarith [mul_nonpos_of_nonneg_of_nonpos positive.le no]
      have leftRate : 0<sideValue p r.direction := by
        have pv := mul_le_mul_of_nonneg_right (show p≤q by linarith) nonnegative
        dsimp [sideValue] at incoming ⊢
        linarith
      have negKick : AcuteCapRates.kick q r.direction.1 r.direction.2<0 := by
        unfold AcuteCapRates.kick
        dsimp [sideValue] at incoming
        exact div_neg_of_neg_of_pos (by linarith) (AcuteCapRates.denom_pos q)
      have outRight : sideValue q w<0 := by
        change sideValue q (reflected (ms i) r.direction)<0
        rw [own_turn h]
        linarith
      have outLeft : 0<sideValue p w := by
        change 0<sideValue p (reflected (ms i) r.direction)
        rw [incline_turn h]
        linarith [mul_nonneg_of_nonpos_of_nonpos negKick.le wide]
      have zRight : sideValue q z=0 := at_point h first.1
      have zLeft : 0≤sideValue p z := by
        dsimp [sideValue] at zRight ⊢
        linarith only [zRight,mul_lt_mul_of_pos_right (show p<q by linarith) y]
      exact no_incline ms p q H K cover ⟨z,w⟩ (moving_of_rate outRight.ne)
        zLeft zRight.le outLeft outRight
  · exact .clear moving clear

/-- From the inside of the positive wedge, a first inclined contact on
its positive side gives at most two inclined reflections in total before
escape or a horizontal hit. The incoming direction may point toward the
apex. The height condition identifies the side of the apex on which the
actual first reflection takes place. -/
theorem first_positive {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (order : p<q) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (insideLeft : 0<sideValue p r.origin) (insideRight : sideValue q r.origin<0)
    {i : Fin n} {t : ℝ} (first : First ms r i t)
    (height : 0<(advance r.origin r.direction t).2) :
    UntilHorizontal ms p q H K 2 r := by
  rcases cover i with h | h | h | h
  · exact .horizontal first (.inl h)
  · exact .horizontal first (.inr h)
  · refine .inclined first (.inl h) ?_
    have contact := at_hit h first.1
    have incoming : sideValue p r.direction<0 := by
      by_contra! no
      linarith [mul_nonneg first.1.1.le no]
    apply after_left ms p q H K _ order wide cover height (at_point h first.1)
    change 0<sideValue p (reflected (ms i) r.direction)
    rw [own_turn h]
    exact neg_pos.mpr incoming
  · refine .inclined first (.inr h) ?_
    have contact := at_hit h first.1
    have incoming : 0<sideValue q r.direction := by
      by_contra! no
      linarith [mul_nonpos_of_nonneg_of_nonpos first.1.1.le no]
    apply after_right ms p q H K _ order wide cover height (at_point h first.1)
    change sideValue q (reflected (ms i) r.direction)<0
    rw [own_turn h]
    exact neg_lt_zero.mpr incoming

/-- A trap must intercept every widening launch on a horizontal mirror,
directly or immediately after one tilted reflection. -/
theorem trapped_forward {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (high : 0<r.origin.2) (insideLeft : 0<sideValue p r.origin)
    (insideRight : sideValue q r.origin<0)
    (nonnegative : 0≤r.direction.2) (moving : r.direction≠(0,0))
    (trapped : ¬Escapes ms r) :
    (∃ i t, First ms r i t ∧ (base (ms i) H ∨ base (ms i) K)) ∨
    (∃ i t j u, First ms r i t ∧ (side (ms i) p 0 ∨ side (ms i) q 0) ∧
      First ms (afterHit r (ms i) t) j u ∧ (base (ms j) H ∨ base (ms j) K)) := by
  have path := forward ms p q H K r pneg qpos wide cover high insideLeft insideRight nonnegative moving
  cases path with
  | clear move gap => exact (trapped (.free _ move gap)).elim
  | horizontal hit line => exact .inl ⟨_,_,hit,line⟩
  | inclined hit line tail =>
    cases tail with
    | clear move gap => exact (trapped (.bounce _ _ _ hit.1 hit.2 (.free _ move gap))).elim
    | horizontal next h => exact .inr ⟨_,_,_,_,hit,line,next,h⟩

private theorem positive_horizontal_speed {m : Mirror} {h t : ℝ} {r : Ray}
    (line : base m h) (hit : Hit r m t) (nonnegative : 0≤r.direction.2) :
    0<r.direction.2 := by
  apply lt_of_le_of_ne nonnegative
  intro zero
  apply hit.2.2
  simp [zero.symm,Mirror.tangent,line.1,line.2]

private theorem horizontal_higher {m : Mirror} {h t : ℝ} {r : Ray}
    (line : base m h) (hit : Hit r m t) (nonnegative : 0≤r.direction.2) :
    r.origin.2<h := by
  have up := positive_horizontal_speed line hit nonnegative
  have atH := base_hit line hit
  dsimp [advance] at atH
  linarith [mul_pos hit.1 up]

private theorem tilted_higher {m : Mirror} {p q t : ℝ} {r : Ray}
    (pneg : p<0) (qpos : 0<q) (insideLeft : 0<sideValue p r.origin)
    (insideRight : sideValue q r.origin<0) (nonnegative : 0≤r.direction.2)
    (hit : Hit r m t) (onSide : side m p 0 ∨ side m q 0) :
    0<(afterHit r m t).direction.2 := by
  rcases onSide with h | h
  · have z := at_hit h hit
    have rate : sideValue p r.direction<0 := by
      by_contra! no
      linarith [mul_nonneg hit.1.le no]
    have kick : 0<AcuteCapRates.kick p r.direction.1 r.direction.2 := by
      unfold AcuteCapRates.kick
      dsimp [sideValue] at rate
      exact div_pos (by linarith) (AcuteCapRates.denom_pos p)
    have form := AcuteCapRates.reflection h r.direction.1 r.direction.2
    rw [show (r.direction.1,r.direction.2)=r.direction by exact Prod.eta _] at form
    change 0<(reflected m r.direction).2
    rw [form]
    dsimp [AcuteCapRates.turn]
    linarith [mul_neg_of_neg_of_pos pneg kick]
  · have z := at_hit h hit
    have rate : 0<sideValue q r.direction := by
      by_contra! no
      linarith [mul_nonpos_of_nonneg_of_nonpos hit.1.le no]
    have kick : AcuteCapRates.kick q r.direction.1 r.direction.2<0 := by
      unfold AcuteCapRates.kick
      dsimp [sideValue] at rate
      exact div_neg_of_neg_of_pos (by linarith) (AcuteCapRates.denom_pos q)
    have form := AcuteCapRates.reflection h r.direction.1 r.direction.2
    rw [show (r.direction.1,r.direction.2)=r.direction by exact Prod.eta _] at form
    change 0<(reflected m r.direction).2
    rw [form]
    dsimp [AcuteCapRates.turn]
    linarith [mul_neg_of_pos_of_neg qpos kick]

/-- A widening launch has an escape if its origin is inside the wedge and
already at or beyond both horizontal levels. In particular, a horizontal
reflection on the far mirror from the far side cannot trap a ray when
the contact lies strictly between the two inclined supporting lines. -/
theorem escape_beyond {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (high : 0<r.origin.2) (insideLeft : 0<sideValue p r.origin)
    (insideRight : sideValue q r.origin<0)
    (nonnegative : 0≤r.direction.2) (moving : r.direction≠(0,0))
    (pastH : H≤r.origin.2) (pastK : K≤r.origin.2) :
    Escapes ms r := by
  by_contra no
  rcases trapped_forward ms p q H K r pneg qpos wide cover high insideLeft insideRight
    nonnegative moving no with ⟨i,t,first,atCap⟩ | ⟨i,t,j,u,first,onSide,next,atCap⟩
  · rcases atCap with h | h
    · exact (not_lt_of_ge pastH) (horizontal_higher h first.1 nonnegative)
    · exact (not_lt_of_ge pastK) (horizontal_higher h first.1 nonnegative)
  · have going := tilted_higher pneg qpos insideLeft insideRight nonnegative first.1 onSide
    have later : r.origin.2≤(afterHit r (ms i) t).origin.2 := by
      dsimp [afterHit,advance]
      linarith [mul_nonneg first.1.1.le nonnegative]
    rcases atCap with h | h
    · exact (not_lt_of_ge (pastH.trans later)) (horizontal_higher h next.1 going.le)
    · exact (not_lt_of_ge (pastK.trans later)) (horizontal_higher h next.1 going.le)

/-- A ray leaving the near horizontal level into the widening wedge
can meet the next horizontal mirror only at the far level from the apex
side. The alternatives list zero or one intermediate inclined reflection. -/
theorem from_near_if_trapped {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (high : 0<r.origin.2) (insideLeft : 0<sideValue p r.origin)
    (insideRight : sideValue q r.origin<0) (atH : r.origin.2=H)
    (nonnegative : 0≤r.direction.2) (moving : r.direction≠(0,0))
    (trapped : ¬Escapes ms r) :
    (∃ i t, First ms r i t ∧ base (ms i) K ∧ 0<r.direction.2) ∨
    (∃ i t j u, First ms r i t ∧ (side (ms i) p 0 ∨ side (ms i) q 0) ∧
      First ms (afterHit r (ms i) t) j u ∧ base (ms j) K ∧
      0<(afterHit r (ms i) t).direction.2) := by
  rcases trapped_forward ms p q H K r pneg qpos wide cover high insideLeft insideRight
    nonnegative moving trapped with ⟨i,t,first,atCap⟩ | ⟨i,t,j,u,first,onSide,next,atCap⟩
  · rcases atCap with h | h
    · exact ((horizontal_higher h first.1 nonnegative).ne atH).elim
    · exact .inl ⟨i,t,first,h,positive_horizontal_speed h first.1 nonnegative⟩
  · have going := tilted_higher pneg qpos insideLeft insideRight nonnegative first.1 onSide
    have later : H≤(afterHit r (ms i) t).origin.2 := by
      dsimp [afterHit,advance]
      linarith [mul_nonneg first.1.1.le nonnegative]
    rcases atCap with h | h
    · exact ((horizontal_higher h next.1 going.le).not_ge later).elim
    · exact .inr ⟨i,t,j,u,first,onSide,next,h,going⟩

end OMA.S_mo_286155.ObtuseWedgePhase

/- ObtusePhaseTermination -/

namespace OMA.S_mo_286155.ObtusePhaseTermination

open TrapezoidBase ObtuseWedgePhase

private theorem not_same_line {m : Mirror} {k t : ℝ} {r : Ray}
    (line : side m k 0) (origin : sideValue k r.origin=0) :
    ¬Hit r m t := by
  intro hit
  have zero := at_point line hit
  rw [sideValue_advance,origin,zero_add] at zero
  have parallel := (mul_eq_zero.mp zero).resolve_left hit.1.ne'
  have tng : m.tangent.1=k*m.tangent.2 := by
    dsimp [Mirror.tangent]; rw [line.1,line.2]; ring
  apply hit.2.2
  dsimp [sideValue] at parallel
  rw [tng]
  calc
    _ = k*r.direction.2*m.tangent.2 := by
      have eq : r.direction.1=k*r.direction.2 := sub_eq_zero.mp parallel
      rw [eq]
    _ = _ := by ring

private theorem reflected_height_bound {m : Mirror} {l : ℝ} {z : Point}
    (lo : l≤m.startPoint.2) (hi : l≤m.endPoint.2)
    (h : z ∈ m.reflectingSegment) : l≤z.2 := by
  obtain ⟨t,pos,small,meet⟩ := h
  have left := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr small.le)
  have right := mul_le_mul_of_nonneg_left hi pos.le
  rw [meet]
  dsimp [advance,Mirror.tangent]
  nlinarith only [left,right]

theorem radial_reflection {m : Mirror} {k : ℝ} (line : side m k 0)
    (v z : Point) (onLine : sideValue k z=0) :
    dot z (reflected m v)=dot z v ∧
      dot (reflected m v) (reflected m v)=dot v v := by
  have expr := AcuteCapRates.reflection line v.1 v.2
  rw [show (v.1,v.2)=v by exact Prod.eta _] at expr
  rw [expr]
  constructor
  · have eq : z.1=k*z.2 := sub_eq_zero.mp onLine
    dsimp [dot,AcuteCapRates.turn]
    rw [eq]
    ring
  · exact ObtuseCornerDrift.turn_sq k v

theorem speed_bound {v : Point} {E : ℝ} (energy : dot v v=E) :
    |v.1|≤1+E ∧ |v.2|≤1+E := by
  dsimp [dot] at energy
  constructor <;> apply abs_le.mpr
  · exact ⟨by nlinarith [sq_nonneg (v.1+1),mul_self_nonneg v.2],
      by nlinarith [sq_nonneg (v.1-1),mul_self_nonneg v.2]⟩
  · exact ⟨by nlinarith [sq_nonneg (v.2+1),mul_self_nonneg v.1],
      by nlinarith [sq_nonneg (v.2-1),mul_self_nonneg v.1]⟩

theorem energy_positive {v : Point} (moving : v≠(0,0)) : 0<dot v v := by
  dsimp [dot]
  by_cases x : v.1=0
  · have y : v.2≠0 := fun y => moving (Prod.ext x y)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr y)
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr x) (mul_self_nonneg _)

/-- If one inclined mirror is separated from the apex on its positive side,
a single reflection budget works for all rays of a fixed nonzero speed.
Each ray reaches a horizontal mirror or escapes within the budget of
inclined reflections. The launch positions may be arbitrary. -/
theorem uniform_phase {n : ℕ} (ms : Fin n → Mirror) (p q H K l E : ℝ)
    (slopes : p<q) (away : 0<l) (Epos : 0<E)
    (cover : ∀ i, base (ms i) H ∨ base (ms i) K ∨ side (ms i) p 0 ∨
      (side (ms i) q 0 ∧ l≤(ms i).startPoint.2 ∧ l≤(ms i).endPoint.2)) :
    ∃ k, ∀ r : Ray, dot r.direction r.direction=E → UntilHorizontal ms p q H K k r := by
  let B := 1+E
  let S := (1+|p|)*B
  let δ := (q-p)*l
  let step := (δ/S)*E
  have Bpos : 0<B := by dsimp [B]; linarith
  have Spos : 0<S := mul_pos (by linarith [abs_nonneg p]) Bpos
  have δpos : 0<δ := mul_pos (sub_pos.mpr slopes) away
  have stepPos : 0<step := mul_pos (div_pos δpos Spos) Epos
  obtain ⟨R,Rnonneg,box⟩ := UnboundedCell.mirror_box ms (0,0)
  let limit := 2*R*B
  have limit_hit (a : Ray) {i : Fin n} {t : ℝ}
      (energy : dot a.direction a.direction=E) (hit : Hit a (ms i) t) :
      -limit≤dot (advance a.origin a.direction t) a.direction ∧
      dot (advance a.origin a.direction t) a.direction≤limit := by
    let z := advance a.origin a.direction t
    have zbox := box i z hit.2.1
    have zx : |z.1|≤R := by simpa using zbox.1
    have zy : |z.2|≤R := by simpa using zbox.2
    have vbox := speed_bound energy
    have bx := mul_le_mul zx vbox.1 (abs_nonneg _) Rnonneg
    have by' := mul_le_mul zy vbox.2 (abs_nonneg _) Rnonneg
    rw [←abs_mul] at bx by'
    have lx := le_abs_self (z.1*a.direction.1)
    have ly := le_abs_self (z.2*a.direction.2)
    have nx := le_abs_self (-(z.1*a.direction.1))
    have ny := le_abs_self (-(z.2*a.direction.2))
    rw [abs_neg] at nx ny
    change -limit≤z.1*a.direction.1+z.2*a.direction.2 ∧
      z.1*a.direction.1+z.2*a.direction.2≤limit
    dsimp [limit]
    change _≤R*B at bx by'
    exact ⟨by linarith only [bx,by',nx,ny],by linarith only [bx,by',lx,ly]⟩
  have grow (a : Ray) (t : ℝ) (energy : dot a.direction a.direction=E) :
      dot (advance a.origin a.direction t) a.direction=dot a.origin a.direction+t*E := by
    rw [←energy]
    dsimp [advance,dot]
    ring
  have right_gap (z : Point) (onLine : sideValue q z=0) (height : l≤z.2) :
      δ≤sideValue p z := by
    have eq : z.1=q*z.2 := sub_eq_zero.mp onLine
    dsimp [δ,sideValue]
    rw [eq]
    have := mul_le_mul_of_nonneg_left height (sub_nonneg.mpr slopes.le)
    nlinarith only [this]
  have rate_bound (v : Point) (energy : dot v v=E) : |sideValue p v|≤S := by
    have b := speed_bound energy
    have prod := mul_le_mul_of_nonneg_left b.2 (abs_nonneg p)
    calc
      |sideValue p v| ≤ |v.1|+|p*v.2| := abs_sub _ _
      _ ≤ B+|p| * B := by rw [abs_mul]; exact add_le_add b.1 prod
      _ = S := by dsimp [S]; ring
  have duration (a : Ray) (t : ℝ) (positive : 0<t) (energy : dot a.direction a.direction=E)
      (changeSide : δ≤|sideValue p (advance a.origin a.direction t)-sideValue p a.origin|) :
      δ/S≤t := by
    rw [sideValue_advance,add_sub_cancel_left,abs_mul,abs_of_pos positive] at changeSide
    exact (div_le_iff₀ Spos).mpr
      (changeSide.trans (mul_le_mul_of_nonneg_left (rate_bound _ energy) positive.le))
  have nonzero (v : Point) (energy : dot v v=E) : v≠(0,0) := by
    intro zero
    rw [zero] at energy
    simp [dot] at energy
    linarith
  have finish (N : ℕ) (a : Ray) (energy : dot a.direction a.direction=E)
      (onSide : sideValue p a.origin=0 ∨ (sideValue q a.origin=0 ∧ l≤a.origin.2))
      (budget : limit < dot a.origin a.direction+(N:ℝ)*step) :
      UntilHorizontal ms p q H K N a := by
    induction N generalizing a with
    | zero =>
      refine .clear (nonzero _ energy) ?_
      intro i t hit
      have b := (limit_hit a energy hit).2
      rw [grow a t energy] at b
      have gain := mul_pos hit.1 Epos
      simp at budget
      linarith
    | succ N ih =>
      rcases next_contact ms a with ⟨i,t,first⟩ | clear
      · let z := advance a.origin a.direction t
        have step_next (k : ℝ) (sideLine : side (ms i) k 0)
            (classify : side (ms i) p 0 ∨ side (ms i) q 0)
            (zside : sideValue p z=0 ∨ (sideValue q z=0 ∧ l≤z.2))
            (displace : δ≤|sideValue p z-sideValue p a.origin|) :
            UntilHorizontal ms p q H K (N+1) a := by
          have time := duration a t first.1.1 energy displace
          have progress := mul_le_mul_of_nonneg_right time Epos.le
          obtain ⟨radial,conserved⟩ := radial_reflection sideLine a.direction z (at_point sideLine first.1)
          refine .inclined first classify (ih _ (conserved.trans energy) zside ?_)
          change limit < dot z (reflected (ms i) a.direction)+(N:ℝ)*step
          rw [radial]
          change limit<dot (advance a.origin a.direction t) a.direction+(N:ℝ)*step
          rw [grow a t energy]
          rw [Nat.cast_succ] at budget
          change step≤t*E at progress
          nlinarith only [progress,budget]
        rcases cover i with h | h | h | ⟨h,lo,hi⟩
        · exact .horizontal first (.inl h)
        · exact .horizontal first (.inr h)
        · have onP := at_point h first.1
          rcases onSide with pStart | ⟨qStart,yStart⟩
          · exact (not_same_line h pStart first.1).elim
          · apply step_next p h (.inl h) (.inl onP)
            change sideValue p z=0 at onP
            rw [onP,zero_sub,abs_neg]
            exact (right_gap _ qStart yStart).trans (le_abs_self _)
        · have onQ := at_point h first.1
          have yHit : l≤z.2 := reflected_height_bound lo hi first.1.2.1
          rcases onSide with pStart | ⟨qStart,_⟩
          · apply step_next q h (.inr h) (.inr ⟨onQ,yHit⟩)
            rw [pStart,sub_zero]
            exact (right_gap _ onQ yHit).trans (le_abs_self _)
          · exact (not_same_line h qStart first.1).elim
      · exact .clear (nonzero _ energy) clear
  obtain ⟨N,above⟩ := exists_nat_gt ((2*limit)/step)
  have gt := (div_lt_iff₀ stepPos).mp above
  refine ⟨N+1,?_⟩
  intro r energy
  rcases next_contact ms r with ⟨i,t,first⟩ | clear
  · let z := advance r.origin r.direction t
    let w := reflected (ms i) r.direction
    have incline (k : ℝ) (onLine : side (ms i) k 0)
        (classify : side (ms i) p 0 ∨ side (ms i) q 0)
        (here : sideValue p z=0 ∨ (sideValue q z=0 ∧ l≤z.2)) :
        UntilHorizontal ms p q H K (N+1) r := by
      obtain ⟨radial,conserved⟩ := radial_reflection onLine r.direction z (at_point onLine first.1)
      have lower := (limit_hit r energy first.1).1
      change -limit≤dot z r.direction at lower
      have enough : limit<dot z w+(N:ℝ)*step := by
        change limit<dot z (reflected (ms i) r.direction)+(N:ℝ)*step
        rw [radial]
        linarith only [lower,gt]
      exact .inclined first classify (finish N ⟨z,w⟩ (conserved.trans energy) here enough)
    rcases cover i with h | h | h | ⟨h,lo,hi⟩
    · exact .horizontal first (.inl h)
    · exact .horizontal first (.inr h)
    · exact incline p h (.inl h) (.inl (at_point h first.1))
    · exact incline q h (.inr h) (.inr ⟨at_point h first.1,
        reflected_height_bound lo hi first.1.2.1⟩)
  · exact .clear (nonzero _ energy) clear

/-- Every nonzero ray has a finite inclined-only phase before it escapes
or reaches a horizontal mirror. -/
theorem finite_phase {n : ℕ} (ms : Fin n → Mirror) (p q H K l : ℝ) (r : Ray)
    (slopes : p<q) (away : 0<l) (moving : r.direction≠(0,0))
    (cover : ∀ i, base (ms i) H ∨ base (ms i) K ∨ side (ms i) p 0 ∨
      (side (ms i) q 0 ∧ l≤(ms i).startPoint.2 ∧ l≤(ms i).endPoint.2)) :
    ∃ k, UntilHorizontal ms p q H K k r := by
  obtain ⟨k,bound⟩ := uniform_phase ms p q H K l (dot r.direction r.direction)
    slopes away (energy_positive moving) cover
  exact ⟨k,bound r rfl⟩

end OMA.S_mo_286155.ObtusePhaseTermination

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

/- ObtuseReturnPressure -/

namespace OMA.S_mo_286155.ObtuseReturnPressure

open TrapezoidBase ObtuseWedgePhase

/-- A horizontal hit whose incoming ray travels away from the apex.
Such a reflection decreases the radial projection. -/
def TowardBase (m : Mirror) (H K : ℝ) (v : Point) : Prop :=
  (base m H ∨ base m K) ∧ 0<v.2

/-- A finite trajectory ending in a clear ray or at the next qualifying
horizontal hit. The budget counts the preceding reflections. -/
inductive UntilBaseApproach {n : ℕ} (ms : Fin n → Mirror) (H K : ℝ) : ℕ → Ray → Prop
  | clear {k r} (moving : r.direction≠(0,0)) (gap : ∀ i t, ¬Hit r (ms i) t) :
      UntilBaseApproach ms H K k r
  | approach {k r i t} (first : First ms r i t) (face : TowardBase (ms i) H K r.direction) :
      UntilBaseApproach ms H K k r
  | ordinary {k r i t} (first : First ms r i t) (other : ¬TowardBase (ms i) H K r.direction)
      (tail : UntilBaseApproach ms H K k (afterHit r (ms i) t)) :
      UntilBaseApproach ms H K (k+1) r

private theorem tangent_energy (m : Mirror) : 0<dot m.tangent m.tangent := by
  apply ObtusePhaseTermination.energy_positive
  intro zero
  have xx : m.endPoint.1-m.startPoint.1=0 := congrArg Prod.fst zero
  have yy : m.endPoint.2-m.startPoint.2=0 := congrArg Prod.snd zero
  exact m.nondegenerate (Prod.ext (sub_eq_zero.mp xx).symm (sub_eq_zero.mp yy).symm)

theorem conserve_motion (m : Mirror) (v : Point) :
    dot (reflected m v) (reflected m v)=dot v v :=
  ParallelogramReflection.reflected_speed m v (tangent_energy m)

private theorem radial_nondec {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (near : 0≤H) (far : 0≤K) (cover : ObtuseCornerDrift.Supports ms p q H K)
    {r : Ray} {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t)
    (face : ¬TowardBase (ms i) H K r.direction) :
    dot (advance r.origin r.direction t) r.direction≤
      dot (advance r.origin r.direction t) (reflected (ms i) r.direction) := by
  let z := advance r.origin r.direction t
  have baseStep {h : ℝ} (line : base (ms i) h) (positive : 0≤h)
      (which : base (ms i) H ∨ base (ms i) K) :
      dot z r.direction≤dot z (reflected (ms i) r.direction) := by
    have down : r.direction.2≤0 := le_of_not_gt (fun up => face ⟨which,up⟩)
    have loc : z.2=h := base_hit line hit
    have form := reflected_base line r.direction.1 r.direction.2
    rw [show (r.direction.1,r.direction.2)=r.direction from Prod.eta _] at form
    rw [form]
    dsimp [dot]
    rw [loc]
    linarith only [mul_nonpos_of_nonneg_of_nonpos positive down]
  rcases cover i with h | h | h | h
  · exact baseStep h near (.inl h)
  · exact baseStep h far (.inr h)
  · exact (ObtusePhaseTermination.radial_reflection h r.direction z (at_point h hit)).1.ge
  · exact (ObtusePhaseTermination.radial_reflection h r.direction z (at_point h hit)).1.ge

private theorem flight_distance (s v : Point) (t : ℝ) (pos : 0≤t) :
    MirrorSeparation.distance s (advance s v t)=t*(|v.1|+|v.2|) := by
  dsimp [MirrorSeparation.distance,advance]
  rw [show s.1-(s.1+t*v.1)= -(t*v.1) by ring,
      show s.2-(s.2+t*v.2)= -(t*v.2) by ring,abs_neg,abs_neg,abs_mul,abs_mul,abs_of_nonneg pos]
  ring

/-- For a bounded family of disjoint mirrors with distinct supports, every
ray of a fixed nonzero speed reaches a horizontal mirror from the apex
side or escapes within a uniform reflection budget. The inclined lines
pass through the apex and the horizontal lines have nonnegative heights. -/
theorem uniform_approach {n : ℕ} (ms : Fin n → Mirror) (p q H K E : ℝ)
    (near : 0≤H) (far : 0≤K) (energy_positive : 0<E)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ k, ∀ r : Ray, dot r.direction r.direction=E → UntilBaseApproach ms H K k r := by
  obtain ⟨δ,δpos,gap⟩ := MirrorSeparation.finite ms distinct disjoint
  obtain ⟨R,Rnonneg,box⟩ := UnboundedCell.mirror_box ms (0,0)
  let B := 1+E
  let limit := 2*R*B
  let step := δ/(2*B)*E
  have Bpos : 0<B := by dsimp [B]; linarith
  have denpos : 0<2*B := by linarith
  have stepPos : 0<step := mul_pos (div_pos δpos denpos) energy_positive
  have bound_hit {z v : Point} {i : Fin n} (inSeg : z ∈ (ms i).reflectingSegment)
      (energy : dot v v=E) : -limit≤dot z v ∧ dot z v≤limit := by
    have bx := (box i z inSeg).1
    have by' := (box i z inSeg).2
    simp only [Prod.fst_zero,sub_zero] at bx
    simp only [Prod.snd_zero,sub_zero] at by'
    have vbox := ObtusePhaseTermination.speed_bound energy
    have hx : |z.1| * |v.1|≤R*B := mul_le_mul bx vbox.1 (abs_nonneg _) Rnonneg
    have hy : |z.2| * |v.2|≤R*B := mul_le_mul by' vbox.2 (abs_nonneg _) Rnonneg
    rw [←abs_mul,abs_le] at hx hy
    dsimp [dot,limit]
    exact ⟨by linarith only [hx.1,hy.1],by linarith only [hx.2,hy.2]⟩
  have grow (r : Ray) (t : ℝ) (Egiven : dot r.direction r.direction=E) :
      dot (advance r.origin r.direction t) r.direction=dot r.origin r.direction+t*E := by
    rw [←Egiven]
    dsimp [dot,advance]
    ring
  have nonzero {v : Point} (energy : dot v v=E) : v≠(0,0) := by
    intro hz
    rw [hz] at energy
    simp [dot] at energy
    linarith
  have minTime {r : Ray} {j i : Fin n} {t : ℝ}
      (here : r.origin ∈ (ms j).reflectingSegment) (hit : Hit r (ms i) t)
      (energy : dot r.direction r.direction=E) : δ/(2*B)≤t := by
    have diff : j≠i := by
      intro id
      subst j
      exact MirrorSeparation.no_immediate_repeat here hit
    have lower := gap j i diff r.origin (MirrorSeparation.reflecting_closed here) _
      (MirrorSeparation.reflecting_closed hit.2.1)
    rw [flight_distance _ _ _ hit.1.le] at lower
    have vbox := ObtusePhaseTermination.speed_bound energy
    have und : |r.direction.1|+|r.direction.2|≤2*B := by dsimp [B]; linarith [vbox.1,vbox.2]
    apply (div_le_iff₀ denpos).mpr
    exact lower.trans (mul_le_mul_of_nonneg_left und hit.1.le)
  have phase (N : ℕ) (a : Ray) (energy : dot a.direction a.direction=E)
      (atMirror : ∃ j, a.origin ∈ (ms j).reflectingSegment)
      (credit : limit<dot a.origin a.direction+(N:ℝ)*step) :
      UntilBaseApproach ms H K N a := by
    induction N generalizing a with
    | zero =>
      refine .clear (nonzero energy) ?_
      intro i t hit
      have cap := (bound_hit hit.2.1 energy).2
      rw [grow a t energy] at cap
      have up := mul_pos hit.1 energy_positive
      simp at credit
      linarith
    | succ N ih =>
      rcases next_contact ms a with ⟨i,t,first⟩ | clear
      · by_cases face : TowardBase (ms i) H K a.direction
        · exact .approach first face
        · obtain ⟨j,here⟩ := atMirror
          have time := minTime here first.1 energy
          have gain : step≤t*E := mul_le_mul_of_nonneg_right time energy_positive.le
          have spare := radial_nondec ms p q H K near far cover first.1 face
          rw [grow a t energy] at spare
          rw [Nat.cast_succ] at credit
          refine .ordinary first face
            (ih (afterHit a (ms i) t) ((conserve_motion (ms i) a.direction).trans energy)
              ⟨i,first.1.2.1⟩ ?_)
          change limit<dot (advance a.origin a.direction t) (reflected (ms i) a.direction)+(N:ℝ)*step
          nlinarith only [spare,gain,credit]
      · exact .clear (nonzero energy) clear
  obtain ⟨N,above⟩ := exists_nat_gt (2*limit/step)
  have above := (div_lt_iff₀ stepPos).mp above
  refine ⟨N+1,?_⟩
  intro r energy
  rcases next_contact ms r with ⟨i,t,first⟩ | clear
  · by_cases face : TowardBase (ms i) H K r.direction
    · exact .approach first face
    · have preserved := (conserve_motion (ms i) r.direction).trans energy
      have lower := (bound_hit first.1.2.1 preserved).1
      refine .ordinary first face (phase N (afterHit r (ms i) t) preserved ⟨i,first.1.2.1⟩ ?_)
      change limit<dot (advance r.origin r.direction t) (reflected (ms i) r.direction)+(N:ℝ)*step
      linarith only [lower,above]
  · exact .clear (nonzero energy) clear

/-- An actual first-hit trajectory with a specified number of horizontal
approaches from the apex side. -/
inductive Approaches {n : ℕ} (ms : Fin n → Mirror) (H K : ℝ) : ℕ → Ray → Prop
  | zero (r : Ray) : Approaches ms H K 0 r
  | ordinary {k r i t} (first : First ms r i t) (other : ¬TowardBase (ms i) H K r.direction)
      (tail : Approaches ms H K k (afterHit r (ms i) t)) : Approaches ms H K k r
  | approach {k r i t} (first : First ms r i t) (face : TowardBase (ms i) H K r.direction)
      (tail : Approaches ms H K k (afterHit r (ms i) t)) : Approaches ms H K (k+1) r

private theorem to_approach {n j k : ℕ} {ms : Fin n → Mirror} {H K : ℝ}
    {r : Ray} {E : ℝ} (path : UntilBaseApproach ms H K j r)
    (energy : dot r.direction r.direction=E) (trapped : ¬Escapes ms r)
    (resume : ∀ a : Ray, dot a.direction a.direction=E → ¬Escapes ms a → Approaches ms H K k a) :
    Approaches ms H K (k+1) r := by
  induction path with
  | clear moving gap => exact (trapped (.free _ moving gap)).elim
  | approach first face =>
    refine .approach first face (resume _ ((conserve_motion _ _).trans energy) ?_)
    intro esc
    exact trapped (.bounce _ _ _ first.1 first.2 esc)
  | ordinary first other _ ih =>
    refine .ordinary first other (ih ((conserve_motion _ _).trans energy) ?_)
    intro esc
    exact trapped (.bounce _ _ _ first.1 first.2 esc)

/-- A nonescaping ray must hit horizontal mirrors from the apex side
arbitrarily many times. A uniform reflection budget is available between
these visits at each fixed nonzero speed. -/
theorem trapped_approaches {n : ℕ} (ms : Fin n → Mirror) (p q H K E : ℝ)
    (near : 0≤H) (far : 0≤K) (positive : 0<E)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (k : ℕ) (r : Ray) (energy : dot r.direction r.direction=E) (trapped : ¬Escapes ms r) :
    Approaches ms H K k r := by
  obtain ⟨N,phase⟩ := uniform_approach ms p q H K E near far positive cover distinct disjoint
  induction k generalizing r with
  | zero => exact .zero _
  | succ k ih => exact to_approach (phase r energy) energy trapped ih

end OMA.S_mo_286155.ObtuseReturnPressure

/- MirrorWordUnfold -/

namespace OMA.S_mo_286155.MirrorWordUnfold

/-- An orthogonal planar transformation, with handedness one or minus one. -/
structure Orthogonal where
  a : ℝ
  b : ℝ
  sign : ℝ
  unit : a*a+b*b=1
  handed : sign*sign=1

def identity : Orthogonal := ⟨1,0,1,by norm_num,by norm_num⟩

noncomputable def Orthogonal.apply (A : Orthogonal) (v : Point) : Point :=
  (A.a*v.1-A.sign*A.b*v.2,A.b*v.1+A.sign*A.a*v.2)

noncomputable def Orthogonal.comp (A B : Orthogonal) : Orthogonal where
  a := A.a*B.a-A.sign*A.b*B.b
  b := A.b*B.a+A.sign*A.a*B.b
  sign := A.sign*B.sign
  unit := by
    calc
      _ = (A.a*A.a+A.b*A.b)*(B.a*B.a+(A.sign*A.sign)*(B.b*B.b)) := by ring
      _ = 1 := by rw [A.unit,A.handed,one_mul,one_mul,B.unit]
  handed := by
    calc
      _ = (A.sign*A.sign)*(B.sign*B.sign) := by ring
      _ = 1 := by rw [A.handed,B.handed,one_mul]

theorem comp_apply (A B : Orthogonal) (v : Point) :
    (A.comp B).apply v = A.apply (B.apply v) := by
  apply Prod.ext <;> dsimp [Orthogonal.comp,Orthogonal.apply]
  · calc
      _ = A.a*(B.a*v.1-B.sign*B.b*v.2)-
          A.sign*A.b*(B.b*v.1+B.sign*B.a*v.2) := by
        have h : A.sign*A.sign=1 := A.handed
        nlinarith only [congrArg (fun x : ℝ => x*B.sign*A.a*B.b*v.2) h]
      _ = _ := rfl
  · have h : A.sign*A.sign=1 := A.handed
    nlinarith only [congrArg (fun x : ℝ => x*B.sign*A.b*B.b*v.2) h]

private theorem tangent_energy (m : Mirror) : 0<dot m.tangent m.tangent := by
  apply ObtusePhaseTermination.energy_positive
  intro zero
  have x : m.endPoint.1-m.startPoint.1=0 := congrArg Prod.fst zero
  have y : m.endPoint.2-m.startPoint.2=0 := congrArg Prod.snd zero
  exact m.nondegenerate (Prod.ext (sub_eq_zero.mp x).symm (sub_eq_zero.mp y).symm)

noncomputable def mirrorLinear (m : Mirror) : Orthogonal where
  a := (reflected m (1,0)).1
  b := (reflected m (1,0)).2
  sign := -1
  unit := by
    have h := ObtuseReturnPressure.conserve_motion m (1,0)
    dsimp [dot] at h
    linarith only [h]
  handed := by norm_num

theorem mirror_apply (m : Mirror) (v : Point) :
    (mirrorLinear m).apply v=reflected m v := by
  let e := m.tangent
  let E := dot e e
  have nonzero : E≠0 := (tangent_energy m).ne'
  let a := (reflected m (1,0)).1
  let b := (reflected m (1,0)).2
  let c := 2*dot v e/E
  have ca : (a+1)*E=2*e.1*e.1 := by
    change (2*dot (1,0) e/E*e.1-1+1)*E=_
    have eq : (2*dot (1,0) e/E)*E=2*dot (1,0) e := div_mul_cancel₀ _ nonzero
    calc
      _ = ((2*dot (1,0) e/E)*E)*e.1 := by ring
      _ = _ := by rw [eq]; dsimp [dot]; ring
  have cb : b*E=2*e.1*e.2 := by
    change (2*dot (1,0) e/E*e.2-0)*E=_
    have eq : (2*dot (1,0) e/E)*E=2*dot (1,0) e := div_mul_cancel₀ _ nonzero
    calc
      _ = ((2*dot (1,0) e/E)*E)*e.2 := by ring
      _ = _ := by rw [eq]; dsimp [dot]; ring
  have cc : c*E=2*dot v e := div_mul_cancel₀ _ nonzero
  apply Prod.ext
  · change a*v.1-(-1)*b*v.2=c*e.1-v.1
    apply mul_right_cancel₀ nonzero
    calc
      _ = (a+1)*E*v.1+b*E*v.2-v.1*E := by ring
      _ = _ := by
        rw [ca,cb]
        dsimp [E,dot] at *
        nlinarith only [congrArg (fun z : ℝ => z*e.1) cc]
  · change b*v.1+(-1)*a*v.2=c*e.2-v.2
    apply mul_right_cancel₀ nonzero
    calc
      _ = b*E*v.1-(a+1)*E*v.2+v.2*E := by ring
      _ = _ := by
        rw [ca,cb]
        dsimp [E,dot] at *
        nlinarith only [congrArg (fun z : ℝ => z*e.2) cc]

theorem mirror_involution (m : Mirror) (v : Point) :
    reflected m (reflected m v)=v := by
  rw [←mirror_apply,←mirror_apply]
  apply Prod.ext <;> dsimp [Orthogonal.apply,mirrorLinear]
  all_goals have h := (mirrorLinear m).unit
  · change (mirrorLinear m).a*( (mirrorLinear m).a*v.1-(-1)*(mirrorLinear m).b*v.2) -
      (-1)*(mirrorLinear m).b*((mirrorLinear m).b*v.1+(-1)*(mirrorLinear m).a*v.2)=v.1
    nlinarith only [congrArg (fun z : ℝ => z*v.1) h]
  · change (mirrorLinear m).b*((mirrorLinear m).a*v.1-(-1)*(mirrorLinear m).b*v.2)+
      (-1)*(mirrorLinear m).a*((mirrorLinear m).b*v.1+(-1)*(mirrorLinear m).a*v.2)=v.2
    nlinarith only [congrArg (fun z : ℝ => z*v.2) h]

noncomputable def wordLinear : List Mirror → Orthogonal
  | [] => identity
  | m::rest => (mirrorLinear m).comp (wordLinear rest)

noncomputable def wordPoint : List Mirror → Point → Point
  | [], z => z
  | m::rest, z => ObtuseTwoGlue.image m (wordPoint rest z)

theorem word_apply_append (a b : List Mirror) (v : Point) :
    (wordLinear (a++b)).apply v=(wordLinear a).apply ((wordLinear b).apply v) := by
  induction a with
  | nil => simp [wordLinear,identity,Orthogonal.apply]
  | cons m a ih =>
    simp only [List.cons_append,wordLinear,comp_apply,ih]

theorem word_sign_append (a b : List Mirror) :
    (wordLinear (a++b)).sign=(wordLinear a).sign*(wordLinear b).sign := by
  induction a with
  | nil => simp [wordLinear,identity]
  | cons m a ih =>
    simp only [List.cons_append,wordLinear,Orthogonal.comp,ih]
    ring

theorem word_sign_double (a : List Mirror) : (wordLinear (a++a)).sign=1 := by
  rw [word_sign_append]
  exact (wordLinear a).handed

theorem word_advance (word : List Mirror) (s v : Point) (t : ℝ) :
    wordPoint word (advance s v t)=advance (wordPoint word s) ((wordLinear word).apply v) t := by
  induction word with
  | nil => simp [wordPoint,wordLinear,identity,Orthogonal.apply]
  | cons m word ih =>
    simp only [wordPoint,wordLinear,comp_apply,mirror_apply,ih,ObtuseTwoGlue.image_advance]

theorem word_affine (word : List Mirror) (z : Point) :
    wordPoint word z=advance (wordPoint word (0,0)) ((wordLinear word).apply z) 1 := by
  have step := word_advance word (0,0) z 1
  simpa [advance] using step

/-- The exact first-hit dynamics following a specified finite mirror word. -/
inductive Follows {n : ℕ} (ms : Fin n → Mirror) : List (Fin n) → Ray → Ray → Prop
  | nil (r : Ray) : Follows ms [] r r
  | hit {i : Fin n} {t : ℝ} {rest : List (Fin n)} {r stop : Ray}
      (first : ObtuseWedgePhase.First ms r i t)
      (tail : Follows ms rest (afterHit r (ms i) t) stop) : Follows ms (i::rest) r stop

theorem follows_append {n : ℕ} {ms : Fin n → Mirror} {a b : List (Fin n)}
    {r s z : Ray} (first : Follows ms a r s) (last : Follows ms b s z) :
    Follows ms (a++b) r z := by
  induction first with
  | nil => exact last
  | hit step tail ih => exact .hit step (ih last)

theorem unfolded {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r stop : Ray} (follows : Follows ms word r stop) :
    (wordLinear (word.map ms)).apply stop.direction=r.direction ∧
    ∃ time : ℝ, 0≤time ∧ (word≠[] → 0<time) ∧
      wordPoint (word.map ms) stop.origin=advance r.origin r.direction time := by
  induction follows with
  | nil r =>
    refine ⟨by simp [wordLinear,identity,Orthogonal.apply],0,le_refl _,by simp,?_⟩
    simp [wordPoint,advance]
  | @hit i t rest r stop step tail ih =>
    obtain ⟨vel,τ,τlo,_,pos⟩ := ih
    have newv : (afterHit r (ms i) t).direction=reflected (ms i) r.direction := rfl
    rw [newv] at vel
    refine ⟨?_,t+τ,(add_pos_of_pos_of_nonneg step.1.1 τlo).le,
      fun _ => add_pos_of_pos_of_nonneg step.1.1 τlo,?_⟩
    · simp only [List.map_cons,wordLinear,comp_apply,mirror_apply,vel,mirror_involution]
    · rw [List.map_cons,wordPoint,pos,ObtuseTwoGlue.image_advance]
      change advance (ObtuseTwoGlue.image (ms i) (advance r.origin r.direction t))
        (reflected (ms i) (reflected (ms i) r.direction)) τ = _
      have fixed := ObtuseTwoGlue.image_fixes (ms i) _ step.1.2.1
      rw [fixed,mirror_involution]
      apply Prod.ext <;> dsimp [advance] <;> ring

/-- Immediately after the last listed reflection the ray is on that
mirror and is transverse to its supporting line. -/
theorem ends_at {n : ℕ} {ms : Fin n → Mirror} {initialWord : List (Fin n)}
    {i : Fin n} {r z : Ray} (wordHit : Follows ms (initialWord++[i]) r z) :
    z.origin ∈ (ms i).reflectingSegment ∧ (ms i).sideRate z.direction≠0 := by
  induction initialWord generalizing r with
  | nil =>
    simp only [List.nil_append] at wordHit
    cases wordHit with
    | hit first tail =>
      cases tail
      refine ⟨first.1.2.1,?_⟩
      have flip : (ms i).sideRate (reflected (ms i) r.direction) =
          -(ms i).sideRate r.direction := by
        dsimp [Mirror.sideRate,reflected]
        ring
      change (ms i).sideRate (reflected (ms i) r.direction)≠0
      rw [flip]
      exact neg_ne_zero.mpr (sub_ne_zero.mpr first.1.2.2)
  | cons j initialWord ih =>
    simp only [List.cons_append] at wordHit
    cases wordHit with
    | hit _ tail => exact ih tail

/-- All words of at most the given length over the finite mirror alphabet. -/
def words (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k+1 => [] :: (List.finRange n).flatMap (fun i => (words n k).map (fun w => i::w))

theorem mem_words {n : ℕ} (k : ℕ) (word : List (Fin n)) (size : word.length≤k) :
    word ∈ words n k := by
  induction k generalizing word with
  | zero =>
    cases word with
    | nil => simp [words]
    | cons i rest => simp at size
  | succ k ih =>
    cases word with
    | nil => simp [words]
    | cons i rest =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨i,by simp,?_⟩
      apply List.mem_map.mpr
      exact ⟨rest,ih rest (by simpa using size),rfl⟩

end OMA.S_mo_286155.MirrorWordUnfold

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

/- MirrorSlopeSigns -/

namespace OMA.S_mo_286155.MirrorSlopeSigns

open MirrorWordUnfold RaySegmentTest

/-- The frame that unfolds a finite mirror word into a straight ray. -/
noncomputable def frame (word : List Mirror) : MirrorFrame.Frame where
  origin := (0,0)
  target := wordPoint word (0,0)
  axis := ((wordLinear word).a,-(wordLinear word).sign*(wordLinear word).b)
  axis_ne := by
    let A := wordLinear word
    intro zero
    have av : A.a=0 := congrArg Prod.fst zero
    have bv : -A.sign*A.b=0 := congrArg Prod.snd zero
    have hs := A.handed
    have snz : -A.sign≠0 := by
      intro z
      have : A.sign=0 := neg_eq_zero.mp z
      rw [this,mul_zero] at hs
      exact zero_ne_one hs
    have bzero := (mul_eq_zero.mp bv).resolve_left snz
    have norm := A.unit
    rw [av,bzero] at norm
    norm_num at norm
  sign := (wordLinear word).sign
  sign_sq := (wordLinear word).handed

theorem frame_vector (w : List Mirror) (v : Point) :
    (frame w).vector v=(wordLinear w).apply v := by
  let A := wordLinear w
  apply Prod.ext
  · dsimp [frame,MirrorFrame.Frame.vector,Orthogonal.apply]
    ring
  · change A.sign*(A.a*v.2-(-A.sign*A.b)*v.1)=A.b*v.1+A.sign*A.a*v.2
    have h := congrArg (fun z : ℝ => z*A.b*v.1) A.handed
    nlinarith only [h]

theorem frame_point (w : List Mirror) (z : Point) : (frame w).point z=wordPoint w z := by
  rw [word_affine w z]
  have h := frame_vector w z
  change ((wordPoint w (0,0)).1+((frame w).vector (z.1-0,z.2-0)).1,
      (wordPoint w (0,0)).2+((frame w).vector (z.1-0,z.2-0)).2)=_
  simp only [sub_zero,Prod.eta,frame_vector,advance,one_mul]

/-- The two angular endpoint determinants of a candidate mirror. -/
noncomputable def left (s : Point) (m : Mirror) (u : ℝ) : ℝ :=
  (m.startPoint.2-s.2)-u*(m.startPoint.1-s.1)

noncomputable def right (s : Point) (m : Mirror) (u : ℝ) : ℝ :=
  (m.endPoint.2-s.2)-u*(m.endPoint.1-s.1)

noncomputable def denominator (s : Point) (m : Mirror) (u : ℝ) : ℝ :=
  right s m u-left s m u

noncomputable def numerator (s : Point) (m : Mirror) : ℝ :=
  orient s m.startPoint m.endPoint

noncomputable def time (s : Point) (m : Mirror) (u : ℝ) : ℝ :=
  numerator s m/denominator s m u

noncomputable def comparison (s : Point) (m l : Mirror) (u : ℝ) : ℝ :=
  numerator s m*denominator s l u-numerator s l*denominator s m u

def SameSign (a b : ℝ) : Prop :=
  (a<0 ↔ b<0) ∧ (0<a ↔ 0<b)

theorem sign_mul {a b c d : ℝ} (h : SameSign a b) (g : SameSign c d) :
    SameSign (a*c) (b*d) := by
  unfold SameSign at *
  simp only [mul_pos_iff,mul_neg_iff]
  tauto

theorem nz_sign {a b : ℝ} (h : SameSign a b) : a≠0 ↔ b≠0 := by
  constructor
  · intro ne
    rcases lt_or_gt_of_ne ne with l | l
    · exact (h.1.mp l).ne
    · exact (h.2.mp l).ne'
  · intro ne
    rcases lt_or_gt_of_ne ne with l | l
    · exact (h.1.mpr l).ne
    · exact (h.2.mpr l).ne'

private theorem aim_dir (s : Point) (u : ℝ) :
    toward s (advance s (1,u) 1)=(1,u) := by
  apply Prod.ext <;> dsimp [advance,toward] <;> ring

private theorem left_orient (s : Point) (m : Mirror) (u : ℝ) :
    orient s (advance s (1,u) 1) m.startPoint=left s m u := by
  dsimp [orient,advance,left]
  ring

private theorem right_orient (s : Point) (m : Mirror) (u : ℝ) :
    orient s (advance s (1,u) 1) m.endPoint=right s m u := by
  dsimp [orient,advance,right]
  ring

theorem time_of_hit (s : Point) (m : Mirror) (u t : ℝ) (hit : Hit ⟨s,(1,u)⟩ m t) :
    t=time s m u := by
  have a := hit_time s (advance s (1,u) 1) m t
  rw [aim_dir] at a
  have eq := a hit
  rw [left_orient,right_orient] at eq
  exact eq

theorem possible (s : Point) (m : Mirror) (u : ℝ) :
    (∃ t, Hit ⟨s,(1,u)⟩ m t) ↔
      left s m u*right s m u<0 ∧ 0<numerator s m*right s m u := by
  have a := crossing_iff s (advance s (1,u) 1) m
  rwa [aim_dir,left_orient,right_orient] at a

theorem denominator_ne {s : Point} {m : Mirror} {u t : ℝ} (hit : Hit ⟨s,(1,u)⟩ m t) :
    denominator s m u≠0 := by
  have eq : denominator s m u=1*m.tangent.2-u*m.tangent.1 := by
    dsimp [denominator,left,right,Mirror.tangent]
    ring
  rw [eq]
  exact sub_ne_zero.mpr hit.2.2

theorem time_possible (s : Point) (m : Mirror) (u : ℝ)
    (has : ∃ t, Hit ⟨s,(1,u)⟩ m t) : Hit ⟨s,(1,u)⟩ m (time s m u) := by
  obtain ⟨t,h⟩ := has
  exact time_of_hit s m u t h ▸ h

/-- The data for an angular cell in one unfolded view. -/
def SameData {n : ℕ} (s : Point) (mirrors : Fin n → Mirror) (u v : ℝ) : Prop :=
  (∀ i, SameSign (left s (mirrors i) u) (left s (mirrors i) v) ∧
    SameSign (right s (mirrors i) u) (right s (mirrors i) v) ∧
    SameSign (denominator s (mirrors i) u) (denominator s (mirrors i) v)) ∧
  ∀ i j, SameSign (comparison s (mirrors i) (mirrors j) u)
    (comparison s (mirrors i) (mirrors j) v)

theorem SameData.symm {n : ℕ} {s : Point} {ms : Fin n → Mirror} {u v : ℝ}
    (same : SameData s ms u v) : SameData s ms v u := by
  have flip {a b : ℝ} (h : SameSign a b) : SameSign b a := ⟨h.1.symm,h.2.symm⟩
  exact ⟨fun i => ⟨flip (same.1 i).1,flip (same.1 i).2.1,flip (same.1 i).2.2⟩,
    fun i j => flip (same.2 i j)⟩

theorem has_iff {n : ℕ} {s : Point} {ms : Fin n → Mirror} {u v : ℝ}
    (same : SameData s ms u v) (i : Fin n) :
    (∃ t, Hit ⟨s,(1,u)⟩ (ms i) t) ↔ (∃ t, Hit ⟨s,(1,v)⟩ (ms i) t) := by
  rw [possible,possible]
  have ⟨l,r,_⟩ := same.1 i
  exact and_congr (sign_mul l r).1 (sign_mul ⟨Iff.rfl,Iff.rfl⟩ r).2

theorem order_iff {n : ℕ} {s : Point} {ms : Fin n → Mirror} {u v : ℝ}
    (same : SameData s ms u v) (i j : Fin n)
    (di : denominator s (ms i) u≠0) (dj : denominator s (ms j) u≠0) :
    (time s (ms i) u<time s (ms j) u) ↔ (time s (ms i) v<time s (ms j) v) := by
  have si := (same.1 i).2.2
  have sj := (same.1 j).2.2
  have dvi := (nz_sign si).mp di
  have dvj := (nz_sign sj).mp dj
  have compare_lt (x : ℝ) (d1 : denominator s (ms i) x≠0) (d2 : denominator s (ms j) x≠0) :
      time s (ms i) x<time s (ms j) x ↔
        comparison s (ms i) (ms j) x/(denominator s (ms i) x*denominator s (ms j) x)<0 := by
    calc
      _ ↔ time s (ms i) x-time s (ms j) x<0 := sub_neg.symm
      _ ↔ _ := by
        unfold time comparison
        rw [div_sub_div _ _ d1 d2,mul_comm (denominator s (ms i) x) (numerator s (ms j))]
  rw [compare_lt u di dj,compare_lt v dvi dvj]
  have signs := sign_mul si sj
  have order := same.2 i j
  unfold SameSign at signs order
  simp only [div_neg_iff]
  tauto

end OMA.S_mo_286155.MirrorSlopeSigns

/- MirrorSlopePaths -/

namespace OMA.S_mo_286155.MirrorSlopePaths

open MirrorWordUnfold MirrorSlopeSigns

noncomputable def copy {n : ℕ} (ms : Fin n → Mirror) (w : List (Fin n)) (i : Fin n) : Mirror :=
  (frame (w.map ms)).mirror (ms i)

/-- The sign data through a fixed maximum number of reflections. -/
def SameThrough {n : ℕ} (s : Point) (ms : Fin n → Mirror) (k : ℕ) (u v : ℝ) : Prop :=
  ∀ w : List (Fin n), w.length≤k → SameData s (copy ms w) u v

private theorem SameThrough.symm {n : ℕ} {s : Point} {ms : Fin n → Mirror} {k : ℕ} {u v : ℝ}
    (h : SameThrough s ms k u v) : SameThrough s ms k v u :=
  fun w hw => (h w hw).symm

private theorem split_last {n : ℕ} {ms : Fin n → Mirror} {r z : Ray}
    {w : List (Fin n)} {i : Fin n} (h : Follows ms (w++[i]) r z) :
    ∃ (base : Ray) (t : ℝ), Follows ms w r base ∧ ObtuseWedgePhase.First ms base i t ∧
      z=afterHit base (ms i) t := by
  induction w generalizing r with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | hit first tail =>
      cases tail
      exact ⟨r,_,.nil _,first,rfl⟩
  | cons j w ih =>
    simp only [List.cons_append] at h
    cases h with
    | hit first tail =>
      obtain ⟨q,t,path,last,eq⟩ := ih tail
      exact ⟨q,t,.hit first path,last,eq⟩

private def Phase {n : ℕ} (ms : Fin n → Mirror) (w : List (Fin n))
    (s : Point) (u : ℝ) (r : Ray) (T : ℝ) : Prop :=
  0≤T ∧ (frame (w.map ms)).vector r.direction=(1,u) ∧
    (frame (w.map ms)).point r.origin=advance s (1,u) T

private theorem phase_from_follow {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {s : Point} {u : ℝ} {r : Ray} (path : Follows ms w ⟨s,(1,u)⟩ r) :
    ∃ T, Phase ms w s u r T ∧ (w≠[] → 0<T) := by
  obtain ⟨direction,T,nonneg,positive,position⟩ := unfolded path
  exact ⟨T,⟨nonneg,(frame_vector _ _).trans direction,(frame_point _ _).trans position⟩,positive⟩

private theorem phase_empty {n : ℕ} {ms : Fin n → Mirror} {s : Point} {u : ℝ} {r : Ray}
    (path : Follows ms [] ⟨s,(1,u)⟩ r) : Phase ms [] s u r 0 := by
  cases path
  refine ⟨le_refl _,?_,?_⟩
  · rw [frame_vector]
    simp [wordLinear,identity,Orthogonal.apply]
  · rw [frame_point]
    simp [wordPoint,advance]

private theorem checkpoint {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)} {i : Fin n}
    {s : Point} {u T : ℝ} {r : Ray}
    (path : Follows ms (w++[i]) ⟨s,(1,u)⟩ r)
    (state : Phase ms (w++[i]) s u r T) (positive : 0<T) :
    Hit ⟨s,(1,u)⟩ (copy ms (w++[i]) i) T := by
  let F := frame ((w++[i]).map ms)
  obtain ⟨contact,cross⟩ := ends_at path
  refine ⟨positive,?_,?_⟩
  · rw [←state.2.2]
    exact (MirrorFrame.map_reflectingSegment F _ _).mpr contact
  · rw [show (copy ms (w++[i]) i).tangent=F.vector (ms i).tangent from MirrorFrame.map_tangent F _]
    rw [←state.2.1]
    exact (MirrorFrame.map_transverse F _ _).mpr (sub_ne_zero.mp cross)

private theorem shift_advance (s v : Point) (T t : ℝ) :
    advance (advance s v T) v t=advance s v (T+t) := by
  apply Prod.ext <;> dsimp [advance] <;> ring

private theorem phase_hit {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {s : Point} {u T : ℝ} {r : Ray} (state : Phase ms w s u r T)
    (i : Fin n) (t : ℝ) :
    Hit r (ms i) t ↔ 0<t ∧ Hit ⟨s,(1,u)⟩ (copy ms w i) (T+t) := by
  let F := frame (w.map ms)
  have current : F.ray r=⟨advance s (1,u) T,(1,u)⟩ := by
    change (⟨F.point r.origin,F.vector r.direction⟩ : Ray)=_
    rw [state.2.1,state.2.2]
  rw [←MirrorFrame.map_hit_iff F r (ms i) t,current]
  change (0<t ∧ _ ∧ _) ↔ 0<t ∧ (0<T+t ∧ _ ∧ _)
  rw [shift_advance]
  constructor
  · rintro ⟨pos,contact,trans⟩
    exact ⟨pos,add_pos_of_nonneg_of_pos state.1 pos,contact,trans⟩
  · rintro ⟨pos,_,contact,trans⟩
    exact ⟨pos,contact,trans⟩

private def Eligible {n : ℕ} (s : Point) (M : Fin n → Mirror) (u T : ℝ) (i : Fin n) : Prop :=
  (∃ t, Hit ⟨s,(1,u)⟩ (M i) t) ∧ T<time s (M i) u

private theorem eligible_has {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {s : Point} {u T : ℝ} {r : Ray} (state : Phase ms w s u r T) (i : Fin n) :
    Eligible s (copy ms w) u T i ↔ ∃ t, Hit r (ms i) t := by
  constructor
  · rintro ⟨has,late⟩
    let t := time s (copy ms w i) u - T
    refine ⟨t,(phase_hit state i t).mpr ⟨sub_pos.mpr late,?_⟩⟩
    have eq : T+t=time s (copy ms w i) u := by dsimp [t]; ring
    rw [eq]
    exact time_possible _ _ _ has
  · rintro ⟨t,h⟩
    have actual := (phase_hit state i t).mp h
    refine ⟨⟨T+t,actual.2⟩,?_⟩
    rw [←time_of_hit _ _ _ _ actual.2]
    linarith only [actual.1]

private theorem eligible_iff {n : ℕ} {s : Point} {M : Fin n → Mirror} {u v U V : ℝ}
    (same : SameData s M u v)
    (prior : (U=0 ∧ V=0) ∨ ∃ j, Hit ⟨s,(1,u)⟩ (M j) U ∧ Hit ⟨s,(1,v)⟩ (M j) V)
    (i : Fin n) : Eligible s M u U i ↔ Eligible s M v V i := by
  have total := has_iff same i
  by_cases has : ∃ t, Hit ⟨s,(1,u)⟩ (M i) t
  · have other := total.mp has
    have uHit := time_possible _ _ _ has
    have vHit := time_possible _ _ _ other
    unfold Eligible
    simp only [has,other,true_and]
    rcases prior with ⟨rfl,rfl⟩ | ⟨j,hitU,hitV⟩
    · exact ⟨fun _ => vHit.1,fun _ => uHit.1⟩
    · rw [time_of_hit _ _ _ _ hitU,time_of_hit _ _ _ _ hitV]
      exact order_iff same j i (denominator_ne hitU) (denominator_ne uHit)
  · exact ⟨fun h => (has h.1).elim,fun h => (has (total.mpr h.1)).elim⟩

private theorem next_character {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {s : Point} {u T : ℝ} {r : Ray} (state : Phase ms w s u r T) (i : Fin n) :
    (∃ t, ObtuseWedgePhase.First ms r i t) ↔
      Eligible s (copy ms w) u T i ∧ ∀ j, Eligible s (copy ms w) u T j →
        time s (copy ms w i) u≤time s (copy ms w j) u := by
  constructor
  · rintro ⟨t,first⟩
    have hi := (phase_hit state i t).mp first.1
    refine ⟨(eligible_has state i).mpr ⟨t,first.1⟩,?_⟩
    intro j hj
    obtain ⟨a,contact⟩ := (eligible_has state j).mp hj
    have actual := (phase_hit state j a).mp contact
    rw [←time_of_hit _ _ _ _ hi.2,←time_of_hit _ _ _ _ actual.2]
    by_contra! early
    exact first.2 j a (by linarith) contact
  · rintro ⟨has,nearest⟩
    obtain ⟨t,hit⟩ := (eligible_has state i).mp has
    have actual := (phase_hit state i t).mp hit
    refine ⟨t,hit,?_⟩
    intro j a earlier contact
    have assigned := nearest j ((eligible_has state j).mpr ⟨a,contact⟩)
    have h := (phase_hit state j a).mp contact
    rw [←time_of_hit _ _ _ _ actual.2,←time_of_hit _ _ _ _ h.2] at assigned
    linarith

private theorem next_transfer {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {s : Point} {u v U V : ℝ} {r q : Ray}
    (firstPhase : Phase ms w s u r U) (secondPhase : Phase ms w s v q V)
    (same : SameData s (copy ms w) u v)
    (prior : (U=0 ∧ V=0) ∨ ∃ j, Hit ⟨s,(1,u)⟩ (copy ms w j) U ∧
      Hit ⟨s,(1,v)⟩ (copy ms w j) V)
    (i : Fin n) (found : ∃ t, ObtuseWedgePhase.First ms r i t) :
    ∃ t, ObtuseWedgePhase.First ms q i t := by
  obtain ⟨h,order⟩ := (next_character firstPhase i).mp found
  refine (next_character secondPhase i).mpr ⟨(eligible_iff same prior i).mp h,?_⟩
  intro j present
  have vu := (eligible_iff same prior j).mpr present
  have hi := time_possible _ _ _ h.1
  have hj := time_possible _ _ _ vu.1
  by_contra! earlier
  have original := (order_iff same j i (denominator_ne hj) (denominator_ne hi)).mpr earlier
  exact (not_lt_of_ge (order j vu)) original

private theorem at_prefix {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {s : Point} {u v : ℝ} {r q : Ray}
    (firstPath : Follows ms w ⟨s,(1,u)⟩ r) (secondPath : Follows ms w ⟨s,(1,v)⟩ q) :
    ∃ U V, Phase ms w s u r U ∧ Phase ms w s v q V ∧
      ((U=0 ∧ V=0) ∨ ∃ j, Hit ⟨s,(1,u)⟩ (copy ms w j) U ∧
        Hit ⟨s,(1,v)⟩ (copy ms w j) V) := by
  rcases w.eq_nil_or_concat with rfl | ⟨p,i,eq⟩
  · exact ⟨0,0,phase_empty firstPath,phase_empty secondPath,.inl ⟨rfl,rfl⟩⟩
  · rw [List.concat_eq_append] at eq
    subst w
    obtain ⟨U,A,Upos⟩ := phase_from_follow firstPath
    obtain ⟨V,B,Vpos⟩ := phase_from_follow secondPath
    exact ⟨U,V,A,B,.inr ⟨i,checkpoint firstPath A (Upos (by simp)),
      checkpoint secondPath B (Vpos (by simp))⟩⟩

private theorem same_next {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {s : Point} {u v : ℝ} {r q : Ray}
    (firstPath : Follows ms w ⟨s,(1,u)⟩ r) (secondPath : Follows ms w ⟨s,(1,v)⟩ q)
    (same : SameData s (copy ms w) u v) (i : Fin n)
    (found : ∃ t, ObtuseWedgePhase.First ms r i t) :
    ∃ t, ObtuseWedgePhase.First ms q i t := by
  obtain ⟨U,V,first,second,past⟩ := at_prefix firstPath secondPath
  exact next_transfer first second same past i found

/-- Identical angular sign data gives exactly the same finite words. -/
theorem words_iff {n : ℕ} (ms : Fin n → Mirror) (s : Point) (u v : ℝ) (k : ℕ)
    (same : SameThrough s ms k u v) (w : List (Fin n)) (size : w.length≤k) :
    (∃ r, Follows ms w ⟨s,(1,u)⟩ r) ↔ (∃ r, Follows ms w ⟨s,(1,v)⟩ r) := by
  have transfer (u v : ℝ) (k : ℕ) (same : SameThrough s ms k u v) (w : List (Fin n))
      (size : w.length≤k) (path : ∃ r, Follows ms w ⟨s,(1,u)⟩ r) :
      ∃ q, Follows ms w ⟨s,(1,v)⟩ q := by
    induction k generalizing w with
    | zero =>
      have empty : w=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
      rw [empty]
      exact ⟨_,.nil _⟩
    | succ k ih =>
      rcases w.eq_nil_or_concat with rfl | ⟨p,i,eq⟩
      · exact ⟨_,.nil _⟩
      · rw [List.concat_eq_append] at eq
        subst w
        have small : p.length≤k := by simpa using size
        obtain ⟨r,word⟩ := path
        obtain ⟨base,t,old,first,_⟩ := split_last word
        obtain ⟨q,new⟩ := ih (fun q len => same q (len.trans (Nat.le_succ _))) p small ⟨base,old⟩
        obtain ⟨τ,next⟩ := same_next old new (same p (small.trans (Nat.le_succ _))) i ⟨t,first⟩
        exact ⟨_,follows_append new (.hit next (.nil _))⟩
  exact ⟨transfer u v k same w size,transfer v u k same.symm w size⟩

private theorem clear_transfer {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {s : Point} {u v : ℝ} {r q : Ray}
    (firstPath : Follows ms w ⟨s,(1,u)⟩ r) (secondPath : Follows ms w ⟨s,(1,v)⟩ q)
    (same : SameData s (copy ms w) u v) (clear : ∀ i t, ¬Hit r (ms i) t) :
    ∀ i t, ¬Hit q (ms i) t := by
  obtain ⟨U,V,first,second,past⟩ := at_prefix firstPath secondPath
  intro i t hit
  have back := (eligible_iff same past i).mpr ((eligible_has second i).mpr ⟨t,hit⟩)
  obtain ⟨a,actual⟩ := (eligible_has first i).mp back
  exact clear i a actual

private theorem has_path {n : ℕ} {ms : Fin n → Mirror} {r : Ray} {k : ℕ}
    (escapes : EscapesWithin ms k r) :
    ∃ w z, w.length≤k ∧ Follows ms w r z ∧ ∀ i t, ¬Hit z (ms i) t := by
  induction escapes with
  | free k r moving clear => exact ⟨[],r,Nat.zero_le _,.nil _,clear⟩
  | bounce k r i t h first tail ih =>
    obtain ⟨word,z,size,path,clear⟩ := ih
    exact ⟨i::word,z,by simpa using Nat.succ_le_succ size,.hit ⟨h,first⟩ path,clear⟩

private theorem escapes_path {n : ℕ} {ms : Fin n → Mirror} {r z : Ray}
    {w : List (Fin n)} (path : Follows ms w r z) (moving : z.direction≠(0,0))
    (clear : ∀ i t, ¬Hit z (ms i) t) : EscapesWithin ms w.length r := by
  induction path with
  | nil => exact .free 0 _ moving clear
  | hit first _ ih => exact .bounce _ _ _ _ first.1 first.2 (ih moving clear)

/-- The answer to escape within k reflections is constant on each sign cell
through depth k, including angular cut directions handled as separate cells. -/
theorem escape_iff {n : ℕ} (ms : Fin n → Mirror) (s : Point) (u v : ℝ) (k : ℕ)
    (same : SameThrough s ms k u v) :
    EscapesWithin ms k ⟨s,(1,u)⟩ ↔ EscapesWithin ms k ⟨s,(1,v)⟩ := by
  have transfer (u v : ℝ) (data : SameThrough s ms k u v) (esc : EscapesWithin ms k ⟨s,(1,u)⟩) :
      EscapesWithin ms k ⟨s,(1,v)⟩ := by
    obtain ⟨w,r,size,old,clear⟩ := has_path esc
    obtain ⟨q,new⟩ := (words_iff ms s u v k data w size).mp ⟨r,old⟩
    have moving : q.direction≠(0,0) := by
      intro zero
      have e := (unfolded new).1
      rw [zero] at e
      have z := congrArg Prod.fst e
      simp [Orthogonal.apply] at z
    exact (escapes_path new moving (clear_transfer old new (data w size) clear)).mono size
  exact ⟨transfer u v same,transfer v u same.symm⟩

end OMA.S_mo_286155.MirrorSlopePaths

/- MirrorWordPeriod -/

namespace OMA.S_mo_286155.MirrorWordPeriod

open MirrorWordUnfold

private theorem affine_sequence (f : ℕ → ℝ) (d : ℝ)
    (step : ∀ n, f (n+1)=f n+d) (n : ℕ) : f n=f 0+(n:ℝ)*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,ih,Nat.cast_succ]
    ring

private theorem bounded_drift (f : ℕ → ℝ) (d C : ℝ)
    (step : ∀ n, f (n+1)=f n+d) (bounded : ∀ n, |f n|≤C) : d=0 := by
  by_contra nonzero
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · obtain ⟨n,hn⟩ := exists_nat_gt ((C+f 0)/(-d))
    have counter := (div_lt_iff₀ (neg_pos.mpr negative)).mp hn
    have h := (abs_le.mp (bounded n)).1
    rw [affine_sequence f d step n] at h
    nlinarith only [counter,h]
  · obtain ⟨n,hn⟩ := exists_nat_gt ((C-f 0)/d)
    have counter := (div_lt_iff₀ positive).mp hn
    have h := (abs_le.mp (bounded n)).2
    rw [affine_sequence f d step n] at h
    linarith only [counter,h]

/-- A nonidentity rotation cannot keep all iterates in a strictly separated
half-plane. This uses an affine functional that decreases by a fixed
amount under the recurrence. No restriction on the rotation angle is needed. -/
theorem rotation_identity (A : Orthogonal) (direct : A.sign=1)
    (v : ℕ → Point) (N : Point) (C ε : ℝ) (positive : 0<ε)
    (bounded : ∀ n, |(v n).1|≤C ∧ |(v n).2|≤C)
    (margin : ∀ n, ε≤dot N (v n))
    (step : ∀ n, A.apply (v (n+1))=v n) :
    A.a=1 ∧ A.b=0 := by
  by_cases ab : A.a=1 ∧ A.b=0
  · exact ab
  have nonid : A.a-1≠0 ∨ A.b≠0 := by
    by_cases aa : A.a=1
    · exact .inr (fun h => ab ⟨aa,h⟩)
    · exact .inl (sub_ne_zero.mpr aa)
  let a := A.a-1
  let b := A.b
  let D := a*a+b*b
  have den : 0<D := by
    rcases nonid with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)
  let W := (a*N.1-b*N.2,b*N.1+a*N.2)
  have diff (z : Point) : dot W (A.apply z)-dot W z=D*dot N z := by
    dsimp [W,Orthogonal.apply,dot,D,a,b]
    rw [direct]
    ring
  let gain := D*ε
  have gainPos : 0<gain := mul_pos den positive
  have loss (n : ℕ) : dot W (v (n+1))≤dot W (v n)-gain := by
    have e := diff (v (n+1))
    rw [step n] at e
    have up := mul_le_mul_of_nonneg_left (margin (n+1)) den.le
    linarith only [e,up]
  have bound (n : ℕ) : dot W (v n)≤dot W (v 0)-(n:ℝ)*gain := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [loss n,ih]
  let R := (|W.1|+|W.2|)*C
  have low (n : ℕ) : -R≤dot W (v n) := by
    have bx := mul_le_mul_of_nonneg_left (bounded n).1 (abs_nonneg W.1)
    have by' := mul_le_mul_of_nonneg_left (bounded n).2 (abs_nonneg W.2)
    rw [←abs_mul,abs_le] at bx by'
    dsimp [dot,R]
    nlinarith only [bx.1,by'.1]
  obtain ⟨n,big⟩ := exists_nat_gt ((R+dot W (v 0))/gain)
  have huge := (div_lt_iff₀ gainPos).mp big
  linarith only [low n,bound n,huge]

private theorem identity_on {A : Orthogonal} (h : A.a=1 ∧ A.b=0) (direct : A.sign=1)
    (v : Point) : A.apply v=v := by
  unfold Orthogonal.apply
  rw [h.1,h.2,direct]
  simp

private theorem follows_energy {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r z : Ray} (wordHit : Follows ms word r z) :
    dot z.direction z.direction=dot r.direction r.direction := by
  induction wordHit with
  | nil => rfl
  | @hit i t rest r stop step tail ih =>
    rw [ih]
    exact ObtuseReturnPressure.conserve_motion (ms i) r.direction

private theorem head_hit {n : ℕ} {ms : Fin n → Mirror} {j : Fin n} {word : List (Fin n)}
    {r z : Ray} (wordHit : Follows ms (j::word) r z) : ∃ t, Hit r (ms j) t := by
  cases wordHit with
  | hit step tail => exact ⟨_,step.1⟩

private theorem square_bound {x R : ℝ} (bound : |x|≤R) : x*x≤R*R := by
  have b := mul_le_mul bound bound (abs_nonneg x) ((abs_nonneg x).trans bound)
  rwa [←abs_mul,abs_of_nonneg (mul_self_nonneg x)] at b

private theorem uniform_leg {r : Ray} {t R E : ℝ} (epos : 0<E)
    (energy : dot r.direction r.direction=E)
    (initial : |r.origin.1|≤R ∧ |r.origin.2|≤R)
    (final : |(advance r.origin r.direction t).1|≤R ∧ |(advance r.origin r.direction t).2|≤R) :
    t≤1+(8*R*R)/E := by
  have hx : |t*r.direction.1|≤2*R := by
    have e : t*r.direction.1=(advance r.origin r.direction t).1-r.origin.1 := by dsimp [advance]; ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith only [initial.1,final.1])
  have hy : |t*r.direction.2|≤2*R := by
    have e : t*r.direction.2=(advance r.origin r.direction t).2-r.origin.2 := by dsimp [advance]; ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith only [initial.2,final.2])
  have length : t*t*E≤8*R*R := by
    rw [←energy]
    dsimp [dot]
    nlinarith only [square_bound hx,square_bound hy]
  have t2 : t*t≤(8*R*R)/E := (le_div_iff₀ epos).mpr length
  nlinarith only [t2,sq_nonneg (t-1),mul_self_nonneg t]

/-- If a repeated mirror word has orientation preserving linear part, any
infinite repetition already repeats the full ray state. The unfolded
translation fixes the only possible launch direction for the word. -/
theorem repeated_word {n : ℕ} (ms : Fin n → Mirror) (i j : Fin n) (rest : List (Fin n))
    (different : MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : Disjoint (ms i).closedSegment (ms j).closedSegment)
    (orbit : ℕ → Ray) (atMirror : ∀ n, (orbit n).origin ∈ (ms i).reflectingSegment)
    (moving : (ms i).sideRate (orbit 0).direction≠0)
    (repeats : ∀ n, Follows ms (j::rest) (orbit n) (orbit (n+1)))
    (direct : (wordLinear ((j::rest).map ms)).sign=1) :
    (∀ n, orbit n=orbit 0) ∧
    ∃ T : ℝ, 0<T ∧
      wordPoint ((j::rest).map ms) (0,0)=
        (T*(orbit 0).direction.1,T*(orbit 0).direction.2) := by
  let word := (j::rest).map ms
  let A := wordLinear word
  let E := dot (orbit 0).direction (orbit 0).direction
  have vne : (orbit 0).direction≠(0,0) := by
    intro eq
    apply moving
    simp [eq,Mirror.sideRate]
  have epos : 0<E := ObtusePhaseTermination.energy_positive vne
  have energy (n : ℕ) : dot (orbit n).direction (orbit n).direction=E := by
    induction n with
    | zero => rfl
    | succ n ih => exact (follows_energy (repeats n)).trans ih
  obtain ⟨R,_,box⟩ := UnboundedCell.mirror_box ms (0,0)
  have withinProjection (n : ℕ) : |(orbit n).origin.1|≤R ∧ |(orbit n).origin.2|≤R := by
    simpa using box i _ (atMirror n)
  obtain ⟨N,e,positive,separation⟩ := MirrorSeparation.projection (ms i) (ms j) different disjoint
  let upper := 1+(8*R*R)/E
  have timePos : 0<upper := by
    have h := mul_nonneg (by norm_num : (0:ℝ)≤8) (mul_self_nonneg R)
    dsimp [upper]
    have up := div_nonneg (show 0≤8*R*R by linarith) epos.le
    linarith
  have margin (n : ℕ) : e/upper≤dot N (orbit n).direction := by
    let r := orbit n
    obtain ⟨t,hit⟩ := head_hit (repeats n)
    have endpoint : |(advance r.origin r.direction t).1|≤R ∧ |(advance r.origin r.direction t).2|≤R := by
      simpa using box j _ hit.2.1
    have tBound : t≤upper := uniform_leg epos (energy n) (withinProjection n) endpoint
    have clear := separation r.origin (MirrorSeparation.reflecting_closed (atMirror n))
      (advance r.origin r.direction t) (MirrorSeparation.reflecting_closed hit.2.1)
    have eRate : e≤t*dot N r.direction := by
      have expansion :
          dot N ((advance r.origin r.direction t).1-r.origin.1,
            (advance r.origin r.direction t).2-r.origin.2)=t*dot N r.direction := by
        dsimp [dot,advance]
        ring
      rw [expansion] at clear
      exact clear
    have sign : 0≤dot N r.direction := by
      by_contra! no
      linarith [mul_neg_of_pos_of_neg hit.1 no]
    apply (div_le_iff₀ timePos).mpr
    have h := eRate.trans (mul_le_mul_of_nonneg_right tBound sign)
    linarith
  have step (n : ℕ) : A.apply (orbit (n+1)).direction = (orbit n).direction :=
    (unfolded (repeats n)).1
  have id := rotation_identity A direct (fun n => (orbit n).direction) N (1+E) (e/upper)
    (div_pos positive timePos) (fun n => ObtusePhaseTermination.speed_bound (energy n)) margin step
  have vel (n : ℕ) : (orbit n).direction=(orbit 0).direction := by
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        _ = A.apply (orbit (n+1)).direction := (identity_on id direct _).symm
        _ = (orbit n).direction := step n
        _ = _ := ih
  let c := wordPoint word (0,0)
  let v := (orbit 0).direction
  have translation (n : ℕ) : ∃ t : ℝ, 0<t ∧
      advance c (orbit (n+1)).origin 1=advance (orbit n).origin v t := by
    obtain ⟨_,t,_,positive,position⟩ := unfolded (repeats n)
    refine ⟨t,positive (by simp),?_⟩
    rw [word_affine,identity_on id direct,vel n] at position
    exact position
  have positions (n : ℕ) : (ms i).signedSide (orbit n).origin=0 :=
    (ms i).signedSide_of_segment (atMirror n)
  have sameTime (n : ℕ) (t : ℝ)
      (path : advance c (orbit (n+1)).origin 1=advance (orbit n).origin v t) :
      (ms i).sideRate c=t*(ms i).sideRate v := by
    have z := congrArg ((ms i).signedSide) path
    rw [Mirror.signedSide_advance,Mirror.signedSide_advance,positions n,zero_add,one_mul] at z
    have a : (ms i).signedSide c + (ms i).sideRate (orbit (n+1)).origin=(ms i).sideRate c := by
      calc
        _ = (ms i).sideRate c + (ms i).signedSide (orbit (n+1)).origin := by
          dsimp [Mirror.signedSide,Mirror.sideRate]
          ring
        _ = _ := by rw [positions,add_zero]
    rwa [a] at z
  obtain ⟨T,Tpos,path⟩ := translation 0
  have each (n : ℕ) : advance c (orbit (n+1)).origin 1=advance (orbit n).origin v T := by
    obtain ⟨t,_,this⟩ := translation n
    have equal : t=T := mul_right_cancel₀ moving ((sameTime n t this).symm.trans (sameTime 0 T path))
    simpa only [equal] using this
  have stepX (n : ℕ) : (orbit (n+1)).origin.1=(orbit n).origin.1+(T*v.1-c.1) := by
    have p := congrArg Prod.fst (each n)
    dsimp [advance] at p
    linarith
  have stepY (n : ℕ) : (orbit (n+1)).origin.2=(orbit n).origin.2+(T*v.2-c.2) := by
    have p := congrArg Prod.snd (each n)
    dsimp [advance] at p
    linarith
  have dx := bounded_drift (fun n => (orbit n).origin.1) (T*v.1-c.1) R stepX
    (fun n => (withinProjection n).1)
  have dy := bounded_drift (fun n => (orbit n).origin.2) (T*v.2-c.2) R stepY
    (fun n => (withinProjection n).2)
  refine ⟨fun n => ?_,T,Tpos,Prod.ext (by linarith [dx]) (by linarith [dy])⟩
  have loc (n : ℕ) : (orbit n).origin=(orbit 0).origin := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply Prod.ext
      · rw [stepX,dx,add_zero,ih]
      · rw [stepY,dy,add_zero,ih]
  have compare {r s : Ray} (loc : r.origin=s.origin) (d : r.direction=s.direction) : r=s := by
    cases r
    cases s
    simp_all
  exact compare (loc n) (vel n)

/-- An endlessly repeated word forces the full ray state to repeat after
at most two blocks. The doubled word has a nonzero unfolded translation
in the ray's direction. -/
theorem doubled_word {n : ℕ} (ms : Fin n → Mirror) (i j : Fin n) (rest : List (Fin n))
    (different : MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : Disjoint (ms i).closedSegment (ms j).closedSegment)
    (orbit : ℕ → Ray) (atMirror : ∀ n, (orbit n).origin ∈ (ms i).reflectingSegment)
    (moving : (ms i).sideRate (orbit 0).direction≠0)
    (repeats : ∀ n, Follows ms (j::rest) (orbit n) (orbit (n+1))) :
    (∀ n, orbit (2*n)=orbit 0) ∧
    ∃ T : ℝ, 0<T ∧
      wordPoint (((j::rest)++(j::rest)).map ms) (0,0)=
        (T*(orbit 0).direction.1,T*(orbit 0).direction.2) := by
  let word := j::rest
  let double n := orbit (2*n)
  have every (n : ℕ) : Follows ms (word++word) (double n) (double (n+1)) := by
    have step := follows_append (repeats (2*n)) (repeats (2*n+1))
    change Follows ms (word++word) (orbit (2*n)) (orbit (2*(n+1)))
    rw [show 2*(n+1)=2*n+1+1 by omega]
    exact step
  have orient : (wordLinear ((word++word).map ms)).sign=1 := by
    rw [List.map_append]
    exact word_sign_double _
  change (∀ n, double n=double 0) ∧
    ∃ T : ℝ, 0<T ∧ wordPoint ((word++word).map ms) (0,0)=
      (T*(double 0).direction.1,T*(double 0).direction.2)
  exact repeated_word ms i j (rest++word) different disjoint double
    (fun n => atMirror (2*n)) (by simpa [double] using moving) every orient

/-- For a fixed finite prefix and a fixed repeated block, there is at most
one possible direction up to positive scaling. The source position is
arbitrary. -/
theorem direction_for_word {n : ℕ} (ms : Fin n → Mirror) (i j : Fin n)
    (initialWord rest : List (Fin n)) (initial : Ray)
    (different : MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : Disjoint (ms i).closedSegment (ms j).closedSegment)
    (orbit : ℕ → Ray) (atMirror : ∀ n, (orbit n).origin ∈ (ms i).reflectingSegment)
    (moving : (ms i).sideRate (orbit 0).direction≠0)
    (repeats : ∀ n, Follows ms (j::rest) (orbit n) (orbit (n+1)))
    (beginning : Follows ms initialWord initial (orbit 0)) :
    let offset := wordPoint (((j::rest)++(j::rest)).map ms) (0,0)
    let direction := (wordLinear (initialWord.map ms)).apply offset
    ∃ scale : ℝ, 0<scale ∧ initial.direction=(scale*direction.1,scale*direction.2) := by
  obtain ⟨_,T,positive,offset⟩ := doubled_word ms i j rest different disjoint orbit atMirror moving repeats
  have turn := (unfolded beginning).1
  let v := (orbit 0).direction
  let A := wordLinear (initialWord.map ms)
  change A.apply v=initial.direction at turn
  refine ⟨1/T,one_div_pos.mpr positive,?_⟩
  rw [←turn,offset]
  have times : (1/T)*T=1 := one_div_mul_cancel positive.ne'
  apply Prod.ext <;> dsimp [Orthogonal.apply]
  · nlinarith only [congrArg (fun z : ℝ => z*(A.a*v.1-A.sign*A.b*v.2)) times]
  · nlinarith only [congrArg (fun z : ℝ => z*(A.b*v.1+A.sign*A.a*v.2)) times]

/-- The repeated block need not start on a mirror. Once its first traversal
finishes, the entire state repeats after at most two further traversals.
The finite initial word and the repeated word fix the initial direction. -/
theorem after_first_block {n : ℕ} (ms : Fin n → Mirror) (i j : Fin n)
    (initialWord middle : List (Fin n)) (initial : Ray)
    (different : MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : Disjoint (ms i).closedSegment (ms j).closedSegment)
    (orbit : ℕ → Ray)
    (repeats : ∀ n, Follows ms (j::(middle++[i])) (orbit n) (orbit (n+1)))
    (beginning : Follows ms initialWord initial (orbit 0)) :
    let block := j::(middle++[i])
    let direction := (wordLinear ((initialWord++block).map ms)).apply
      (wordPoint ((block++block).map ms) (0,0))
    (∀ n, orbit (2*n+1)=orbit 1) ∧
      ∃ scale : ℝ, 0<scale ∧ initial.direction=(scale*direction.1,scale*direction.2) := by
  let block := j::(middle++[i])
  let tail n := orbit (n+1)
  have atMirror (n : ℕ) :
      (tail n).origin ∈ (ms i).reflectingSegment ∧ (ms i).sideRate (tail n).direction≠0 := by
    apply ends_at (initialWord := j::middle)
    exact repeats n
  have next (n : ℕ) : Follows ms block (tail n) (tail (n+1)) := repeats (n+1)
  have start : Follows ms (initialWord++block) initial (tail 0) :=
    follows_append beginning (repeats 0)
  refine ⟨?_,?_⟩
  · exact (doubled_word ms i j (middle++[i]) different disjoint tail
      (fun n => (atMirror n).1) (atMirror 0).2 next).1
  · exact direction_for_word ms i j (initialWord++block) (middle++[i]) initial different disjoint
      tail (fun n => (atMirror n).1) (atMirror 0).2 next start

end OMA.S_mo_286155.MirrorWordPeriod

/- MirrorWordAvoidance -/

namespace OMA.S_mo_286155.MirrorWordAvoidance

open MirrorWordUnfold MirrorWordPeriod

private noncomputable def avoidOne (a : Point) (x : ℝ) : Point :=
  if x≤(a.1+a.2)/2 then ((a.1+2*a.2)/3,a.2) else (a.1,(2*a.1+a.2)/3)

private theorem avoidOne_bounds (a : Point) (x : ℝ) (width : a.1<a.2) :
    a.1≤(avoidOne a x).1 ∧ (avoidOne a x).2≤a.2 ∧
    (avoidOne a x).1<(avoidOne a x).2 ∧
    (x<(avoidOne a x).1 ∨ (avoidOne a x).2<x) := by
  unfold avoidOne
  split
  · rename_i hx
    dsimp
    exact ⟨by linarith,le_refl _,by linarith,.inl (by linarith)⟩
  · rename_i hx
    dsimp
    exact ⟨le_refl _,by linarith,by linarith,.inr (by linarith [lt_of_not_ge hx])⟩

private noncomputable def avoidList : List ℝ → Point → Point
  | [], a => a
  | x::rest, a => avoidList rest (avoidOne a x)

private theorem avoidList_bounds (xs : List ℝ) (a : Point) (width : a.1<a.2) :
    a.1≤(avoidList xs a).1 ∧ (avoidList xs a).2≤a.2 ∧
    (avoidList xs a).1<(avoidList xs a).2 ∧
    ∀ x ∈ xs, x<(avoidList xs a).1 ∨ (avoidList xs a).2<x := by
  induction xs generalizing a with
  | nil => exact ⟨le_refl _,le_refl _,width,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x rest ih =>
    obtain ⟨lo,hi,thick,outside⟩ := avoidOne_bounds a x width
    obtain ⟨begin,stop,still,avoid⟩ := ih (avoidOne a x) thick
    refine ⟨lo.trans begin,stop.trans hi,still,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | later
    · exact outside.elim (fun h => .inl (h.trans_le begin)) (fun h => .inr (stop.trans_lt h))
    · exact avoid y later

private noncomputable def intervals (xs : ℕ → List ℝ) (seed : Point) : ℕ → Point
  | 0 => seed
  | k+1 => avoidList (xs k) (intervals xs seed k)

/-- A sequence of finite lists of real numbers omits some real number.
The proof uses nested nonempty intervals and the least-upper-bound property. -/
theorem avoid_finite_lists (xs : ℕ → List ℝ) (lo hi : ℝ) (width : lo<hi) :
    ∃ x : ℝ, lo<x ∧ x<hi ∧ ∀ k, x ∉ xs k := by
  let L := (2*lo+hi)/3
  let R := (lo+2*hi)/3
  have loL : lo<L := by dsimp [L]; linarith
  have LR : L<R := by dsimp [L,R]; linarith
  have Rhi : R<hi := by dsimp [R]; linarith
  let I := intervals xs (L,R)
  have wide (k : ℕ) : (I k).1<(I k).2 := by
    induction k with
    | zero => exact LR
    | succ k ih => exact (avoidList_bounds (xs k) (I k) ih).2.2.1
  have low : Monotone (fun k => (I k).1) := by
    apply monotone_nat_of_le_succ
    intro k
    exact (avoidList_bounds (xs k) (I k) (wide k)).1
  have high : Antitone (fun k => (I k).2) := by
    apply antitone_nat_of_succ_le
    intro k
    exact (avoidList_bounds (xs k) (I k) (wide k)).2.1
  have bound (j k : ℕ) : (I j).1≤(I k).2 := by
    rcases le_total j k with h | h
    · exact (low h).trans (wide k).le
    · exact (wide j).le.trans (high h)
  let S := Set.range (fun k => (I k).1)
  have nonempty : S.Nonempty := ⟨(I 0).1,⟨0,rfl⟩⟩
  have upper (b : ℝ) (member : b ∈ S) (k : ℕ) : b≤(I k).2 := by
    change ∃ j : ℕ, (I j).1=b at member
    obtain ⟨j,eq⟩ := member
    rw [←eq]
    exact bound j k
  have bounded : BddAbove S := ⟨(I 0).2,fun b member => upper b member 0⟩
  let v := sSup S
  have above (k : ℕ) : (I k).1≤v := le_csSup bounded ⟨k,rfl⟩
  have below (k : ℕ) : v≤(I k).2 :=
    csSup_le nonempty (fun b member => upper b member k)
  refine ⟨v,loL.trans_le (above 0),(below 0).trans_lt Rhi,?_⟩
  intro k contains
  rcases (avoidList_bounds (xs k) (I k) (wide k)).2.2.2 v contains with impossible | impossible
  · exact (not_lt_of_ge (above (k+1))) impossible
  · exact (not_lt_of_ge (below (k+1))) impossible

private noncomputable def direction {n : ℕ} (ms : Fin n → Mirror)
    (initialWord block : List (Fin n)) : Point :=
  (wordLinear ((initialWord++block).map ms)).apply (wordPoint ((block++block).map ms) (0,0))

private noncomputable def slopes {n : ℕ} (ms : Fin n → Mirror) (k : ℕ) : List ℝ :=
  (words n k).flatMap fun initialWord => (words n k).map fun block =>
    (direction ms initialWord block).2/(direction ms initialWord block).1

/-- The ray follows a finite initial word and then repeats a nonempty word
indefinitely under the original first-hit rule. -/
def EventuallyRepeats {n : ℕ} (ms : Fin n → Mirror) (r : Ray) : Prop :=
  ∃ (initialWord block : List (Fin n)) (orbit : ℕ → Ray),
    block≠[] ∧ Follows ms initialWord r (orbit 0) ∧
      ∀ k, Follows ms block (orbit k) (orbit (k+1))

/-- From every source there is a direction with no eventually repeating
mirror itinerary. Hence an arrangement trapping every direction must
support genuinely aperiodic trapped rays. -/
theorem exists_nonrepeating {n : ℕ} (ms : Fin n → Mirror) (source : Point)
    (lo hi : ℝ) (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ x : ℝ, lo<x ∧ x<hi ∧ ¬ EventuallyRepeats ms ⟨source,(1,x)⟩ := by
  obtain ⟨x,lower,upper,missing⟩ := avoid_finite_lists (slopes ms) lo hi width
  refine ⟨x,lower,upper,?_⟩
  rintro ⟨initialWord,block,orbit,nonempty,beginning,repeats⟩
  cases block with
  | nil => exact nonempty rfl
  | cons j rest =>
    rcases List.eq_nil_or_concat rest with empty | ⟨middle,i,word⟩
    · subst rest
      have hit := ends_at (initialWord := []) (repeats 0)
      have next : ∃ t, Hit (orbit 1) (ms j) t := by
        cases repeats 1 with
        | hit first tail => exact ⟨_,first.1⟩
      exact (next.elim fun t h => MirrorSeparation.no_immediate_repeat hit.1 h)
    · rw [List.concat_eq_append] at word
      subst rest
      have unequal : i≠j := by
        intro same
        subst i
        have hit := ends_at (initialWord := j::middle) (repeats 0)
        have next : ∃ t, Hit (orbit 1) (ms j) t := by
          cases repeats 1 with
          | hit first tail => exact ⟨_,first.1⟩
        exact (next.elim fun t h => MirrorSeparation.no_immediate_repeat hit.1 h)
      obtain ⟨_,c,pos,velocity⟩ := after_first_block ms i j initialWord middle ⟨source,(1,x)⟩
        (different i j unequal) (disjoint i j unequal) orbit repeats beginning
      let block := j::(middle++[i])
      let d := direction ms initialWord block
      have vx : 1=c*d.1 := congrArg Prod.fst velocity
      have vy : x=c*d.2 := congrArg Prod.snd velocity
      have nz : d.1≠0 := by intro z; rw [z,mul_zero] at vx; exact one_ne_zero vx
      have eq : x=d.2/d.1 := by
        apply (eq_div_iff nz).mpr
        rw [vy,mul_assoc,mul_comm d.2 d.1,←mul_assoc,←vx,one_mul]
      let k := max initialWord.length block.length
      apply missing k
      rw [eq]
      apply List.mem_flatMap.mpr
      refine ⟨initialWord,mem_words k initialWord (le_max_left _ _),?_⟩
      apply List.mem_map.mpr
      exact ⟨block,mem_words k block (le_max_right _ _),rfl⟩

/-- Infinitely many exact first-hit reflections, with every successor
state obtained by specular reflection at the recorded first hit. -/
def HasInfinitePath {n : ℕ} (ms : Fin n → Mirror) (r : Ray) : Prop :=
  ∃ (path : ℕ → Ray) (index : ℕ → Fin n) (time : ℕ → ℝ),
    path 0=r ∧ ∀ k,
      ObtuseWedgePhase.First ms (path k) (index k) (time k) ∧
      path (k+1)=afterHit (path k) (ms (index k)) (time k)

private theorem infinite_path {n : ℕ} (ms : Fin n → Mirror) (r : Ray)
    (moving : r.direction≠(0,0)) (trapped : ¬Escapes ms r) : HasInfinitePath ms r := by
  classical
  let State := {a : Ray // a.direction≠(0,0) ∧ ¬Escapes ms a}
  have contact (s : State) : ∃ i t, ObtuseWedgePhase.First ms s.val i t := by
    rcases ObtuseWedgePhase.next_contact ms s.val with found | clear
    · exact found
    · exact (s.property.2 (.free _ s.property.1 clear)).elim
  choose i t first using contact
  let next (s : State) : State :=
    ⟨afterHit s.val (ms (i s)) (t s),by
      constructor
      · intro zero
        have energy := ObtuseReturnPressure.conserve_motion (ms (i s)) s.val.direction
        change reflected (ms (i s)) s.val.direction=(0,0) at zero
        rw [zero] at energy
        have pos := ObtusePhaseTermination.energy_positive s.property.1
        simp [dot] at energy
        exact pos.ne energy
      · intro rest
        exact s.property.2 (.bounce _ _ _ (first s).1 (first s).2 rest)⟩
  let path (k : ℕ) : State := Nat.rec ⟨r,moving,trapped⟩ (fun _ s => next s) k
  refine ⟨fun k => (path k).val,fun k => i (path k),fun k => t (path k),rfl,?_⟩
  exact fun k => ⟨first (path k),rfl⟩

/-- In every open interval of launch slopes, an escaping direction or an
infinite ray with a nonrepeating mirror itinerary must exist. -/
theorem escape_or_aperiodic {n : ℕ} (ms : Fin n → Mirror) (source : Point)
    (lo hi : ℝ) (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ x : ℝ, lo<x ∧ x<hi ∧
      (Escapes ms ⟨source,(1,x)⟩ ∨
        HasInfinitePath ms ⟨source,(1,x)⟩ ∧ ¬EventuallyRepeats ms ⟨source,(1,x)⟩) := by
  obtain ⟨x,lower,upper,aperiodic⟩ := exists_nonrepeating ms source lo hi width different disjoint
  have moving : ((1:ℝ),x)≠(0,0) := fun h => one_ne_zero (congrArg Prod.fst h)
  refine ⟨x,lower,upper,?_⟩
  by_cases escapes : Escapes ms ⟨source,(1,x)⟩
  · exact .inl escapes
  · exact .inr ⟨infinite_path ms _ moving escapes,aperiodic⟩

end OMA.S_mo_286155.MirrorWordAvoidance

/- MirrorWordSpread -/

namespace OMA.S_mo_286155.MirrorWordSpread

open MirrorWordUnfold

private noncomputable def difference (p q : Point) : Point := (p.1-q.1,p.2-q.2)

private theorem preserves_squared_length (A : Orthogonal) (z : Point) :
    dot (A.apply z) (A.apply z)=dot z z := by
  dsimp [dot,Orthogonal.apply]
  calc
    _ = (A.a*A.a+A.b*A.b)*(z.1*z.1+(A.sign*A.sign)*(z.2*z.2)) := by ring
    _ = _ := by rw [A.unit,A.handed,one_mul,one_mul]

private theorem same_separation (word : List Mirror) (p q : Point) :
    dot (difference (wordPoint word p) (wordPoint word q))
      (difference (wordPoint word p) (wordPoint word q)) =
      dot (difference p q) (difference p q) := by
  have linear : difference (wordPoint word p) (wordPoint word q) =
      (wordLinear word).apply (difference p q) := by
    rw [word_affine word p,word_affine word q]
    apply Prod.ext <;> dsimp [difference,advance,Orthogonal.apply] <;> ring
  rw [linear,preserves_squared_length]

private theorem speed_limit {v : Point} {E : ℝ} (energy : dot v v≤E) :
    |v.1|≤1+E ∧ |v.2|≤1+E := by
  have exactSpeed : dot v v=dot v v := rfl
  have bound := ObtusePhaseTermination.speed_bound exactSpeed
  have upper : 1+dot v v≤1+E := by linarith
  exact ⟨bound.1.trans upper,bound.2.trans upper⟩

private theorem leg_distance (r : Ray) (t : ℝ) (pos : 0≤t) :
    MirrorSeparation.distance r.origin (advance r.origin r.direction t) =
      t*(|r.direction.1|+|r.direction.2|) := by
  dsimp [MirrorSeparation.distance,advance]
  rw [show r.origin.1-(r.origin.1+t*r.direction.1)= -(t*r.direction.1) by ring,
      show r.origin.2-(r.origin.2+t*r.direction.2)= -(t*r.direction.2) by ring,
      abs_neg,abs_neg,abs_mul,abs_mul,abs_of_nonneg pos]
  ring

private theorem duration {n : ℕ} {ms : Fin n → Mirror} {r : Ray} {t δ E : ℝ}
    {i j : Fin n} (den : 0<2*(1+E))
    (gap : ∀ i j, i≠j → ∀ z ∈ (ms i).closedSegment,
        ∀ w ∈ (ms j).closedSegment, δ≤MirrorSeparation.distance z w)
    (bound : dot r.direction r.direction≤E)
    (start : r.origin ∈ (ms i).reflectingSegment) (hit : Hit r (ms j) t) :
    δ/(2*(1+E))≤t := by
  have different : i≠j := by
    intro eq
    subst j
    exact MirrorSeparation.no_immediate_repeat start hit
  have L := gap i j different _ (MirrorSeparation.reflecting_closed start) _
    (MirrorSeparation.reflecting_closed hit.2.1)
  rw [leg_distance _ _ hit.1.le] at L
  have speed := speed_limit bound
  apply (div_le_iff₀ den).mpr
  exact L.trans (mul_le_mul_of_nonneg_left (by linarith [speed.1,speed.2]) hit.1.le)

private theorem unfold_bounded {n : ℕ} (ms : Fin n → Mirror) (δ E : ℝ)
    (positive : 0<δ) (den : 0<2*(1+E))
    (gap : ∀ i j, i≠j → ∀ z ∈ (ms i).closedSegment,
        ∀ w ∈ (ms j).closedSegment, δ≤MirrorSeparation.distance z w)
    {word : List (Fin n)} {r z : Ray} (hits : Follows ms word r z)
    (bound : dot r.direction r.direction≤E) (countFirst : Bool)
    (start : countFirst=true → ∃ i, r.origin ∈ (ms i).reflectingSegment) :
    ∃ time : ℝ, 0≤time ∧
      ((word.length : ℝ)-(if countFirst then 0 else 1))*(δ/(2*(1+E)))≤time ∧
      wordPoint (word.map ms) z.origin=advance r.origin r.direction time := by
  let c := δ/(2*(1+E))
  have cpos : 0<c := div_pos positive den
  induction hits generalizing countFirst with
  | nil r =>
    refine ⟨0,le_refl _,?_,by simp [wordPoint,advance]⟩
    cases countFirst <;> simp <;> linarith only [cpos]
  | @hit i t rest r stop first tail ih =>
    have preserve := ObtuseReturnPressure.conserve_motion (ms i) r.direction
    have next_bound : dot (afterHit r (ms i) t).direction (afterHit r (ms i) t).direction≤E :=
      preserve.trans_le bound
    obtain ⟨τ,τnonneg,τlong,τpath⟩ :=
      ih next_bound true (fun _ => ⟨i,first.1.2.1⟩)
    have cost : ((rest.length : ℝ)*c)≤τ := by simpa [c] using τlong
    have long : (((i::rest).length : ℝ)-(if countFirst then 0 else 1))*c≤t+τ := by
      cases countFirst
      · have step := first.1.1
        simp [List.length_cons,Nat.cast_succ]
        linarith only [cost,step]
      · have began := start rfl
        obtain ⟨j,jHit⟩ := began
        have step : c≤t := duration den gap bound jHit first.1
        simp only [List.length_cons,Nat.cast_succ,if_true,sub_zero]
        nlinarith only [step,cost]
    refine ⟨t+τ,add_nonneg first.1.1.le τnonneg,long,?_⟩
    rw [List.map_cons,wordPoint,τpath,ObtuseTwoGlue.image_advance]
    change advance (ObtuseTwoGlue.image (ms i) (advance r.origin r.direction t))
      (reflected (ms i) (reflected (ms i) r.direction)) τ=_
    rw [ObtuseTwoGlue.image_fixes (ms i) _ first.1.2.1,mirror_involution]
    apply Prod.ext <;> dsimp [advance] <;> ring

private theorem final_box {n : ℕ} (ms : Fin n → Mirror) (R : ℝ)
    (box : ∀ i z, z∈(ms i).reflectingSegment → |z.1|≤R ∧ |z.2|≤R)
    {r z : Ray} {word : List (Fin n)} (nonempty : word≠[]) (hits : Follows ms word r z) :
    |z.origin.1|≤R ∧ |z.origin.2|≤R := by
  rcases word.eq_nil_or_concat with empty | ⟨begin,i,eq⟩
  · exact (nonempty empty).elim
  · rw [eq,List.concat_eq_append] at hits
    exact box i z.origin (ends_at hits).1

private theorem squared_coordinate {x R : ℝ} (h : |x|≤R) : x*x≤R*R := by
  have e := mul_le_mul h h (abs_nonneg _) ((abs_nonneg x).trans h)
  simpa only [←abs_mul,abs_of_nonneg (mul_self_nonneg x)] using e

private theorem unfolded_box (word : List Mirror) (p q : Point) (R : ℝ)
    (here : |p.1|≤R ∧ |p.2|≤R) (there : |q.1|≤R ∧ |q.2|≤R) :
    let w := difference (wordPoint word p) (wordPoint word q)
    |w.1|≤1+8*R*R ∧ |w.2|≤1+8*R*R := by
  have bx : |p.1-q.1|≤2*R := (abs_sub _ _).trans (by linarith [here.1,there.1])
  have by' : |p.2-q.2|≤2*R := (abs_sub _ _).trans (by linarith [here.2,there.2])
  have sq : dot (difference p q) (difference p q)≤8*R*R := by
    dsimp [dot,difference]
    nlinarith only [squared_coordinate bx,squared_coordinate by']
  apply speed_limit
  rwa [same_separation]

/-- For any fixed arrangement and bounded interval of slopes, all
launches from the same source that share their first k reflections lie
within a constant divided by k-1 of each other. -/
theorem shared_word_bound {n : ℕ} (ms : Fin n → Mirror) (M : ℝ) (nonneg : 0≤M)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ A : ℝ, 0<A ∧ ∀ (s : Point) (u v : ℝ), |u|≤M → |v|≤M →
      ∀ (word : List (Fin n)) (p q : Ray), word≠[] →
      Follows ms word ⟨s,(1,u)⟩ p → Follows ms word ⟨s,(1,v)⟩ q →
      ((word.length : ℝ)-1)*|u-v|≤A := by
  obtain ⟨δ,δpos,gap⟩ := MirrorSeparation.finite ms different disjoint
  obtain ⟨R,_,inBox⟩ := UnboundedCell.mirror_box ms (0,0)
  let E := 1+M*M
  let c := δ/(2*(1+E))
  let D := 1+8*R*R
  have den : 0<2*(1+E) := by dsimp [E]; nlinarith [mul_self_nonneg M]
  have cpos : 0<c := div_pos δpos den
  have dpos : 0<D := by dsimp [D]; nlinarith [mul_self_nonneg R]
  have mpos : 0<1+M := by linarith
  refine ⟨D*(1+M)/c,div_pos (mul_pos dpos mpos) cpos,?_⟩
  intro s u v bu bv word p q nonempty pu qv
  have energy : dot (1,u) (1,u)≤E := by dsimp [dot,E]; nlinarith only [squared_coordinate bu]
  obtain ⟨t,tpos,count,first⟩ := unfold_bounded ms δ E δpos den gap pu energy false (by simp)
  obtain ⟨_,τ,_,_,second⟩ := unfolded qv
  have boundBox (i : Fin n) (z : Point) (h : z ∈ (ms i).reflectingSegment) :
      |z.1|≤R ∧ |z.2|≤R := by simpa using inBox i z h
  have pB := final_box ms R boundBox nonempty pu
  have qB := final_box ms R boundBox nonempty qv
  have bbox := unfolded_box (word.map ms) p.origin q.origin R pB qB
  rw [first,second] at bbox
  let d := difference (advance s (1,u) t) (advance s (1,v) τ)
  have step : t*(u-v)=d.2-v*d.1 := by dsimp [d,difference,advance]; ring
  have boxX : |d.1|≤D := bbox.1
  have boxY : |d.2|≤D := bbox.2
  have travel : t*|u-v|≤D*(1+M) := by
    rw [←abs_of_nonneg tpos,←abs_mul,step]
    calc
      _ ≤ |d.2|+|v*d.1| := abs_sub _ _
      _ ≤ D+M*D := by
        rw [abs_mul]
        exact add_le_add boxY (mul_le_mul bv boxX (abs_nonneg _) nonneg)
      _ = _ := by ring
  have lower : ((word.length : ℝ)-1)*c≤t := by simpa [c] using count
  apply (le_div_iff₀ cpos).mpr
  have result := (mul_le_mul_of_nonneg_right lower (abs_nonneg _)).trans travel
  nlinarith only [result]

/-- Distinct slopes from the same source cannot share arbitrarily long
first-hit words. This is the finite-prefix form of injectivity of an
infinite mirror itinerary at a fixed source. -/
theorem separates_slopes {n : ℕ} (ms : Fin n → Mirror)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (s : Point) (u v : ℝ) (unequal : u≠v) :
    ∃ k : ℕ, ∀ (word : List (Fin n)), k≤word.length →
      ¬ ∃ p q, Follows ms word ⟨s,(1,u)⟩ p ∧ Follows ms word ⟨s,(1,v)⟩ q := by
  let M := max |u| |v|
  obtain ⟨A,_,bound⟩ := shared_word_bound ms M ((abs_nonneg u).trans (le_max_left _ _)) different disjoint
  have margin := abs_pos.mpr (sub_ne_zero.mpr unequal)
  obtain ⟨k,large⟩ := exists_nat_gt (A/|u-v| + 1)
  refine ⟨k+1,?_⟩
  intro word length
  rintro ⟨p,q,pu,qv⟩
  have nonempty : word≠[] := by
    intro same
    rw [same,List.length_nil] at length
    omega
  have reals : (k:ℝ)+1≤(word.length:ℝ) := by exact_mod_cast length
  have bigger : A/|u-v|<(word.length:ℝ)-1 := by linarith
  have too := (div_lt_iff₀ margin).mp bigger
  exact too.not_ge (bound s u v (le_max_left _ _) (le_max_right _ _) word p q nonempty pu qv)

theorem finite_prefix {n : ℕ} (ms : Fin n → Mirror) (k : ℕ) (r : Ray)
    (moving : r.direction≠(0,0)) (trapped : ¬Escapes ms r) :
    ∃ (word : List (Fin n)) (z : Ray), word.length=k ∧ Follows ms word r z := by
  induction k generalizing r with
  | zero => exact ⟨[],r,rfl,.nil _⟩
  | succ k ih =>
    rcases ObtuseWedgePhase.next_contact ms r with ⟨i,t,first⟩ | clear
    · let q := afterHit r (ms i) t
      have qMoving : q.direction≠(0,0) := by
        intro stop
        have energy := ObtuseReturnPressure.conserve_motion (ms i) r.direction
        change reflected (ms i) r.direction=(0,0) at stop
        rw [stop] at energy
        have pos := ObtusePhaseTermination.energy_positive moving
        simp [dot] at energy
        exact pos.ne energy
      have qTrapped : ¬Escapes ms q := fun escape => trapped (.bounce _ _ _ first.1 first.2 escape)
      obtain ⟨word,z,size,path⟩ := ih q qMoving qTrapped
      exact ⟨i::word,z,by simp [size],.hit first path⟩
    · exact (trapped (.free _ moving clear)).elim

/-- If a whole interval of launches is trapped, then sufficiently long
finite trajectories from that interval have arbitrarily many distinct
mirror words. All paths are computed with the first-hit rule. -/
theorem arbitrarily_many_words {n : ℕ} (ms : Fin n → Mirror)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (s : Point) (lo hi : ℝ) (width : lo<hi)
    (trapped : ∀ u : ℝ, lo<u → u<hi → ¬Escapes ms ⟨s,(1,u)⟩) (m : ℕ) :
    ∃ (length : ℕ) (slope : Fin m → ℝ) (word : Fin m → List (Fin n)),
      Function.Injective word ∧ ∀ i, lo<slope i ∧ slope i<hi ∧ (word i).length=length ∧
        ∃ p, Follows ms (word i) ⟨s,(1,slope i)⟩ p := by
  classical
  let delta := (hi-lo)/((m:ℝ)+1)
  have den : 0<(m:ℝ)+1 := by positivity
  have dpos : 0<delta := div_pos (sub_pos.mpr width) den
  have full : delta*((m:ℝ)+1)=hi-lo := div_mul_cancel₀ _ den.ne'
  let slope (i : Fin m) := lo+((i.val:ℝ)+1)*delta
  have bounds (i : Fin m) : lo<slope i ∧ slope i<hi := by
    have starts : 0<(i.val:ℝ)+1 := by positivity
    have before : (i.val:ℝ)<(m:ℝ) := by exact_mod_cast i.isLt
    have inc := mul_lt_mul_of_pos_right (add_lt_add_right before 1) dpos
    have xl := mul_pos starts dpos
    dsimp [slope]
    refine ⟨by linarith only [xl],?_⟩
    nlinarith only [inc,full]
  have spaced {i j : Fin m} (diff : i≠j) : delta≤|slope i-slope j| := by
    have val_ne : i.val≠j.val := fun h => diff (Fin.ext h)
    rcases lt_or_gt_of_ne val_ne with ij | ji
    · have cast : (i.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast (show i.val+1≤j.val by omega)
      have h := mul_le_mul_of_nonneg_right cast dpos.le
      have minus : delta≤ -(slope i-slope j) := by dsimp [slope]; nlinarith only [h]
      have upto := le_abs_self (-(slope i-slope j))
      rw [abs_neg] at upto
      exact minus.trans upto
    · have cast : (j.val:ℝ)+1≤(i.val:ℝ) := by exact_mod_cast (show j.val+1≤i.val by omega)
      have h := mul_le_mul_of_nonneg_right cast dpos.le
      have plus : delta≤slope i-slope j := by dsimp [slope]; nlinarith only [h]
      exact plus.trans (le_abs_self _)
  let M := max |lo| |hi|
  have nonneg : 0≤M := (abs_nonneg lo).trans (le_max_left _ _)
  obtain ⟨A,_,within⟩ := shared_word_bound ms M nonneg different disjoint
  have slope_limit (i : Fin m) : |slope i|≤M := by
    apply abs_le.mpr
    have lower := ((abs_le.mp (le_max_left |lo| |hi|)).1).trans (bounds i).1.le
    have upper := (bounds i).2.le.trans ((abs_le.mp (le_max_right |lo| |hi|)).2)
    exact ⟨lower,upper⟩
  obtain ⟨L,hL⟩ := exists_nat_gt (A/delta)
  have too := (div_lt_iff₀ dpos).mp hL
  have paths (i : Fin m) : ∃ (word : List (Fin n)) (z : Ray),
      word.length=L+1 ∧ Follows ms word ⟨s,(1,slope i)⟩ z :=
    finite_prefix ms (L+1) _ (fun h => one_ne_zero (congrArg Prod.fst h))
      (trapped _ (bounds i).1 (bounds i).2)
  choose word path words using paths
  refine ⟨L+1,slope,word,?_,?_⟩
  · intro i j equal
    by_contra diff
    have nonempty : word i≠[] := by
      intro h
      have e := (words i).1
      rw [h,List.length_nil] at e
      omega
    have ref := within s (slope i) (slope j) (slope_limit i) (slope_limit j)
      (word i) (path i) (path j) nonempty (words i).2 (equal.symm ▸ (words j).2)
    rw [(words i).1] at ref
    have cap : (L:ℝ)*|slope i-slope j|≤A := by
      simpa only [Nat.cast_succ,add_sub_cancel_right] using ref
    have low := mul_le_mul_of_nonneg_left (spaced diff) (show 0≤(L:ℝ) by positivity)
    linarith only [too,cap,low]
  · intro i
    exact ⟨(bounds i).1,(bounds i).2,(words i).1,path i,(words i).2⟩

end OMA.S_mo_286155.MirrorWordSpread

/- MirrorSlopeCells -/

namespace OMA.S_mo_286155.MirrorSlopeCells

open MirrorWordUnfold MirrorSlopeSigns MirrorSlopePaths

/-- A polynomial of degree at most one in the launch slope. -/
structure Affine where
  offset : ℝ
  rate : ℝ

noncomputable def Affine.eval (f : Affine) (x : ℝ) : ℝ :=
  f.offset+f.rate*x

noncomputable def Affine.sub (f g : Affine) : Affine :=
  ⟨f.offset-g.offset,f.rate-g.rate⟩

noncomputable def Affine.scale (t : ℝ) (f : Affine) : Affine :=
  ⟨t*f.offset,t*f.rate⟩

noncomputable def Affine.cuts (f : Affine) : List ℝ :=
  if f.rate=0 then [] else [-f.offset/f.rate]

private theorem eval_sub (f g : Affine) (x : ℝ) : (f.sub g).eval x=f.eval x-g.eval x := by
  dsimp [Affine.sub,Affine.eval]
  ring

private theorem eval_scale (t : ℝ) (f : Affine) (x : ℝ) : (f.scale t).eval x=t*f.eval x := by
  dsimp [Affine.scale,Affine.eval]
  ring

private theorem sign_between (f : Affine) (u v : ℝ)
    (avoids : ∀ x ∈ f.cuts, x<u ∨ v<x) (sorted : u≤v) :
    SameSign (f.eval u) (f.eval v) := by
  by_cases constant : f.rate=0
  · simp [SameSign,Affine.eval,constant]
  · let cut := -f.offset/f.rate
    have membership : cut∈f.cuts := by simp [Affine.cuts,constant,cut]
    have at_zero : f.rate*cut= -f.offset := by
      dsimp [cut]
      rw [mul_comm,div_mul_cancel₀ _ constant]
    have factored (x : ℝ) : f.eval x=f.rate*(x-cut) := by
      calc
        _ = f.rate*x-f.rate*cut := by dsimp [Affine.eval]; rw [at_zero]; ring
        _ = _ := by ring
    rw [factored u,factored v]
    apply sign_mul ⟨Iff.rfl,Iff.rfl⟩
    rcases avoids cut membership with lo | hi
    · have far := lo.trans_le sorted
      simp [SameSign,sub_pos.mpr lo,sub_pos.mpr far,not_lt_of_ge (sub_pos.mpr lo).le,
        not_lt_of_ge (sub_pos.mpr far).le]
    · have far := sorted.trans_lt hi
      simp [SameSign,sub_neg.mpr hi,sub_neg.mpr far,not_lt_of_ge (sub_neg.mpr hi).le,
        not_lt_of_ge (sub_neg.mpr far).le]

private noncomputable def endpointForm (s e : Point) : Affine :=
  ⟨e.2-s.2,s.1-e.1⟩

private noncomputable def denomForm (s : Point) (m : Mirror) : Affine :=
  (endpointForm s m.endPoint).sub (endpointForm s m.startPoint)

private noncomputable def compareForm (s : Point) (m l : Mirror) : Affine :=
  ((denomForm s l).scale (numerator s m)).sub ((denomForm s m).scale (numerator s l))

private theorem left_form (s : Point) (m : Mirror) (u : ℝ) :
    (endpointForm s m.startPoint).eval u=left s m u := by
  dsimp [endpointForm,Affine.eval,left]
  ring

private theorem right_form (s : Point) (m : Mirror) (u : ℝ) :
    (endpointForm s m.endPoint).eval u=right s m u := by
  dsimp [endpointForm,Affine.eval,right]
  ring

private theorem denom_form (s : Point) (m : Mirror) (u : ℝ) :
    (denomForm s m).eval u=denominator s m u := by
  simp [denomForm,eval_sub,left_form,right_form,denominator]

private theorem compare_form (s : Point) (m l : Mirror) (u : ℝ) :
    (compareForm s m l).eval u=comparison s m l u := by
  simp [compareForm,eval_sub,eval_scale,denom_form,comparison]

private noncomputable def forms {n : ℕ} (s : Point) (ms : Fin n → Mirror) : List Affine :=
  (List.finRange n).flatMap (fun i => [endpointForm s (ms i).startPoint,
    endpointForm s (ms i).endPoint,denomForm s (ms i)]) ++
  (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => compareForm s (ms i) (ms j)))

/-- A finite list of cut slopes sufficient through any fixed reflection depth.
The list may contain duplicates. Constant forms require no cuts. -/
noncomputable def critical {n : ℕ} (s : Point) (ms : Fin n → Mirror) (depth : ℕ) : List ℝ :=
  (words n depth).flatMap (fun w => (forms s (copy ms w)).flatMap Affine.cuts)

private theorem data_between {n : ℕ} {ms : Fin n → Mirror} {s : Point}
    {depth : ℕ} {u v : ℝ} (ordered : u≤v)
    (empty : ∀ x∈critical s ms depth, x<u ∨ v<x) :
    SameThrough s ms depth u v := by
  intro w size
  let M := copy ms w
  have sign (f : Affine) (h : f∈forms s M) : SameSign (f.eval u) (f.eval v) := by
    apply sign_between f u v _ ordered
    intro x hx
    apply empty x
    unfold critical
    exact List.mem_flatMap.mpr ⟨w,mem_words depth w size,List.mem_flatMap.mpr ⟨f,h,hx⟩⟩
  have member (i : Fin n) (f : Affine) (inRow : f ∈ [endpointForm s (M i).startPoint,
      endpointForm s (M i).endPoint,denomForm s (M i)]) : f ∈ forms s M := by
    unfold forms
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,by simp,inRow⟩)
  constructor
  · intro i
    have ml := sign (endpointForm s (M i).startPoint) (member i _ (by simp))
    have mr := sign (endpointForm s (M i).endPoint) (member i _ (by simp))
    have md := sign (denomForm s (M i)) (member i _ (by simp))
    rw [left_form,left_form] at ml
    rw [right_form,right_form] at mr
    rw [denom_form,denom_form] at md
    exact ⟨ml,mr,md⟩
  · intro i j
    have h : compareForm s (M i) (M j)∈forms s M := by
      unfold forms
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,by simp,
        List.mem_map.mpr ⟨j,by simp,rfl⟩⟩)
    have same := sign (compareForm s (M i) (M j)) h
    rw [compare_form,compare_form] at same
    exact same

/-- Away from the finite set of cuts, every open interval has constant
escape status through the selected number of reflections. Test the cuts
separately because an endpoint or grazing contact can change a word there. -/
theorem finite_slope_test {n : ℕ} (s : Point) (ms : Fin n → Mirror) (depth : ℕ) :
    ∃ cuts : List ℝ, ∀ u v : ℝ, u≤v → (∀ x∈cuts, x<u ∨ v<x) →
      (EscapesWithin ms depth ⟨s,(1,u)⟩ ↔ EscapesWithin ms depth ⟨s,(1,v)⟩) := by
  refine ⟨critical s ms depth,?_⟩
  intro u v order empty
  exact escape_iff ms s u v depth (data_between order empty)

/-- The same finite partition determines every finite first-hit word up to
the selected depth, including in arrangements with angular degeneracies. -/
theorem finite_word_test {n : ℕ} (s : Point) (ms : Fin n → Mirror) (depth : ℕ)
    (u v : ℝ) (order : u≤v) (empty : ∀ x∈critical s ms depth, x<u ∨ v<x)
    (w : List (Fin n)) (size : w.length≤depth) :
    (∃ z, Follows ms w ⟨s,(1,u)⟩ z) ↔ (∃ z, Follows ms w ⟨s,(1,v)⟩ z) :=
  words_iff ms s u v depth (data_between order empty) w size

private theorem cut_clearance (xs : List ℝ) (u : ℝ) (regular : u∉xs) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x∈xs, ε≤|u-x| := by
  induction xs with
  | nil => exact ⟨1,zero_lt_one,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x tail ih =>
    have unequal : u≠x := fun eq => regular (List.mem_cons.mpr (.inl eq))
    have rest := fun h => regular (List.mem_cons_of_mem x h)
    obtain ⟨d,pos,h⟩ := ih rest
    refine ⟨min |u-x| d,lt_min (abs_pos.mpr (sub_ne_zero.mpr unequal)) pos,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | before
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h y before)

private theorem cuts_outside (xs : List ℝ) (u v ε : ℝ)
    (clear : ∀ x∈xs, ε≤|u-x|) (close : |v-u|<ε) (order : u≤v) :
    ∀ x∈xs, x<u ∨ v<x := by
  intro x hx
  by_contra! inside
  have bound := clear x hx
  have tune := close
  rw [abs_of_nonpos (sub_nonpos.mpr inside.1)] at bound
  rw [abs_of_nonneg (sub_nonneg.mpr order)] at tune
  linarith only [bound,tune,inside.2]

/-- An escaping ray away from the cut list has a whole neighborhood of
rays escaping within the same reflection budget. -/
theorem stable_away_from_cuts {n : ℕ} (s : Point) (ms : Fin n → Mirror) (depth : ℕ) (u : ℝ)
    (regular : u∉critical s ms depth) :
    ∃ ε : ℝ, 0<ε ∧ ∀ v, |v-u|<ε →
      (EscapesWithin ms depth ⟨s,(1,u)⟩ ↔ EscapesWithin ms depth ⟨s,(1,v)⟩) := by
  obtain ⟨ε,pos,clear⟩ := cut_clearance (critical s ms depth) u regular
  refine ⟨ε,pos,?_⟩
  intro v close
  rcases le_total u v with order | order
  · exact escape_iff ms s u v depth (data_between order (cuts_outside _ _ _ _ clear close order))
  · have other : ∀ x∈critical s ms depth, x<v ∨ u<x := by
      intro x hx
      by_contra! inside
      have bound := clear x hx
      have tune := close
      rw [abs_of_nonneg (sub_nonneg.mpr inside.2)] at bound
      rw [abs_of_nonpos (sub_nonpos.mpr order)] at tune
      linarith only [bound,tune,inside.1]
    exact (escape_iff ms s v u depth (data_between order other)).symm

/-- If every launch in an interval is trapped, that interval contains a
cut slope, at some depth at least as large as any specified threshold.
Thus the union of the finite cut lists is dense in every trapped interval. -/
theorem cuts_in_trapped_interval {n : ℕ} (s : Point) (ms : Fin n → Mirror)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (lo hi : ℝ) (gap : lo<hi) (minDepth : ℕ)
    (trapped : ∀ x : ℝ, lo<x → x<hi → ¬ Escapes ms ⟨s,(1,x)⟩) :
    ∃ depth : ℕ, minDepth≤depth ∧ ∃ cut∈critical s ms depth, lo<cut ∧ cut<hi := by
  let u := (2*lo+hi)/3
  let v := (lo+2*hi)/3
  have loU : lo<u := by dsimp [u]; linarith
  have ordered : u<v := by dsimp [u,v]; linarith
  have vHi : v<hi := by dsimp [v]; linarith
  obtain ⟨k,separates⟩ := MirrorWordSpread.separates_slopes ms different disjoint s u v ordered.ne
  let depth := max minDepth k
  refine ⟨depth,le_max_left _ _,?_⟩
  by_contra! none
  have empty : ∀ x∈critical s ms depth, x<u ∨ v<x := by
    intro x hx
    by_contra! within
    exact (not_lt_of_ge (none x hx (loU.trans_le within.1))) (within.2.trans_lt vHi)
  obtain ⟨word,p,length,first⟩ := MirrorWordSpread.finite_prefix ms k ⟨s,(1,u)⟩
    (fun eq => one_ne_zero (congrArg Prod.fst eq)) (trapped u loU (ordered.trans vHi))
  have wsmall : word.length≤depth := by rw [length]; exact le_max_right _ _
  obtain ⟨q,second⟩ := (finite_word_test s ms depth u v ordered.le empty word wsmall).mp ⟨p,first⟩
  exact separates word length.ge ⟨p,q,first,second⟩

end OMA.S_mo_286155.MirrorSlopeCells

#print axioms OMA.S_mo_286155.MirrorSlopePaths.words_iff
#print axioms OMA.S_mo_286155.MirrorSlopePaths.escape_iff
#print axioms OMA.S_mo_286155.MirrorSlopeCells.finite_slope_test
#print axioms OMA.S_mo_286155.MirrorSlopeCells.finite_word_test
#print axioms OMA.S_mo_286155.MirrorSlopeCells.stable_away_from_cuts
#print axioms OMA.S_mo_286155.MirrorSlopeCells.cuts_in_trapped_interval
