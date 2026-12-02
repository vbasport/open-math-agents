import Mathlib.Data.Real.Basic

/-!
# Reflections needed for escape in obtuse triangles

ObtuseTwo.minimum gives a concrete disjoint example with exact minimum two.
ObtuseEndpointEscape.endpoint_escape gives a sufficient endpoint condition for other obtuse triangles.
The three-reflection example is verified separately by ObtuseBounceCertificate.py.

Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `lake env lean ObtuseBounceProof.lean` in a project with these dependencies.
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

/- ObtuseTwoExample -/

namespace OMA.S_mo_286155.ObtuseTwo

def a : Mirror :=
  ⟨(-2,1),(-22,11),fun h => by have x : (-2:ℝ) = -22 := congrArg Prod.fst h; grind⟩

def b : Mirror :=
  ⟨(-22,-22),(22,22),fun h => by have x : (-22:ℝ) = 22 := congrArg Prod.fst h; grind⟩

def c : Mirror :=
  ⟨(-17,9),(8,9),fun h => by have x : (-17:ℝ) = 8 := congrArg Prod.fst h; grind⟩

def d : Mirror :=
  ⟨(-34,12),(11,12),fun h => by have x : (-34:ℝ) = 11 := congrArg Prod.fst h; grind⟩

def mirrors (i : Fin 4) : Mirror :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def source : Point := (-5,7)

@[simp] theorem mirrors_zero : mirrors 0 = a := rfl
@[simp] theorem mirrors_one : mirrors 1 = b := rfl
@[simp] theorem mirrors_two : mirrors 2 = c := rfl
@[simp] theorem mirrors_three : mirrors 3 = d := rfl

theorem index_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  by_cases h1 : i.val = 1
  · exact Or.inr (Or.inl (Fin.ext h1))
  by_cases h2 : i.val = 2
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
  exact Or.inr (Or.inr (Or.inr (Fin.ext (by change i.val = 3; omega))))

/-- Even at their endpoints the four segments are pairwise disjoint. -/
theorem mirror_closures_disjoint (i j : Fin 4) (different : i ≠ j) :
    Disjoint (mirrors i).closedSegment (mirrors j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨s,hs,hs',ep⟩ := hp
  obtain ⟨t,ht,ht',eq⟩ := hq
  have hx := congrArg Prod.fst (ep.symm.trans eq)
  have hy := congrArg Prod.snd (ep.symm.trans eq)
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    rcases index_cases j with rfl | rfl | rfl | rfl <;>
    first | exact different rfl | (dsimp [advance,Mirror.tangent,mirrors,a,b,c,d] at hx hy; grind)

theorem source_exterior (i : Fin 4) : source ∉ (mirrors i).closedSegment := by
  rintro ⟨t,ht,ht',eq⟩
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    dsimp [source,advance,Mirror.tangent,mirrors,a,b,c,d] at hx hy <;> grind

end OMA.S_mo_286155.ObtuseTwo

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

/- ObtuseTwoLower -/

namespace OMA.S_mo_286155.ObtuseTwo
open RaySegmentTest

private theorem direct_hit (v : Point) (moving : v ≠ (0,0)) :
    ∃ i t, Hit ⟨source,v⟩ (mirrors i) t := by
  obtain ⟨x,y⟩ := v
  let z := advance source (x,y) 1
  have aim : toward source z = (x,y) := by
    apply Prod.ext <;> simp [z,toward,advance]
  have nz : x≠0 ∨ y≠0 := by
    by_cases hx : x=0
    · refine .inr (fun hy => moving (Prod.ext hx hy))
    · exact .inl hx
  have cover : (2*x+y<0 ∧ 4*x+17*y<0) ∨
      (17*y<29*x ∧ 27*y<15*x) ∨ (0<2*x+12*y ∧ 2*x<13*y) := by grind
  rw [← aim]
  rcases cover with h | h | h
  · obtain ⟨t,hit,_⟩ := ObtuseTwoCross.reverse source z a
      (by dsimp [orient,source,a,z,advance]; grind)
      (by dsimp [orient,source,a,z,advance]; grind)
      (by dsimp [orient,source,a]; grind)
    exact ⟨0,t,hit⟩
  · obtain ⟨t,hit,_⟩ := ObtuseTwoCross.forward source z b
      (by dsimp [orient,source,b,z,advance]; grind)
      (by dsimp [orient,source,b,z,advance]; grind)
      (by dsimp [orient,source,b]; grind)
    exact ⟨1,t,hit⟩
  · obtain ⟨t,hit,_⟩ := ObtuseTwoCross.reverse source z c
      (by dsimp [orient,source,c,z,advance]; grind)
      (by dsimp [orient,source,c,z,advance]; grind)
      (by dsimp [orient,source,c]; grind)
    exact ⟨2,t,hit⟩

/-- For a candidate contact z on m there is a mirror before z on the
incoming leg, or a mirror after z on the line from the reflected source. -/
private def obstruction (m : Mirror) (z : Point) : Prop :=
  (∃ (i : Fin 4) (t : ℝ), Hit ⟨source,toward source z⟩ (mirrors i) t ∧ t<1) ∨
  (∃ (i : Fin 4) (t : ℝ), Hit ⟨ObtuseTwoGlue.image m source,toward (ObtuseTwoGlue.image m source) z⟩
    (mirrors i) t ∧ 1<t)

private theorem image_a : ObtuseTwoGlue.image a source = (-43/5,-1/5) := by
  apply Prod.ext <;> norm_num [ObtuseTwoGlue.image, a, source, toward, reflected, dot, advance, Mirror.tangent] <;> grind

private theorem image_b : ObtuseTwoGlue.image b source = (7,-5) := by
  apply Prod.ext <;> norm_num [ObtuseTwoGlue.image, b, source, toward, reflected, dot, advance, Mirror.tangent] <;> grind

private theorem image_c : ObtuseTwoGlue.image c source = (-5,11) := by
  apply Prod.ext <;> norm_num [ObtuseTwoGlue.image, c, source, toward, reflected, dot, advance, Mirror.tangent] <;> grind

private theorem segments_obstruct (i : Fin 4) (u : ℝ) (lo : 0<u) (hi : u<1) :
    obstruction (mirrors i) (advance (mirrors i).startPoint (mirrors i).tangent u) := by
  rcases index_cases i with rfl | rfl | rfl | rfl
  · simp only [mirrors_zero, obstruction]
    by_cases cut0 : 50*u ≤ 7
    · right
      refine ⟨1,?_⟩
      simp only [mirrors_one, image_a]
      apply ObtuseTwoCross.far_forward <;>
        norm_num [orient, source, a, b, c, d, advance, Mirror.tangent] <;> grind
    right
    refine ⟨3,?_⟩
    simp only [mirrors_three, image_a]
    apply ObtuseTwoCross.far_reverse <;>
      norm_num [orient, source, a, b, c, d, advance, Mirror.tangent] <;> grind
  · simp only [mirrors_one, obstruction]
    by_cases cut0 : 100*u ≤ 47
    · left
      refine ⟨0,?_⟩
      simp only [mirrors_zero]
      apply ObtuseTwoCross.near_reverse <;>
        norm_num [orient, source, a, b, c, d, advance, Mirror.tangent] <;> grind
    by_cases cut1 : 25*u ≤ 18
    · right
      refine ⟨3,?_⟩
      simp only [mirrors_three, image_b]
      apply ObtuseTwoCross.far_reverse <;>
        norm_num [orient, source, a, b, c, d, advance, Mirror.tangent] <;> grind
    left
    refine ⟨2,?_⟩
    simp only [mirrors_two]
    apply ObtuseTwoCross.near_reverse <;>
      norm_num [orient, source, a, b, c, d, advance, Mirror.tangent] <;> grind
  · simp only [mirrors_two, obstruction]
    by_cases cut0 : 100*u ≤ 47
    · right
      refine ⟨0,?_⟩
      simp only [mirrors_zero, image_c]
      apply ObtuseTwoCross.far_reverse <;>
        norm_num [orient, source, a, b, c, d, advance, Mirror.tangent] <;> grind
    right
    refine ⟨1,?_⟩
    simp only [mirrors_one, image_c]
    apply ObtuseTwoCross.far_forward <;>
      norm_num [orient, source, a, b, c, d, advance, Mirror.tangent] <;> grind
  · simp only [mirrors_three, obstruction]
    left
    refine ⟨2,?_⟩
    simp only [mirrors_two]
    apply ObtuseTwoCross.near_reverse <;>
      norm_num [orient, source, a, b, c, d, advance, Mirror.tangent] <;> grind

/-- No launch from this source escapes with zero or one reflection. -/
theorem no_escape_within_one (v : Point) : ¬ EscapesWithinOne mirrors ⟨source,v⟩ := by
  intro esc
  cases esc with
  | free move clear =>
    obtain ⟨i,t,hit⟩ := direct_hit v move
    exact clear i t hit
  | bounce i t hit first _ clear =>
    obtain ⟨u,lo,hi,point⟩ := hit.2.1
    have obs := segments_obstruct i u lo hi
    rw [← point] at obs
    rcases obs with ⟨j,k,h,lt⟩ | ⟨j,k,h,lt⟩
    · obtain ⟨early,found⟩ := ObtuseTwoGlue.earlier source v (mirrors j) t k hit.1 lt h
      exact first j _ early found
    · exact clear j _ (ObtuseTwoGlue.after source v (mirrors i) (mirrors j) t k hit lt h)

end OMA.S_mo_286155.ObtuseTwo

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

/- ObtuseTwoWitness -/

namespace OMA.S_mo_286155.ObtuseTwo

def middleRay : Ray := ⟨(-1,-1),(-2,1)⟩
def finalRay : Ray := ⟨(-27,12),(-2,-1)⟩

/-- The ray crosses the transparent endpoint of A at time 3 before hitting
the interior of B at time 4. -/
theorem first_hit_b : Hit ⟨source,(1,-2)⟩ (mirrors 1) 4 := by
  refine ⟨by grind, ⟨21/44, by grind, by grind, ?_⟩, ?_⟩
  · apply Prod.ext <;> dsimp [source,mirrors,b,advance,Mirror.tangent] <;> grind
  · dsimp [mirrors,b,Mirror.tangent]
    grind

theorem before_b (i : Fin 4) (t : ℝ) (early : t<4) :
    ¬ Hit ⟨source,(1,-2)⟩ (mirrors i) t := by
  rintro ⟨pos,⟨s,hs,hs',e⟩,_⟩
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    dsimp [source,mirrors,a,b,c,d,advance,Mirror.tangent] at hx hy <;> grind

theorem next_b : afterHit ⟨source,(1,-2)⟩ (mirrors 1) 4 = middleRay := by
  have p : advance source (1,-2) 4=((-1,-1):Point) := by
    apply Prod.ext <;> dsimp [source,advance] <;> grind
  have vel : reflected (mirrors 1) (1,-2)=((-2,1):Point) := by
    apply Prod.ext <;> dsimp [mirrors,b,reflected,Mirror.tangent,dot] <;> grind
  change (⟨advance source (1,-2) 4,reflected (mirrors 1) (1,-2)⟩ : Ray)=middleRay
  rw [p,vel]
  rfl

/-- The reflected ray crosses the near horizontal support outside C and
reaches D at (-27,12), seven forty-fifths of the way along it. -/
theorem second_hit_d : Hit middleRay (mirrors 3) 13 := by
  refine ⟨by grind, ⟨7/45, by grind, by grind, ?_⟩, ?_⟩
  · apply Prod.ext <;> dsimp [middleRay,mirrors,d,advance,Mirror.tangent] <;> grind
  · dsimp [middleRay,mirrors,d,Mirror.tangent]
    grind

theorem before_d (i : Fin 4) (t : ℝ) (early : t<13) : ¬ Hit middleRay (mirrors i) t := by
  rintro ⟨pos,⟨s,hs,hs',e⟩,_⟩
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    dsimp [middleRay,mirrors,a,b,c,d,advance,Mirror.tangent] at hx hy <;> grind

theorem next_d : afterHit middleRay (mirrors 3) 13 = finalRay := by
  have p : advance middleRay.origin middleRay.direction 13=((-27,12):Point) := by
    apply Prod.ext <;> dsimp [middleRay,advance] <;> grind
  have vel : reflected (mirrors 3) middleRay.direction=((-2,-1):Point) := by
    apply Prod.ext <;> dsimp [middleRay,mirrors,d,reflected,Mirror.tangent,dot] <;> grind
  change (⟨advance middleRay.origin middleRay.direction 13,reflected (mirrors 3) middleRay.direction⟩ : Ray)=finalRay
  rw [p,vel]
  rfl

theorem clear_after_d (i : Fin 4) (t : ℝ) : ¬ Hit finalRay (mirrors i) t := by
  rintro ⟨pos,⟨s,hs,hs',e⟩,_⟩
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    dsimp [finalRay,mirrors,a,b,c,d,advance,Mirror.tangent] at hx hy <;> grind

/-- An explicit path with two first-hit reflections and a free final leg. -/
theorem two_bounce_escape : EscapesWithin mirrors 2 ⟨source,(1,-2)⟩ := by
  apply EscapesWithin.bounce 1 _ 1 4 first_hit_b before_b
  rw [next_b]
  apply EscapesWithin.bounce 0 _ 3 13 second_hit_d before_d
  rw [next_d]
  apply EscapesWithin.free 0 _ _ clear_after_d
  intro h
  have bad : (-1:ℝ)=0 := congrArg Prod.snd h
  grind

end OMA.S_mo_286155.ObtuseTwo

/- ObtuseTwoMinimum -/

namespace OMA.S_mo_286155.ObtuseTwo

/-- For this disjoint, four-mirror obtuse triangle, an escape with at most
k reflections exists exactly for k ≥ 2. The explicit launch is (1,-2). -/
theorem minimum (k : ℕ) :
    (∃ v : Point, v ≠ (0,0) ∧ EscapesWithin mirrors k ⟨source,v⟩) ↔ 2≤k := by
  constructor
  · rintro ⟨v,_,path⟩
    by_contra small
    exact no_escape_within_one v (escapesWithin_one_iff.mp (path.mono (show k≤1 by omega)))
  · intro enough
    refine ⟨(1,-2),fun h => one_ne_zero (congrArg Prod.fst h),two_bounce_escape.mono enough⟩

end OMA.S_mo_286155.ObtuseTwo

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

/- ObtuseEndpointRates -/

namespace OMA.S_mo_286155.ObtuseEndpointEscape

/-- At the limiting angle the reflected ray is horizontal. Throughout the
closed angle range the vertical velocity is nonpositive, and reflection
reverses the rate of change of the support coordinate `x - p*y`. -/
theorem velocity {m : Mirror} {p r : ℝ} (line : TrapezoidCorner.Lateral m p 0)
    (angle : p*p-1-2*p*r ≤ 0) :
    (reflected m (-r,-1)).2 ≤ 0 ∧
    (reflected m (-r,-1)).1-p*(reflected m (-r,-1)).2 = r-p := by
  rw [AcuteCapRates.reflection line]
  let I := AcuteCapRates.kick p (-r) (-1)
  let D := 1+p*p
  have den : 0 < D := AcuteCapRates.denom_pos p
  have prod : I*D = 2*(p*(-1)-(-r)) := AcuteCapRates.kick_eq p (-r) (-1)
  change -1-p*I ≤ 0 ∧ -r+I-p*(-1-p*I) = r-p
  constructor
  · apply (mul_le_mul_iff_left₀ den).mp
    calc
      (-1-p*I)*D = -D-p*(I*D) := by grind
      _ = p*p-1-2*p*r := by rw [prod]; dsimp [D]; grind
      _ ≤ 0*D := by simpa using angle
  · calc
      -r+I-p*(-1-p*I) = -r+p+I*D := by dsimp [D]; grind
      _ = r-p := by rw [prod]; grind

end OMA.S_mo_286155.ObtuseEndpointEscape

/- ObtuseEndpointEscape -/

namespace OMA.S_mo_286155.ObtuseEndpointEscape

open TrapezoidCorner

/-- Either ordering of the endpoints is allowed. -/
def LowerEndpoint (m : Mirror) (ℓ : ℝ) : Prop :=
  (m.startPoint.2 = ℓ ∧ ℓ < m.endPoint.2) ∨
  (m.endPoint.2 = ℓ ∧ ℓ < m.startPoint.2)

noncomputable def slope (u q b ℓ : ℝ) : ℝ := (b*u-q*ℓ)/(b-ℓ)

private theorem interior_lower {m : Mirror} {ℓ : ℝ} (bound : LowerEndpoint m ℓ)
    {z : Point} (inside : z ∈ m.reflectingSegment) : ℓ < z.2 := by
  obtain ⟨s,hs,he,rfl⟩ := inside
  change ℓ < m.startPoint.2+s*(m.endPoint.2-m.startPoint.2)
  rcases bound with ⟨fixed,lt⟩ | ⟨fixed,lt⟩
  · rw [fixed]
    have := mul_pos hs (sub_pos.mpr lt)
    grind
  · rw [fixed]
    have := mul_pos (sub_pos.mpr he) (sub_pos.mpr lt)
    grind

private theorem interior_horizontal {m : Mirror} {h : ℝ} (line : Horizontal m h)
    {z : Point} (inside : z ∈ m.reflectingSegment) : z.2 = h := by
  obtain ⟨s,_,_,rfl⟩ := inside
  dsimp [advance,Mirror.tangent]
  rw [line.1,line.2]
  grind

private theorem interior_lateral {m : Mirror} {p : ℝ} (line : Lateral m p 0)
    {z : Point} (inside : z ∈ m.reflectingSegment) : z.1 = p*z.2 := by
  obtain ⟨s,_,_,rfl⟩ := inside
  dsimp [advance,Mirror.tangent]
  rw [line.1,line.2]
  grind

private theorem first_geometry {p u r b t : ℝ} (hb : 0 < b) (hp : p<u)
    (hr : r<u) (ht : 0<t) (line : u*b+t*(-r) = p*(b+t*(-1))) :
    t*(r-p) = b*(u-p) ∧ 0 < r-p ∧ b<t := by
  have balance : t*(r-p)=b*(u-p) := by grind
  have rise : 0 < r-p := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos ht.le h
    have := mul_pos hb (sub_pos.mpr hp)
    grind
  refine ⟨balance,rise,?_⟩
  by_contra! h
  have := mul_le_mul_of_nonneg_right h rise.le
  have := mul_pos hb (sub_pos.mpr hr)
  grind

/-- Aim from (u*b,b) through the lower endpoint (q*ℓ,ℓ). When the reflected
vertical component on the p support is nonpositive, this direction escapes
directly or after one bounce. Horizontal mirrors may lie at any height ≥ b.
The p segments need not cover the apex or span the source height. -/
theorem endpoint_escape {n : ℕ} (ms : Fin n → Mirror) (p u q b ℓ : ℝ)
    (pos : 0 < ℓ) (below : ℓ < b) (left : p<u) (right : u<q)
    (angle : p*p-1-2*p*slope u q b ℓ ≤ 0)
    (cover : ∀ i, (∃ h, b ≤ h ∧ Horizontal (ms i) h) ∨
      Lateral (ms i) p 0 ∨ (Lateral (ms i) q 0 ∧ LowerEndpoint (ms i) ℓ)) :
    EscapesWithinOne ms ⟨(u*b,b),(-slope u q b ℓ,-1)⟩ := by
  let r := slope u q b ℓ
  let ray : Ray := ⟨(u*b,b),(-r,-1)⟩
  change EscapesWithinOne ms ray
  have hb := lt_trans pos below
  have balance : r*(b-ℓ)=b*u-q*ℓ := div_mul_cancel₀ _ (sub_ne_zero.mpr below.ne')
  have hr : r<u := by
    by_contra! contra
    have := mul_le_mul_of_nonneg_right contra (sub_nonneg.mpr below.le)
    have := mul_pos pos (sub_pos.mpr right)
    grind
  have alone {i : Fin n} {t : ℝ} (hit : Hit ray (ms i) t) :
      Lateral (ms i) p 0 := by
    rcases cover i with ⟨h,above,line⟩ | line | ⟨line,endpoint⟩
    · have eq := interior_horizontal line hit.2.1
      change b+t*(-1)=h at eq
      have ht := hit.1
      grind
    · exact line
    · have eq := interior_lateral line hit.2.1
      change u*b+t*(-r)=q*(b+t*(-1)) at eq
      have zero : (t-(b-ℓ))*(q-r)=0 := by grind
      have time := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
        (sub_ne_zero.mpr (lt_trans hr right).ne'))
      have above := interior_lower endpoint hit.2.1
      change ℓ < b+t*(-1) at above
      grind
  by_cases contact : ∃ i t, Hit ray (ms i) t
  · obtain ⟨i,t,hit⟩ := contact
    have line := alone hit
    have incidence := interior_lateral line hit.2.1
    change u*b+t*(-r) = p*(b+t*(-1)) at incidence
    obtain ⟨time,rise,deep⟩ := first_geometry hb left hr hit.1 incidence
    obtain ⟨down,normal⟩ := velocity line angle
    let z := advance ray.origin ray.direction t
    let w := reflected (ms i) ray.direction
    change w.2 ≤ 0 at down
    change w.1-p*w.2=r-p at normal
    have zline : z.1=p*z.2 := incidence
    have low : z.2<0 := by change b+t*(-1)<0; grind
    refine .bounce ray i t hit ?_ ?_ ?_
    · intro j s early obstruction
      have eq := interior_lateral (alone obstruction) obstruction.2.1
      change u*b+s*(-r)=p*(b+s*(-1)) at eq
      have same : s*(r-p)=t*(r-p) := by grind
      exact early.ne (mul_right_cancel₀ rise.ne' same)
    · change w ≠ (0,0)
      intro stop
      rw [stop] at normal
      dsimp only at normal
      grind
    · intro j s obstruction
      change Hit ⟨z,w⟩ (ms j) s at obstruction
      have hs := obstruction.1
      have gain := mul_nonpos_of_nonneg_of_nonpos hs.le down
      rcases cover j with ⟨h,above,horiz⟩ | oblique | ⟨_,endpoint⟩
      · have eq := interior_horizontal horiz obstruction.2.1
        change z.2+s*w.2=h at eq
        grind
      · have eq := interior_lateral oblique obstruction.2.1
        change z.1+s*w.1 = p*(z.2+s*w.2) at eq
        have zero : s*(w.1-p*w.2)=0 := by grind
        rw [normal] at zero
        exact (mul_ne_zero hs.ne' rise.ne') zero
      · have high := interior_lower endpoint obstruction.2.1
        change ℓ<z.2+s*w.2 at high
        grind
  · refine .free ray ?_ (fun i t hit => contact ⟨i,t,hit⟩)
    intro zero
    have y := congrArg Prod.snd zero
    change (-1:ℝ)=0 at y
    grind

end OMA.S_mo_286155.ObtuseEndpointEscape

#print axioms OMA.S_mo_286155.ObtuseTwo.mirror_closures_disjoint
#print axioms OMA.S_mo_286155.ObtuseTwo.source_exterior
#print axioms OMA.S_mo_286155.ObtuseTwo.minimum
#print axioms OMA.S_mo_286155.ObtuseEndpointEscape.endpoint_escape
