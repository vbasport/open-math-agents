import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Uniform reflection bounds for segment mirrors

Two entry points capture the results.
* `OMA.S_mo_286155.uniform_escape_bound_at_iff` characterizes every mirror count and budget.
* `OMA.S_mo_286155.MirrorChannel.square_height_minimum` gives the exact answer for the four-mirror family.

Use Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
In a project with these dependencies, run `lake env lean MirrorCountProof.lean`.
The dynamics use the definitions from the proposed MO-286155 statement.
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

/- MirrorChannel -/

namespace OMA.S_mo_286155.MirrorChannel

/-- The vertical wall x=a from height -M to M. -/
def verticalWall (a M : ℝ) (hM : 1 < M) : Mirror where
  startPoint := (a,-M)
  endPoint := (a,M)
  nondegenerate := by
    intro e
    have h : -M = M := congrArg Prod.snd e
    grind

def rightWall (M : ℝ) (hM : 1 < M) := verticalWall 1 M hM
def leftWall (M : ℝ) (hM : 1 < M) := verticalWall (-1) M hM

/-- The plate at y=b extends from x=-1/2 to x=1/2. -/
noncomputable def plate (b : ℝ) : Mirror where
  startPoint := (-(1/2),b)
  endPoint := (1/2,b)
  nondegenerate := by
    intro e
    have h : -(1/2 : ℝ) = 1/2 := congrArg Prod.fst e
    grind

noncomputable def topPlate := plate 1
noncomputable def bottomPlate := plate (-1)
def source : Point := (0,0)

noncomputable def mirrors (M : ℝ) (hM : 1 < M) (i : Fin 4) : Mirror :=
  if i = 0 then rightWall M hM else if i = 1 then leftWall M hM
  else if i = 2 then topPlate else bottomPlate

@[simp] theorem mirrors_zero (M : ℝ) (hM : 1 < M) : mirrors M hM 0 = rightWall M hM := rfl
@[simp] theorem mirrors_one (M : ℝ) (hM : 1 < M) : mirrors M hM 1 = leftWall M hM := rfl
@[simp] theorem mirrors_two (M : ℝ) (hM : 1 < M) : mirrors M hM 2 = topPlate := rfl
@[simp] theorem mirrors_three (M : ℝ) (hM : 1 < M) : mirrors M hM 3 = bottomPlate := rfl

theorem index_cases (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  by_cases h₀ : i.val = 0
  · exact .inl (Fin.ext h₀)
  by_cases h₁ : i.val = 1
  · exact .inr (.inl (Fin.ext h₁))
  by_cases h₂ : i.val = 2
  · exact .inr (.inr (.inl (Fin.ext h₂)))
  exact .inr (.inr (.inr (Fin.ext (by change i.val = 3; omega))))

private theorem between_iff (y a b : ℝ) (h : a < b) :
    (∃ s : ℝ, 0 < s ∧ s < 1 ∧ y = a+s*(b-a)) ↔ a < y ∧ y < b := by
  have hd := sub_pos.mpr h
  constructor
  · rintro ⟨s, hs, hs', rfl⟩
    have low := mul_pos hs hd
    have high := mul_lt_mul_of_pos_right hs' hd
    grind
  · rintro ⟨lo, hi⟩
    refine ⟨(y-a)/(b-a), div_pos (sub_pos.mpr lo) hd,
      (div_lt_iff₀ hd).mpr (by grind), ?_⟩
    rw [div_mul_cancel₀ _ (ne_of_gt hd)]
    grind

theorem vertical_interior (a M : ℝ) (hM : 1 < M) (p : Point) :
    p ∈ (verticalWall a M hM).reflectingSegment ↔ p.1=a ∧ -M < p.2 ∧ p.2 < M := by
  have h : -M < M := by grind
  constructor
  · rintro ⟨s, hs, hs', eq⟩
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    dsimp [advance, Mirror.tangent, verticalWall] at x y
    exact ⟨by grind, (between_iff p.2 (-M) M h).mp ⟨s, hs, hs', y⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨s, hs, hs', y⟩ := (between_iff p.2 (-M) M h).mpr hy
    exact ⟨s,hs,hs',Prod.ext (by simpa [advance, Mirror.tangent, verticalWall] using hx) y⟩

theorem plate_interior (b : ℝ) (p : Point) :
    p ∈ (plate b).reflectingSegment ↔ p.2=b ∧ -(1/2) < p.1 ∧ p.1 < 1/2 := by
  have h : -(1/2 : ℝ) < 1/2 := by grind
  constructor
  · rintro ⟨s, hs, hs', eq⟩
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    dsimp [advance, Mirror.tangent, plate] at x y
    exact ⟨by grind, (between_iff _ _ _ h).mp ⟨s,hs,hs',x⟩⟩
  · rintro ⟨hy, hx⟩
    obtain ⟨s, hs, hs', x⟩ := (between_iff _ _ _ h).mpr hx
    exact ⟨s,hs,hs',Prod.ext x (by simpa [advance, Mirror.tangent, plate] using hy)⟩

theorem hit_vertical_iff (a M : ℝ) (hM : 1 < M) (r : Ray) (t : ℝ) :
    Hit r (verticalWall a M hM) t ↔ 0<t ∧ (advance r.origin r.direction t).1 = a ∧
      -M < (advance r.origin r.direction t).2 ∧ (advance r.origin r.direction t).2 < M ∧
      r.direction.1 ≠ 0 := by
  have trans : (r.direction.1*(verticalWall a M hM).tangent.2 ≠
      r.direction.2*(verticalWall a M hM).tangent.1) ↔ r.direction.1 ≠ 0 := by
    simp [verticalWall, Mirror.tangent, show M+M ≠ 0 by grind]
  simp only [Hit, vertical_interior, trans, and_assoc]

theorem hit_plate_iff (b : ℝ) (r : Ray) (t : ℝ) :
    Hit r (plate b) t ↔ 0<t ∧ (advance r.origin r.direction t).2 = b ∧
      -(1/2) < (advance r.origin r.direction t).1 ∧ (advance r.origin r.direction t).1 < 1/2 ∧
      r.direction.2 ≠ 0 := by
  have trans : (r.direction.1*(plate b).tangent.2 ≠
      r.direction.2*(plate b).tangent.1) ↔ r.direction.2 ≠ 0 := by
    dsimp [plate, Mirror.tangent]
    grind
  simp only [Hit, plate_interior, trans, and_assoc]

theorem hit_right_iff (M : ℝ) (hM : 1 < M) (r : Ray) (t : ℝ) :
    Hit r (rightWall M hM) t ↔ 0<t ∧ (advance r.origin r.direction t).1 = 1 ∧
      -M < (advance r.origin r.direction t).2 ∧ (advance r.origin r.direction t).2 < M ∧
      r.direction.1 ≠ 0 := hit_vertical_iff _ _ _ _ _

theorem hit_left_iff (M : ℝ) (hM : 1 < M) (r : Ray) (t : ℝ) :
    Hit r (leftWall M hM) t ↔ 0<t ∧ (advance r.origin r.direction t).1 = -1 ∧
      -M < (advance r.origin r.direction t).2 ∧ (advance r.origin r.direction t).2 < M ∧
      r.direction.1 ≠ 0 := hit_vertical_iff _ _ _ _ _

theorem hit_top_iff (r : Ray) (t : ℝ) :
    Hit r topPlate t ↔ 0<t ∧ (advance r.origin r.direction t).2 = 1 ∧
      -(1/2) < (advance r.origin r.direction t).1 ∧ (advance r.origin r.direction t).1 < 1/2 ∧
      r.direction.2 ≠ 0 := hit_plate_iff _ _ _

theorem hit_bottom_iff (r : Ray) (t : ℝ) :
    Hit r bottomPlate t ↔ 0<t ∧ (advance r.origin r.direction t).2 = -1 ∧
      -(1/2) < (advance r.origin r.direction t).1 ∧ (advance r.origin r.direction t).1 < 1/2 ∧
      r.direction.2 ≠ 0 := hit_plate_iff _ _ _

theorem reflect_vertical (a M : ℝ) (hM : 1 < M) (v : Point) :
    reflected (verticalWall a M hM) v = (-v.1,v.2) := by
  let d := M-(-M)
  have hd : d ≠ 0 := by dsimp [d]; grind
  have he : (verticalWall a M hM).tangent = (0,d) := by simp [verticalWall, Mirror.tangent,d]
  simp only [reflected, he, dot, mul_zero, zero_add, zero_sub]
  have hc := div_mul_cancel₀ (2*(v.2*d)) (mul_ne_zero hd hd)
  apply Prod.ext
  · rfl
  · change 2*(v.2*d)/(d*d)*d - v.2 = v.2
    have h : 2*(v.2*d)/(d*d)*d = 2*v.2 := by
      apply mul_right_cancel₀ hd
      calc
        _ = 2*(v.2*d)/(d*d)*(d*d) := by rw [mul_assoc]
        _ = _ := by rw [hc]; grind
    grind

theorem reflect_right (M : ℝ) (hM : 1 < M) (v : Point) :
    reflected (rightWall M hM) v = (-v.1,v.2) := reflect_vertical _ _ _ _

theorem reflect_left (M : ℝ) (hM : 1 < M) (v : Point) :
    reflected (leftWall M hM) v = (-v.1,v.2) := reflect_vertical _ _ _ _

theorem reflect_plate (b : ℝ) (v : Point) : reflected (plate b) v = (v.1,-v.2) := by
  apply Prod.ext <;> dsimp [reflected, plate, Mirror.tangent, dot] <;> grind

theorem reflect_top (v : Point) : reflected topPlate v = (v.1,-v.2) := reflect_plate _ _
theorem reflect_bottom (v : Point) : reflected bottomPlate v = (v.1,-v.2) := reflect_plate _ _

/-- To exclude an earlier hit it is enough to keep the ray off the two wall lines,
and outside the open horizontal plates whenever it crosses their heights. -/
theorem first_of_clear_before (M : ℝ) (hM : 1 < M) (r : Ray) (T : ℝ)
    (walls : ∀ t : ℝ, 0<t → t<T →
      (advance r.origin r.direction t).1 ≠ 1 ∧ (advance r.origin r.direction t).1 ≠ -1)
    (plates : ∀ t : ℝ, 0<t → t<T →
      ((advance r.origin r.direction t).2 = 1 ∨ (advance r.origin r.direction t).2 = -1) →
      (advance r.origin r.direction t).1 ≤ -(1/2) ∨ 1/2 ≤ (advance r.origin r.direction t).1) :
    ∀ i t, t<T → ¬ Hit r (mirrors M hM i) t := by
  intro i t before hit
  rcases index_cases i with rfl | rfl | rfl | rfl
  · have h := (hit_right_iff M hM r t).mp hit
    exact (walls t h.1 before).1 h.2.1
  · have h := (hit_left_iff M hM r t).mp hit
    exact (walls t h.1 before).2 h.2.1
  · obtain ⟨ht,h,lo,hi,_⟩ := (hit_top_iff r t).mp hit
    rcases plates t ht before (.inl h) with h' | h' <;> grind
  · obtain ⟨ht,h,lo,hi,_⟩ := (hit_bottom_iff r t).mp hit
    rcases plates t ht before (.inr h) with h' | h' <;> grind

/-- Closed vertical walls and the shorter plates are separated at every M>1. -/
theorem mirror_closures_disjoint (M : ℝ) (hM : 1 < M) (i j : Fin 4) (different : i ≠ j) :
    Disjoint (mirrors M hM i).closedSegment (mirrors M hM j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  obtain ⟨s, hs₀, hs₁, e⟩ := hi
  obtain ⟨u, hu₀, hu₁, f⟩ := hj
  have x := congrArg Prod.fst (e.symm.trans f)
  have y := congrArg Prod.snd (e.symm.trans f)
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    rcases index_cases j with rfl | rfl | rfl | rfl <;>
    first | exact different rfl | (dsimp [advance, Mirror.tangent, mirrors, rightWall, leftWall,
      topPlate, bottomPlate, verticalWall, plate] at x y; grind)

theorem source_exterior (M : ℝ) (hM : 1 < M) (i : Fin 4) : source ∉ (mirrors M hM i).closedSegment := by
  rintro ⟨s, hs₀, hs₁, e⟩
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  rcases index_cases i with rfl | rfl | rfl | rfl <;>
    dsimp [source, advance, Mirror.tangent, mirrors, rightWall, leftWall, topPlate, bottomPlate,
      verticalWall, plate] at x y <;> grind

end OMA.S_mo_286155.MirrorChannel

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

/- ChannelSmallSlope -/

namespace OMA.S_mo_286155.ChannelSmallSlope
open MirrorChannel

/-- In the shallow-horizontal-drift case the ray stays between the two caps.
At a cap it must point back into the strip. The last inequality records the
maximum horizontal distance accumulated in the first j flights. -/
private structure InStrip (L : ℝ) (j : ℕ) (r : Ray) : Prop where
  low : -1 ≤ r.origin.2
  high : r.origin.2 ≤ 1
  lowerIn : r.origin.2 = -1 → 0 < r.direction.2
  upperIn : r.origin.2 = 1 → r.direction.2 < 0
  moving : r.direction.2 ≠ 0
  slope : L * |r.direction.1| ≤ |r.direction.2|
  drift : L * |r.origin.1| ≤ 2*(j:ℝ)

/-- Time until the cap in the direction of vertical travel. -/
private theorem next_level {L : ℝ} {j : ℕ} {r : Ray} (p : InStrip L j r) :
    ∃ t : ℝ, 0<t ∧ t*|r.direction.2| ≤ 2 ∧
      ((advance r.origin r.direction t).2 = 1 ∨ (advance r.origin r.direction t).2 = -1) := by
  have lo := p.low
  have hi := p.high
  rcases lt_or_gt_of_ne p.moving with neg | pos
  · have room : -1 < r.origin.2 := lt_of_le_of_ne lo (fun h => (not_lt_of_ge neg.le) (p.lowerIn h.symm))
    let t := (1+r.origin.2)/(-r.direction.2)
    have ht : 0<t := div_pos (by grind) (neg_pos.mpr neg)
    have length : t*(-r.direction.2) = 1+r.origin.2 := div_mul_cancel₀ _ (neg_ne_zero.mpr p.moving)
    refine ⟨t, ht, ?_, .inr ?_⟩
    · rw [abs_of_neg neg, length]; grind
    · change r.origin.2+t*r.direction.2 = -1
      grind
  · have room : r.origin.2 < 1 := lt_of_le_of_ne hi (fun h => (not_lt_of_ge pos.le) (p.upperIn h))
    let t := (1-r.origin.2)/r.direction.2
    have ht : 0<t := div_pos (sub_pos.mpr room) pos
    have length : t*r.direction.2 = 1-r.origin.2 := div_mul_cancel₀ _ p.moving
    refine ⟨t, ht, ?_, .inl ?_⟩
    · rw [abs_of_pos pos, length]; grind
    · change r.origin.2+t*r.direction.2 = 1
      grind

private theorem next_drift {L : ℝ} {j : ℕ} {r : Ray} (p : InStrip L j r)
    (hL : 0 ≤ L) {u : ℝ} (hu : 0 ≤ u) (length : u*|r.direction.2| ≤ 2) :
    L*|(advance r.origin r.direction u).1| ≤ 2*((j:ℝ)+1) := by
  have inc := mul_le_mul_of_nonneg_left p.slope hu
  have bound := p.drift
  have tri := mul_le_mul_of_nonneg_left (abs_add_le r.origin.1 (u*r.direction.1)) hL
  rw [abs_mul, abs_of_nonneg hu] at tri
  change L*|r.origin.1+u*r.direction.1| ≤ _
  grind

private theorem inside_cap {L x : ℝ} {j B : ℕ} (hj : j ≤ B) (big : 4*((B:ℝ)+1)<L)
    (drift : L*|x| ≤ 2*((j:ℝ)+1)) : -(1/2:ℝ) < x ∧ x < 1/2 := by
  have hj' : (j:ℝ) ≤ B := Nat.cast_le.mpr hj
  have hb : 0 ≤ (B:ℝ) := Nat.cast_nonneg B
  have pos : 0 < L := by grind
  apply abs_lt.mp
  by_contra! h
  have scaled := mul_le_mul_of_nonneg_left h pos.le
  grind

private theorem next_cap (M : ℝ) (hM : 1<M) {B j : ℕ} {L : ℝ} {r : Ray}
    (p : InStrip L j r) (hj : j ≤ B) (big : 4*((B:ℝ)+1)<L) :
    ∃ t : ℝ, 0<t ∧ t*|r.direction.2| ≤ 2 ∧ ∃ i, Hit r (mirrors M hM i) t := by
  obtain ⟨t, ht, length, top | bottom⟩ := next_level p
  · have hb := Nat.cast_nonneg (α:=ℝ) B
    have inside := inside_cap hj big (next_drift p (by grind) ht.le length)
    exact ⟨t,ht,length,2,(hit_top_iff r t).mpr ⟨ht,top,inside.1,inside.2,p.moving⟩⟩
  · have hb := Nat.cast_nonneg (α:=ℝ) B
    have inside := inside_cap hj big (next_drift p (by grind) ht.le length)
    exact ⟨t,ht,length,3,(hit_bottom_iff r t).mpr ⟨ht,bottom,inside.1,inside.2,p.moving⟩⟩

theorem no_escape (M : ℝ) (hM : 1<M) (B : ℕ) (L : ℝ) (v : Point)
    (big : 4*((B:ℝ)+1)<L) (moving : v.2 ≠ 0) (slope : L*|v.1| ≤ |v.2|) :
    ¬ EscapesWithin (mirrors M hM) B ⟨source,v⟩ := by
  have hb := Nat.cast_nonneg (α:=ℝ) B
  have hL : 0 ≤ L := by grind
  apply no_bounded_escape_of_invariant (mirrors M hM) B (InStrip L)
  · intro j r hj p
    obtain ⟨t, _, _, i, hit⟩ := next_cap M hM p hj big
    exact ⟨i,t,hit⟩
  · intro j r i u hj p hit first
    obtain ⟨t, ht, length, k, htHit⟩ := next_cap M hM p hj.le big
    have le : u ≤ t := le_of_not_gt (fun h => first k t h htHit)
    have found := hit.1
    have mag := mul_le_mul_of_nonneg_right le (abs_nonneg r.direction.2)
    have drift := next_drift p hL found.le (mag.trans length)
    have xlim := inside_cap hj.le big drift
    have lo := p.low
    have hi := p.high
    rcases index_cases i with rfl | rfl | rfl | rfl
    · have x := ((hit_right_iff M hM r u).mp hit).2.1
      grind
    · have x := ((hit_left_iff M hM r u).mp hit).2.1
      grind
    · have y := ((hit_top_iff r u).mp hit).2.1
      have forward : 0 < r.direction.2 := by
        change r.origin.2+u*r.direction.2 = 1 at y
        by_contra! back
        have strict : r.direction.2 < 0 := lt_of_le_of_ne back p.moving
        have := mul_neg_of_pos_of_neg found strict
        grind
      have vel : reflected (mirrors M hM 2) r.direction = (r.direction.1,-r.direction.2) := reflect_top _
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · change -1 ≤ (advance _ _ _).2; rw [y]; grind
      · change (advance _ _ _).2 ≤ 1; rw [y]
      · change (advance _ _ _).2 = -1 → _; rw [y]; grind
      · intro _; change (reflected _ _).2 < 0; rw [vel]; exact neg_neg_of_pos forward
      · change (reflected _ _).2 ≠ 0; rw [vel]; exact neg_ne_zero.mpr p.moving
      · change L*|(reflected _ _).1| ≤ |(reflected _ _).2|; rw [vel]; simpa using p.slope
      · simpa [afterHit] using drift
    · have y := ((hit_bottom_iff r u).mp hit).2.1
      have forward : r.direction.2 < 0 := by
        change r.origin.2+u*r.direction.2 = -1 at y
        by_contra! back
        have strict : 0 < r.direction.2 := lt_of_le_of_ne back (Ne.symm p.moving)
        have := mul_pos found strict
        grind
      have vel : reflected (mirrors M hM 3) r.direction = (r.direction.1,-r.direction.2) := reflect_bottom _
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · change -1 ≤ (advance _ _ _).2; rw [y]
      · change (advance _ _ _).2 ≤ 1; rw [y]; grind
      · intro _; change 0 < (reflected _ _).2; rw [vel]; exact neg_pos.mpr forward
      · change (advance _ _ _).2 = 1 → _; rw [y]; grind
      · change (reflected _ _).2 ≠ 0; rw [vel]; exact neg_ne_zero.mpr p.moving
      · change L*|(reflected _ _).1| ≤ |(reflected _ _).2|; rw [vel]; simpa using p.slope
      · simpa [afterHit] using drift
  · exact ⟨by simp [source], by simp [source], by simp [source], by simp [source], moving, slope, by simp [source]⟩

end OMA.S_mo_286155.ChannelSmallSlope

/- ChannelLargeSlope -/

namespace OMA.S_mo_286155.ChannelLargeSlope

open MirrorChannel

/-- In the strip, travel toward the right is allowed up to but excluding
the right wall, and symmetrically for travel toward the left. -/
def horizontal (p v : Point) : Prop :=
  (0 < v.1 ∧ -1 ≤ p.1 ∧ p.1 < 1) ∨ (v.1 < 0 ∧ -1 < p.1 ∧ p.1 ≤ 1)

structure Guard (M L : ℝ) (k : ℕ) (r : Ray) : Prop where
  side : horizontal r.origin r.direction
  slope : |r.direction.2| ≤ L*|r.direction.1|
  margin : |r.origin.2| + 2*((k:ℝ)+1)*L < M

/-- Horizontal travel of at most W gives vertical displacement of at most W*L. -/
theorem height_bound (p v : Point) (L t W : ℝ) (hL : 0 ≤ L) (ht : 0 < t)
    (slope : |v.2| ≤ L*|v.1|) (width : t*|v.1| ≤ W) :
    |(advance p v t).2| ≤ |p.2| + W*L := by
  have h := mul_le_mul_of_nonneg_left slope ht.le
  have bound := mul_le_mul_of_nonneg_right width hL
  calc
    |(advance p v t).2| ≤ |p.2| + |t*v.2| := abs_add_le _ _
    _ = |p.2| + t*|v.2| := by rw [abs_mul, abs_of_pos ht]
    _ ≤ _ := by grind

/-- The forward wall supplies a candidate hit within the given horizontal allowance. -/
theorem wall_within (M : ℝ) (hM : 1 < M) (L W : ℝ) (hL : 0 ≤ L) {r : Ray}
    (side : horizontal r.origin r.direction) (slope : |r.direction.2| ≤ L*|r.direction.1|)
    (cap : |r.origin.2| + W*L < M)
    (right : 0 < r.direction.1 → 1-r.origin.1 ≤ W)
    (left : r.direction.1 < 0 → r.origin.1+1 ≤ W) :
    ∃ (i : Fin 4) (t : ℝ), Hit r (mirrors M hM i) t ∧ t*|r.direction.1| ≤ W := by
  have interior (t : ℝ) (ht : 0 < t) (w : t*|r.direction.1| ≤ W) :
      -M < (advance r.origin r.direction t).2 ∧ (advance r.origin r.direction t).2 < M :=
    abs_lt.mp (lt_of_le_of_lt (height_bound _ _ _ _ _ hL ht slope w) cap)
  rcases side with ⟨vx,lo,hi⟩ | ⟨vx,lo,hi⟩
  · let t := (1-r.origin.1)/r.direction.1
    have ht : 0 < t := div_pos (sub_pos.mpr hi) vx
    have e : t*r.direction.1 = 1-r.origin.1 := div_mul_cancel₀ _ (ne_of_gt vx)
    have w : t*|r.direction.1| ≤ W := by rw [abs_of_pos vx, e]; exact right vx
    obtain ⟨yl,yh⟩ := interior t ht w
    refine ⟨0,t,?_,w⟩
    rw [mirrors_zero]
    apply (hit_right_iff M hM r t).mpr
    exact ⟨ht, by dsimp [advance]; grind, yl, yh, ne_of_gt vx⟩
  · let t := (r.origin.1+1)/(-r.direction.1)
    have ht : 0 < t := div_pos (by grind) (neg_pos.mpr vx)
    have e : t*(-r.direction.1) = r.origin.1+1 := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr vx))
    have w : t*|r.direction.1| ≤ W := by rw [abs_of_neg vx, e]; exact left vx
    obtain ⟨yl,yh⟩ := interior t ht w
    refine ⟨1,t,?_,w⟩
    rw [mirrors_one]
    apply (hit_left_iff M hM r t).mpr
    exact ⟨ht, by dsimp [advance]; grind, yl, yh, ne_of_lt vx⟩

private theorem wall_candidate (M : ℝ) (hM : 1 < M) (L : ℝ) (hL : 0 ≤ L)
    {k : ℕ} {r : Ray} (g : Guard M L k r) :
    ∃ (i : Fin 4) (t : ℝ), Hit r (mirrors M hM i) t ∧ t*|r.direction.1| ≤ 2 := by
  apply wall_within M hM L 2 hL g.side g.slope
  · have e := g.margin
    have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL
    grind
  · intro pos
    rcases g.side with ⟨_,lo,hi⟩ | ⟨_,lo,hi⟩ <;> grind
  · intro neg
    rcases g.side with ⟨_,lo,hi⟩ | ⟨_,lo,hi⟩ <;> grind

private theorem from_right {p v : Point} {t : ℝ} (side : horizontal p v)
    (ht : 0 < t) (h : (advance p v t).1 = 1) :
    horizontal (advance p v t) (-v.1,v.2) := by
  have pos : 0 < v.1 := by
    rcases side with ⟨pos, _, _⟩ | ⟨neg, _, hi⟩
    · exact pos
    · have back := mul_neg_of_pos_of_neg ht neg
      dsimp [advance] at h
      grind
  right
  dsimp only [Prod.fst]
  rw [h]
  grind

private theorem from_left {p v : Point} {t : ℝ} (side : horizontal p v)
    (ht : 0 < t) (h : (advance p v t).1 = -1) :
    horizontal (advance p v t) (-v.1,v.2) := by
  have neg : v.1 < 0 := by
    rcases side with ⟨pos, lo, _⟩ | ⟨neg, _, _⟩
    · have forward := mul_pos ht pos
      dsimp [advance] at h
      grind
    · exact neg
  left
  dsimp only [Prod.fst]
  rw [h]
  grind

private theorem from_plate {p q v : Point} (side : horizontal p v)
    (lo : -(1/2:ℝ) < q.1) (hi : q.1 < (1/2:ℝ)) :
    horizontal q (v.1,-v.2) := by
  rcases side with ⟨pos,_,_⟩ | ⟨neg,_,_⟩
  · exact Or.inl ⟨pos, by grind, by grind⟩
  · exact Or.inr ⟨neg, by grind, by grind⟩

theorem after_contact (M : ℝ) (hM : 1 < M) (r : Ray) (i : Fin 4) (t : ℝ)
    (side : horizontal r.origin r.direction) (hit : Hit r (mirrors M hM i) t) :
    let next := afterHit r (mirrors M hM i) t
    horizontal next.origin next.direction ∧
      |next.direction.1| = |r.direction.1| ∧ |next.direction.2| = |r.direction.2| := by
  change horizontal (advance r.origin r.direction t) (reflected (mirrors M hM i) r.direction) ∧
    |(reflected (mirrors M hM i) r.direction).1| = |r.direction.1| ∧
    |(reflected (mirrors M hM i) r.direction).2| = |r.direction.2|
  rcases index_cases i with rfl | rfl | rfl | rfl
  · rw [mirrors_zero] at hit ⊢
    obtain ⟨ht,hx,_,_,_⟩ := (hit_right_iff M hM r t).mp hit
    rw [reflect_right]
    exact ⟨from_right side ht hx, abs_neg _, rfl⟩
  · rw [mirrors_one] at hit ⊢
    obtain ⟨ht,hx,_,_,_⟩ := (hit_left_iff M hM r t).mp hit
    rw [reflect_left]
    exact ⟨from_left side ht hx, abs_neg _, rfl⟩
  · rw [mirrors_two] at hit ⊢
    obtain ⟨_,_,lo,hi,_⟩ := (hit_top_iff r t).mp hit
    rw [reflect_top]
    exact ⟨from_plate side lo hi, rfl, abs_neg _⟩
  · rw [mirrors_three] at hit ⊢
    obtain ⟨_,_,lo,hi,_⟩ := (hit_bottom_iff r t).mp hit
    rw [reflect_bottom]
    exact ⟨from_plate side lo hi, rfl, abs_neg _⟩

/-- The same obstruction applies from any ray satisfying the strip guard. -/
theorem no_escape_of_guard (M : ℝ) (hM : 1 < M) (k : ℕ) (L : ℝ) (r : Ray)
    (hL : 0 ≤ L) (guard : Guard M L k r) : ¬ EscapesWithin (mirrors M hM) k r := by
  apply no_bounded_escape_of_descent (mirrors M hM) (Guard M L)
  · intro k r g
    obtain ⟨i,t,hit,_⟩ := wall_candidate M hM L hL g
    exact ⟨i,t,hit⟩
  · intro k r i t g hit first
    obtain ⟨j,T,wall,w⟩ := wall_candidate M hM L hL g
    have early : t ≤ T := le_of_not_gt (fun late => first j T late wall)
    have traveled := le_trans (mul_le_mul_of_nonneg_right early (abs_nonneg r.direction.1)) w
    have hb := height_bound r.origin r.direction L t 2 hL hit.1 g.slope traveled
    obtain ⟨side,ex,ey⟩ := after_contact M hM r i t g.side hit
    refine ⟨side, by rw [ex,ey]; exact g.slope, ?_⟩
    change |(advance r.origin r.direction t).2| + 2*((k:ℝ)+1)*L < M
    have old := g.margin
    simp only [Nat.cast_succ] at old
    grind
  · exact guard

/-- A ray whose ratio of vertical speed to horizontal speed is at most L
cannot escape within B bounces if each vertical wall extends past 2(B+1)L. -/
theorem no_escape (M : ℝ) (hM : 1 < M) (B : ℕ) (L : ℝ) (v : Point)
    (hL : 0 ≤ L) (nonzero : v.1 ≠ 0) (slope : |v.2| ≤ L*|v.1|)
    (height : 2*((B:ℝ)+1)*L < M) :
    ¬ EscapesWithin (mirrors M hM) B ⟨source,v⟩ := by
  apply no_escape_of_guard M hM B L _ hL
  refine ⟨?_,slope,?_⟩
  · change horizontal (0,0) v
    by_cases pos : 0 < v.1
    · exact Or.inl ⟨pos, by grind, by grind⟩
    · exact Or.inr ⟨by grind, by grind, by grind⟩
  · simpa [source] using height

end OMA.S_mo_286155.ChannelLargeSlope

/- FourRectangle -/

namespace OMA.S_mo_286155.FourRectangle

/-- Swap the roles of the coordinates to treat either kind of side uniformly. -/
private def X (sw : Bool) (p : Point) : ℝ := if sw then p.2 else p.1
private def Y (sw : Bool) (p : Point) : ℝ := if sw then p.1 else p.2
private def P (sw : Bool) (x y : ℝ) : Point := if sw then (y,x) else (x,y)
@[simp] private theorem xp (sw : Bool) (x y : ℝ) : X sw (P sw x y) = x := by cases sw <;> rfl
@[simp] private theorem yp (sw : Bool) (x y : ℝ) : Y sw (P sw x y) = y := by cases sw <;> rfl
private theorem p_ext {sw : Bool} {p q : Point} (hx : X sw p = X sw q)
    (hy : Y sw p = Y sw q) : p = q := by
  cases sw
  · exact Prod.ext hx hy
  · exact Prod.ext hy hx
@[simp] private theorem xa (s : Bool) (p v : Point) (t : ℝ) :
    X s (advance p v t) = X s p+t*X s v := by cases s <;> rfl
@[simp] private theorem ya (s : Bool) (p v : Point) (t : ℝ) :
    Y s (advance p v t) = Y s p+t*Y s v := by cases s <;> rfl
@[simp] private theorem xt (s : Bool) (m : Mirror) :
    X s m.tangent = X s m.endPoint-X s m.startPoint := by cases s <;> rfl
@[simp] private theorem yt (s : Bool) (m : Mirror) :
    Y s m.tangent = Y s m.endPoint-Y s m.startPoint := by cases s <;> rfl

private def wall (s : Bool) (m : Mirror) (x : ℝ) : Prop :=
  X s m.startPoint=x ∧ X s m.endPoint=x

private def ceiling (s : Bool) (m : Mirror) (y : ℝ) : Prop :=
  Y s m.startPoint=y ∧ Y s m.endPoint=y

private theorem hitWall {s : Bool} {r : Ray} {m : Mirror} {x t : ℝ}
    (w : wall s m x) (h : Hit r m t) : X s (advance r.origin r.direction t) = x := by
  obtain ⟨u,_,_,meet⟩ := h.2.1
  rw [meet, xa, xt, w.1, w.2]; simp

private theorem hitCeiling {s : Bool} {r : Ray} {m : Mirror} {y t : ℝ}
    (w : ceiling s m y) (h : Hit r m t) : Y s (advance r.origin r.direction t) = y := by
  obtain ⟨u,_,_,meet⟩ := h.2.1
  rw [meet, ya, yt, w.1, w.2]; simp

private theorem reflectWall {s : Bool} {m : Mirror} {x : ℝ} (w : wall s m x)
    (a b : ℝ) : reflected m (P s a b) = P s (-a) b := by
  have zx : X s m.tangent = 0 := by rw [xt, w.1, w.2, sub_self]
  have nz : Y s m.tangent ≠ 0 := by
    intro h
    rw [yt, sub_eq_zero] at h
    exact m.nondegenerate (p_ext (w.1.trans w.2.symm) h.symm)
  let e := Y s m.tangent
  have ne : e*e ≠ 0 := mul_ne_zero nz nz
  have hg := div_mul_cancel₀ (2*(b*e)) ne
  have coeff : (2*(b*e)/(e*e))*e = 2*b := by
    apply mul_right_cancel₀ nz
    change (2*(b*e)/(e*e))*e*e=2*b*e
    rw [mul_assoc, hg]; grind
  cases s
  · change m.tangent.1 = 0 at zx
    change (2*(b*m.tangent.2)/(m.tangent.2*m.tangent.2))*m.tangent.2 = _ at coeff
    apply Prod.ext <;> (simp [reflected, P, dot, zx, coeff] <;> grind)
  · change m.tangent.2 = 0 at zx
    change (2*(b*m.tangent.1)/(m.tangent.1*m.tangent.1))*m.tangent.1 = _ at coeff
    apply Prod.ext <;> (simp [reflected, P, dot, zx, coeff] <;> grind)

private theorem finiteBound {n : ℕ} (f : Fin n → ℝ) : ∃ B, ∀ i, f i ≤ B := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih (fun i => f i.succ)
    exact ⟨max b (f 0), Fin.cases (le_max_right _ _) (fun i => (hb i).trans (le_max_left _ _))⟩

private theorem hitBelow {n : ℕ} (ms : Fin n → Mirror) (s : Bool) :
    ∃ B : ℝ, ∀ {r : Ray} {t : ℝ} {i : Fin n}, Hit r (ms i) t →
      Y s (advance r.origin r.direction t) ≤ B := by
  obtain ⟨B,hB⟩ := finiteBound fun i => max (Y s (ms i).startPoint) (Y s (ms i).endPoint)
  refine ⟨B,?_⟩
  intro r t i h
  obtain ⟨u,hu,hu',meet⟩ := h.2.1
  rw [meet, ya, yt]
  let a := Y s (ms i).startPoint
  let b := Y s (ms i).endPoint
  change a+u*(b-a) ≤ B
  have ha : a ≤ B := (le_max_left _ _).trans (hB i)
  have hb : b ≤ B := (le_max_right _ _).trans (hB i)
  by_cases hab : a ≤ b
  · have := mul_le_mul_of_nonneg_right hu'.le (sub_nonneg.mpr hab)
    grind
  · have := mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr (le_of_not_ge hab))
    grind

/-- In the outward strip, only the next supporting line can return a
transverse hit. One round across the strip gains a fixed positive height. -/
private theorem strip {n : ℕ} (ms : Fin n → Mirror) (s : Bool)
    (W W' H y d v T : ℝ) (hT : 0 < T) (hv : 0 < v) (nd : d ≠ 0)
    (across : W+T*d=W') (hy : H ≤ y)
    (cover : ∀ i, wall s (ms i) W ∨ wall s (ms i) W' ∨
      ∃ h, h≤H ∧ ceiling s (ms i) h) :
    Escapes ms ⟨P s W y, P s d v⟩ := by
  obtain ⟨B,hB⟩ := hitBelow ms s
  have gain := mul_pos hT hv
  obtain ⟨N,hN⟩ := exists_nat_gt ((B-y)/(T*v))
  have high := (div_lt_iff₀ gain).mp hN
  have bound : B < y + (N:ℝ)*(T*v) := by grind
  clear hN high
  induction N generalizing W W' y d with
  | zero =>
    simp at bound
    apply Escapes.free
    · intro h; have hy' := congrArg (Y s) h
      have z : Y s (0,0) = 0 := by cases s <;> rfl
      rw [yp,z] at hy'; grind
    · intro i t hit
      have hb := hB hit
      change Y s (advance (P s W y) (P s d v) t) ≤ B at hb
      simp at hb
      have := mul_pos hit.1 hv
      grind
  | succ k ih =>
    let r : Ray := ⟨P s W y, P s d v⟩
    have only {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t) : t=T ∧ wall s (ms i) W' := by
      rcases cover i with w|w|⟨h,hh,w⟩
      · have hh := hitWall w hit
        change X s (advance (P s W y) (P s d v) t) = W at hh
        simp at hh
        have := mul_ne_zero hit.1.ne' nd
        grind
      · have hh := hitWall w hit
        change X s (advance (P s W y) (P s d v) t) = W' at hh
        simp at hh
        have eq : (t-T)*d=0 := by grind
        exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right nd),w⟩
      · have hhit := hitCeiling w hit
        change Y s (advance (P s W y) (P s d v) t) = h at hhit
        simp at hhit
        have := mul_pos hit.1 hv
        grind
    by_cases meet : ∃ i, Hit r (ms i) T
    · obtain ⟨i,hit⟩ := meet
      apply Escapes.bounce r i T hit (fun j u small hu => (ne_of_lt small) (only hu).1)
      change Escapes ms ⟨advance (P s W y) (P s d v) T,reflected (ms i) (P s d v)⟩
      have endpt : advance (P s W y) (P s d v) T = P s W' (y+T*v) :=
        p_ext (sw:=s) (by simpa using across) (by simp)
      rw [endpt, reflectWall (only hit).2]
      apply ih (W:=W') (W':=W) (y:=y+T*v) (d:=-d)
      · exact neg_ne_zero.mpr nd
      · grind
      · grind
      · intro j; rcases cover j with w|w|other
        · exact .inr (.inl w)
        · exact .inl w
        · exact .inr (.inr other)
      · rw [Nat.cast_succ] at bound
        grind
    · refine Escapes.free r ?_ ?_
      · intro h
        have z : Y s (0,0) = 0 := by cases s <;> rfl
        have he : Y s (P s d v) = Y s (0,0) := congrArg (Y s) h
        rw [yp,z] at he; grind
      · intro i t hit
        exact meet ⟨i,(only hit).1 ▸ hit⟩

/-- Every mirror lies on one of the four infinite side lines. Mirrors may
extend beyond the corners and may be subdivided arbitrarily. -/
def onRectangle (m : Mirror) (left right bottom top : ℝ) : Prop :=
  (m.startPoint.1=left ∧ m.endPoint.1=left) ∨
  (m.startPoint.1=right ∧ m.endPoint.1=right) ∨
  (m.startPoint.2=bottom ∧ m.endPoint.2=bottom) ∨
  (m.startPoint.2=top ∧ m.endPoint.2=top)

/-- Aim at the upper-right corner. An initial reflection starts a zigzag
in a strip whose successive crossing points gain a fixed height. -/
theorem interior {n : ℕ} (ms : Fin n → Mirror)
    (left right bottom top : ℝ) (source : Point)
    (xl : left < source.1) (xr : source.1 < right)
    (yb : bottom < source.2) (yt : source.2 < top)
    (cover : ∀ i, onRectangle (ms i) left right bottom top) :
    ∃ v : Point, v ≠ (0,0) ∧ Escapes ms ⟨source,v⟩ := by
  let a := right-source.1
  let b := top-source.2
  let r : Ray := ⟨source,(a,b)⟩
  have ha : 0<a := sub_pos.mpr xr
  have hb : 0<b := sub_pos.mpr yt
  have ax : source.1+a=right := by dsimp [a]; grind
  have by' : source.2+b=top := by dsimp [b]; grind
  have aim : advance r.origin r.direction 1 = (right,top) := by
    apply Prod.ext <;> simpa [advance,r] using (by first | exact ax | exact by')
  have moving : r.direction ≠ (0,0) := fun h => ha.ne' (congrArg Prod.fst h)
  refine ⟨r.direction,moving,?_⟩
  change Escapes ms r
  have only {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t) :
      t=1 ∧ (wall false (ms i) right ∨ wall true (ms i) top) := by
    rcases cover i with w|w|w|w
    · have hh := hitWall (s:=false) w hit
      change source.1+t*a=left at hh
      have := mul_pos hit.1 ha
      grind
    · have hh := hitWall (s:=false) w hit
      change source.1+t*a=right at hh
      have prod : (t-1)*a=0 := by grind
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right ha.ne'), .inl w⟩
    · have hh := hitWall (s:=true) w hit
      change source.2+t*b=bottom at hh
      have := mul_pos hit.1 hb
      grind
    · have hh := hitWall (s:=true) w hit
      change source.2+t*b=top at hh
      have prod : (t-1)*b=0 := by grind
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right hb.ne'), .inr w⟩
  by_cases meet : ∃ i, Hit r (ms i) 1
  · obtain ⟨i,hit⟩ := meet
    apply Escapes.bounce r i 1 hit (fun j t early h => (ne_of_lt early) (only h).1)
    rw [aim]
    rcases (only hit).2 with w|w
    · change Escapes ms ⟨P false right top, reflected (ms i) (P false a b)⟩
      rw [reflectWall w]
      let T := (right-left)/a
      have ht : 0<T := div_pos (sub_pos.mpr (xl.trans xr)) ha
      have tt : T*a=right-left := div_mul_cancel₀ _ ha.ne'
      apply strip ms false right left top top (-a) b T ht hb (neg_ne_zero.mpr ha.ne')
      · grind
      · exact le_refl _
      · intro j; rcases cover j with w|w|w|w
        · exact .inr (.inl w)
        · exact .inl w
        · exact .inr (.inr ⟨bottom,(yb.trans yt).le,w⟩)
        · exact .inr (.inr ⟨top,le_refl _, w⟩)
    · change Escapes ms ⟨P true top right, reflected (ms i) (P true b a)⟩
      rw [reflectWall w]
      let T := (top-bottom)/b
      have ht : 0<T := div_pos (sub_pos.mpr (yb.trans yt)) hb
      have tt : T*b=top-bottom := div_mul_cancel₀ _ hb.ne'
      apply strip ms true top bottom right right (-b) a T ht ha (neg_ne_zero.mpr hb.ne')
      · grind
      · exact le_refl _
      · intro j; rcases cover j with w|w|w|w
        · exact .inr (.inr ⟨left,(xl.trans xr).le,w⟩)
        · exact .inr (.inr ⟨right,le_refl _,w⟩)
        · exact .inr (.inl w)
        · exact .inl w
  · refine Escapes.free r moving ?_
    intro i t hit
    exact meet ⟨i,(only hit).1 ▸ hit⟩

private theorem exteriorStrip {n : ℕ} (ms : Fin n → Mirror) (sw : Bool)
    (source : Point) (l r : ℝ) (lr : l ≤ r)
    (outside : X sw source ≤ l ∨ r ≤ X sw source)
    (cover : ∀ i, wall sw (ms i) l ∨ wall sw (ms i) r ∨ ∃ h, ceiling sw (ms i) h) :
    ∃ v : Point, v ≠ (0,0) ∧ Escapes ms ⟨source,v⟩ := by
  obtain ⟨d,nonzero,clear⟩ : ∃ d : ℝ, d ≠ 0 ∧ ∀ t : ℝ, 0 < t →
      X sw source+t*d ≠ l ∧ X sw source+t*d ≠ r := by
    rcases outside with h|h
    · exact ⟨-1, by grind, fun t ht => by grind⟩
    · exact ⟨1, one_ne_zero, fun t ht => by grind⟩
  have moving : P sw d 0 ≠ (0,0) := by
    intro h
    have z : X sw (0,0) = 0 := by cases sw <;> rfl
    exact nonzero (by simpa only [xp,z] using congrArg (X sw) h)
  refine ⟨P sw d 0,moving,Escapes.free _ moving ?_⟩
  intro i t hit
  rcases cover i with w|w|⟨h,w⟩
  · have hx := hitWall w hit
    change X sw (advance source (P sw d 0) t) = l at hx
    exact (clear t hit.1).1 (by simpa using hx)
  · have hx := hitWall w hit
    change X sw (advance source (P sw d 0) t) = r at hx
    exact (clear t hit.1).2 (by simpa using hx)
  · have zero : Y sw (ms i).tangent=0 := by rw [yt,w.1,w.2,sub_self]
    apply hit.2.2
    cases sw
    · change (ms i).tangent.2=0 at zero
      change d*(ms i).tangent.2=0*(ms i).tangent.1
      simp [zero]
    · change (ms i).tangent.1=0 at zero
      change 0*(ms i).tangent.2=d*(ms i).tangent.1
      simp [zero]

/-- Any finite collection of mirrors supported on the four extended sides
of an axis-aligned rectangle admits an escaping ray from every source. -/
theorem rectangle_escape {n : ℕ}
    (ms : Fin n → Mirror) (left right bottom top : ℝ) (source : Point)
    (width : left<right) (height : bottom<top)
    (cover : ∀ i, onRectangle (ms i) left right bottom top) :
    ∃ v : Point, v ≠ (0,0) ∧ Escapes ms ⟨source,v⟩ := by
  by_cases hx : left < source.1 ∧ source.1 < right
  · by_cases hy : bottom < source.2 ∧ source.2 < top
    · exact interior ms _ _ _ _ source hx.1 hx.2 hy.1 hy.2 cover
    · apply exteriorStrip ms true source bottom top height.le
      · change source.2≤bottom ∨ top≤source.2; grind
      · intro i; rcases cover i with w|w|w|w
        · exact .inr (.inr ⟨left,w⟩)
        · exact .inr (.inr ⟨right,w⟩)
        · exact .inl w
        · exact .inr (.inl w)
  · apply exteriorStrip ms false source left right width.le
    · change source.1≤left ∨ right≤source.1; grind
    · intro i; rcases cover i with w|w|w|w
      · exact .inl w
      · exact .inr (.inl w)
      · exact .inr (.inr ⟨bottom,w⟩)
      · exact .inr (.inr ⟨top,w⟩)

end OMA.S_mo_286155.FourRectangle

/- ChannelEscape -/

namespace OMA.S_mo_286155.MirrorChannel

/-- Bounded vertical walls and horizontal center plates all lie on the
four extended side lines of the unit square. -/
theorem finite_center_escape (M : ℝ) (hM : 1 < M) :
    ∃ v : Point, v ≠ (0,0) ∧ Escapes (mirrors M hM) ⟨source,v⟩ := by
  apply FourRectangle.rectangle_escape (mirrors M hM) (-1) 1 (-1) 1 source
    (by grind) (by grind)
  intro i
  rcases index_cases i with rfl | rfl | rfl | rfl
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
  · exact .inr (.inr (.inl ⟨rfl,rfl⟩))

end OMA.S_mo_286155.MirrorChannel

/- UnboundedChannel -/

namespace OMA.S_mo_286155.MirrorChannel

/-- A height sufficient to rule out every escape using at most B reflections.
This convenient quadratic choice does not optimize the dimensions. -/
noncomputable def tallHeight (B : ℕ) : ℝ :=
  2*((B:ℝ)+1)*(4*((B:ℝ)+1)+1)+2

theorem tallHeight_gt_one (B : ℕ) : 1 < tallHeight B := by
  have nonnegative := Nat.cast_nonneg (α:=ℝ) B
  have width : 0 ≤ 4*((B:ℝ)+1)+1 := by grind
  have := mul_nonneg (by grind : 0 ≤ 2*((B:ℝ)+1)) width
  dsimp [tallHeight]
  grind

/-- Every emission direction fails to escape within the specified budget.
With small horizontal speed the ray keeps bouncing between the two caps.
Otherwise the long walls intercept it before it can get high enough to exit. -/
theorem tall_channel_excludes (B : ℕ) (v : Point) (moving : v ≠ (0,0)) :
    ¬ EscapesWithin (mirrors (tallHeight B) (tallHeight_gt_one B)) B ⟨source,v⟩ := by
  let L : ℝ := 4*((B:ℝ)+1)+1
  have nonnegative := Nat.cast_nonneg (α:=ℝ) B
  have big : 4*((B:ℝ)+1) < L := by dsimp [L]; grind
  have pos : 0<L := by grind
  by_cases large : |v.2| ≤ L*|v.1|
  · have vx : v.1 ≠ 0 := by
      intro h
      rw [h,abs_zero,mul_zero] at large
      exact moving (Prod.ext h (abs_nonpos_iff.mp large))
    exact ChannelLargeSlope.no_escape _ (tallHeight_gt_one B) B L v pos.le vx large
      (by dsimp [L,tallHeight]; grind)
  · have small := lt_of_not_ge large
    have vy : v.2 ≠ 0 := by
      intro h
      rw [h,abs_zero] at small
      exact (not_lt_of_ge (mul_nonneg pos.le (abs_nonneg _))) small
    exact ChannelSmallSlope.no_escape _ (tallHeight_gt_one B) B L v big vy small.le

/-- No bound depending only on the number of mirrors can guarantee that an
escaping direction is detected within that many reflections, even among valid
four-mirror arrangements which definitely admit a finite escape. -/
theorem arbitrarily_many_required (B : ℕ) :
    ∃ (m : Fin 4 → Mirror) (p : Point),
      (∀ i j, i ≠ j → Disjoint (m i).closedSegment (m j).closedSegment) ∧
      (∀ i, p ∉ (m i).closedSegment) ∧
      (∃ v : Point, v ≠ (0,0) ∧ Escapes m ⟨p,v⟩) ∧
      (∀ v : Point, v ≠ (0,0) → ¬ EscapesWithin m B ⟨p,v⟩) :=
  ⟨mirrors _ (tallHeight_gt_one B), source,
   mirror_closures_disjoint _ _, source_exterior _ _,
   finite_center_escape _ _, tall_channel_excludes B⟩

end OMA.S_mo_286155.MirrorChannel

/- PaddedChannel -/

namespace OMA.S_mo_286155.PaddedChannel

/-- A unit segment at height one. Consecutive added segments have a gap of two. -/
def extra (a : ℕ) : Mirror where
  startPoint := (3+3*(a:ℝ),1)
  endPoint := (4+3*(a:ℝ),1)
  nondegenerate := by
    intro eq
    have h : 3 + 3*(a:ℝ) = 4 + 3*(a:ℝ) := congrArg Prod.fst eq
    grind

def embed (k : ℕ) (i : Fin 4) : Fin (4+k) := Fin.castAdd k i

noncomputable def mirrors (M : ℝ) (hM : 1<M) (k : ℕ) (i : Fin (4+k)) : Mirror :=
  if h : i.val < 4 then MirrorChannel.mirrors M hM ⟨i.val,h⟩ else extra (i.val-4)

theorem mirrors_embed (M : ℝ) (hM : 1<M) (k : ℕ) (i : Fin 4) :
    mirrors M hM k (embed k i) = MirrorChannel.mirrors M hM i := by
  simp [mirrors, embed, i.isLt]

private theorem extra_bounds (a : ℕ) (p : Point) (h : p ∈ (extra a).closedSegment) :
    3+3*(a:ℝ) ≤ p.1 ∧ p.1 ≤ 4+3*(a:ℝ) := by
  obtain ⟨t,lo,hi,rfl⟩ := h
  dsimp [extra, Mirror.tangent, advance]
  grind

private theorem channel_closed_left (M : ℝ) (hM : 1<M) (i : Fin 4) (p : Point)
    (h : p ∈ (MirrorChannel.mirrors M hM i).closedSegment) : p.1 ≤ 1 := by
  obtain ⟨t,lo,hi,rfl⟩ := h
  rcases MirrorChannel.index_cases i with rfl | rfl | rfl | rfl <;>
    dsimp [MirrorChannel.mirrors, MirrorChannel.rightWall, MirrorChannel.leftWall,
      MirrorChannel.verticalWall, MirrorChannel.topPlate, MirrorChannel.bottomPlate,
      MirrorChannel.plate, Mirror.tangent, advance] <;> grind

private theorem closed_of_open (m : Mirror) {p : Point} (h : p ∈ m.reflectingSegment) :
    p ∈ m.closedSegment := by
  obtain ⟨s,lo,hi,eq⟩ := h
  exact ⟨s,lo.le,hi.le,eq⟩

theorem channel_left (M : ℝ) (hM : 1<M) (i : Fin 4) (p : Point)
    (h : p ∈ (MirrorChannel.mirrors M hM i).reflectingSegment) : p.1 ≤ 1 :=
  channel_closed_left M hM i p (closed_of_open _ h)

private theorem extra_right (a : ℕ) (p : Point) (h : p ∈ (extra a).closedSegment) :
    1 < p.1 := by
  have lo := (extra_bounds a p h).1
  have pos := Nat.cast_nonneg (α := ℝ) a
  grind

theorem old_or_right (M : ℝ) (hM : 1<M) (k : ℕ) (j : Fin (4+k)) :
    (∃ i : Fin 4, mirrors M hM k j = MirrorChannel.mirrors M hM i) ∨
    ∀ p ∈ (mirrors M hM k j).reflectingSegment, 1 < p.1 := by
  by_cases h : j.val < 4
  · exact .inl ⟨⟨j.val,h⟩,dif_pos h⟩
  · right
    rw [mirrors,dif_neg h]
    exact fun p hp => extra_right _ p (closed_of_open _ hp)

private theorem old_extra_disjoint (M : ℝ) (hM : 1<M) (i : Fin 4) (a : ℕ) :
    Disjoint (MirrorChannel.mirrors M hM i).closedSegment (extra a).closedSegment := by
  apply Set.disjoint_left.mpr
  intro p old added
  exact (not_lt_of_ge (channel_closed_left M hM i p old)) (extra_right a p added)

private theorem extra_disjoint (a b : ℕ) (different : a ≠ b) :
    Disjoint (extra a).closedSegment (extra b).closedSegment := by
  have gap (i j : ℕ) (ordered : i < j) : 4+3*(i:ℝ) < 3+3*(j:ℝ) := by
    have step : ((i+1 : ℕ) : ℝ) ≤ (j:ℝ) := Nat.cast_le.mpr ordered
    rw [Nat.cast_add, Nat.cast_one] at step
    grind
  apply Set.disjoint_left.mpr
  intro p pA pB
  have boundsA := extra_bounds a p pA
  have boundsB := extra_bounds b p pB
  rcases lt_or_gt_of_ne different with h | h
  · have := gap a b h
    grind
  · have := gap b a h
    grind

theorem mirror_closures_disjoint (M : ℝ) (hM : 1<M) (k : ℕ) (i j : Fin (4+k))
    (different : i ≠ j) : Disjoint (mirrors M hM k i).closedSegment (mirrors M hM k j).closedSegment := by
  have ne : i.val ≠ j.val := fun h => different (Fin.ext h)
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
  · simpa [mirrors,hi,hj] using MirrorChannel.mirror_closures_disjoint M hM
      ⟨i.val,hi⟩ ⟨j.val,hj⟩ (fun h => ne (congrArg (fun t : Fin 4 => t.val) h))
  · simpa [mirrors,hi,hj] using old_extra_disjoint M hM ⟨i.val,hi⟩ (j.val-4)
  · simpa [mirrors,hi,hj] using (old_extra_disjoint M hM ⟨j.val,hj⟩ (i.val-4)).symm
  · simpa [mirrors,hi,hj] using extra_disjoint (i.val-4) (j.val-4) (by omega)

theorem source_exterior (M : ℝ) (hM : 1<M) (k : ℕ) (i : Fin (4+k)) :
    MirrorChannel.source ∉ (mirrors M hM k i).closedSegment := by
  by_cases h : i.val < 4
  · simpa [mirrors,h] using MirrorChannel.source_exterior M hM ⟨i.val,h⟩
  · rw [mirrors,dif_neg h]
    intro h'
    have bad := extra_right _ _ h'
    change (1:ℝ)<0 at bad
    grind

theorem on_rectangle (M : ℝ) (hM : 1<M) (k : ℕ) (j : Fin (4+k)) :
    FourRectangle.onRectangle (mirrors M hM k j) (-1) 1 (-1) 1 := by
  by_cases h : j.val < 4
  · rw [mirrors,dif_pos h]
    have old (i : Fin 4) : FourRectangle.onRectangle (MirrorChannel.mirrors M hM i) (-1) 1 (-1) 1 := by
      rcases MirrorChannel.index_cases i with rfl | rfl | rfl | rfl
      · exact .inr (.inl ⟨rfl,rfl⟩)
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
      · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
    exact old _
  · rw [mirrors,dif_neg h]
    exact .inr (.inr (.inr ⟨rfl,rfl⟩))

theorem escape (M : ℝ) (hM : 1<M) (k : ℕ) :
    ∃ v : Point, v ≠ (0,0) ∧ Escapes (mirrors M hM k) ⟨MirrorChannel.source,v⟩ :=
  FourRectangle.rectangle_escape _ (-1) 1 (-1) 1 _ (by grind) (by grind) (on_rectangle M hM k)

end OMA.S_mo_286155.PaddedChannel

/- HalfplaneExtension -/

namespace OMA.S_mo_286155.HalfplaneExtension

private theorem dot_advance (N p v : Point) (t : ℝ) :
    dot N (advance p v t) = dot N p + t*dot N v := by
  dsimp [dot, advance]; grind

/-- Add any number of mirrors beyond a separating line. A bounded escape
from the enlarged arrangement yields an escape with the same budget in the
original arrangement. At the first added mirror the incoming ray has
already crossed the separating line going out, so its straight continuation
is clear of every original mirror. -/
theorem transfer {n m : ℕ} (old : Fin n → Mirror) (new : Fin m → Mirror)
    (N : Point) (c : ℝ)
    (includeOld : ∀ i, ∃ j, new j = old i)
    (oldInside : ∀ i p, p ∈ (old i).reflectingSegment → dot N p ≤ c)
    (which : ∀ j, (∃ i, new j = old i) ∨
      ∀ p, p ∈ (new j).reflectingSegment → c < dot N p)
    {k : ℕ} {r : Ray} (path : EscapesWithin new k r) (start : dot N r.origin ≤ c) :
    EscapesWithin old k r := by
  have transfer_clear (r : Ray) (t : ℝ) (clear : ∀ j, ¬ Hit r (new j) t) :
      ∀ i, ¬ Hit r (old i) t := by
    intro i
    obtain ⟨j, ident⟩ := includeOld i
    simpa only [ident] using clear j
  induction path with
  | free k r move clear =>
    exact .free _ _ move (fun i t => transfer_clear r t (fun j => clear j t) i)
  | bounce k r j t hit first tail ih =>
    have oldFirst : ∀ i u, u<t → ¬ Hit r (old i) u :=
      fun i u h => transfer_clear r u (fun l => first l u h) i
    rcases which j with ⟨i,ident⟩ | beyond
    · have oldHit : Hit r (old i) t := ident ▸ hit
      have nextInside := oldInside i _ oldHit.2.1
      exact .bounce _ _ i t oldHit oldFirst (ident ▸ ih nextInside)
    · have outside := beyond _ hit.2.1
      rw [dot_advance] at outside
      have speed : 0 < dot N r.direction := by
        by_contra! hz
        have := mul_nonpos_of_nonneg_of_nonpos hit.1.le hz
        grind
      have moving : r.direction ≠ (0,0) := by
        intro zero
        rw [zero] at speed
        simp [dot] at speed
      refine .free _ _ moving ?_
      intro i u hu
      by_cases before : u<t
      · exact oldFirst i u before hu
      · have inside := oldInside i _ hu.2.1
        rw [dot_advance] at inside
        have := mul_le_mul_of_nonneg_right (le_of_not_gt before) speed.le
        grind

end OMA.S_mo_286155.HalfplaneExtension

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

/- CircuitChart -/

namespace OMA.S_mo_286155.ThreeLine

noncomputable def det (p q : Point) : ℝ := p.1*q.2-p.2*q.1

noncomputable def height (A : Point) (a : ℝ) (x : Point) : ℝ := a + det x A

/-- Vertices opposite A, B and C, in displacement coordinates centered on the source. -/
structure BaryChart (A B C : Point) (a b c : ℝ) where
  x : Point
  y : Point
  z : Point
  wx : ℝ
  wy : ℝ
  wz : ℝ
  wx_pos : 0 < wx
  wy_pos : 0 < wy
  wz_pos : 0 < wz
  weight_sum : wx + wy + wz = 1
  balance_x : wx*x.1 + wy*y.1 + wz*z.1 = 0
  balance_y : wx*x.2 + wy*y.2 + wz*z.2 = 0
  xA : 0 < height A a x
  xB : height B b x = 0
  xC : height C c x = 0
  yA : height A a y = 0
  yB : 0 < height B b y
  yC : height C c y = 0
  zA : height A a z = 0
  zB : height B b z = 0
  zC : 0 < height C c z
  independent : det (y.1-x.1, y.2-x.2) (z.1-x.1, z.2-x.2) ≠ 0

private noncomputable def crossing (B C : Point) (b c : ℝ) : Point :=
  ((b*C.1-c*B.1)/det B C, (b*C.2-c*B.2)/det B C)

private theorem crossing_coords (B C : Point) (b c : ℝ) (hne : det B C ≠ 0) :
    (crossing B C b c).1 * det B C = b*C.1-c*B.1 ∧
    (crossing B C b c).2 * det B C = b*C.2-c*B.2 :=
  ⟨div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne⟩

private theorem crossing_heights (A B C : Point) (a b c : ℝ) (x : Point)
    (hne : det B C ≠ 0)
    (hx : x.1 * det B C = b*C.1-c*B.1 ∧ x.2 * det B C = b*C.2-c*B.2) :
    height B b x = 0 ∧ height C c x = 0 ∧
    height A a x * det B C = det B C*a + det C A*b + det A B*c := by
  have scaled (L : Point) (h : ℝ) :
      height L h x * det B C = h * det B C + (b*C.1-c*B.1)*L.2 - (b*C.2-c*B.2)*L.1 := by
    calc
      _ = h * det B C + (x.1 * det B C)*L.2 - (x.2 * det B C)*L.1 := by
        dsimp only [height, det]
        grind
      _ = _ := by rw [hx.1, hx.2]
  constructor
  · apply mul_right_cancel₀ hne
    rw [scaled, zero_mul]
    dsimp [det]
    grind
  constructor
  · apply mul_right_cancel₀ hne
    rw [scaled, zero_mul]
    dsimp [det]
    grind
  · rw [scaled]
    dsimp [det]
    grind

private theorem independent_of_heights (B C x y z : Point) (b c : ℝ)
    (xb : height B b x = 0) (xc : height C c x = 0)
    (yb : 0 < height B b y) (yc : height C c y = 0)
    (zb : height B b z = 0) (zc : 0 < height C c z) :
    det (y.1-x.1, y.2-x.2) (z.1-x.1, z.2-x.2) ≠ 0 := by
  have identity :
      det (y.1-x.1, y.2-x.2) (z.1-x.1, z.2-x.2) * det B C =
      (height B b y - height B b x)*(height C c z - height C c x) -
      (height C c y - height C c x)*(height B b z - height B b x) := by
    dsimp [height, det]
    grind
  rw [xb, xc, yc, zb] at identity
  intro hz
  rw [hz] at identity
  have positive := mul_pos yb zc
  grind

private theorem cofactor_signs (i j k a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (signs : (0 < i ∧ 0 < j ∧ 0 < k) ∨ (i < 0 ∧ j < 0 ∧ k < 0)) :
    let D := i*a+j*b+k*c
    i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ D ≠ 0 ∧
      0 < D/i ∧ 0 < D/j ∧ 0 < D/k ∧ 0 < (i*a)/D ∧ 0 < (j*b)/D ∧ 0 < (k*c)/D := by
  dsimp only
  rcases signs with ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩
  · have ia := mul_pos hi ha
    have jb := mul_pos hj hb
    have kc := mul_pos hk hc
    have positive := add_pos (add_pos ia jb) kc
    exact ⟨hi.ne',hj.ne',hk.ne',positive.ne',div_pos positive hi,div_pos positive hj,
      div_pos positive hk, div_pos ia positive, div_pos jb positive, div_pos kc positive⟩
  · have ia := mul_neg_of_neg_of_pos hi ha
    have jb := mul_neg_of_neg_of_pos hj hb
    have kc := mul_neg_of_neg_of_pos hk hc
    have negative := add_neg (add_neg ia jb) kc
    exact ⟨hi.ne,hj.ne,hk.ne,negative.ne,div_pos_of_neg_of_neg negative hi,
      div_pos_of_neg_of_neg negative hj, div_pos_of_neg_of_neg negative hk,
      div_pos_of_neg_of_neg ia negative, div_pos_of_neg_of_neg jb negative,
      div_pos_of_neg_of_neg kc negative⟩

private theorem coordinate_balance {wx wy wz D i j k a b c : ℝ} (hd : D ≠ 0)
    (h1 : wx*D = i*a) (h2 : wy*D = j*b) (h3 : wz*D = k*c)
    (u v w X Y Z : ℝ) (hX : X*i = b*w-c*v) (hY : Y*j = c*u-a*w) (hZ : Z*k = a*v-b*u) :
    wx*X + wy*Y + wz*Z = 0 := by
  apply mul_right_cancel₀ hd
  calc
    _ = (wx*D)*X + (wy*D)*Y + (wz*D)*Z := by grind
    _ = a*(X*i) + b*(Y*j) + c*(Z*k) := by rw [h1,h2,h3]; grind
    _ = 0*D := by rw [hX,hY,hZ]; grind

/-- If the three oriented directions form a strict circuit, their supporting
lines bound a triangle containing the origin strictly in its interior. -/
theorem circuit_chart (A B C : Point) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (signs : (0 < det B C ∧ 0 < det C A ∧ 0 < det A B) ∨
      (det B C < 0 ∧ det C A < 0 ∧ det A B < 0)) : Nonempty (BaryChart A B C a b c) := by
  let i := det B C
  let j := det C A
  let k := det A B
  let D := i*a+j*b+k*c
  obtain ⟨hi,hj,hk,hd,di,dj,dk,hw,hv,hu⟩ := cofactor_signs i j k a b c ha hb hc signs
  let x := crossing B C b c
  let y := crossing C A c a
  let z := crossing A B a b
  have hx := crossing_coords B C b c hi
  have hy := crossing_coords C A c a hj
  have hz := crossing_coords A B a b hk
  obtain ⟨xB,xC,p₀⟩ := crossing_heights A B C a b c x hi hx
  obtain ⟨yC,yA,p₁⟩ := crossing_heights B C A b c a y hj hy
  obtain ⟨zA,zB,p₂⟩ := crossing_heights C A B c a b z hk hz
  change height A a x * i = D at p₀
  change height B b y * j = j*b+k*c+i*a at p₁
  change height C c z * k = k*c+i*a+j*b at p₂
  have xA : 0 < height A a x := by
    have eq : height A a x = D/i :=
      mul_right_cancel₀ hi (p₀.trans (div_mul_cancel₀ _ hi).symm)
    exact eq ▸ di
  have yB : 0 < height B b y := by
    have eq : height B b y = D/j := by
      apply mul_right_cancel₀ hj
      rw [p₁, div_mul_cancel₀ _ hj]
      dsimp only [D]
      grind
    exact eq ▸ dj
  have zC : 0 < height C c z := by
    have eq : height C c z = D/k := by
      apply mul_right_cancel₀ hk
      rw [p₂, div_mul_cancel₀ _ hk]
      dsimp only [D]
      grind
    exact eq ▸ dk
  let wx := (i*a)/D
  let wy := (j*b)/D
  let wz := (k*c)/D
  have wxD : wx*D = i*a := div_mul_cancel₀ _ hd
  have wyD : wy*D = j*b := div_mul_cancel₀ _ hd
  have wzD : wz*D = k*c := div_mul_cancel₀ _ hd
  have weight_sum : wx+wy+wz=1 := by
    apply mul_right_cancel₀ hd
    rw [add_mul, add_mul, wxD, wyD, wzD, one_mul]
  exact ⟨⟨x,y,z,wx,wy,wz,hw,hv,hu,weight_sum,
    coordinate_balance hd wxD wyD wzD A.1 B.1 C.1 x.1 y.1 z.1 hx.1 hy.1 hz.1,
    coordinate_balance hd wxD wyD wzD A.2 B.2 C.2 x.2 y.2 z.2 hx.2 hy.2 hz.2,
    xA,xB,xC,yA,yB,yC,zA,zB,zC,independent_of_heights B C x y z b c xB xC yB yC zB zC⟩⟩

end OMA.S_mo_286155.ThreeLine

/- ThreeLineReduction -/

namespace OMA.S_mo_286155.ThreeLine

/-- Vertices x, y, z lie opposite supporting lines 0, 1, 2 respectively. -/
structure SupportTriangle (mirrors : Fin 3 → Mirror) (source : Point) where
  x : Point
  y : Point
  z : Point
  wx : ℝ
  wy : ℝ
  wz : ℝ
  wx_pos : 0 < wx
  wy_pos : 0 < wy
  wz_pos : 0 < wz
  weight_sum : wx+wy+wz = 1
  source_x : source.1 = wx*x.1 + wy*y.1 + wz*z.1
  source_y : source.2 = wx*x.2 + wy*y.2 + wz*z.2
  x0 : (mirrors 0).signedSide x ≠ 0
  x1 : (mirrors 1).signedSide x = 0
  x2 : (mirrors 2).signedSide x = 0
  y0 : (mirrors 0).signedSide y = 0
  y1 : (mirrors 1).signedSide y ≠ 0
  y2 : (mirrors 2).signedSide y = 0
  z0 : (mirrors 0).signedSide z = 0
  z1 : (mirrors 1).signedSide z = 0
  z2 : (mirrors 2).signedSide z ≠ 0
  independent : det (y.1-x.1,y.2-x.2) (z.1-x.1,z.2-x.2) ≠ 0

private noncomputable def oppositeVector (v : Point) : Point := (-v.1,-v.2)

private theorem det_reverse (a b : Point) : det a b = -det b a := by dsimp [det]; grind
private theorem det_self_zero (a : Point) : det a a = 0 := by dsimp [det]; grind
private theorem det_flip (a b : Point) : det (oppositeVector a) b = -det a b := by
  dsimp [det, oppositeVector]; grind

private theorem oppositeVector_nonzero {v : Point} (h : v ≠ (0,0)) :
    oppositeVector v ≠ (0,0) := by
  intro eq
  have x : -v.1 = 0 := congrArg Prod.fst eq
  have y : -v.2 = 0 := congrArg Prod.snd eq
  exact h (Prod.ext (neg_eq_zero.mp x) (neg_eq_zero.mp y))

/-- Two weak homogeneous half-plane constraints always share a nonzero ray. -/
private theorem two_limits (a b : Point) :
    ∃ v : Point, v ≠ (0,0) ∧ 0 ≤ det v a ∧ 0 ≤ det v b := by
  have getParallel : ∃ v : Point, v ≠ (0,0) ∧ det v a = 0 := by
    by_cases h : a = (0,0)
    · exact ⟨(1,0), fun e => one_ne_zero (congrArg Prod.fst e), by rw [h]; dsimp [det]; grind⟩
    · exact ⟨a, h, det_self_zero a⟩
  obtain ⟨v, hn, hp⟩ := getParallel
  by_cases h : 0 ≤ det v b
  · exact ⟨v, hn, hp.ge, h⟩
  · exact ⟨oppositeVector v, oppositeVector_nonzero hn, by rw [det_flip, hp]; grind,
      by rw [det_flip]; grind⟩

private def Blocked (a b c : Point) : Prop :=
  ∀ v : Point, v ≠ (0,0) → 0 ≤ det v a → 0 ≤ det v b → 0 ≤ det v c → False

private theorem blocked_rotate {a b c : Point} (h : Blocked a b c) : Blocked b c a :=
  fun v hn hb hc ha => h v hn ha hb hc

private theorem blocked_nonzero {a b c : Point} (h : Blocked a b c) : a ≠ (0,0) := by
  obtain ⟨v, hn, hb, hc⟩ := two_limits b c
  rintro rfl
  exact h v hn (by dsimp [det]; grind) hb hc

/-- Test both orientations parallel to a. Its other two determinants
must differ in sign, or one orientation would satisfy all constraints. -/
private theorem adjacent_cofactors {a b c : Point} (h : Blocked a b c) :
    (0 < det a b ∧ 0 < det c a) ∨ (det a b < 0 ∧ det c a < 0) := by
  have ne := blocked_nonzero h
  have pos : ¬ (0 ≤ det a b ∧ det c a ≤ 0) := by
    intro ⟨ab, ca⟩
    exact h a ne (det_self_zero _).ge ab (by rw [det_reverse a c]; grind)
  have neg : ¬ (det a b ≤ 0 ∧ 0 ≤ det c a) := by
    intro ⟨ab, ca⟩
    apply h (oppositeVector a) (oppositeVector_nonzero ne)
    · rw [det_flip, det_self_zero]; grind
    · rw [det_flip]; grind
    · rw [det_flip, det_reverse a c]; grind
  grind

private theorem blocked_cofactor_signs {a b c : Point} (h : Blocked a b c) :
    (0 < det b c ∧ 0 < det c a ∧ 0 < det a b) ∨
    (det b c < 0 ∧ det c a < 0 ∧ det a b < 0) := by
  have ab := adjacent_cofactors h
  have bc := adjacent_cofactors (blocked_rotate h)
  grind

private noncomputable def effective (m : Mirror) (s : Point) : Point :=
  (m.signedSide s*m.tangent.1, m.signedSide s*m.tangent.2)

private theorem effective_det (m : Mirror) (s v : Point) :
    det v (effective m s) = m.signedSide s * m.sideRate v := by
  dsimp only [effective, det, Mirror.sideRate]
  grind

private theorem index_cases_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  by_cases h : i.val = 0
  · exact .inl (Fin.ext h)
  by_cases k : i.val = 1
  · exact .inr (.inl (Fin.ext k))
  exact .inr (.inr (Fin.ext (by change i.val = 2; omega)))

private theorem off_line {m : Mirror} {s : Point} (ne : effective m s ≠ (0,0)) :
    m.signedSide s ≠ 0 := by
  intro h
  apply ne
  dsimp only [effective]
  simp [h]

private def translate (s p : Point) : Point := (s.1+p.1,s.2+p.2)

private theorem height_side (m : Mirror) (s p : Point) :
    height (effective m s) (m.signedSide s * m.signedSide s) p =
      m.signedSide s * m.signedSide (translate s p) := by
  unfold height
  rw [effective_det]
  have shift : m.signedSide (translate s p) = m.signedSide s + m.sideRate p := by
    dsimp [translate, Mirror.signedSide, Mirror.sideRate]
    grind
  rw [shift]
  grind

/-- Every configuration of three supporting lines either admits a direct
recession ray or bounds a nondegenerate triangle with the source strictly
inside. Each vertex is the intersection of the indicated pair of lines. -/
theorem threeLine_support_reduction (mirrors : Fin 3 → Mirror) (s : Point) :
    (∃ v : Point, v ≠ (0,0) ∧
        ∀ i, 0 ≤ (mirrors i).signedSide s * (mirrors i).sideRate v) ∨
      Nonempty (SupportTriangle mirrors s) := by
  classical
  let a := effective (mirrors 0) s
  let b := effective (mirrors 1) s
  let c := effective (mirrors 2) s
  by_cases free : ∃ v : Point, v ≠ (0,0) ∧
      0 ≤ det v a ∧ 0 ≤ det v b ∧ 0 ≤ det v c
  · obtain ⟨v, hn, h0, h1, h2⟩ := free
    refine .inl ⟨v, hn, ?_⟩
    intro i
    rw [← effective_det]
    rcases index_cases_three i with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · have blocked : Blocked a b c :=
      fun v hn ha hb hc => free ⟨v, hn, ha, hb, hc⟩
    have ha := off_line (blocked_nonzero blocked)
    have hb := off_line (blocked_nonzero (blocked_rotate blocked))
    have hc := off_line (blocked_nonzero (blocked_rotate (blocked_rotate blocked)))
    obtain ⟨chart⟩ := circuit_chart a b c _ _ _
      (mul_self_pos.mpr ha) (mul_self_pos.mpr hb) (mul_self_pos.mpr hc) (blocked_cofactor_signs blocked)
    have inc (m : Mirror) (p : Point) (h : m.signedSide s ≠ 0)
        (hz : height (effective m s) (m.signedSide s * m.signedSide s) p = 0) :
        m.signedSide (translate s p) = 0 :=
      (mul_eq_zero.mp ((height_side m s p).symm.trans hz)).resolve_left h
    have miss (m : Mirror) (p : Point)
        (hz : 0 < height (effective m s) (m.signedSide s * m.signedSide s) p) :
        m.signedSide (translate s p) ≠ 0 := by
      rw [height_side] at hz
      intro h
      rw [h, mul_zero] at hz
      exact (lt_irrefl _) hz
    refine .inr ⟨{
      x := translate s chart.x, y := translate s chart.y, z := translate s chart.z
      wx := chart.wx, wy := chart.wy, wz := chart.wz
      wx_pos := chart.wx_pos, wy_pos := chart.wy_pos, wz_pos := chart.wz_pos
      weight_sum := chart.weight_sum
      source_x := ?_, source_y := ?_
      x0 := miss _ _ chart.xA, x1 := inc _ _ hb chart.xB, x2 := inc _ _ hc chart.xC
      y0 := inc _ _ ha chart.yA, y1 := miss _ _ chart.yB, y2 := inc _ _ hc chart.yC
      z0 := inc _ _ ha chart.zA, z1 := inc _ _ hb chart.zB, z2 := miss _ _ chart.zC
      independent := ?_ }⟩
    · have := chart.weight_sum
      have := chart.balance_x
      dsimp only [translate]; grind
    · have := chart.weight_sum
      have := chart.balance_y
      dsimp only [translate]; grind
    · simpa only [translate, add_sub_add_left_eq_sub] using chart.independent

/-- The supporting-line alternative gives an unobstructed half-line for
the original mirrors. -/
theorem threeLineReduction (mirrors : Fin 3 → Mirror) (s : Point) :
    (∃ v : Point, v ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨s,v⟩ (mirrors i) t) ∨
      Nonempty (SupportTriangle mirrors s) := by
  rcases threeLine_support_reduction mirrors s with ⟨v, hn, away⟩ | triangle
  · exact .inl ⟨v, hn, recession_clear _ _ _ away⟩
  · exact .inr triangle

end OMA.S_mo_286155.ThreeLine

/- TriangleEscape -/

namespace OMA.S_mo_286155.TriangleEscape

/-- Affine linear coordinate, equal to zero at the target vertex. -/
noncomputable def height (normal vertex p : Point) : ℝ :=
  normal.1 * (p.1 - vertex.1) + normal.2 * (p.2 - vertex.2)

private theorem height_advance (normal vertex p d : Point) (t : ℝ) :
    height normal vertex (advance p d t) = height normal vertex p + t * dot normal d := by
  dsimp [height, advance, dot]
  grind

/-- Both endpoints on the level-one line suffice to put the whole mirror there. -/
theorem opposite_of_endpoints (m : Mirror) (normal vertex : Point)
    (a : height normal vertex m.startPoint = 1)
    (b : height normal vertex m.endPoint = 1) :
    ∀ p ∈ m.reflectingSegment, height normal vertex p = 1 := by
  intro p hp
  obtain ⟨s, _, _, rfl⟩ := hp
  have hz : dot normal m.tangent = 0 := by
    dsimp [height] at a b
    dsimp [Mirror.tangent, dot]
    grind
  rw [height_advance, a, hz, mul_zero, add_zero]

private theorem transverse_ne_zero {r : Ray} {m : Mirror} {t : ℝ} (hit : Hit r m t) :
    reflected m r.direction ≠ (0, 0) := by
  have flip : m.sideRate (reflected m r.direction) = -m.sideRate r.direction := by
    dsimp only [Mirror.sideRate, reflected]
    grind
  intro zero
  rw [zero] at flip
  simp [Mirror.sideRate] at flip
  exact hit.2.2 (sub_eq_zero.mp flip.symm).symm

/-- A shot aimed at a vertex at time one can only hit one of that vertex's
incident supporting lines at that exact time. -/
private theorem incident_time {source direction vertex : Point} {m : Mirror}
    (aim : advance source direction 1 = vertex) (incident : m.signedSide vertex = 0)
    {t : ℝ} (hit : Hit ⟨source, direction⟩ m t) : t = 1 := by
  have hr : m.sideRate direction ≠ 0 := sub_ne_zero.mpr hit.2.2
  rw [← aim, Mirror.signedSide_advance, one_mul] at incident
  have cross := m.signedSide_of_segment hit.2.1
  change m.signedSide (advance source direction t) = 0 at cross
  rw [Mirror.signedSide_advance] at cross
  have prod : (t-1)*m.sideRate direction = 0 := by grind
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right hr)

/-- Real-coordinate certificate for the triangle's vertex strategy. The
source is at a height strictly between zero and one and the ray reaches
the vertex at time one. Mirrors through the vertex are allowed to reflect
there if their outgoing directions have nonpositive height rate.
All other mirrors lie on the height-one line. -/
theorem aim_within_one {n : ℕ} (mirrors : Fin n → Mirror) (source direction vertex normal : Point)
    (aim : advance source direction 1 = vertex)
    (inside : -1 < dot normal direction) (incoming : dot normal direction < 0)
    (sides : ∀ i, (mirrors i).signedSide vertex = 0 ∨
      ∀ p ∈ (mirrors i).reflectingSegment, height normal vertex p = 1)
    (outward : ∀ i, (mirrors i).signedSide vertex = 0 →
      dot normal (reflected (mirrors i) direction) ≤ 0) :
    EscapesWithinOne mirrors ⟨source, direction⟩ := by
  have zero : height normal vertex vertex = 0 := by simp [height]
  have start : height normal vertex source + dot normal direction = 0 := by
    simpa only [← aim, height_advance, one_mul] using zero
  have only {i : Fin n} {t : ℝ} (hit : Hit ⟨source, direction⟩ (mirrors i) t) :
      (mirrors i).signedSide vertex = 0 ∧ t = 1 := by
    cases sides i with
    | inl h => exact ⟨h, incident_time aim h hit⟩
    | inr h =>
      have he := h _ hit.2.1
      change height normal vertex (advance source direction t) = 1 at he
      rw [height_advance] at he
      have neg := mul_neg_of_pos_of_neg hit.1 incoming
      grind
  have moving : direction ≠ (0, 0) := by
    intro h
    rw [h] at incoming
    simp [dot] at incoming
  by_cases contact : ∃ i, Hit ⟨source, direction⟩ (mirrors i) 1
  · obtain ⟨i, hi⟩ := contact
    have hi' := (only hi).1
    refine EscapesWithinOne.bounce _ i 1 hi (fun j t early hit => ?_) (transverse_ne_zero hi) ?_
    · exact (ne_of_lt early) (only hit).2
    · rw [aim]
      intro j u hit
      cases sides j with
      | inl h =>
        have cross := (mirrors j).signedSide_of_segment hit.2.1
        change (mirrors j).signedSide (advance vertex (reflected (mirrors i) direction) u) = 0 at cross
        rw [Mirror.signedSide_advance, h, zero_add] at cross
        exact (mul_ne_zero (ne_of_gt hit.1) (sub_ne_zero.mpr hit.2.2)) cross
      | inr h =>
        have he := h _ hit.2.1
        change height normal vertex (advance vertex (reflected (mirrors i) direction) u) = 1 at he
        rw [height_advance, zero, zero_add] at he
        have nonpos := mul_nonpos_of_nonneg_of_nonpos hit.1.le (outward i hi')
        grind
  · apply EscapesWithinOne.free _ moving
    intro i t hit
    have eq := (only hit).2
    subst t
    exact contact ⟨i, hit⟩

theorem aim_escape {n : ℕ} (mirrors : Fin n → Mirror) (source direction vertex normal : Point)
    (aim : advance source direction 1 = vertex)
    (inside : -1 < dot normal direction) (incoming : dot normal direction < 0)
    (sides : ∀ i, (mirrors i).signedSide vertex = 0 ∨
      ∀ p ∈ (mirrors i).reflectingSegment, height normal vertex p = 1)
    (outward : ∀ i, (mirrors i).signedSide vertex = 0 →
      dot normal (reflected (mirrors i) direction) ≤ 0) :
    Escapes mirrors ⟨source, direction⟩ :=
  (aim_within_one mirrors source direction vertex normal aim inside incoming sides outward).escapes

end OMA.S_mo_286155.TriangleEscape

/- TriangleCoordinates -/

namespace OMA.S_mo_286155.TriangleCoordinates

/-- A linear functional that takes the value one on each incident edge.
Its level-one line is the supporting line opposite the chosen vertex. -/
theorem normal_exists (u v : Point) (hd : u.1*v.2-u.2*v.1 ≠ 0) :
    ∃ N : Point, dot N u = 1 ∧ dot N v = 1 := by
  let D := u.1*v.2-u.2*v.1
  let N : Point := ((v.2-u.2)/D, (u.1-v.1)/D)
  have h₁ : N.1 * D = v.2-u.2 := div_mul_cancel₀ _ hd
  have h₂ : N.2 * D = u.1-v.1 := div_mul_cancel₀ _ hd
  have pair (w : Point) (hw : (v.2-u.2)*w.1+(u.1-v.1)*w.2 = D) :
      dot N w = 1 := by
    apply mul_right_cancel₀ hd
    change (N.1*w.1+N.2*w.2)*D = 1*D
    calc
      _ = (N.1*D)*w.1 + (N.2*D)*w.2 := by grind
      _ = 1*D := by rw [h₁, h₂, hw, one_mul]
  refine ⟨N, pair u ?_, pair v ?_⟩ <;> dsimp [D] <;> grind

private theorem nonzero_tangent (m : Mirror) : m.tangent ≠ (0, 0) := by
  intro h
  have hx : m.endPoint.1 - m.startPoint.1 = 0 := congrArg Prod.fst h
  have hy : m.endPoint.2 - m.startPoint.2 = 0 := congrArg Prod.snd h
  exact m.nondegenerate (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)

/-- Zero determinant means parallel vectors. The multiplier is nonzero
when both vectors are nonzero. -/
theorem parallel_scale (u e : Point) (hu : u ≠ (0,0)) (he : e ≠ (0,0))
    (hd : u.1*e.2 = u.2*e.1) :
    ∃ k : ℝ, k ≠ 0 ∧ e = (k*u.1,k*u.2) := by
  have closure (k : ℝ) (hx : k*u.1 = e.1) (hy : k*u.2 = e.2) :
      k ≠ 0 ∧ e = (k*u.1,k*u.2) := by
    refine ⟨?_, Prod.ext hx.symm hy.symm⟩
    intro hz
    subst k
    simp only [zero_mul] at hx hy
    exact he (Prod.ext hx.symm hy.symm)
  by_cases h : u.1 = 0
  · have h' : u.2 ≠ 0 := fun hz => hu (Prod.ext h hz)
    let k := e.2 / u.2
    have hy : k*u.2 = e.2 := div_mul_cancel₀ _ h'
    have hx : e.1 = 0 := (mul_eq_zero.mp (by simpa [h] using hd.symm)).resolve_left h'
    exact ⟨k, closure k (by rw [h, mul_zero, hx]) hy⟩
  · let k := e.1 / u.1
    have hx : k*u.1 = e.1 := div_mul_cancel₀ _ h
    have hy : k*u.2 = e.2 := by
      apply mul_left_cancel₀ h
      calc
        u.1*(k*u.2) = u.2*(k*u.1) := by grind
        _ = u.1*e.2 := by rw [hx, hd]
    exact ⟨k, closure k hx hy⟩

/-- Two distinct vertices on a mirror's supporting line determine a
nonzero multiple of the mirror tangent, regardless of endpoint order. -/
theorem tangent_multiple (m : Mirror) (x y : Point) (hxy : y ≠ x)
    (hx : m.signedSide x = 0) (hy : m.signedSide y = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ m.tangent = (k*(y.1-x.1),k*(y.2-x.2)) := by
  apply parallel_scale (y.1-x.1,y.2-x.2) m.tangent _ (nonzero_tangent m)
  · dsimp [Mirror.signedSide] at hx hy
    dsimp
    grind
  · intro h
    have h₁ : y.1-x.1 = 0 := congrArg Prod.fst h
    have h₂ : y.2-x.2 = 0 := congrArg Prod.snd h
    exact hxy (Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂))

/-- Strict positivity of the squared length of an edge. -/
theorem dot_pos (u : Point) (hu : u ≠ (0,0)) : 0 < dot u u := by
  by_cases h : u.1 = 0
  · have h' : u.2 ≠ 0 := fun hz => hu (Prod.ext h hz)
    simpa [dot,h] using mul_self_pos.mpr h'
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

/-- The supporting line through two distinct level-one points has both endpoints at level one. -/
theorem opposite_endpoints (m : Mirror) (x y z N : Point) (hyz : z ≠ y)
    (hy : m.signedSide y = 0) (hz : m.signedSide z = 0)
    (hNy : dot N (y.1-x.1,y.2-x.2) = 1) (hNz : dot N (z.1-x.1,z.2-x.2) = 1) :
    TriangleEscape.height N x m.startPoint = 1 ∧ TriangleEscape.height N x m.endPoint = 1 := by
  obtain ⟨k, _, he⟩ := tangent_multiple m y z hyz hy hz
  have hNd : dot N (z.1-y.1,z.2-y.2) = 0 := by
    dsimp [dot] at hNy hNz ⊢
    grind
  have hNt : dot N m.tangent = 0 := by
    calc
      dot N m.tangent = k * dot N (z.1-y.1,z.2-y.2) := by
        rw [he]
        dsimp [dot]
        grind
      _ = 0 := by rw [hNd, mul_zero]
  let d := TriangleEscape.height N x m.startPoint - TriangleEscape.height N x y
  have dx : d * m.tangent.1 = 0 := by
    calc
      d * m.tangent.1 = (m.startPoint.1-y.1) * dot N m.tangent + N.2 * m.signedSide y := by
        dsimp [d, TriangleEscape.height, dot, Mirror.signedSide]
        grind
      _ = 0 := by rw [hNt, hy]; simp
  have dy : d * m.tangent.2 = 0 := by
    calc
      d * m.tangent.2 = (m.startPoint.2-y.2) * dot N m.tangent - N.1 * m.signedSide y := by
        dsimp [d, TriangleEscape.height, dot, Mirror.signedSide]
        grind
      _ = 0 := by rw [hNt, hy]; simp
  have hd : d = 0 := by
    by_contra hn
    have ht1 := (mul_eq_zero.mp dx).resolve_left hn
    have ht2 := (mul_eq_zero.mp dy).resolve_left hn
    apply m.nondegenerate
    apply Prod.ext
    · exact (sub_eq_zero.mp ht1).symm
    · exact (sub_eq_zero.mp ht2).symm
  have hs : TriangleEscape.height N x m.startPoint = 1 :=
    (sub_eq_zero.mp hd).trans hNy
  refine ⟨hs, ?_⟩
  calc
    TriangleEscape.height N x m.endPoint =
        TriangleEscape.height N x m.startPoint + dot N m.tangent := by
      dsimp [TriangleEscape.height, dot, Mirror.tangent]
      grind
    _ = 1 := by rw [hs, hNt, add_zero]

theorem opposite_level (m : Mirror) (x y z N : Point) (hyz : z ≠ y)
    (hy : m.signedSide y = 0) (hz : m.signedSide z = 0)
    (hNy : dot N (y.1-x.1,y.2-x.2) = 1) (hNz : dot N (z.1-x.1,z.2-x.2) = 1) :
    ∀ p ∈ m.reflectingSegment, TriangleEscape.height N x p = 1 := by
  obtain ⟨hstart, hend⟩ := opposite_endpoints m x y z N hyz hy hz hNy hNz
  exact TriangleEscape.opposite_of_endpoints m N x hstart hend

end OMA.S_mo_286155.TriangleCoordinates

/- TriangleReflection -/

namespace OMA.S_mo_286155.TriangleReflection

/-- A mirror on the line from a vertex to the next vertex can have either
orientation and any positive length. Here its tangent is a nonzero multiple
of the vector joining the two vertices. -/
theorem outgoing_clearance (m : Mirror) (N u v : Point) (b c k : ℝ)
    (hk : k ≠ 0) (he : m.tangent = (k*u.1, k*u.2))
    (hNu : dot N u = 1) (hNv : dot N v = 1)
    (hu : 0 < dot u u) (hside : dot u u ≤ 2 * dot u v)
    (hb : 0 < b) (hc : 0 < c) :
    dot N (reflected m (-(b*u.1 + c*v.1), -(b*u.2 + c*v.2))) < 0 := by
  let w : Point := (-(b*u.1 + c*v.1), -(b*u.2 + c*v.2))
  change dot N (reflected m w) < 0
  let e := m.tangent
  have ee : dot e e = k*k*(dot u u) := by
    dsimp [e]
    rw [he]
    dsimp [dot]
    grind
  have we : dot w e = -k*(b*dot u u + c*dot u v) := by
    dsimp [e]
    rw [he]
    dsimp [w, dot]
    grind
  have Ne : dot N e = k := by
    calc
      dot N e = k * dot N u := by dsimp [e]; rw [he]; dsimp [dot]; grind
      _ = k := by rw [hNu, mul_one]
  have Nw : dot N w = -(b+c) := by
    calc
      dot N w = -(b*dot N u+c*dot N v) := by dsimp [w, dot]; grind
      _ = -(b+c) := by rw [hNu, hNv]; simp
  have posEE : 0 < dot e e := ee ▸ mul_pos (mul_self_pos.mpr hk) hu
  let q := 2 * dot w e / dot e e
  have hq : q * dot e e = 2 * dot w e := div_mul_cancel₀ _ (ne_of_gt posEE)
  have projection : dot N (reflected m w) = q * dot N e - dot N w := by
    change N.1 * (q * e.1 - w.1) + N.2 * (q * e.2 - w.2) =
      q * (N.1 * e.1 + N.2 * e.2) - (N.1 * w.1 + N.2 * w.2)
    grind
  rw [projection, Ne, Nw]
  rw [ee] at hq
  rw [we] at hq
  have hcancel : (q*k + b + c) * dot u u = -b*dot u u + c*(dot u u-2*dot u v) := by
    have h : k * ((q*k + b + c) * dot u u) =
        k * (-b*dot u u + c*(dot u u-2*dot u v)) := by grind
    exact mul_left_cancel₀ hk h
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (sub_nonpos.mpr hside)
  have hnegative : -b*dot u u < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hu
  have hproduct : (q*k + b + c) * dot u u < 0 := hcancel ▸ (by grind)
  have hfactor : q*k + b + c < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hn (le_of_lt hu))) hproduct
  grind

/-- The side BC being shortest gives the dot-product inequality needed at
the opposite vertex, by expanding |u-v|² ≤ |v|². -/
theorem shortest_side_bound (u v : Point)
    (h : dot (u.1-v.1, u.2-v.2) (u.1-v.1, u.2-v.2) ≤ dot v v) :
    dot u u ≤ 2 * dot u v := by
  dsimp [dot] at *
  grind

end OMA.S_mo_286155.TriangleReflection

/- TriangleInterior -/

namespace OMA.S_mo_286155.TriangleInterior

/-- Relative to a selected vertex, each mirror is either along one of the
two incident sides, or lies on the opposite line of height one. -/
def ChartSides {n : ℕ} (mirrors : Fin n → Mirror) (V N u v : Point) : Prop :=
  ∀ i, ((mirrors i).signedSide V = 0 ∧
      ((∃ k : ℝ, k ≠ 0 ∧ (mirrors i).tangent = (k*u.1, k*u.2)) ∨
       (∃ k : ℝ, k ≠ 0 ∧ (mirrors i).tangent = (k*v.1, k*v.2)))) ∨
    ((mirrors i).signedSide V ≠ 0 ∧
      ∀ p ∈ (mirrors i).reflectingSegment, TriangleEscape.height N V p = 1)

/-- If the side opposite V is shortest, a ray from an interior source to V
escapes, possibly after a single reflection at V. The proof only needs the
two resulting inequalities comparing the lengths with the mixed dot product. -/
theorem chart_escape {n : ℕ} (mirrors : Fin n → Mirror) (source V N u v : Point) (b c : ℝ)
    (hNu : dot N u = 1) (hNv : dot N v = 1)
    (hu : 0 < dot u u) (hv : 0 < dot v v)
    (shortU : dot u u ≤ 2 * dot u v) (shortV : dot v v ≤ 2 * dot u v)
    (hb : 0 < b) (hc : 0 < c) (hsum : b+c < 1)
    (sx : source.1 = V.1 + b*u.1 + c*v.1) (sy : source.2 = V.2 + b*u.2 + c*v.2)
    (sides : ChartSides mirrors V N u v) :
    ∃ direction : Point, direction ≠ (0,0) ∧ EscapesWithinOne mirrors ⟨source, direction⟩ := by
  let w : Point := (-(b*u.1 + c*v.1), -(b*u.2 + c*v.2))
  have aim : advance source w 1 = V := by
    apply Prod.ext <;> dsimp [advance, w] <;> grind
  have rate : dot N w = -(b+c) := by
    calc
      dot N w = -(b * dot N u + c * dot N v) := by dsimp [w, dot]; grind
      _ = _ := by rw [hNu, hNv]; grind
  have incoming : dot N w < 0 := by rw [rate]; grind
  have moving : w ≠ (0,0) := by
    intro hw
    rw [hw] at incoming
    simp [dot] at incoming
  refine ⟨w, moving, TriangleEscape.aim_within_one mirrors source w V N aim
    (by rw [rate]; grind) incoming ?_ ?_⟩
  · intro i
    exact (sides i).imp And.left And.right
  · intro i through
    rcases sides i with ⟨_, first | second⟩ | ⟨off, _⟩
    · obtain ⟨k, hk, he⟩ := first
      exact le_of_lt (TriangleReflection.outgoing_clearance (mirrors i) N u v b c k
        hk he hNu hNv hu shortU hb hc)
    · obtain ⟨k, hk, he⟩ := second
      have vu : dot v u = dot u v := by dsimp [dot]; grind
      have swap : w = (-(c*v.1 + b*u.1), -(c*v.2 + b*u.2)) := by
        apply Prod.ext <;> dsimp [w] <;> grind
      rw [swap]
      exact le_of_lt (TriangleReflection.outgoing_clearance (mirrors i) N v u c b k
        hk he hNv hNu hv (by rwa [vu]) hc hb)
    · exact (off through).elim

/-- Euclidean squared distance. -/
noncomputable def distSq (p q : Point) : ℝ :=
  (p.1-q.1)*(p.1-q.1) + (p.2-q.2)*(p.2-q.2)

/-- Escape toward the vertex V opposite a shortest side of a nondegenerate
triangle. The source is specified by its positive barycentric weights. Each
mirror may be an arbitrary subsegment of its assigned supporting line. -/
theorem ordered_triangle_escape {n : ℕ} (mirrors : Fin n → Mirror) (source V B C : Point)
    (a b c : ℝ)
    (noncol : (B.1-V.1)*(C.2-V.2) - (B.2-V.2)*(C.1-V.1) ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (sum : a+b+c = 1)
    (sx : source.1 = a*V.1 + b*B.1 + c*C.1)
    (sy : source.2 = a*V.2 + b*B.2 + c*C.2)
    (shortB : distSq B C ≤ distSq V B) (shortC : distSq B C ≤ distSq V C)
    (sides : ∀ i, ((mirrors i).signedSide V = 0 ∧
        ((mirrors i).signedSide B = 0 ∨ (mirrors i).signedSide C = 0)) ∨
      ((mirrors i).signedSide V ≠ 0 ∧
        (mirrors i).signedSide B = 0 ∧ (mirrors i).signedSide C = 0)) :
    ∃ direction : Point, direction ≠ (0,0) ∧ EscapesWithinOne mirrors ⟨source, direction⟩ := by
  let u : Point := (B.1 - V.1, B.2 - V.2)
  let v : Point := (C.1 - V.1, C.2 - V.2)
  have nd : u.1*v.2 - u.2*v.1 ≠ 0 := noncol
  obtain ⟨N, hNu, hNv⟩ := TriangleCoordinates.normal_exists u v nd
  have nzU : u ≠ (0,0) := by
    intro h
    rw [h] at hNu
    simp [dot] at hNu
  have nzV : v ≠ (0,0) := by
    intro h
    rw [h] at hNv
    simp [dot] at hNv
  have bv : B ≠ V := by
    intro eq
    apply nzU
    simp [u, eq]
  have cv : C ≠ V := by
    intro eq
    apply nzV
    simp [v, eq]
  have cb : C ≠ B := by
    intro eq
    have same : v = u := by simp [u, v, eq]
    rw [same] at nd
    exact nd (by grind)
  have shortU : dot u u ≤ 2 * dot u v := by
    apply TriangleReflection.shortest_side_bound
    dsimp [dot,u,v,distSq] at shortC ⊢
    grind
  have shortV : dot v v ≤ 2 * dot u v := by
    have vu : dot v u = dot u v := by dsimp [dot]; grind
    rw [← vu]
    apply TriangleReflection.shortest_side_bound
    dsimp [dot,u,v,distSq] at shortB ⊢
    grind
  have chartX : source.1 = V.1 + b*u.1 + c*v.1 := by
    have h := congrArg (fun t : ℝ => t*V.1) sum
    dsimp [u,v]
    grind
  have chartY : source.2 = V.2 + b*u.2 + c*v.2 := by
    have h := congrArg (fun t : ℝ => t*V.2) sum
    dsimp [u,v]
    grind
  apply chart_escape mirrors source V N u v b c hNu hNv (TriangleCoordinates.dot_pos u nzU)
    (TriangleCoordinates.dot_pos v nzV) shortU shortV hb hc (by grind) chartX chartY
  intro i
  rcases sides i with ⟨incident, through | through⟩ | ⟨off, throughB, throughC⟩
  · exact Or.inl ⟨incident, Or.inl
      (TriangleCoordinates.tangent_multiple (mirrors i) V B bv incident through)⟩
  · exact Or.inl ⟨incident, Or.inr
      (TriangleCoordinates.tangent_multiple (mirrors i) V C cv incident through)⟩
  · exact Or.inr ⟨off, TriangleCoordinates.opposite_level
      (mirrors i) V B C N cb throughB throughC hNu hNv⟩

end OMA.S_mo_286155.TriangleInterior

/- TwoMirrors -/

namespace OMA.S_mo_286155

private def opposite (v : Point) : Point := (-v.1, -v.2)

private theorem tangent_nonzero (m : Mirror) : m.tangent ≠ (0, 0) := by
  intro eq
  have hx : m.endPoint.1 - m.startPoint.1 = 0 := congrArg Prod.fst eq
  have hy : m.endPoint.2 - m.startPoint.2 = 0 := congrArg Prod.snd eq
  exact m.nondegenerate (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)

private theorem opposite_nonzero {v : Point} (hv : v ≠ (0, 0)) :
    opposite v ≠ (0, 0) := by
  intro eq
  have hx : -v.1 = 0 := congrArg Prod.fst eq
  have hy : -v.2 = 0 := congrArg Prod.snd eq
  exact hv (Prod.ext (neg_eq_zero.mp hx) (neg_eq_zero.mp hy))

/-- A transverse hit fixes a single signed parameter along the entire line
through the source, including points behind it. -/
private theorem line_equation {source v : Point} {t : ℝ} {m : Mirror}
    (hit : Hit ⟨source, v⟩ m t) :
    t * (v.1*m.tangent.2 - v.2*m.tangent.1) =
      (m.startPoint.1-source.1)*m.tangent.2 -
      (m.startPoint.2-source.2)*m.tangent.1 := by
  obtain ⟨s, _, _, h⟩ := hit.2.1
  have hx : source.1+t*v.1 = m.startPoint.1+s*m.tangent.1 := congrArg Prod.fst h
  have hy : source.2+t*v.2 = m.startPoint.2+s*m.tangent.2 := congrArg Prod.snd h
  calc
    _ = ((source.1+t*v.1)*m.tangent.2 - (source.2+t*v.2)*m.tangent.1) -
        (source.1*m.tangent.2 - source.2*m.tangent.1) := by grind
    _ = _ := by rw [hx, hy]; grind

/-- A single mirror cannot meet both opposite rays transversely. -/
private theorem one_side (m : Mirror) (source v : Point) :
    (∀ t, ¬ Hit ⟨source, v⟩ m t) ∨
    (∀ t, ¬ Hit ⟨source, opposite v⟩ m t) := by
  classical
  by_cases forward : ∃ t, Hit ⟨source, v⟩ m t
  · right
    obtain ⟨t, ht⟩ := forward
    intro u hu
    have h := (line_equation ht).trans (line_equation hu).symm
    dsimp [opposite] at h
    have zero : (t+u) * (v.1*m.tangent.2 - v.2*m.tangent.1) = 0 := by grind
    have nz : t+u ≠ 0 := ne_of_gt (add_pos ht.1 hu.1)
    exact ht.2.2 (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz))
  · exact .inl (fun t h => forward ⟨t, h⟩)

private theorem tangent_clear (m : Mirror) (source : Point) (t : ℝ) :
    ¬ Hit ⟨source, m.tangent⟩ m t :=
  fun h => h.2.2 (mul_comm _ _)

private theorem opposite_tangent_clear (m : Mirror) (source : Point) (t : ℝ) :
    ¬ Hit ⟨source, opposite m.tangent⟩ m t := by
  intro h
  apply h.2.2
  change -(m.tangent.1)*m.tangent.2 = -(m.tangent.2)*m.tangent.1
  grind

/-- With at most two mirrors, a direct ray escapes without any bounce.
Choose a direction parallel to the first mirror. The second mirror cannot
block both orientations of that line. Neither disjointness nor a restriction
on the source is needed for this particular statement about transverse hits. -/
theorem atMostTwo_direct {n : ℕ} (hn : n ≤ 2) (mirrors : Fin n → Mirror) (source : Point) :
    ∃ v : Point, v ≠ (0, 0) ∧ ∀ i t, ¬ Hit ⟨source, v⟩ (mirrors i) t := by
  cases n with
  | zero => exact ⟨(1,0), fun h => one_ne_zero (congrArg Prod.fst h), fun i => Fin.elim0 i⟩
  | succ n =>
    cases n with
    | zero =>
      refine ⟨(mirrors 0).tangent, tangent_nonzero _, ?_⟩
      intro i
      have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
      rw [hi]
      exact tangent_clear _ _
    | succ k =>
      have hk : k = 0 := by omega
      subst k
      have both {v : Point} (h₀ : ∀ t, ¬ Hit ⟨source, v⟩ (mirrors 0) t)
          (h₁ : ∀ t, ¬ Hit ⟨source, v⟩ (mirrors 1) t) :
          ∀ i t, ¬ Hit ⟨source, v⟩ (mirrors i) t := by
        intro i
        have hi : i = 0 ∨ i = 1 := by
          by_cases h : i.val = 0
          · exact .inl (Fin.ext h)
          · exact .inr (Fin.ext (by change i.val = 1; omega))
        rcases hi with rfl | rfl
        · exact h₀
        · exact h₁
      rcases one_side (mirrors 1) source (mirrors 0).tangent with clear | clear
      · exact ⟨_, tangent_nonzero _, both (tangent_clear _ _) clear⟩
      · exact ⟨_, opposite_nonzero (tangent_nonzero _),
          both (opposite_tangent_clear _ _) clear⟩

theorem atMostTwo_escape {n : ℕ} (hn : n ≤ 2) (mirrors : Fin n → Mirror) (source : Point) :
    ∃ v : Point, v ≠ (0, 0) ∧ Escapes mirrors ⟨source, v⟩ := by
  obtain ⟨v, move, clear⟩ := atMostTwo_direct hn mirrors source
  exact ⟨v, move, .free _ move clear⟩

end OMA.S_mo_286155

/- ThreeMirrors -/

namespace OMA.S_mo_286155
open TriangleInterior

def area (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem area_rotate (a b c : Point) : area b c a = area a b c := by
  dsimp [area]; grind

private theorem distSq_swap (p q : Point) : distSq p q = distSq q p := by
  dsimp [distSq]; grind

/-- Exactly two of the triangle's three vertices belong to each supporting line. -/
def triangleSides {n : ℕ} (M : Fin n → Mirror) (x y z : Point) : Prop :=
  ∀ i, let f := (M i).signedSide
       (f x ≠ 0 ∧ f y = 0 ∧ f z = 0) ∨
       (f y ≠ 0 ∧ f z = 0 ∧ f x = 0) ∨
       (f z ≠ 0 ∧ f x = 0 ∧ f y = 0)

private theorem sides_rotate {n : ℕ} {M : Fin n → Mirror} {x y z : Point}
    (h : triangleSides M x y z) : triangleSides M y z x := by
  intro i
  have hi := h i
  dsimp at hi ⊢
  tauto

theorem shortest_escape {n : ℕ} (M : Fin n → Mirror) (s x y z : Point) (a b c : ℝ)
    (hind : area x y z ≠ 0) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a+b+c=1) (hx : s.1=a*x.1+b*y.1+c*z.1) (hy : s.2=a*x.2+b*y.2+c*z.2)
    (sides : triangleSides M x y z) :
    ∃ d : Point, d ≠ (0,0) ∧ EscapesWithinOne M ⟨s,d⟩ := by
  have atVertex (V B C : Point) (p q r : ℝ)
      (ind : area V B C ≠ 0) (pPos : 0<p) (qPos : 0<q) (rPos : 0<r)
      (sum : p+q+r=1) (sx : s.1=p*V.1+q*B.1+r*C.1) (sy : s.2=p*V.2+q*B.2+r*C.2)
      (inc : triangleSides M V B C) (hB : distSq B C ≤ distSq V B)
      (hC : distSq B C ≤ distSq C V) :
      ∃ d : Point, d ≠ (0,0) ∧ EscapesWithinOne M ⟨s,d⟩ := by
    refine ordered_triangle_escape M s V B C p q r ind pPos qPos rPos sum sx sy hB
      (by rwa [distSq_swap V C]) ?_
    intro i
    have hi := inc i
    dsimp at hi
    tauto
  by_cases first : distSq y z ≤ distSq z x
  · by_cases second : distSq y z ≤ distSq x y
    · exact atVertex x y z a b c hind ha hb hc hsum hx hy sides second first
    · exact atVertex z x y c a b (by rwa [area_rotate, area_rotate]) hc ha hb
        (by grind) (by grind) (by grind) (sides_rotate (sides_rotate sides)) (by grind) (by grind)
  · by_cases second : distSq z x ≤ distSq x y
    · exact atVertex y z x b c a (by rwa [area_rotate]) hb hc ha
        (by grind) (by grind) (by grind) (sides_rotate sides) (by grind) second
    · exact atVertex z x y c a b (by rwa [area_rotate, area_rotate]) hc ha hb
        (by grind) (by grind) (by grind) (sides_rotate (sides_rotate sides)) (by grind) (by grind)

/-- For three mirrors, some direction escapes directly or after a single
reflection. In valid disjoint configurations, the first reflecting mirror is unique. -/
theorem three_mirrors_within_one (M : Fin 3 → Mirror) (s : Point) :
    ∃ d : Point, d ≠ (0,0) ∧ EscapesWithinOne M ⟨s,d⟩ := by
  rcases ThreeLine.threeLineReduction M s with direct | triangle
  · obtain ⟨d, hd, clear⟩ := direct
    exact ⟨d, hd, .free _ hd clear⟩
  · obtain ⟨T⟩ := triangle
    refine shortest_escape M s T.x T.y T.z T.wx T.wy T.wz T.independent
      T.wx_pos T.wy_pos T.wz_pos T.weight_sum T.source_x T.source_y ?_
    intro i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨j, hj⟩
      by_cases h0 : j=0
      · exact .inl (Fin.ext h0)
      by_cases h1 : j=1
      · exact .inr (.inl (Fin.ext h1))
      exact .inr (.inr (Fin.ext (by change j=2; omega)))
    rcases cases with rfl | rfl | rfl
    · exact .inl ⟨T.x0, T.y0, T.z0⟩
    · exact .inr (.inl ⟨T.y1, T.z1, T.x1⟩)
    · exact .inr (.inr ⟨T.z2, T.x2, T.y2⟩)

/-- The sharp uniform bound for at most three mirrors. -/
theorem atMostThree_within_one {n : ℕ} (hn : n ≤ 3) (M : Fin n → Mirror) (s : Point) :
    ∃ d : Point, d ≠ (0,0) ∧ EscapesWithinOne M ⟨s,d⟩ := by
  by_cases h : n=3
  · subst n
    exact three_mirrors_within_one M s
  · obtain ⟨d, hd, clear⟩ := atMostTwo_direct (by omega : n ≤ 2) M s
    exact ⟨d, hd, .free _ hd clear⟩

theorem atMostThree_escape {n : ℕ} (hn : n ≤ 3) (M : Fin n → Mirror) (s : Point) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes M ⟨s,d⟩ := by
  obtain ⟨d, moving, path⟩ := atMostThree_within_one hn M s
  exact ⟨d, moving, path.escapes⟩

/-- Any configuration trapping every direction would need at least four mirrors. -/
theorem four_le_of_all_trapped {n : ℕ} (M : Fin n → Mirror) (s : Point)
    (trapped : ∀ d : Point, d ≠ (0,0) → ¬ Escapes M ⟨s,d⟩) : 4 ≤ n := by
  by_contra! hn
  obtain ⟨d, moving, path⟩ := atMostThree_escape (by omega : n ≤ 3) M s
  exact trapped d moving path

end OMA.S_mo_286155

/- ThreeMirrorEscape -/

namespace OMA.S_mo_286155.ThreeMirrorExample

def a : Mirror where
  startPoint := (-6, -2)
  endPoint := (3, -2)
  nondegenerate := by
    intro h
    have hx : (-6 : ℝ) = 3 := congrArg Prod.fst h
    grind

def b : Mirror where
  startPoint := (8, -6)
  endPoint := (-1, 3)
  nondegenerate := by
    intro h
    have hx : (8 : ℝ) = -1 := congrArg Prod.fst h
    grind

def c : Mirror where
  startPoint := (-2, 8)
  endPoint := (-2, -1)
  nondegenerate := by
    intro h
    have hy : (8 : ℝ) = -1 := congrArg Prod.snd h
    grind

def mirrors (i : Fin 3) : Mirror := if i = 0 then a else if i = 1 then b else c

@[simp] theorem mirrors_zero : mirrors 0 = a := rfl
@[simp] theorem mirrors_one : mirrors 1 = b := rfl
@[simp] theorem mirrors_two : mirrors 2 = c := rfl

theorem index_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  by_cases h' : i.val = 1
  · exact Or.inr (Or.inl (Fin.ext h'))
  exact Or.inr (Or.inr (Fin.ext (by change i.val = 2; omega)))

def incoming : Ray := ⟨(0, 0), (-1, -1)⟩
def outgoing : Ray := ⟨(-2, -2), (-1, 1)⟩

/-- At time two the ray hits the interior of the horizontal mirror, four ninths
of the way along it. -/
theorem incoming_hit : Hit incoming a 2 := by
  refine ⟨by grind, ⟨4 / 9, by grind, by grind, ?_⟩, ?_⟩
  · apply Prod.ext <;> dsimp [advance, incoming, a, Mirror.tangent] <;> grind
  · dsimp [incoming, a, Mirror.tangent]
    grind

theorem incoming_first (i : Fin 3) (t : ℝ) (ht : t < 2) : ¬ Hit incoming (mirrors i) t := by
  intro hit
  obtain ⟨pos, ⟨s, hs, hs', eq⟩, _⟩ := hit
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  rcases index_cases i with rfl | rfl | rfl <;>
    dsimp [advance, Mirror.tangent, mirrors, a, b, c, incoming] at hx hy <;> grind

theorem reflected_ray :
    (⟨advance incoming.origin incoming.direction 2, reflected a incoming.direction⟩ : Ray) =
    outgoing := by
  have contact : advance incoming.origin incoming.direction 2 = ((-2, -2) : Point) := by
    apply Prod.ext <;> dsimp [advance, incoming] <;> grind
  have velocity : reflected a incoming.direction = ((-1, 1) : Point) := by
    apply Prod.ext <;> dsimp [reflected, Mirror.tangent, dot, incoming, a] <;> grind
  rw [contact, velocity]
  rfl

/-- The reflected half-line never hits a mirror at a positive time. -/
theorem outgoing_clear (i : Fin 3) (t : ℝ) : ¬ Hit outgoing (mirrors i) t := by
  intro hit
  obtain ⟨pos, ⟨s, hs, hs', eq⟩, _⟩ := hit
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  rcases index_cases i with rfl | rfl | rfl <;>
    dsimp [advance, Mirror.tangent, mirrors, a, b, c, outgoing] at hx hy <;> grind

theorem incoming_escapes : Escapes mirrors incoming := by
  apply Escapes.bounce incoming 0 2 incoming_hit incoming_first
  rw [mirrors_zero, reflected_ray]
  apply Escapes.free _ _ outgoing_clear
  intro h
  have hx : (-1 : ℝ) = 0 := congrArg Prod.fst h
  grind

private theorem a_bounds {p : Point} (h : p ∈ a.closedSegment) :
    p.1 ≤ 3 ∧ p.2 = -2 := by
  obtain ⟨s, _, h1, rfl⟩ := h
  simp [a, advance, Mirror.tangent]
  grind

private theorem b_bounds {p : Point} (h : p ∈ b.closedSegment) :
    -1 ≤ p.1 ∧ p.1 + p.2 = 2 := by
  obtain ⟨s, _, h1, rfl⟩ := h
  simp [b, advance, Mirror.tangent]
  grind

private theorem c_bounds {p : Point} (h : p ∈ c.closedSegment) :
    p.1 = -2 ∧ -1 ≤ p.2 := by
  obtain ⟨s, _, h1, rfl⟩ := h
  simp [c, advance, Mirror.tangent]
  grind

private theorem ab_disjoint : Disjoint a.closedSegment b.closedSegment := by
  apply Set.disjoint_left.mpr
  intro p ha hb
  obtain ⟨_, _⟩ := a_bounds ha
  obtain ⟨_, _⟩ := b_bounds hb
  grind

private theorem ac_disjoint : Disjoint a.closedSegment c.closedSegment := by
  apply Set.disjoint_left.mpr
  intro p ha hc
  obtain ⟨_, _⟩ := a_bounds ha
  obtain ⟨_, _⟩ := c_bounds hc
  grind

private theorem bc_disjoint : Disjoint b.closedSegment c.closedSegment := by
  apply Set.disjoint_left.mpr
  intro p hb hc
  obtain ⟨_, _⟩ := b_bounds hb
  obtain ⟨_, _⟩ := c_bounds hc
  grind

theorem mirror_closures_disjoint (i j : Fin 3) (h : i ≠ j) :
    Disjoint (mirrors i).closedSegment (mirrors j).closedSegment := by
  rcases index_cases i with rfl | rfl | rfl <;>
    rcases index_cases j with rfl | rfl | rfl <;>
    simp only [mirrors_zero, mirrors_one, mirrors_two] <;>
    first | exact ab_disjoint | exact ac_disjoint | exact bc_disjoint |
            exact ab_disjoint.symm | exact ac_disjoint.symm | exact bc_disjoint.symm |
            exact False.elim (h rfl)

theorem origin_exterior (i : Fin 3) : ((0, 0) : Point) ∉ (mirrors i).closedSegment := by
  rcases index_cases i with rfl | rfl | rfl
  · rw [mirrors_zero]
    intro ha
    have hy := (a_bounds ha).2
    change (0 : ℝ) = -2 at hy
    grind
  · rw [mirrors_one]
    intro hb
    have hs := (b_bounds hb).2
    change (0 : ℝ) + 0 = 2 at hs
    grind
  · rw [mirrors_two]
    intro hc
    have hx := (c_bounds hc).1
    change (0 : ℝ) = -2 at hx
    grind


end OMA.S_mo_286155.ThreeMirrorExample

/- ThreeMirrorShadow -/

namespace OMA.S_mo_286155.ThreeMirrorExample

private theorem hitTime {d : ℝ} (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ t*d = 2 :=
  ⟨2/d, div_pos (by grind) hd, div_mul_cancel₀ _ (ne_of_gt hd)⟩

private theorem segmentParameter {r : ℝ} (hl : 0 < r) (hr : r < 9) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s*9 = r := by
  have hn : (0 : ℝ) < 9 := by grind
  exact ⟨r/9, div_pos hl hn, (div_lt_iff₀ hn).mpr (by simpa using hr),
    div_mul_cancel₀ _ (ne_of_gt hn)⟩

private theorem hitsA {x y : ℝ} (hy : y < 0) (hl : 3*y < x) (hr : 2*x < -3*y) :
    ∃ t, Hit ⟨(0,0), (x,y)⟩ a t := by
  obtain ⟨t, ht, he⟩ := hitTime (neg_pos.mpr hy)
  have lo := mul_lt_mul_of_pos_left hl ht
  have hi := mul_lt_mul_of_pos_left hr ht
  obtain ⟨s, hs, hs', eq⟩ := segmentParameter (r := t*x+6) (by grind) (by grind)
  refine ⟨t, ht, ⟨s, hs, hs', ?_⟩, ?_⟩
  · apply Prod.ext <;> dsimp [a, advance, Mirror.tangent] <;> grind
  · dsimp [a, Mirror.tangent]
    grind

private theorem hitsB {x y : ℝ} (hd : 0 < x+y) (hl : 0 < 3*x+y) (hr : 0 < 3*x+4*y) :
    ∃ t, Hit ⟨(0,0), (x,y)⟩ b t := by
  obtain ⟨t, ht, he⟩ := hitTime hd
  have lo := mul_pos ht hl
  have hi := mul_pos ht hr
  obtain ⟨s, hs, hs', eq⟩ := segmentParameter (r := 8-t*x) (by grind) (by grind)
  refine ⟨t, ht, ⟨s, hs, hs', ?_⟩, ?_⟩
  · apply Prod.ext <;> dsimp [b, advance, Mirror.tangent] <;> grind
  · dsimp [b, Mirror.tangent]
    grind

private theorem hitsC {x y : ℝ} (hx : x < 0) (hl : x < 2*y) (hr : y < -4*x) :
    ∃ t, Hit ⟨(0,0), (x,y)⟩ c t := by
  obtain ⟨t, ht, he⟩ := hitTime (neg_pos.mpr hx)
  have lo := mul_lt_mul_of_pos_left hl ht
  have hi := mul_lt_mul_of_pos_left hr ht
  obtain ⟨s, hs, hs', eq⟩ := segmentParameter (r := 8-t*y) (by grind) (by grind)
  refine ⟨t, ht, ⟨s, hs, hs', ?_⟩, ?_⟩
  · apply Prod.ext <;> dsimp [c, advance, Mirror.tangent] <;> grind
  · dsimp [c, Mirror.tangent]
    grind

/-- Every nonzero ray from the origin meets the interior of at least one
mirror transversely. In particular this configuration has no direct escape
through an endpoint or along the line of a mirror. -/
theorem all_directions_hit (v : Point) (moving : v ≠ (0,0)) :
    ∃ (i : Fin 3) (t : ℝ), Hit ⟨(0,0), v⟩ (mirrors i) t := by
  obtain ⟨x,y⟩ := v
  have nz : x ≠ 0 ∨ y ≠ 0 := by
    by_cases hx : x = 0
    · exact Or.inr (fun hy => moving (Prod.ext hx hy))
    · exact Or.inl hx
  have cover : (y < 0 ∧ 3*y < x ∧ 2*x < -3*y) ∨
      (0 < x+y ∧ 0 < 3*x+y ∧ 0 < 3*x+4*y) ∨
      (x < 0 ∧ x < 2*y ∧ y < -4*x) := by grind
  rcases cover with ⟨hy,hl,hr⟩ | ⟨hd,hl,hr⟩ | ⟨hx,hl,hr⟩
  · exact ⟨0, by simpa only [mirrors_zero] using hitsA hy hl hr⟩
  · exact ⟨1, by simpa only [mirrors_one] using hitsB hd hl hr⟩
  · exact ⟨2, by simpa only [mirrors_two] using hitsC hx hl hr⟩

end OMA.S_mo_286155.ThreeMirrorExample

/- MirrorCountThreshold -/

namespace OMA.S_mo_286155

/-- There is a bound on how many reflections are needed to find *some*
escape, uniformly across all valid configurations of this size that have
an escape. Configurations that trap every direction play no role here. -/
def UniformEscapeBoundAt (n budget : ℕ) : Prop :=
  ∀ (M : Fin n → Mirror) (s : Point),
    (∀ i j, i ≠ j → Disjoint (M i).closedSegment (M j).closedSegment) →
    (∀ i, s ∉ (M i).closedSegment) →
    (∃ v : Point, v ≠ (0,0) ∧ Escapes M ⟨s,v⟩) →
    ∃ v : Point, v ≠ (0,0) ∧ EscapesWithin M budget ⟨s,v⟩

def HasUniformEscapeBound (n : ℕ) : Prop := ∃ B, UniformEscapeBoundAt n B

/-- For every fixed mirror count of at least four, and every fixed budget,
some legal placement has a finite escape but none within that budget. -/
theorem no_uniform_escape_bound_four_add (k : ℕ) : ¬ HasUniformEscapeBound (4+k) := by
  rintro ⟨B, universal⟩
  let height := MirrorChannel.tallHeight B
  have h : 1 < height := MirrorChannel.tallHeight_gt_one B
  let M := PaddedChannel.mirrors height h k
  let p := MirrorChannel.source
  obtain ⟨v, hv, quick⟩ := universal M p (PaddedChannel.mirror_closures_disjoint height h k)
    (PaddedChannel.source_exterior height h k) (PaddedChannel.escape height h k)
  have fst_dot (q : Point) : dot (1,0) q = q.1 := by simp [dot]
  have smaller := HalfplaneExtension.transfer (MirrorChannel.mirrors height h) M (1,0) 1
    (fun i => ⟨PaddedChannel.embed k i,PaddedChannel.mirrors_embed height h k i⟩)
    (fun i q hq => by rw [fst_dot]; exact PaddedChannel.channel_left height h i q hq)
    (fun j => (PaddedChannel.old_or_right height h k j).imp_right
      (fun remote q hq => by rw [fst_dot]; exact remote q hq))
    quick (by simp [p,MirrorChannel.source,fst_dot])
  exact MirrorChannel.tall_channel_excludes B v hv smaller

/-- A mirror-count-only reflection bound exists exactly for counts zero
through three. The general finite-mirror escape conjecture is left open. -/
theorem uniform_escape_bound_iff (n : ℕ) : HasUniformEscapeBound n ↔ n ≤ 3 := by
  constructor
  · intro universal
    by_contra! many
    have eq : n = 4 + (n-4) := by omega
    exact no_uniform_escape_bound_four_add (n-4) (eq ▸ universal)
  · intro small
    refine ⟨1, ?_⟩
    intro M s _ _ _
    obtain ⟨v,hv,path⟩ := atMostThree_within_one small M s
    exact ⟨v,hv,escapesWithin_one_iff.mpr path⟩

/-- Exact classification, including sharpness at three mirrors.
For zero, one, or two mirrors every budget works; for three mirrors at
least one bounce is necessary in the worst case. For each larger mirror
count every uniform finite budget fails. -/
theorem uniform_escape_bound_at_iff (n B : ℕ) :
    UniformEscapeBoundAt n B ↔ n ≤ 2 ∨ (n = 3 ∧ 1 ≤ B) := by
  constructor
  · intro uniform
    have few := (uniform_escape_bound_iff n).mp ⟨B,uniform⟩
    by_cases two : n ≤ 2
    · exact .inl two
    have three : n = 3 := by omega
    refine .inr ⟨three, ?_⟩
    by_contra! none
    have zero : B=0 := by omega
    subst n
    subst B
    let M := ThreeMirrorExample.mirrors
    obtain ⟨v, moving, path⟩ := uniform M (0,0)
      ThreeMirrorExample.mirror_closures_disjoint ThreeMirrorExample.origin_exterior
      (atMostThree_escape (by decide) M (0,0))
    obtain ⟨i,t,hit⟩ := ThreeMirrorExample.all_directions_hit v moving
    exact (escapesWithin_zero_iff.mp path).2 i t hit
  · rintro (two | ⟨rfl, budget⟩) M s _ _ _
    · obtain ⟨v,moving,clear⟩ := atMostTwo_direct two M s
      exact ⟨v,moving,.free _ _ moving clear⟩
    · obtain ⟨v,moving,path⟩ := atMostThree_within_one (by decide) M s
      exact ⟨v,moving,(escapesWithin_one_iff.mpr path).mono budget⟩

end OMA.S_mo_286155

/- CapFlight -/

namespace OMA.S_mo_286155.ChannelCapPrefix

open MirrorChannel

/-- Between the cap levels, vertical motion points inward at either boundary. -/
structure StripState (r : Ray) : Prop where
  low : -1 ≤ r.origin.2
  high : r.origin.2 ≤ 1
  lowerIn : r.origin.2 = -1 → 0 < r.direction.2
  upperIn : r.origin.2 = 1 → r.direction.2 < 0
  moving : r.direction.2 ≠ 0

/-- The vertical distance to the next cap level is at most one plus the
absolute starting height. From the origin the first flight costs only one. -/
theorem exists_next_level {r : Ray} (p : StripState r) :
    ∃ t : ℝ, 0 < t ∧ t * |r.direction.2| ≤ 1 + |r.origin.2| ∧
      ((advance r.origin r.direction t).2 = 1 ∨ (advance r.origin r.direction t).2 = -1) := by
  rcases lt_or_gt_of_ne p.moving with neg | pos
  · have room : -1 < r.origin.2 :=
      lt_of_le_of_ne p.low (fun h => (not_lt_of_ge neg.le) (p.lowerIn h.symm))
    let t := (1 + r.origin.2) / (-r.direction.2)
    have ht : 0 < t := div_pos (by grind) (neg_pos.mpr neg)
    have length : t * (-r.direction.2) = 1 + r.origin.2 := div_mul_cancel₀ _ (neg_ne_zero.mpr p.moving)
    refine ⟨t, ht, ?_, .inr ?_⟩
    · rw [abs_of_neg neg, length]
      have h := le_abs_self r.origin.2; grind
    · change r.origin.2 + t * r.direction.2 = -1
      grind
  · have room : r.origin.2 < 1 :=
      lt_of_le_of_ne p.high (fun h => (not_lt_of_ge pos.le) (p.upperIn h))
    let t := (1 - r.origin.2) / r.direction.2
    have ht : 0 < t := div_pos (sub_pos.mpr room) pos
    have length : t * r.direction.2 = 1 - r.origin.2 := div_mul_cancel₀ _ p.moving
    refine ⟨t, ht, ?_, .inl ?_⟩
    · rw [abs_of_pos pos, length, sub_eq_add_neg]
      have h := neg_le_abs r.origin.2; grind
    · change r.origin.2 + t * r.direction.2 = 1
      grind

/-- A hit strictly inside the horizontal cap width can only be a cap hit.
It turns the vertical velocity inward and preserves horizontal velocity. -/
theorem cap_state {M : ℝ} {hM : 1 < M} {r : Ray} (p : StripState r)
    {i : Fin 4} {t : ℝ} (hit : Hit r (mirrors M hM i) t)
    (inside : |(advance r.origin r.direction t).1| < 1/2) :
    StripState (afterHit r (mirrors M hM i) t) ∧
      (afterHit r (mirrors M hM i) t).direction.1 = r.direction.1 ∧
      |(afterHit r (mirrors M hM i) t).direction.2| = |r.direction.2| := by
  obtain ⟨left, right⟩ := abs_lt.mp inside
  rcases index_cases i with rfl | rfl | rfl | rfl
  · have x := ((hit_right_iff M hM r t).mp hit).2.1
    grind
  · have x := ((hit_left_iff M hM r t).mp hit).2.1
    grind
  · have y := ((hit_top_iff r t).mp hit).2.1
    have forward : 0 < r.direction.2 := by
      change r.origin.2 + t * r.direction.2 = 1 at y
      by_contra! back
      have strict := lt_of_le_of_ne back p.moving
      have := mul_neg_of_pos_of_neg hit.1 strict
      have := p.high
      grind
    have vel : reflected (mirrors M hM 2) r.direction = (r.direction.1,-r.direction.2) :=
      reflect_top _
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · change -1 ≤ (advance _ _ _).2; rw [y]; grind
    · change (advance _ _ _).2 ≤ 1; rw [y]
    · change (advance _ _ _).2 = -1 → _; rw [y]; grind
    · intro _; change (reflected _ _).2 < 0; rw [vel]; exact neg_neg_of_pos forward
    · change (reflected _ _).2 ≠ 0; rw [vel]; exact neg_ne_zero.mpr p.moving
    · change (reflected _ _).1 = _; rw [vel]
    · change |(reflected _ _).2| = _; rw [vel]; exact abs_neg _
  · have y := ((hit_bottom_iff r t).mp hit).2.1
    have forward : r.direction.2 < 0 := by
      change r.origin.2 + t * r.direction.2 = -1 at y
      by_contra! back
      have strict := lt_of_le_of_ne back (Ne.symm p.moving)
      have := mul_pos hit.1 strict
      have := p.low
      grind
    have vel : reflected (mirrors M hM 3) r.direction = (r.direction.1,-r.direction.2) :=
      reflect_bottom _
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · change -1 ≤ (advance _ _ _).2; rw [y]
    · change (advance _ _ _).2 ≤ 1; rw [y]; grind
    · intro _; change 0 < (reflected _ _).2; rw [vel]; exact neg_pos.mpr forward
    · change (advance _ _ _).2 = 1 → _; rw [y]; grind
    · change (reflected _ _).2 ≠ 0; rw [vel]; exact neg_ne_zero.mpr p.moving
    · change (reflected _ _).1 = _; rw [vel]
    · change |(reflected _ _).2| = _; rw [vel]; exact abs_neg _

end OMA.S_mo_286155.ChannelCapPrefix

/- ChannelCapPrefix -/

namespace OMA.S_mo_286155.ChannelCapPrefix
open MirrorChannel

/-- The credit for the current height makes the first trip (one unit)
and subsequent trips (two units) fit the same recurrence. -/
private structure Stage (v : Point) (k : ℕ) (r : Ray) : Prop where
  strip : StripState r
  small : |r.origin.1| < 1/2
  oriented : 0 ≤ r.origin.1*r.direction.1
  dx : r.direction.1 = v.1
  dy : |r.direction.2| = |v.2|
  credit : |r.origin.1| *|v.2| + |r.origin.2| *|v.1| ≤ 2*(k:ℝ)*|v.1|

/-- Horizontal displacement at any time up to reaching the opposite cap line. -/
private theorem flight_bound {v : Point} {k : ℕ} {r : Ray} (stage : Stage v k r)
    {u : ℝ} (hu : 0 ≤ u) (length : u*|r.direction.2| ≤ 1+|r.origin.2|) :
    |(advance r.origin r.direction u).1| *|v.2| ≤ (2*(k:ℝ)+1)*|v.1| := by
  have tri := mul_le_mul_of_nonneg_right (abs_add_le r.origin.1 (u*r.direction.1)) (abs_nonneg v.2)
  rw [abs_mul, abs_of_nonneg hu, stage.dx] at tri
  rw [stage.dy] at length
  have next := mul_le_mul_of_nonneg_right length (abs_nonneg v.1)
  have remaining := stage.credit
  change |r.origin.1 + u*r.direction.1| *|v.2| ≤ _
  rw [stage.dx]
  grind

private theorem cap_width {v : Point} {j k : ℕ} {x : ℝ}
    (hj : k < j) (hy : v.2 ≠ 0)
    (drift : 2*(2*(j:ℝ)-1)*|v.1| < |v.2|)
    (bound : |x| *|v.2| ≤ (2*(k:ℝ)+1)*|v.1|) : |x| < 1/2 := by
  have le : (k:ℝ)+1 ≤ (j:ℝ) := by
    simpa only [Nat.cast_succ] using (Nat.cast_le.mpr hj : ((k+1:ℕ):ℝ) ≤ (j:ℝ))
  have q : 2*(k:ℝ)+1 ≤ 2*(j:ℝ)-1 := by grind
  have qb := mul_le_mul_of_nonneg_right q (abs_nonneg v.1)
  have pos := abs_pos.mpr hy
  by_contra! h
  have lower := mul_le_mul_of_nonneg_right h pos.le
  grind

/-- A finite escaping trajectory must survive the first j forced cap
reflections. During these reflections horizontal drift retains its sign.
The strict bound excludes any encounter with the endpoint of a cap. -/
theorem force_prefix (M : ℝ) (hM : 1<M) (v : Point) (j B : ℕ)
    (hy : v.2 ≠ 0) (drift : 2*(2*(j:ℝ)-1)*|v.1| < |v.2|)
    (esc : EscapesWithin (mirrors M hM) B ⟨source,v⟩) :
    j ≤ B ∧ ∃ r, EscapesWithin (mirrors M hM) (B-j) r ∧ |r.origin.1| < 1/2 ∧
      r.origin.1*r.direction.1 ≥ 0 ∧ |r.origin.2| ≤ 1 ∧
      |r.direction.1| = |v.1| ∧ |r.direction.2| = |v.2| := by
  have advanceSteps (k : ℕ) (hj : k ≤ j) :
      k ≤ B ∧ ∃ r, EscapesWithin (mirrors M hM) (B-k) r ∧ Stage v k r := by
    induction k with
    | zero =>
      refine ⟨Nat.zero_le _, ⟨source,v⟩, by simpa using esc, ?_⟩
      exact {
        strip := ⟨by simp [source], by simp [source], by simp [source], by simp [source], hy⟩
        small := by dsimp [source]; rw [abs_zero]; grind
        oriented := by simp [source]
        dx := rfl
        dy := rfl
        credit := by simp [source] }
    | succ k ih =>
      obtain ⟨hkB, r, path, stage⟩ := ih (by omega)
      obtain ⟨t, ht, len, endpoint⟩ := exists_next_level stage.strip
      have small : |(advance r.origin r.direction t).1| < 1/2 :=
        cap_width hj hy drift (flight_bound stage ht.le len)
      have target : ∃ i, Hit r (mirrors M hM i) t := by
        obtain ⟨l,h⟩ := abs_lt.mp small
        rcases endpoint with top | bottom
        · exact ⟨2,(hit_top_iff r t).mpr ⟨ht,top,l,h,stage.strip.moving⟩⟩
        · exact ⟨3,(hit_bottom_iff r t).mpr ⟨ht,bottom,l,h,stage.strip.moving⟩⟩
      obtain ⟨i, obstruction⟩ := target
      cases budget : B-k with
      | zero =>
        rw [budget] at path
        exact False.elim ((escapesWithin_zero_iff.mp path).2 i t obstruction)
      | succ d =>
        rw [budget] at path
        cases path with
        | free _ _ _ clear => exact False.elim (clear i t obstruction)
        | bounce _ _ h u hit first tail =>
          have early : u ≤ t := le_of_not_gt fun later => first i t later obstruction
          have len' := (mul_le_mul_of_nonneg_right early (abs_nonneg r.direction.2)).trans len
          have bound := flight_bound stage hit.1.le len'
          have small' := cap_width hj hy drift bound
          obtain ⟨strip, dx, dy⟩ := cap_state stage.strip hit small'
          have kcast : ((k+1:ℕ):ℝ) = (k:ℝ)+1 := Nat.cast_succ _
          refine ⟨by omega, _, ?_, {
            strip := strip
            small := small'
            oriented := ?_
            dx := dx.trans stage.dx
            dy := dy.trans stage.dy
            credit := ?_ }⟩
          · rwa [show B-(k+1) = d by omega]
          · rw [dx]
            change 0 ≤ (r.origin.1+u*r.direction.1)*r.direction.1
            have inc := mul_nonneg hit.1.le (mul_self_nonneg r.direction.1)
            have old := stage.oriented
            grind
          · have ybound := abs_le.mpr ⟨strip.low, strip.high⟩
            have yscaled := mul_le_mul_of_nonneg_right ybound (abs_nonneg v.1)
            change |(advance r.origin r.direction u).1| *|v.2| +
              |(afterHit r _ u).origin.2| *|v.1| ≤ 2*(((k+1):ℕ):ℝ)*|v.1|
            rw [kcast]
            grind
  obtain ⟨hj, r, path, stage⟩ := advanceSteps j (Nat.le_refl _)
  exact ⟨hj, r, path, stage.small, stage.oriented, abs_le.mpr ⟨stage.strip.low,stage.strip.high⟩,
    congrArg abs stage.dx, stage.dy⟩

end OMA.S_mo_286155.ChannelCapPrefix

/- ChannelWallTail -/

namespace OMA.S_mo_286155.ChannelWallTail

open MirrorChannel

/-- A ray already pointing away from the center line needs at most one unit
of horizontal travel to its first vertical wall. After each reflection, two
units suffice. Short horizontal plates can only shorten a first-hit leg. -/
theorem no_escape (M : ℝ) (hM : 1 < M) (k : ℕ) (L : ℝ) (r : Ray)
    (hL : 0≤L) (hx : r.direction.1≠0) (inner : |r.origin.1|<1/2)
    (aligned : 0≤r.origin.1*r.direction.1) (slope : |r.direction.2|≤L*|r.direction.1|)
    (height : |r.origin.2|+(2*(k:ℝ)+1)*L<M) :
    ¬ EscapesWithin (mirrors M hM) k r := by
  have bounds := abs_lt.mp inner
  have side : ChannelLargeSlope.horizontal r.origin r.direction := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact .inr ⟨h,by grind,by grind⟩
    · exact .inl ⟨h,by grind,by grind⟩
  have cap : |r.origin.2| + 1*L < M := by
    have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL
    grind
  obtain ⟨j,T,wall,dist⟩ := ChannelLargeSlope.wall_within M hM L 1 hL side slope cap
    (fun h => by
      have := nonneg_of_mul_nonneg_left aligned h
      grind)
    (fun h => by
      have := nonpos_of_mul_nonneg_left aligned h
      grind)
  intro path
  cases path with
  | free k r moving clear => exact clear j T wall
  | bounce n r i t hit first tail =>
    have early : t ≤ T := le_of_not_gt (fun late => first j T late wall)
    have w := le_trans (mul_le_mul_of_nonneg_right early (abs_nonneg r.direction.1)) dist
    have y := ChannelLargeSlope.height_bound r.origin r.direction L t 1 hL hit.1 slope w
    obtain ⟨side',x',y'⟩ := ChannelLargeSlope.after_contact M hM r i t side hit
    apply ChannelLargeSlope.no_escape_of_guard M hM n L _ hL _ tail
    refine ⟨side', by rw [x',y']; exact slope, ?_⟩
    change |(advance r.origin r.direction t).2| + 2*((n:ℝ)+1)*L < M
    simp only [Nat.cast_succ] at height
    grind

end OMA.S_mo_286155.ChannelWallTail

/- ChannelSharpLower -/

namespace OMA.S_mo_286155.ChannelSharpLower

open MirrorChannel

/-- Either j caps are forced before the slope reaches the next threshold,
or all B+1 of the initial cap encounters are forced. -/
private theorem slope_band (B : ℕ) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 < Y) :
    (∃ j : ℕ, j ≤ B ∧ 2*(2*(j:ℝ)-1)*X < Y ∧ Y ≤ (4*(j:ℝ)+2)*X) ∨
    2*(2*((B+1:ℕ):ℝ)-1)*X < Y := by
  induction B with
  | zero =>
    by_cases upper : Y ≤ 2*X
    · left
      exact ⟨0, Nat.le_refl _, by simp; grind, by simpa using upper⟩
    · right
      simp
      grind
  | succ B ih =>
    rcases ih with ⟨j,hj,lo,hi⟩ | next
    · exact Or.inl ⟨j, Nat.le_trans hj (Nat.le_succ _), lo, hi⟩
    · by_cases hi : Y ≤ (4*((B+1:ℕ):ℝ)+2)*X
      · exact Or.inl ⟨B+1,Nat.le_refl _,next,hi⟩
      · right
        simp only [Nat.cast_succ] at *
        grind

/-- The two odd counts 2j+1 and 4k−2j−1 add up to 4k and differ by at
least two. Their product is at most 4k²−1. -/
private theorem height_budget {k j : ℕ} (hk : 0 < k) (hj : j ≤ 2*k-1) :
    1 + (2*(((2*k-1-j):ℕ):ℝ)+1)*(4*(j:ℝ)+2) < 8*(k:ℝ)*(k:ℝ) := by
  have h2 : 1 ≤ 2*k := by omega
  rw [Nat.cast_sub hj, Nat.cast_sub h2]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  by_cases less : j < k
  · have gap : ((j+1 : ℕ) : ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_succ] at gap
    have sq := mul_nonneg
      (show 0 ≤ 2*(k:ℝ)-2*(j:ℝ)-2 by grind)
      (show 0 ≤ 2*(k:ℝ)-2*(j:ℝ) by grind)
    grind
  · have gap : (k:ℝ) ≤ (j:ℝ) := Nat.cast_le.mpr (by omega)
    have sq := mul_nonneg
      (show 0 ≤ 2*(j:ℝ)-2*(k:ℝ) by grind)
      (show 0 ≤ 2*(j:ℝ)-2*(k:ℝ)+2 by grind)
    grind

/-- For walls of half-height at least 8k², every escape from the origin
takes at least 2k reflections. -/
theorem no_short_escape (k : ℕ) (hk : 0 < k) (M : ℝ) (hM : 1 < M)
    (tall : 8*(k:ℝ)*(k:ℝ) ≤ M) (v : Point) (moving : v ≠ (0,0)) :
    ¬ EscapesWithin (mirrors M hM) (2*k-1) ⟨source,v⟩ := by
  let B := 2*k-1
  change ¬ EscapesWithin (mirrors M hM) B ⟨source,v⟩
  by_cases vertical : v.1 = 0
  · have hy : v.2 ≠ 0 := fun h => moving (Prod.ext vertical h)
    apply ChannelSmallSlope.no_escape M hM B (4*((B:ℝ)+1)+1) v (by grind) hy
    rw [vertical,abs_zero,mul_zero]
    exact abs_nonneg _
  by_cases flat : v.2 = 0
  · apply ChannelWallTail.no_escape M hM B 0 ⟨source,v⟩ (le_refl _) vertical
    · change |(0:ℝ)| < 1/2
      rw [abs_zero]
      grind
    · change 0 ≤ 0*v.1
      rw [zero_mul]
    · change |v.2| ≤ 0*|v.1|
      rw [flat,abs_zero,zero_mul]
    · change |(0:ℝ)|+_ < M
      rw [abs_zero,mul_zero,zero_add]
      grind
  intro esc
  have positive := abs_pos.mpr flat
  rcases slope_band B |v.1| |v.2| (abs_nonneg _) positive with ⟨j,hj,lo,hi⟩ | all
  · obtain ⟨_,r,remaining,inner,aligned,level,xmag,ymag⟩ :=
      ChannelCapPrefix.force_prefix M hM v j B flat lo esc
    have nz : r.direction.1 ≠ 0 := by
      intro h
      rw [h,abs_zero] at xmag
      exact vertical (abs_eq_zero.mp xmag.symm)
    have hj0 := Nat.cast_nonneg (α := ℝ) j
    apply (ChannelWallTail.no_escape M hM (B-j) (4*(j:ℝ)+2) r (by grind) nz inner aligned
      (by rw [xmag,ymag]; exact hi) ?_) remaining
    have bound := height_budget hk hj
    change |r.origin.2|+(2*(((2*k-1-j):ℕ):ℝ)+1)*(4*(j:ℝ)+2) < M
    grind
  · have impossible := (ChannelCapPrefix.force_prefix M hM v (B+1) B flat all esc).1
    omega

theorem height200 (v : Point) (moving : v ≠ (0,0)) :
    ¬ EscapesWithin (mirrors 200 (by grind)) 9 ⟨source,v⟩ :=
  no_short_escape 5 (by decide) 200 (by grind) (by grind) v moving

end OMA.S_mo_286155.ChannelSharpLower

/- ChannelWallRun -/

namespace OMA.S_mo_286155.MirrorChannel

private noncomputable def wallRay (a H w v : ℝ) : Ray := ⟨(w,v*H),(-w*a,v)⟩

/-- Once the ray is beyond the horizontal plates, the only possible contact
is the opposite vertical wall after exactly one width of travel. Its endpoints
are transparent, so the inequality testing this contact is strict. -/
private theorem wall_leg (M : ℝ) (hM : 1<M) (K a : ℝ) (hK : 1≤K)
    (rel : 4*K*a=1) (ha : 0<a) (H w v : ℝ) (hsw : w=1 ∨ w= -1)
    (hsv : v=1 ∨ v= -1) (lo : 2*K≤H) :
    (∀ j t, Hit (wallRay a H w v) (mirrors M hM j) t → t=8*K ∧ H+8*K<M) ∧
    (H+8*K<M → ∃ i, Hit (wallRay a H w v) (mirrors M hM i) (8*K) ∧
      afterHit (wallRay a H w v) (mirrors M hM i) (8*K) =
        wallRay a (H+8*K) (-w) v) := by
  let r := wallRay a H w v
  have xx (t : ℝ) : (advance r.origin r.direction t).1 = w*(1-t*a) := by
    dsimp [advance, r, wallRay]; ring
  have yy (t : ℝ) : (advance r.origin r.direction t).2 = v*(H+t) := by
    dsimp [advance, r, wallRay]; ring
  have width : (8*K)*a=2 := by linarith
  have endX : (advance r.origin r.direction (8*K)).1 = -w := by rw [xx, width]; ring
  have Tpos : 0<8*K := by linarith
  have noPlate (t : ℝ) (ht : 0<t) :
      (advance r.origin r.direction t).2≠1 ∧ (advance r.origin r.direction t).2≠ -1 := by
    rw [yy]
    rcases hsv with h|h <;> rw [h] <;> constructor <;> linarith
  have timeEq (t : ℝ) (ht : 0<t)
      (hx : (advance r.origin r.direction t).1=1 ∨ (advance r.origin r.direction t).1= -1) :
      t=8*K := by
    rw [xx] at hx
    have pos := mul_pos ht ha
    have eq : t*a=2 := by
      rcases hsw with h|h <;> rw [h] at hx <;> rcases hx with hx|hx <;> linarith
    exact mul_right_cancel₀ ha.ne' (eq.trans width.symm)
  have bound (t : ℝ) (ht : 0<t) (height : -M<(advance r.origin r.direction t).2
      ∧ (advance r.origin r.direction t).2<M) : H+t<M := by
    rw [yy] at height
    rcases hsv with h|h <;> rw [h] at height <;> rcases height with ⟨h₁,h₂⟩ <;> linarith
  constructor
  · intro j t hit
    rcases index_cases j with rfl|rfl|rfl|rfl
    · obtain ⟨ht,hx,l,u,_⟩ := (hit_right_iff M hM _ _).mp hit
      have e := timeEq t ht (.inl hx)
      exact ⟨e, e ▸ bound t ht ⟨l,u⟩⟩
    · obtain ⟨ht,hx,l,u,_⟩ := (hit_left_iff M hM _ _).mp hit
      have e := timeEq t ht (.inr hx)
      exact ⟨e, e ▸ bound t ht ⟨l,u⟩⟩
    · obtain ⟨ht,hy,_⟩ := (hit_top_iff _ _).mp hit
      exact False.elim ((noPlate t ht).1 hy)
    · obtain ⟨ht,hy,_⟩ := (hit_bottom_iff _ _).mp hit
      exact False.elim ((noPlate t ht).2 hy)
  · intro low
    have ys : -M<(advance r.origin r.direction (8*K)).2 ∧
        (advance r.origin r.direction (8*K)).2<M := by
      rw [yy]
      rcases hsv with h|h <;> rw [h] <;> constructor <;> linarith
    have upd : advance r.origin r.direction (8*K) = (-w,v*(H+8*K)) :=
      Prod.ext endX (yy _)
    rcases hsw with wh|wh
    · refine ⟨1, (hit_left_iff M hM r _).mpr ⟨Tpos, endX.trans (by rw [wh]), ys.1,ys.2, ?_⟩, ?_⟩
      · change -w*a≠0
        rw [wh]; linarith
      · change (⟨advance r.origin r.direction (8*K), reflected (leftWall M hM) r.direction⟩ : Ray) = _
        rw [upd, reflect_left]
        simp [r,wallRay]
    · refine ⟨0, (hit_right_iff M hM r _).mpr ⟨Tpos, endX.trans (by rw [wh]; norm_num), ys.1,ys.2, ?_⟩, ?_⟩
      · change -w*a≠0
        rw [wh]; linarith
      · change (⟨advance r.origin r.direction (8*K), reflected (rightWall M hM) r.direction⟩ : Ray) = _
        rw [upd, reflect_right]
        simp [r,wallRay]

theorem wall_run (M : ℝ) (hM : 1<M) (K a : ℝ) (hK : 1≤K) (rel : 4*K*a=1)
    (ha : 0<a) (q : ℕ) (H w v : ℝ) (hsw : w=1∨w= -1) (hsv : v=1∨v= -1)
    (lo : 2*K≤H) (sum : H+8*K*(q:ℝ)=M-6*K) :
    EscapesWithin (mirrors M hM) q ⟨(w,v*H),(-w*a,v)⟩ := by
  change EscapesWithin _ q (wallRay a H w v)
  induction q generalizing H w with
  | zero =>
    obtain ⟨onlyWall,_⟩ := wall_leg M hM K a hK rel ha H w v hsw hsv lo
    apply EscapesWithin.free
    · intro he
      have : v=0 := congrArg Prod.snd he
      rcases hsv with hv|hv <;> linarith
    · intro j t hit
      have high := (onlyWall j t hit).2
      simp at sum
      linarith
  | succ q ih =>
    obtain ⟨onlyWall,existsWall⟩ := wall_leg M hM K a hK rel ha H w v hsw hsv lo
    rw [Nat.cast_succ] at sum
    have sum' : (H+8*K)+8*K*(q:ℝ) = M-6*K := by linarith
    have nonnegative := mul_nonneg (show 0≤8*K by linarith) (Nat.cast_nonneg (α:=ℝ) q)
    obtain ⟨i,hit,update⟩ := existsWall (by linarith)
    apply EscapesWithin.bounce q _ i (8*K) hit
    · intro j u hu hj
      exact (ne_of_lt hu) (onlyWall j u hj).1
    · rw [update]
      apply ih (H+8*K) (-w) (by rcases hsw with h|h <;> simp [h])
      · linarith
      · exact sum'

end OMA.S_mo_286155.MirrorChannel

/- ChannelOptimalWitness -/

namespace OMA.S_mo_286155.MirrorChannel

private abbrev shortRay (x e a : ℝ) : Ray := ⟨(x,e),(a,-e)⟩

/-- After the last plate, the next crossing of a plate's supporting line
is already beyond its endpoint. The next reflection is the right wall. -/
private theorem firstLong {M : ℝ} {hM : 1<M} {K a e : ℝ} {q : ℕ}
    (hK : 1≤K) (ha : 0<a) (rel : 4*K*a=1) (hm : 2*K<M) (sign : e=1 ∨ e= -1)
    (tail : EscapesWithin (mirrors M hM) q ⟨(1,(-e)*(2*K)),(-a,-e)⟩) :
    EscapesWithin (mirrors M hM) (q+1) (shortRay ((2*K-1)*a) e a) := by
  let x := (2*K-1)*a
  let T := 2*K+1
  let r := shortRay x e a
  have posT : 0<T := by dsimp [T]; grind
  have posX : 0<x := mul_pos (by grind) ha
  have x1 : x+T*a=1 := by dsimp [x,T]; grind
  have y1 : e+T*(-e)=(-e)*(2*K) := by dsimp [T]; grind
  have hit : Hit r (mirrors M hM 0) T := by
    rw [mirrors_zero]
    apply (hit_right_iff M hM r T).mpr
    change 0<T ∧ x+T*a=1 ∧ -M<e+T*(-e) ∧ e+T*(-e)<M ∧ a≠0
    rcases sign with rfl|rfl <;> grind
  refine EscapesWithin.bounce q r 0 T hit (first_of_clear_before M hM r T ?_ ?_) ?_
  · intro t ht before
    change x+t*a≠1 ∧ x+t*a≠ -1
    have := mul_lt_mul_of_pos_right before ha
    have := mul_pos ht ha
    grind
  · intro t ht before atPlate
    change e+t*(-e)=1 ∨ e+t*(-e)= -1 at atPlate
    change x+t*a ≤ -(1/2) ∨ 1/2≤x+t*a
    have eq : t=2 := by rcases sign with rfl|rfl <;> grind
    right; subst t; dsimp [x]; grind
  · have eq : afterHit r (mirrors M hM 0) T = ⟨(1,(-e)*(2*K)),(-a,-e)⟩ := by
      rw [afterHit,mirrors_zero,reflect_right]
      change (Ray.mk (x+T*a,e+T*(-e)) (-a,-e)) = _
      rw [x1,y1]
    rwa [eq]

/-- Successive short-plate hits consume two time units. Their x coordinate
increases by 2a, ending at (2K−1)a, strictly inside the last plate. -/
private theorem plateRun {M : ℝ} {hM : 1<M} {K a : ℝ} {budget : ℕ}
    (ha : 0<a) (rel : 4*K*a=1)
    (done : ∀ e : ℝ, e=1 ∨ e= -1 →
      EscapesWithin (mirrors M hM) budget (shortRay ((2*K-1)*a) e a))
    (q : ℕ) (x e : ℝ) (sign : e=1 ∨ e= -1) (hx : 0<x)
    (span : x+2*(q:ℝ)*a=(2*K-1)*a) :
    EscapesWithin (mirrors M hM) (q+budget) (shortRay x e a) := by
  induction q generalizing x e with
  | zero =>
    have eq : x=(2*K-1)*a := by simpa using span
    simpa [eq] using done e sign
  | succ q ih =>
    rw [Nat.cast_succ] at span
    have rem := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) ha.le
    have afterX : 0<x+2*a := by grind
    have beforeEnd : x+2*a < 1/2 := by grind
    let r := shortRay x e a
    have next := ih (x+2*a) (-e) (by rcases sign with rfl|rfl <;> grind) afterX (by grind)
    have first := first_of_clear_before M hM r 2 (by
      intro t ht before
      change x+t*a≠1 ∧ x+t*a≠ -1
      have := mul_pos ht ha
      have := mul_lt_mul_of_pos_right before ha
      grind) (by
      intro t ht before atPlate
      change e+t*(-e)=1 ∨ e+t*(-e)= -1 at atPlate
      rcases sign with rfl|rfl <;> grind)
    have leg (i : Fin 4) (hit : Hit r (mirrors M hM i) 2)
        (out : reflected (mirrors M hM i) r.direction = (a,e)) :
        EscapesWithin (mirrors M hM) (q+budget+1) r := by
      refine EscapesWithin.bounce _ r i 2 hit first ?_
      have eq : afterHit r (mirrors M hM i) 2 = shortRay (x+2*a) (-e) a := by
        rw [afterHit,out]
        change (Ray.mk (x+2*a,e+2*(-e)) (a,e)) = ⟨(x+2*a,-e),(a,-(-e))⟩
        rw [neg_neg, show e+2*(-e) = -e by grind]
      rwa [eq]
    rw [Nat.succ_add]
    rcases sign with rfl|rfl
    · apply leg 3
      · rw [mirrors_three]; apply (hit_bottom_iff _ _).mpr
        change 0<(2:ℝ) ∧ 1+2*(-1)= -1 ∧ -(1/2)<x+2*a ∧ x+2*a<1/2 ∧ (-1:ℝ)≠0
        grind
      · rw [mirrors_three,reflect_bottom]; dsimp [r,shortRay]; simp
    · apply leg 2
      · rw [mirrors_two]; apply (hit_top_iff _ _).mpr
        change 0<(2:ℝ) ∧ -1+2*(-(-1))=1 ∧ -(1/2)<x+2*a ∧ x+2*a<1/2 ∧ (-(-1):ℝ)≠0
        grind
      · rw [mirrors_two,reflect_top]; dsimp [r,shortRay]; simp

theorem squareHeight_gt_one (k : ℕ) (hk : 1≤k) : 1 < 8*(k:ℝ)^2 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ k by grind)
  grind

/-- A concrete escape with k plate contacts followed by k wall contacts,
for every positive k at height 8k². -/
theorem square_height_upper (k : ℕ) (hk : 1≤k) :
    EscapesWithin (mirrors (8*(k:ℝ)^2) (squareHeight_gt_one k hk)) (2*k)
      ⟨source,(1/(4*(k:ℝ)),1)⟩ := by
  cases k with
  | zero => omega
  | succ n =>
    let K := ((n+1 : ℕ):ℝ)
    let M := 8*K^2
    let a := 1/(4*K)
    have hM : 1<M := squareHeight_gt_one (n+1) hk
    have kn : K=(n:ℝ)+1 := Nat.cast_succ _
    have nn := Nat.cast_nonneg (α:=ℝ) n
    have hK : 1≤K := by grind
    have den : 0<4*K := by grind
    have ha : 0<a := div_pos zero_lt_one den
    have rel : 4*K*a=1 := by dsimp [a]; rw [one_div,mul_inv_cancel₀ den.ne']
    have ha' : a<1/2 := by
      have aux := mul_le_mul_of_nonneg_right hK ha.le
      grind
    have kk : K≤K^2 := by
      have aux := mul_le_mul_of_nonneg_right hK (show 0≤K by grind)
      grind
    have done (e : ℝ) (s : e=1 ∨ e= -1) :
        EscapesWithin (mirrors M hM) (n+1) (shortRay ((2*K-1)*a) e a) := by
      apply firstLong hK ha rel (by dsimp [M]; grind) s
      have vSign : -e=1 ∨ -e= -1 := by rcases s with rfl|rfl <;> grind
      have exactHeight : 2*K+8*K*(n:ℝ)=M-6*K := by
        dsimp [M]; rw [kn]; grind
      have tail := wall_run M hM K a hK rel ha n (2*K) 1 (-e) (.inl rfl) vSign
        (le_refl _) exactHeight
      simpa only [neg_one_mul] using tail
    let r : Ray := ⟨source,(a,1)⟩
    have hit : Hit r (mirrors M hM 2) 1 := by
      rw [mirrors_two]; apply (hit_top_iff _ _).mpr
      change 0<(1:ℝ) ∧ 0+1*1=1 ∧ -(1/2)<0+1*a ∧ 0+1*a<1/2 ∧ (1:ℝ)≠0
      grind
    have first := first_of_clear_before M hM r 1 (by
      intro t ht before
      change 0+t*a≠1 ∧ 0+t*a≠ -1
      have := mul_lt_mul_of_pos_right before ha
      have := mul_pos ht ha
      grind) (by
      intro t ht before plate
      change 0+t*1=1 ∨ 0+t*1= -1 at plate
      grind)
    have update : afterHit r (mirrors M hM 2) 1 = shortRay a 1 a := by
      rw [afterHit,mirrors_two,reflect_top]
      dsimp [r,source,advance,shortRay]
      simp
    have span : a+2*(n:ℝ)*a=(2*K-1)*a := by rw [kn]; grind
    have tail := plateRun ha rel done n a 1 (.inl rfl) ha span
    have path := EscapesWithin.bounce _ r 2 1 hit first (update.symm ▸ tail)
    have count : n+(n+1)+1 = 2*(n+1) := by omega
    rw [count] at path
    exact path

end OMA.S_mo_286155.MirrorChannel

/- ChannelWitness -/

namespace OMA.S_mo_286155.MirrorChannel

private theorem tall : (1 : ℝ) < 200 := by norm_num
private noncomputable abbrev walls := mirrors 200 tall
private abbrev launch (x y vx vy : ℝ) : Ray := ⟨(x,y),(vx,vy)⟩

private theorem certifiedStep {k : ℕ} {r next : Ray} {i : Fin 4} {t : ℝ}
    (hit : Hit r (walls i) t) (first : ∀ j u, u<t → ¬Hit r (walls j) u)
    (update : afterHit r (walls i) t = next) (tail : EscapesWithin walls k next) :
    EscapesWithin walls (k+1) r :=
  EscapesWithin.bounce k r i t hit first (update.symm ▸ tail)

private theorem splitContact {r : Ray} {j : Fin 4} {u : ℝ} (h : Hit r (walls j) u) :
    (0<u ∧ (advance r.origin r.direction u).1=1 ∧
      -200<(advance r.origin r.direction u).2 ∧ (advance r.origin r.direction u).2<200) ∨
    (0<u ∧ (advance r.origin r.direction u).1= -1 ∧
      -200<(advance r.origin r.direction u).2 ∧ (advance r.origin r.direction u).2<200) ∨
    (0<u ∧ (advance r.origin r.direction u).2=1 ∧
      -(1/2)<(advance r.origin r.direction u).1 ∧ (advance r.origin r.direction u).1<1/2) ∨
    (0<u ∧ (advance r.origin r.direction u).2= -1 ∧
      -(1/2)<(advance r.origin r.direction u).1 ∧ (advance r.origin r.direction u).1<1/2) := by
  rcases index_cases j with rfl|rfl|rfl|rfl
  · obtain ⟨ht,hx,hl,hh,_⟩ := (hit_right_iff 200 tall _ _).mp h
    exact .inl ⟨ht,hx,hl,hh⟩
  · obtain ⟨ht,hx,hl,hh,_⟩ := (hit_left_iff 200 tall _ _).mp h
    exact .inr (.inl ⟨ht,hx,hl,hh⟩)
  · obtain ⟨ht,hy,hl,hh,_⟩ := (hit_top_iff _ _).mp h
    exact .inr (.inr (.inl ⟨ht,hy,hl,hh⟩))
  · obtain ⟨ht,hy,hl,hh,_⟩ := (hit_bottom_iff _ _).mp h
    exact .inr (.inr (.inr ⟨ht,hy,hl,hh⟩))

/-- At each row the target time, lack of an earlier contact (including other
mirrors), and resulting velocity and contact position are checked exactly. -/
macro "verify_channel_bounce " i:term "," t:term "," nextR:term : tactic =>
  `(tactic| (
    refine certifiedStep (i:=$i) (t:=$t) (next:=$nextR) ?_ ?_ ?_ ?_
    · norm_num [walls, mirrors_zero, mirrors_one, mirrors_two, mirrors_three, hit_right_iff,
        hit_left_iff, hit_top_iff, hit_bottom_iff, advance, launch]
    · intro j u earlier hit
      obtain h := splitContact hit
      rcases h with ⟨hp,he,hl,hh⟩ | ⟨hp,he,hl,hh⟩ | ⟨hp,he,hl,hh⟩ | ⟨hp,he,hl,hh⟩ <;>
        dsimp only [advance, launch] at he hl hh <;> linarith
    · norm_num [afterHit, walls, mirrors_zero, mirrors_one, mirrors_two, mirrors_three,
        reflect_right, reflect_left, reflect_top, reflect_bottom, advance, launch]))

set_option maxHeartbeats 400000 in
/-- At height 200 this ray hits the short plates five times, then the tall
walls five times. After the right-wall hit at height −170 it escapes. -/
theorem height200_escape_within_ten :
    EscapesWithin (mirrors 200 tall) 10 ⟨source,(1/20,1)⟩ := by
  change EscapesWithin walls 10 (launch 0 0 (1/20) 1)
  verify_channel_bounce 2, 1,  launch (1/20) 1 (1/20) (-1)
  verify_channel_bounce 3, 2,  launch (3/20) (-1) (1/20) 1
  verify_channel_bounce 2, 2,  launch (5/20) 1 (1/20) (-1)
  verify_channel_bounce 3, 2,  launch (7/20) (-1) (1/20) 1
  verify_channel_bounce 2, 2,  launch (9/20) 1 (1/20) (-1)
  verify_channel_bounce 0, 11, launch 1 (-10) (-1/20) (-1)
  verify_channel_bounce 1, 40, launch (-1) (-50) (1/20) (-1)
  verify_channel_bounce 0, 40, launch 1 (-90) (-1/20) (-1)
  verify_channel_bounce 1, 40, launch (-1) (-130) (1/20) (-1)
  verify_channel_bounce 0, 40, launch 1 (-170) (-1/20) (-1)
  apply EscapesWithin.free
  · intro e
    have : (-1:ℝ)=0 := congrArg Prod.snd e
    norm_num at this
  · intro j u hit
    obtain h := splitContact hit
    rcases h with ⟨hp,he,hl,hh⟩ | ⟨hp,he,hl,hh⟩ | ⟨hp,he,hl,hh⟩ | ⟨hp,he,hl,hh⟩ <;>
      dsimp only [advance, launch] at he hl hh <;> linarith

end OMA.S_mo_286155.MirrorChannel

/- ChannelOptimality -/

namespace OMA.S_mo_286155.MirrorChannel

/-- For this source and layout an escape with at most B reflections exists
exactly when B is at least 2k. This quantifies over every launch direction. -/
theorem square_height_minimum (k : ℕ) (hk : 1 ≤ k) (B : ℕ)
    (hM : 1 < 8*(k:ℝ)^2) :
    (∃ v : Point, v ≠ (0,0) ∧
      EscapesWithin (mirrors (8*(k:ℝ)^2) hM) B ⟨source,v⟩) ↔ 2*k ≤ B := by
  constructor
  · rintro ⟨v,moving,path⟩
    by_contra! smaller
    have lower := ChannelSharpLower.no_short_escape k (by omega) _ hM
      (by rw [pow_two]; grind) v moving
    exact lower (path.mono (by omega))
  · intro budget
    refine ⟨(1/(4*(k:ℝ)),1), ?_, (square_height_upper k hk).mono budget⟩
    intro zero
    exact one_ne_zero (congrArg Prod.snd zero)

/-- A concrete instance of the sharp threshold. -/
theorem height200_minimum (B : ℕ) :
    (∃ v : Point, v ≠ (0,0) ∧ EscapesWithin (mirrors 200 (by grind)) B ⟨source,v⟩)
      ↔ 10 ≤ B := by
  constructor
  · rintro ⟨v,moving,path⟩
    by_contra! smaller
    exact ChannelSharpLower.height200 v moving (path.mono (by omega))
  · intro budget
    refine ⟨(1/20,1), ?_, height200_escape_within_ten.mono budget⟩
    intro zero
    exact one_ne_zero (congrArg Prod.snd zero)

end OMA.S_mo_286155.MirrorChannel

#print axioms OMA.S_mo_286155.uniform_escape_bound_at_iff
#print axioms OMA.S_mo_286155.MirrorChannel.square_height_minimum
#print axioms OMA.S_mo_286155.MirrorChannel.height200_minimum
