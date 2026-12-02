import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The right mirror after a horizontal return

Exact departure heights after a horizontal reflection constrain the next right contact.
See ObtuseRightApproach.md for the geometry.

Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `lake env lean ObtuseRightApproachProof.lean` in a project with these dependencies.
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

theorem own_turn {m : Mirror} {k : ℝ} (onLine : side m k 0) (v : Point) :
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

theorem horizontal_nondecrease {m : Mirror} {k t : ℝ} {r : Ray}
    (line : side m k 0) (origin : 0≤sideValue k r.origin) (hit : Hit r m t) :
    r.direction.1≤(reflected m r.direction).1 := by
  have loc := at_point line hit
  rw [sideValue_advance] at loc
  have rate : sideValue k r.direction≤0 := by
    by_contra! bad
    linarith only [loc,origin,mul_pos hit.1 bad]
  have form := AcuteCapRates.reflection line r.direction.1 r.direction.2
  rw [Prod.eta] at form
  rw [form]
  dsimp [sideValue] at rate
  have gain : 0≤AcuteCapRates.kick k r.direction.1 r.direction.2 := by
    unfold AcuteCapRates.kick
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith only [rate]))
      (AcuteCapRates.denom_pos k).le
  change r.direction.1≤r.direction.1+AcuteCapRates.kick k r.direction.1 r.direction.2
  linarith only [gain]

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

/-- From one reflecting segment to another at fixed speed, the
separation gives a positive lower bound on flight time. -/
theorem flight_lower_bound {n : ℕ} (ms : Fin n → Mirror) {δ E : ℝ}
    (energy_positive : 0<E)
    (gap : ∀ i j, i≠j → ∀ z ∈ (ms i).closedSegment,
      ∀ w ∈ (ms j).closedSegment, δ≤MirrorSeparation.distance z w)
    {r : Ray} {j i : Fin n} {t : ℝ}
    (here : r.origin ∈ (ms j).reflectingSegment) (hit : Hit r (ms i) t)
    (energy : dot r.direction r.direction=E) : δ/(2*(1+E))≤t := by
  have diff : j≠i := by
    intro id
    subst j
    exact MirrorSeparation.no_immediate_repeat here hit
  have lower := gap j i diff r.origin (MirrorSeparation.reflecting_closed here) _
    (MirrorSeparation.reflecting_closed hit.2.1)
  rw [flight_distance _ _ _ hit.1.le] at lower
  have vbox := ObtusePhaseTermination.speed_bound energy
  have und : |r.direction.1|+|r.direction.2|≤2*(1+E) := by linarith only [vbox.1,vbox.2]
  apply (div_le_iff₀ (show 0<2*(1+E) by linarith only [energy_positive])).mpr
  exact lower.trans (mul_le_mul_of_nonneg_left und hit.1.le)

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
          have time := flight_lower_bound ms energy_positive gap here first.1 energy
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

/- ObtuseCornerEscape -/

namespace OMA.S_mo_286155.ObtuseCornerEscape

open TrapezoidBase

abbrev Supports := @ObtuseCornerDrift.Supports

theorem extend {n : ℕ} (ms : Fin n → Mirror) (s v : Point) (L : ℝ) (nonnegative : 0≤L)
    (prefixClear : ∀ i t, t ≤ L → ¬Hit ⟨s,v⟩ (ms i) t)
    (tail : Escapes ms ⟨advance s v L,v⟩) : Escapes ms ⟨s,v⟩ := by
  have advance_sum (t : ℝ) : advance (advance s v L) v t = advance s v (L+t) := by
    apply Prod.ext <;> dsimp [advance] <;> grind
  cases tail with
  | free _ moving clear =>
    refine .free _ moving ?_
    intro i t hit
    by_cases pre : t≤L
    · exact prefixClear i t pre hit
    · refine clear i (t-L) ⟨by grind,?_,hit.2.2⟩
      rw [advance_sum, show L+(t-L)=t by grind]
      exact hit.2.1
  | bounce _ i t hit first next =>
    refine .bounce _ i (L+t) ⟨?_,?_,hit.2.2⟩ ?_ ?_
    · have := hit.1; grind
    · rw [← advance_sum]; exact hit.2.1
    · intro j u early hu
      by_cases pre : u≤L
      · exact prefixClear j u pre hu
      · refine first j (u-L) (by grind) ⟨by grind,?_,hu.2.2⟩
        rw [advance_sum, show L+(u-L)=u by grind]
        exact hu.2.1
    · rw [← advance_sum]; exact next

private theorem from_corner {n : ℕ} (ms : Fin n → Mirror) (p q H K A B Y dy : ℝ)
    (pNeg : p<0) (qPos : 0<q) (high : 0<H) (order : H<K) (rise : 0<B)
    (drift : -p*B<A) (whereAt : Y=H ∨ Y=K) (vertical : -B≤dy ∧ dy≤B)
    (cover : Supports ms p q H K) : Escapes ms ⟨(p*Y,Y),(-A,dy)⟩ := by
  have hY : 0<Y := whereAt.elim (fun eq => eq.symm ▸ high) (fun eq => eq.symm ▸ high.trans order)
  have side := mul_neg_of_neg_of_pos pNeg hY
  exact ObtuseCornerDrift.escape ms p q H K A B pNeg qPos high order rise drift cover
    (p*Y,Y) (-A,dy) ⟨side,le_refl _,by
      rcases whereAt with h | h
      · exact .inl h
      · exact .inr (.inl h),le_refl _,vertical⟩

private theorem far_lateral {n : ℕ} (ms : Fin n → Mirror) (p q H K A B : ℝ)
    (pNeg : p<0) (qPos : 0<q) (positive : 0<K) (order : H<K)
    (up : 0<B) (drift : -p*B<A) (cover : Supports ms p q H K)
    (m : Mirror) (line : side m p 0) :
    Escapes ms ⟨(p*K,K),reflected m (-A,B)⟩ := by
  let F := MirrorFrame.axisSigns (p*K,K) 1 (-1) (by simp) (by simp)
  have fpoint (z : Point) : F.point z=(z.1-p*K,K-z.2) := by
    dsimp [F]
    rw [MirrorFrame.axisSigns_point]; apply Prod.ext <;> dsimp <;> grind
  have fvector (z : Point) : F.vector z=(z.1,-z.2) := by
    dsimp [F]
    rw [MirrorFrame.axisSigns_vector]; simp
  have wall {s : ℝ} {l : Mirror} (h : side l s 0) :
      TrapezoidWedge.wall (-s) ((s-p)*K) (F.mirror l) := by
    change TrapezoidWedge.side (-s) (F.point l.startPoint)=(s-p)*K ∧
      TrapezoidWedge.side (-s) (F.point l.endPoint)=(s-p)*K
    rw [fpoint,fpoint]
    rcases h with ⟨f,g⟩
    dsimp [TrapezoidWedge.side]
    grind
  have rpos := mul_pos (show 0<q-p by grind) positive
  apply (MirrorFrame.map_escapes_iff F ms _).mp
  change Escapes _ ⟨F.point (p*K,K),F.vector (reflected m (-A,B))⟩
  rw [fpoint, MirrorFrame.map_reflected, fvector, sub_self, sub_self]
  apply TrapezoidWedge.after_left _ 0 ((q-p)*K) (-p) (-q) A B rpos
    (by grind) (by grind) up drift _ (F.mirror m)
  · simpa using wall line
  · intro i
    have high {h : ℝ} (atH : h≤K) (line : base (ms i) h) :
        TrapezoidWedge.above (F.mirror (ms i)) := by
      change 0≤(F.point (ms i).startPoint).2 ∧ 0≤(F.point (ms i).endPoint).2
      rw [fpoint,fpoint,line.1,line.2]
      exact ⟨sub_nonneg.mpr atH,sub_nonneg.mpr atH⟩
    rcases cover i with h | h | h | h
    · exact .inr (.inr (high order.le h))
    · exact .inr (.inr (high (le_refl _) h))
    · exact .inl (by simpa using wall h)
    · exact .inr (.inl (wall h))

private theorem aim {n : ℕ} (ms : Fin n → Mirror) (p q H K x y Y : ℝ)
    (pNeg : p<0) (qPos : 0<q) (height : 0<y) (low : y<H) (order : H<K)
    (left : p*y<x) (right : x<q*y) (target : Y=H ∨ Y=K)
    (supports : Supports ms p q H K)
    (nearClear : Y=K → ∀ i, base (ms i) H →
      advance (x,y) (p*Y-x,Y-y) ((H-y)/(Y-y)) ∉ (ms i).reflectingSegment)
    (lateralNext : ∀ i, side (ms i) p 0 → (p*Y,Y) ∈ (ms i).reflectingSegment →
      Escapes ms ⟨(p*Y,Y),reflected (ms i) (p*Y-x,Y-y)⟩) :
    Escapes ms ⟨(x,y),(p*Y-x,Y-y)⟩ := by
  let A := x-p*Y
  let B := Y-y
  let r : Ray := ⟨(x,y),(-A,B)⟩
  have hY : H≤Y := target.elim (fun h => h.symm.le) (fun h => h ▸ order.le)
  have up : 0<B := by dsimp [B]; grind
  have bias : -p*B<A := by dsimp [A,B]; grind
  have apos : 0<A := (mul_pos (neg_pos.mpr pNeg) up).trans bias
  have at_corner : advance r.origin r.direction 1 = (p*Y,Y) := by
    apply Prod.ext <;> dsimp [r,advance,A,B] <;> grind
  have direction : (-A,B) = (p*Y-x,Y-y) := by
    apply Prod.ext <;> dsimp [A,B] <;> grind
  have stop {i : Fin n} {t : ℝ} (prior : t≤1) (hit : Hit r (ms i) t) :
      t=1 ∧ (base (ms i) Y ∨ side (ms i) p 0) := by
    have ht := hit.1
    rcases supports i with Hline | Kline | Pline | Qline
    · have z := base_hit Hline hit
      change y+t*B=H at z
      rcases target with hy | hy
      · refine ⟨?_,.inl (hy.symm ▸ Hline)⟩
        have eq : (t-1)*B=0 := by dsimp [B] at z ⊢; grind
        exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right up.ne')
      · exfalso
        have eq : t=(H-y)/B := (eq_div_iff up.ne').mpr (by grind)
        apply nearClear hy i Hline
        have h := hit.2.1
        change advance (x,y) (-A,B) t ∈ _ at h
        rwa [direction,eq] at h
    · have z := base_hit Kline hit
      change y+t*B=K at z
      rcases target with hy | hy
      · have := mul_le_mul_of_nonneg_right prior up.le
        dsimp [B] at *
        grind
      · refine ⟨?_,.inl (hy.symm ▸ Kline)⟩
        have eq : (t-1)*B=0 := by dsimp [B] at z ⊢; grind
        exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right up.ne')
    · have z := side_hit Pline hit
      change x+t*(-A)=p*(y+t*B)+0 at z
      have eq : (t-1)*(x-p*y)=0 := by dsimp [A,B] at z; grind
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_pos.mpr left).ne'),.inr Pline⟩
    · have z := side_hit Qline hit
      change x+t*(-A)=q*(y+t*B)+0 at z
      have more := mul_pos (mul_pos qPos ht) up
      have less := mul_pos ht apos
      grind
  rw [← direction]
  change Escapes ms r
  by_cases contact : ∃ i, Hit r (ms i) 1
  · obtain ⟨i,hit⟩ := contact
    refine .bounce r i 1 hit (fun j t early ht => early.ne (stop early.le ht).1) ?_
    rcases (stop (le_refl _) hit).2 with h | pLine
    · change Escapes ms ⟨advance r.origin r.direction 1,reflected (ms i) (-A,B)⟩
      rw [at_corner,reflected_base h]
      exact from_corner ms p q H K A B Y (-B) pNeg qPos (height.trans low) order up
        bias target ⟨le_refl _,by linarith⟩ supports
    · have mem := hit.2.1
      change advance r.origin r.direction 1 ∈ _ at mem
      rw [at_corner] at mem
      change Escapes ms ⟨advance r.origin r.direction 1,reflected (ms i) (-A,B)⟩
      rw [at_corner,direction]
      exact lateralNext i pLine mem
  · apply extend ms (x,y) (-A,B) 1 (by norm_num)
    · intro i t early hit
      exact contact ⟨i,(stop early hit).1 ▸ hit⟩
    · change Escapes ms ⟨advance r.origin r.direction 1,(-A,B)⟩
      rw [at_corner]
      exact from_corner ms p q H K A B Y B pNeg qPos (height.trans low) order up
        bias target ⟨by linarith,le_refl _⟩ supports

/-- The launch at the nearer apex-side corner escapes if that corner lies
outside the reflecting interiors of the left-side mirrors. -/
theorem near_corner {n : ℕ} (ms : Fin n → Mirror) (p q H K x y : ℝ)
    (pNeg : p<0) (qPos : 0<q) (height : 0<y) (low : y<H) (order : H<K)
    (left : p*y<x) (right : x<q*y) (supports : Supports ms p q H K)
    (gap : ∀ i, side (ms i) p 0 → (p*H,H) ∉ (ms i).reflectingSegment) :
    Escapes ms ⟨(x,y),(p*H-x,H-y)⟩ := by
  apply aim ms p q H K x y H pNeg qPos height low order left right (.inl rfl) supports
  · exact fun impossible => (order.ne impossible).elim
  · exact fun i line contact => (gap i line contact).elim

/-- The launch at the farther apex-side corner escapes if it passes the
nearer horizontal level through a gap or a transparent endpoint. -/
theorem far_corner {n : ℕ} (ms : Fin n → Mirror) (p q H K x y : ℝ)
    (pNeg : p<0) (qPos : 0<q) (height : 0<y) (low : y<H) (order : H<K)
    (left : p*y<x) (right : x<q*y) (supports : Supports ms p q H K)
    (gap : ∀ i, base (ms i) H →
      advance (x,y) (p*K-x,K-y) ((H-y)/(K-y)) ∉ (ms i).reflectingSegment) :
    Escapes ms ⟨(x,y),(p*K-x,K-y)⟩ := by
  apply aim ms p q H K x y K pNeg qPos height low order left right (.inr rfl) supports
  · exact fun _ => gap
  · intro i onSide _
    let A := x-p*K
    let B := K-y
    have dir : (p*K-x,K-y)=(-A,B) := by
      apply Prod.ext <;> dsimp [A,B] <;> grind
    rw [dir]
    exact far_lateral ms p q H K A B pNeg qPos (by grind) order
      (by dsimp [B]; grind) (by dsimp [A,B]; grind) supports (ms i) onSide

/-- The outgoing direction from the near corner travels between the two
inclined supporting lines and away from the source when the apex is obtuse. -/
theorem near_rates (p q H x y : ℝ)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (low : y<H) (left : p*y<x) :
    let V := AcuteCapRates.turn p (p*H-x) (H-y)
    0<V.2 ∧ p*V.2<V.1 ∧ V.1<q*V.2 := by
  let X := p*H-x
  let B := H-y
  let J := AcuteCapRates.kick p X B
  have num : 0<p*B-X := by dsimp [X,B]; grind
  have jpos : 0<J := div_pos (mul_pos (by norm_num) num) (AcuteCapRates.denom_pos p)
  have identity : J*(1+p*p)=2*(p*B-X) := AcuteCapRates.kick_eq p X B
  have ypos : 0<B-p*J := by
    have := mul_neg_of_neg_of_pos pNeg jpos
    dsimp [B]
    grind
  have xneg : X<0 := by
    have := mul_neg_of_neg_of_pos pNeg (sub_pos.mpr low)
    dsimp [X,B] at *
    grind
  have rate : X+J-q*(B-p*J)= X-q*B + J*(1+p*q) := by ring
  have nonpos := mul_nonpos_of_nonneg_of_nonpos jpos.le obtuse
  have qby := mul_pos qPos (sub_pos.mpr low)
  change 0<B-p*J ∧ p*(B-p*J)<X+J ∧ X+J<q*(B-p*J)
  refine ⟨ypos,?_,?_⟩
  · have equal : X+J-p*(B-p*J)=p*B-X := by nlinarith only [identity]
    linarith
  · change 0<q*B at qby
    linarith

/-- If the near-corner shot bounces on the apex mirror, it crosses the far
horizontal level along a straight line. A transparent crossing there suffices
for escape. The same launch also works if the near corner is transparent
or occupied by a horizontal mirror. -/
theorem through_far_level {n : ℕ} (ms : Fin n → Mirror) (p q H K x y : ℝ)
    (pNeg : p<0) (qPos : 0<q) (height : 0<y) (low : y<H) (order : H<K)
    (left : p*y<x) (right : x<q*y) (obtuse : 1+p*q≤0) (supports : Supports ms p q H K)
    (gap : let V := AcuteCapRates.turn p (p*H-x) (H-y)
      ∀ i, base (ms i) K →
        advance (p*H,H) V ((K-H)/V.2) ∉ (ms i).reflectingSegment) :
    Escapes ms ⟨(x,y),(p*H-x,H-y)⟩ := by
  apply aim ms p q H K x y H pNeg qPos height low order left right (.inl rfl) supports
  · exact fun impossible => (order.ne impossible).elim
  · intro i onSide _
    let V := AcuteCapRates.turn p (p*H-x) (H-y)
    obtain ⟨up,lower,upper⟩ := near_rates p q H x y pNeg qPos obtuse low left
    change 0<V.2 at up
    change p*V.2<V.1 at lower
    change V.1<q*V.2 at upper
    rw [AcuteCapRates.reflection (show TrapezoidCorner.Lateral (ms i) p 0 from onSide)]
    change Escapes ms ⟨(p*H,H),V⟩
    refine .free _ (fun e => up.ne' (congrArg Prod.snd e)) ?_
    intro j t hit
    have ht := hit.1
    rcases supports j with h | h | h | h
    · have z := base_hit h hit
      change H+t*V.2=H at z
      exact (mul_pos ht up).ne' (by linarith)
    · have z := base_hit h hit
      change H+t*V.2=K at z
      have eq : t=(K-H)/V.2 := (eq_div_iff up.ne').mpr (by linarith)
      apply gap j h
      rcases hit with ⟨_,mem,_⟩
      change advance (p*H,H) V t ∈ _ at mem
      rwa [eq] at mem
    · have z := side_hit h hit
      change p*H+t*V.1=p*(H+t*V.2)+0 at z
      have := mul_lt_mul_of_pos_left lower ht
      nlinarith
    · have z := side_hit h hit
      change p*H+t*V.1=q*(H+t*V.2)+0 at z
      have := mul_lt_mul_of_pos_left upper ht
      have := mul_lt_mul_of_pos_right (show p<q by grind) (height.trans low)
      nlinarith

/-- Any shot aimed beyond the far corner and missing both horizontal mirrors
escapes, possibly after reflection at its target. The targets give a whole
interval of launch directions. -/
theorem beyond_far {n : ℕ} (ms : Fin n → Mirror) (p q H K x y L : ℝ)
    (pNeg : p<0) (qPos : 0<q) (height : 0<y) (low : y<H) (order : H<K)
    (left : p*y<x) (right : x<q*y) (past : K<L) (obtuse : 1+p*q≤0)
    (supports : Supports ms p q H K)
    (gap : ∀ i h, (h=H ∨ h=K) → base (ms i) h →
      advance (x,y) (p*L-x,L-y) ((h-y)/(L-y)) ∉ (ms i).reflectingSegment) :
    Escapes ms ⟨(x,y),(p*L-x,L-y)⟩ := by
  let X := p*L-x
  let B := L-y
  let r : Ray := ⟨(x,y),(X,B)⟩
  have hb : 0<B := sub_pos.mpr (low.trans (order.trans past))
  have hx : X<0 := by
    have below : p*(L-y)<0 := mul_neg_of_neg_of_pos pNeg hb
    dsimp [X] at *
    linarith
  have moving : r.direction≠(0,0) := fun e => hb.ne' (congrArg Prod.snd e)
  have arrive : advance r.origin r.direction 1=(p*L,L) := by
    apply Prod.ext <;> dsimp [r,advance,X,B] <;> grind
  have only {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t) : t=1 ∧ side (ms i) p 0 := by
    have cap {h : ℝ} (alt : h=H ∨ h=K) (onBase : base (ms i) h) : False := by
      have pos := base_hit onBase hit
      change y+t*B=h at pos
      have eq : t=(h-y)/B := (eq_div_iff hb.ne').mpr (by linarith)
      have mem := hit.2.1
      change advance (x,y) (X,B) t ∈ _ at mem
      exact gap i h alt onBase (eq ▸ mem)
    rcases supports i with h | h | h | h
    · exact (cap (.inl rfl) h).elim
    · exact (cap (.inr rfl) h).elim
    · have z := side_hit h hit
      change x+t*X=p*(y+t*B)+0 at z
      have eq : (t-1)*(x-p*y)=0 := by dsimp [X,B] at z; grind
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_pos.mpr left).ne'),h⟩
    · have z := side_hit h hit
      change x+t*X=q*(y+t*B)+0 at z
      have hp := mul_pos (mul_pos qPos hit.1) hb
      have hop := mul_neg_of_pos_of_neg hit.1 hx
      nlinarith
  change Escapes ms r
  by_cases contact : ∃ i, Hit r (ms i) 1
  · obtain ⟨i,hit⟩ := contact
    refine .bounce r i 1 hit (fun _ _ earlier h => earlier.ne (only h).1) ?_
    let V := AcuteCapRates.turn p X B
    obtain ⟨up,lower,upper⟩ := near_rates p q L x y pNeg qPos obtuse
      (low.trans (order.trans past)) left
    change 0<V.2 at up
    change p*V.2<V.1 at lower
    change V.1<q*V.2 at upper
    change Escapes ms ⟨advance r.origin r.direction 1,reflected (ms i) (X,B)⟩
    rw [arrive, AcuteCapRates.reflection (show TrapezoidCorner.Lateral (ms i) p 0 from (only hit).2)]
    change Escapes ms ⟨(p*L,L),V⟩
    refine .free _ (fun e => up.ne' (congrArg Prod.snd e)) ?_
    intro j t hit
    have ht := hit.1
    have inc := mul_pos ht up
    rcases supports j with h | h | h | h
    · have z := base_hit h hit
      change L+t*V.2=H at z
      linarith
    · have z := base_hit h hit
      change L+t*V.2=K at z
      linarith
    · have z := side_hit h hit
      change p*L+t*V.1=p*(L+t*V.2)+0 at z
      have := mul_lt_mul_of_pos_left lower ht
      nlinarith
    · have z := side_hit h hit
      change p*L+t*V.1=q*(L+t*V.2)+0 at z
      have := mul_lt_mul_of_pos_left upper ht
      have := mul_lt_mul_of_pos_right (show p<q by grind) (height.trans (low.trans (order.trans past)))
      nlinarith
  · exact .free r moving (fun i t hit => contact ⟨i,(only hit).1 ▸ hit⟩)

/-- Both aimed rays must be blocked in any trapped configuration.
The first contact condition concerns the lateral mirror at the nearer
corner. The second concerns the crossing en route to the farther corner. -/
theorem necessary {n : ℕ} (ms : Fin n → Mirror) (p q H K x y : ℝ)
    (pNeg : p<0) (qPos : 0<q) (height : 0<y) (low : y<H) (order : H<K)
    (left : p*y<x) (right : x<q*y) (supports : Supports ms p q H K)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    (∃ i, side (ms i) p 0 ∧ (p*H,H) ∈ (ms i).reflectingSegment) ∧
    (∃ i, base (ms i) H ∧
      advance (x,y) (p*K-x,K-y) ((H-y)/(K-y)) ∈ (ms i).reflectingSegment) := by
  constructor
  · by_contra absent
    apply trapped
    refine ⟨(p*H-x,H-y),?_,near_corner ms p q H K x y pNeg qPos height low order left right supports ?_⟩
    · exact fun e => (sub_pos.mpr low).ne' (congrArg Prod.snd e)
    · exact fun i line mem => absent ⟨i,line,mem⟩
  · by_contra absent
    apply trapped
    refine ⟨(p*K-x,K-y),?_,far_corner ms p q H K x y pNeg qPos height low order left right supports ?_⟩
    · exact fun e => (sub_pos.mpr (low.trans order)).ne' (congrArg Prod.snd e)
    · exact fun i line mem => absent ⟨i,line,mem⟩

end OMA.S_mo_286155.ObtuseCornerEscape

/- ObtuseCornerReduction -/

namespace OMA.S_mo_286155.ObtuseCornerReduction

open TrapezoidBase

theorem side_not_base {m : Mirror} {p y : ℝ} (line : side m p 0)
    (h : base m y) : False := by
  have eq : m.startPoint.2=m.endPoint.2 := h.1.trans h.2.symm
  apply m.nondegenerate
  exact Prod.ext (by rw [line.1,line.2,eq]) eq

theorem slopes_distinct {m : Mirror} {p q : ℝ} (pLine : side m p 0)
    (qLine : side m q 0) (pq : p≠q) : False := by
  have yz (z : Point) (a : z.1=p*z.2+0) (b : z.1=q*z.2+0) : z.2=0 := by
    have zero : (p-q)*z.2=0 := by linarith only [a,b]
    exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr pq)
  have start := yz _ pLine.1 qLine.1
  have stop := yz _ pLine.2 qLine.2
  apply side_not_base pLine (show base m 0 from ⟨start,stop⟩)

/-- Three points associated with one side of the triangle. -/
def Contacts (A C D : Mirror) (p H K x y : ℝ) : Prop :=
  (p*H,H) ∈ A.reflectingSegment ∧
  advance (x,y) (p*K-x,K-y) ((H-y)/(K-y)) ∈ C.reflectingSegment ∧
  (let V := AcuteCapRates.turn p (p*H-x) (H-y)
   advance (p*H,H) V ((K-H)/V.2) ∈ D.reflectingSegment)

/-- The two corner shots on the left force three reflecting contacts in
any putative trap. Either inclined mirror may cover the apex. -/
theorem left_contacts {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pNeg : p<0) (qPos : 0<q) (height : 0<y)
    (low : y<H) (order : H<K) (left : p*y<x) (right : x<q*y)
    (obtuse : 1+p*q≤0)
    (indices : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    Contacts (ms P) (ms C) (ms D) p H K x y := by
  have support : ObtuseCornerEscape.Supports ms p q H K := by
    intro i
    rcases indices i with rfl|rfl|rfl|rfl
    · exact .inr (.inr (.inl pLine))
    · exact .inr (.inr (.inr qLine))
    · exact .inl near
    · exact .inr (.inl far)
  have neq : p≠q := (pNeg.trans qPos).ne
  obtain ⟨⟨i,a,h⟩,⟨j,b,g⟩⟩ :=
    ObtuseCornerEscape.necessary ms p q H K x y pNeg qPos height low order left right support trapped
  refine ⟨?_,?_,?_⟩
  · rcases indices i with rfl|rfl|rfl|rfl
    · exact h
    · exact (slopes_distinct a qLine neq).elim
    · exact (side_not_base a near).elim
    · exact (side_not_base a far).elim
  · rcases indices j with rfl|rfl|rfl|rfl
    · exact (side_not_base pLine b).elim
    · exact (side_not_base qLine b).elim
    · exact g
    · exact (order.ne (b.1.symm.trans far.1)).elim
  · by_contra blocked
    apply trapped
    refine ⟨(p*H-x,H-y),fun eq => (sub_pos.mpr low).ne' (congrArg Prod.snd eq),?_⟩
    apply ObtuseCornerEscape.through_far_level ms p q H K x y pNeg qPos height low order
      left right obtuse support
    dsimp only
    intro i onBase found
    rcases indices i with rfl|rfl|rfl|rfl
    · exact side_not_base pLine onBase
    · exact side_not_base qLine onBase
    · exact order.ne (near.1.symm.trans onBase.1)
    · exact blocked found

noncomputable def flip : MirrorFrame.Frame :=
  MirrorFrame.axisSigns (0,0) (-1) 1 (by simp) (by simp)

theorem flip_point (a : Point) : flip.point a=(-a.1,a.2) := by
  unfold flip
  rw [MirrorFrame.axisSigns_point]
  simp

theorem flip_vector (v : Point) : flip.vector v=(-v.1,v.2) := by
  unfold flip
  rw [MirrorFrame.axisSigns_vector]
  simp

theorem flip_line {m : Mirror} {p : ℝ} (line : side m p 0) :
    side (flip.mirror m) (-p) 0 := by
  have e := line.1
  have f := line.2
  change (flip.point m.startPoint).1=(-p)*(flip.point m.startPoint).2+0 ∧
    (flip.point m.endPoint).1=(-p)*(flip.point m.endPoint).2+0
  rw [flip_point,flip_point]
  dsimp
  constructor <;> linarith

theorem flip_base {m : Mirror} {h : ℝ} (line : base m h) :
    base (flip.mirror m) h := by
  change (flip.point m.startPoint).2=h ∧ (flip.point m.endPoint).2=h
  rw [flip_point,flip_point]
  exact line

theorem flip_turn (p X Y : ℝ) :
    flip.vector (AcuteCapRates.turn p X Y) = AcuteCapRates.turn (-p) (-X) Y := by
  have kick : AcuteCapRates.kick (-p) (-X) Y = -AcuteCapRates.kick p X Y := by
    unfold AcuteCapRates.kick
    rw [show 1+(-p)*(-p)=1+p*p by ring,
      show 2*((-p)*Y-(-X))= -(2*(p*Y-X)) by ring,neg_div]
  rw [flip_vector]
  apply Prod.ext <;> dsimp [AcuteCapRates.turn] <;> rw [kick] <;> ring

private theorem flip_contacts (A C D : Mirror) (q H K x y : ℝ)
    (h : Contacts (flip.mirror A) (flip.mirror C) (flip.mirror D) (-q) H K (-x) y) :
    Contacts A C D q H K x y := by
  obtain ⟨first,second,third⟩ := h
  have corner (z : ℝ) : flip.point (q*z,z)=((-q)*z,z) := by
    rw [flip_point]; apply Prod.ext <;> dsimp <;> ring
  have orig : flip.point (x,y)=(-x,y) := flip_point (x,y)
  have vel (h : ℝ) : flip.vector (q*h-x,h-y)=((-q)*h-(-x),h-y) := by
    rw [flip_vector]; apply Prod.ext <;> dsimp <;> ring
  refine ⟨?_,?_,?_⟩
  · apply (MirrorFrame.map_reflectingSegment flip (q*H,H) A).mp
    simpa only [corner] using first
  · apply (MirrorFrame.map_reflectingSegment flip _ C).mp
    rwa [MirrorFrame.map_advance,orig,vel]
  · let V := AcuteCapRates.turn q (q*H-x) (H-y)
    let W := AcuteCapRates.turn (-q) ((-q)*H-(-x)) (H-y)
    have vector : flip.vector V=W := by
      dsimp [V,W]
      rw [flip_turn]
      congr 1
      ring
    have vy : W.2=V.2 := by rw [←vector,flip_vector]
    apply (MirrorFrame.map_reflectingSegment flip _ D).mp
    change flip.point (advance (q*H,H) V ((K-H)/V.2)) ∈ _
    rw [MirrorFrame.map_advance,corner,vector,←vy]
    exact third

/-- Both near corners must reflect. Each horizontal mirror must cover the
points required by the two corresponding corner shots in its interior. -/
theorem necessary {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pNeg : p<0) (qPos : 0<q) (height : 0<y)
    (low : y<H) (order : H<K) (left : p*y<x) (right : x<q*y)
    (obtuse : 1+p*q≤0)
    (indices : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    Contacts (ms P) (ms C) (ms D) p H K x y ∧
      Contacts (ms Q) (ms C) (ms D) q H K x y := by
  refine ⟨left_contacts ms P Q C D p q H K x y pNeg qPos height low order
    left right obtuse indices pLine qLine near far trapped,?_⟩
  apply flip_contacts
  have blocked : ¬ ∃ v : Point, v≠(0,0) ∧
      Escapes (fun i => flip.mirror (ms i)) ⟨(-x,y),v⟩ := by
    intro h
    apply trapped
    apply (MirrorFrame.map_source_escape_iff flip ms (x,y)).mp
    simpa only [flip_point] using h
  apply left_contacts (fun i => flip.mirror (ms i)) Q P C D (-q) (-p) H K (-x) y
    (neg_neg_of_pos qPos) (neg_pos.mpr pNeg) height low order
    (by linarith) (by linarith) (by nlinarith only [obtuse]) _
    (flip_line qLine) (flip_line pLine) (flip_base near) (flip_base far) blocked
  intro i
  rcases indices i with a | b | h
  · exact .inr (.inl a)
  · exact .inl b
  · exact .inr (.inr h)

private theorem close {m : Mirror} {z : Point} (hit : z ∈ m.reflectingSegment) :
    z ∈ m.closedSegment := by
  obtain ⟨t,lo,hi,point⟩ := hit
  exact ⟨t,lo.le,hi.le,point⟩

theorem horizontal_closed {m : Mirror} {H : ℝ} (line : base m H) (x : ℝ) :
    (x,H) ∈ m.closedSegment ↔
      min m.startPoint.1 m.endPoint.1≤x ∧ x≤max m.startPoint.1 m.endPoint.1 := by
  let a := m.startPoint.1
  let b := m.endPoint.1
  have different : a≠b := fun e => m.nondegenerate (Prod.ext e (line.1.trans line.2.symm))
  constructor
  · rintro ⟨t,lo,hi,point⟩
    have eq : x=a+t*(b-a) := congrArg Prod.fst point
    rcases lt_or_gt_of_ne different with ab | ba
    · rw [min_eq_left ab.le,max_eq_right ab.le]
      have inc := mul_nonneg lo (sub_nonneg.mpr ab.le)
      have left := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr ab.le)
      exact ⟨by linarith,by linarith⟩
    · rw [min_eq_right ba.le,max_eq_left ba.le]
      have low := mul_nonpos_of_nonneg_of_nonpos lo (sub_nonpos.mpr ba.le)
      have high := mul_le_mul_of_nonpos_right hi (sub_nonpos.mpr ba.le)
      exact ⟨by linarith,by linarith⟩
  · rintro ⟨lower,upper⟩
    let t := (x-a)/(b-a)
    have same : t*(b-a)=x-a := div_mul_cancel₀ _ (sub_ne_zero.mpr different.symm)
    have bounds : 0≤t ∧ t≤1 := by
      rcases lt_or_gt_of_ne different with ab | ba
      · have den := sub_pos.mpr ab
        rw [min_eq_left ab.le] at lower
        rw [max_eq_right ab.le] at upper
        exact ⟨div_nonneg (sub_nonneg.mpr lower) den.le,(div_le_iff₀ den).mpr (by linarith)⟩
      · have den := sub_neg.mpr ba
        rw [min_eq_right ba.le] at lower
        rw [max_eq_left ba.le] at upper
        exact ⟨(le_div_iff_of_neg den).mpr (by linarith),
          (div_le_iff_of_neg den).mpr (by linarith)⟩
    refine ⟨t,bounds.1,bounds.2,Prod.ext ?_ ?_⟩
    · change x=a+t*(b-a)
      linarith
    · dsimp [advance,Mirror.tangent]
      rw [line.1,line.2]
      ring

/-- With disjoint closed mirrors, the nearer horizontal segment must lie
strictly between the two near corners. -/
theorem near_inside {A B C D : Mirror} {p q H K x y : ℝ}
    (pneg : p<0) (qpos : 0<q) (pos : 0<y) (low : y<H) (order : H<K)
    (left : p*y<x) (right : x<q*y) (near : base C H)
    (ac : Disjoint A.closedSegment C.closedSegment)
    (bc : Disjoint B.closedSegment C.closedSegment)
    (L : Contacts A C D p H K x y) (R : Contacts B C D q H K x y) :
    ∀ z ∈ C.closedSegment, p*H<z.1 ∧ z.1<q*H := by
  let t := (H-y)/(K-y)
  let X := x+t*(p*K-x)
  have den : 0<K-y := sub_pos.mpr (low.trans order)
  have tpos : 0<t := div_pos (sub_pos.mpr low) den
  have tlt : t<1 := (div_lt_one den).mpr (by linarith)
  have ty : t*(K-y)=H-y := div_mul_cancel₀ _ den.ne'
  have mid : (X,H) ∈ C.closedSegment := by
    have eq : advance (x,y) (p*K-x,K-y) t=(X,H) := Prod.ext rfl (by change y+t*(K-y)=H; linarith)
    exact eq ▸ close L.2.1
  have xl : p*H<X := by
    have v : X-p*H=(1-t)*(x-p*y) := by
      have hy := congrArg (fun z : ℝ => p*z) ty
      dsimp [X]
      change p*(t*(K-y))=p*(H-y) at hy
      nlinarith only [hy]
    have := mul_pos (sub_pos.mpr tlt) (sub_pos.mpr left)
    linarith
  have xr : X<q*H := by
    have move : p*K-x<0 := by
      have := mul_neg_of_neg_of_pos pneg den
      nlinarith only [this,left]
    have xdec : X<x := by
      dsimp [X]
      linarith [mul_neg_of_pos_of_neg tpos move]
    apply (xdec.trans right).trans
    exact mul_lt_mul_of_pos_left low qpos
  have absentL : (p*H,H) ∉ C.closedSegment :=
    fun hit => Set.disjoint_left.mp ac (close L.1) hit
  have absentR : (q*H,H) ∉ C.closedSegment :=
    fun hit => Set.disjoint_left.mp bc (close R.1) hit
  obtain ⟨inLow,inHigh⟩ := (horizontal_closed near X).mp mid
  have goodL : p*H<min C.startPoint.1 C.endPoint.1 := by
    by_contra! fail
    exact absentL ((horizontal_closed near (p*H)).mpr ⟨fail,xl.le.trans inHigh⟩)
  have goodR : max C.startPoint.1 C.endPoint.1<q*H := by
    by_contra! fail
    exact absentR ((horizontal_closed near (q*H)).mpr ⟨inLow.trans xr.le,fail⟩)
  intro z contact
  have ⟨t,_,_,eq⟩ := contact
  have zy : z.2=H := by
    rw [eq]
    dsimp [advance,Mirror.tangent]
    rw [near.1,near.2]
    ring
  have id : (z.1,H)=z := Prod.ext rfl zy.symm
  have cover := (horizontal_closed near z.1).mp (id.symm ▸ contact)
  exact ⟨goodL.trans_le cover.1,cover.2.trans_lt goodR⟩

end OMA.S_mo_286155.ObtuseCornerReduction

/- ObtuseGapFan -/

namespace OMA.S_mo_286155.ObtuseGapFan

open TrapezoidBase

noncomputable def aim (p L x y : ℝ) : Ray := ⟨(x,y),(p*L-x,L-y)⟩

noncomputable def cross_near (p H L x y : ℝ) : Point :=
  advance (x,y) (p*L-x,L-y) ((H-y)/(L-y))

noncomputable def outgoing (p L x y : ℝ) : Point :=
  AcuteCapRates.turn p (p*L-x) (L-y)

noncomputable def landing (p K L x y : ℝ) : Point :=
  advance (p*L,L) (outgoing p L x y) ((K-L)/(outgoing p L x y).2)

noncomputable def returned (p K L x y : ℝ) : Ray :=
  ⟨landing p K L x y,((outgoing p L x y).1,-(outgoing p L x y).2)⟩

private theorem inclined_transverse {m : Mirror} {p L x y : ℝ}
    (onSide : side m p 0) (inside : p*y<x) :
    (p*L-x)*m.tangent.2≠(L-y)*m.tangent.1 := by
  have relation : m.tangent.1=p*m.tangent.2 := by
    dsimp [Mirror.tangent]
    rw [onSide.1,onSide.2]
    ring
  have vertical : m.tangent.2≠0 := by
    intro z
    have zz : m.tangent.1=0 := by rw [relation,z,mul_zero]
    apply m.nondegenerate
    exact Prod.ext (sub_eq_zero.mp zz).symm (sub_eq_zero.mp z).symm
  intro meet
  rw [relation] at meet
  have close : (p*L-x)*m.tangent.2=p*(L-y)*m.tangent.2 := by
    rw [meet]
    ring
  have eq := mul_right_cancel₀ vertical close
  linarith only [eq,inside]

theorem crossed_near {p H L x y : ℝ} (up : y<L) :
    (cross_near p H L x y).2=H := by
  have e : (H-y)/(L-y)*(L-y)=H-y := div_mul_cancel₀ _ (sub_pos.mpr up).ne'
  dsimp [cross_near,advance]
  linarith only [e]

/-- An entire fan of shots through near-mirror gaps gives necessary
contacts on both the inclined mirror and the far horizontal mirror. -/
theorem forced_return {n : ℕ} (ms : Fin n → Mirror) (p q H K L x y : ℝ)
    (pneg : p<0) (qpos : 0<q) (above : 0<y) (below : y<H)
    (near : H≤L) (far : L<K) (left : p*y<x) (right : x<q*y)
    (obtuse : 1+p*q≤0) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (gap : ∀ j, base (ms j) H → cross_near p H L x y ∉ (ms j).reflectingSegment)
    (trapped : ¬Escapes ms (aim p L x y)) :
    (∃ i, side (ms i) p 0 ∧ (p*L,L) ∈ (ms i).reflectingSegment) ∧
    (∃ j, base (ms j) K ∧ landing p K L x y ∈ (ms j).reflectingSegment) ∧
    ¬Escapes ms (returned p K L x y) := by
  let r := aim p L x y
  let A := x-p*L
  let B := L-y
  have hL : 0<L := above.trans (below.trans_le near)
  have hH : 0<H := above.trans below
  have hK : 0<K := hL.trans far
  have order : H<K := near.trans_lt far
  have up : 0<B := sub_pos.mpr (below.trans_le near)
  have drift : -p*B<A := by dsimp [A,B]; nlinarith only [left]
  have apos : 0<A := (mul_pos (neg_pos.mpr pneg) up).trans drift
  have rdir : r.direction=(-A,B) := by
    apply Prod.ext <;> dsimp [r,aim,A,B] <;> ring
  have moving : r.direction≠(0,0) := by rw [rdir]; exact fun h => up.ne' (congrArg Prod.snd h)
  have arrive : advance r.origin r.direction 1=(p*L,L) := by
    apply Prod.ext <;> dsimp [r,aim,advance] <;> ring
  have first_left {j : Fin n} {t : ℝ} (line : side (ms j) p 0) (hit : Hit r (ms j) t) :
      t=1 := by
    have e := side_hit line hit
    change x+t*(p*L-x)=p*(y+t*(L-y))+0 at e
    have zero : (t-1)*(x-p*y)=0 := by nlinarith only [e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_pos.mpr left).ne')
  have only {j : Fin n} {t : ℝ} (hit : Hit r (ms j) t) :
      (side (ms j) p 0 ∧ t=1) ∨ (base (ms j) K ∧ t=(K-y)/B) := by
    rcases cover j with h | h | h | h
    · exfalso
      have meet := base_hit h hit
      change y+t*B=H at meet
      have tH := (eq_div_iff up.ne').mpr (show t*B=H-y by linarith only [meet])
      have mem := hit.2.1
      apply gap j h
      change advance (x,y) (p*L-x,L-y) t ∈ _ at mem
      rw [tH] at mem
      exact mem
    · have meet := base_hit h hit
      change y+t*B=K at meet
      exact .inr ⟨h,(eq_div_iff up.ne').mpr (by linarith only [meet])⟩
    · exact .inl ⟨h,first_left h hit⟩
    · have e := side_hit h hit
      change x+t*(p*L-x)=q*(y+t*(L-y))+0 at e
      have gain := mul_pos hit.1 (mul_pos qpos up)
      have drop := mul_pos hit.1 apos
      dsimp only [A,B] at gain drop
      exfalso
      nlinarith only [e,right,gain,drop]
  have beyond : 1<(K-y)/B := (one_lt_div up).mpr (by dsimp [B]; linarith only [far])
  have contact : ∃ i, side (ms i) p 0 ∧ (p*L,L) ∈ (ms i).reflectingSegment := by
    by_contra! absent
    apply trapped
    have hOnly {j : Fin n} {t : ℝ} (h : Hit r (ms j) t) :
        base (ms j) K ∧ t=(K-y)/B := by
      rcases only h with ⟨line,atOne⟩ | farHit
      · exact (absent j line (by simpa only [atOne,arrive] using h.2.1)).elim
      · exact farHit
    by_cases found : ∃ j, Hit r (ms j) ((K-y)/B)
    · obtain ⟨j,hit⟩ := found
      let z := advance r.origin r.direction ((K-y)/B)
      have loc : z.2=K := base_hit (hOnly hit).1 hit
      have space : z.1≤p*z.2 := by
        have addition := mul_lt_mul_of_pos_left (sub_pos.mpr left) (sub_pos.mpr beyond)
        change x+((K-y)/B)*(p*L-x)≤p*(y+((K-y)/B)*(L-y))
        nlinarith only [addition]
      have negX : z.1<0 := space.trans_lt (loc ▸ mul_neg_of_neg_of_pos pneg hK)
      refine .bounce r j ((K-y)/B) hit (fun i t earlier h => earlier.ne (hOnly h).2) ?_
      change Escapes ms ⟨z,reflected (ms j) r.direction⟩
      rw [rdir,reflected_base (hOnly hit).1]
      apply ObtuseCornerDrift.escape ms p q H K A B pneg qpos hH order up drift cover
      exact ⟨negX,space,.inr (.inl loc),le_refl _,⟨le_refl _,by linarith only [up]⟩⟩
    · exact .free r moving (fun i t h => found ⟨i,(hOnly h).2 ▸ h⟩)
  obtain ⟨i,line,point⟩ := contact
  have hit : Hit r (ms i) 1 :=
    ⟨zero_lt_one,arrive.symm ▸ point,inclined_transverse line left⟩
  have first {j : Fin n} {t : ℝ} (early : t<1) : ¬ Hit r (ms j) t := by
    intro h
    rcases only h with ⟨_,eq⟩ | ⟨_,eq⟩
    · exact early.ne eq
    · exact (not_lt_of_ge (eq ▸ beyond.le)) early
  let W := outgoing p L x y
  let next : Ray := ⟨(p*L,L),W⟩
  let flight := (K-L)/W.2
  have reflect : reflected (ms i) r.direction=W :=
    AcuteCapRates.reflection line (p*L-x) (L-y)
  have blocked : ¬Escapes ms next := by
    intro exits
    exact trapped (.bounce r i 1 hit (fun _ _ h => first h) (by rwa [arrive,reflect]))
  obtain ⟨going,divergeL,divergeR⟩ :=
    ObtuseCornerEscape.near_rates p q L x y pneg qpos obtuse (below.trans_le near) left
  change 0<W.2 at going
  change p*W.2<W.1 at divergeL
  change W.1<q*W.2 at divergeR
  have after_only {j : Fin n} {t : ℝ} (h : Hit next (ms j) t) : base (ms j) K ∧ t=flight := by
    have tp := h.1
    rcases cover j with m | m | m | m
    · have loc := base_hit m h
      change L+t*W.2=H at loc
      exfalso; linarith [mul_pos tp going]
    · have loc := base_hit m h
      change L+t*W.2=K at loc
      exact ⟨m,(eq_div_iff going.ne').mpr (by linarith only [loc])⟩
    · have loc := side_hit m h
      change p*L+t*W.1=p*(L+t*W.2)+0 at loc
      exfalso
      nlinarith only [loc,mul_lt_mul_of_pos_left divergeL tp]
    · have loc := side_hit m h
      change p*L+t*W.1=q*(L+t*W.2)+0 at loc
      have corner := mul_lt_mul_of_pos_right (pneg.trans qpos) hL
      exfalso
      nlinarith only [loc,corner,mul_lt_mul_of_pos_left divergeR tp]
  have existsHit : ∃ j, Hit next (ms j) flight := by
    by_contra! missing
    apply blocked
    exact .free next (fun h => going.ne' (congrArg Prod.snd h))
      (fun j t h => missing j ((after_only h).2 ▸ h))
  obtain ⟨j,nextHit⟩ := existsHit
  have farLine := (after_only nextHit).1
  refine ⟨⟨i,line,point⟩,⟨j,farLine,nextHit.2.1⟩,?_⟩
  intro escapes
  apply blocked
  refine .bounce next j flight nextHit (fun k t early h => early.ne (after_only h).2) ?_
  change Escapes ms ⟨landing p K L x y,reflected (ms j) (W.1,W.2)⟩
  rw [reflected_base farLine]
  exact escapes

theorem forced {n : ℕ} (ms : Fin n → Mirror) (p q H K L x y : ℝ)
    (pneg : p<0) (qpos : 0<q) (above : 0<y) (below : y<H)
    (near : H≤L) (far : L<K) (left : p*y<x) (right : x<q*y)
    (obtuse : 1+p*q≤0) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (gap : ∀ j, base (ms j) H → cross_near p H L x y ∉ (ms j).reflectingSegment)
    (trapped : ¬Escapes ms (aim p L x y)) :
    (∃ i, side (ms i) p 0 ∧ (p*L,L) ∈ (ms i).reflectingSegment) ∧
    ∃ j, base (ms j) K ∧ landing p K L x y ∈ (ms j).reflectingSegment := by
  obtain ⟨wall,cap,_⟩ :=
    forced_return ms p q H K L x y pneg qpos above below near far left right obtuse cover gap trapped
  exact ⟨wall,cap⟩

/-- The horizontal kick depends on the source's offset from the side,
not on the height of the contact. -/
noncomputable def kick (p x y : ℝ) : ℝ := 2*(x-p*y)/(1+p*p)

theorem velocity (p L x y : ℝ) :
    outgoing p L x y=(p*L-x+kick p x y,L-y-p*kick p x y) := by
  have same : p*(L-y)-(p*L-x)=x-p*y := by ring
  simp only [outgoing, AcuteCapRates.turn, AcuteCapRates.kick, same, kick]

theorem upward {p L x y : ℝ} (negative : p<0) (inside : p*y<x) (up : y<L) :
    0<L-y-p*kick p x y := by
  have positive : 0<kick p x y :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr inside)) (AcuteCapRates.denom_pos p)
  linarith only [sub_pos.mpr up,mul_neg_of_neg_of_pos negative positive]

theorem landing_x (p K L x y : ℝ) (negative : p<0) (inside : p*y<x) (up : y<L) :
    (landing p K L x y).1=p*K+(K-L)*(x-p*y)/(L-y-p*kick p x y) := by
  let w := L-y-p*kick p x y
  have positive : 0<w := upward negative inside up
  have changeSpeed : kick p x y*(1+p*p)=2*(x-p*y) :=
    div_mul_cancel₀ _ (AcuteCapRates.denom_pos p).ne'
  have divergence : p*L-x+kick p x y=p*w+(x-p*y) := by
    dsimp [w]
    nlinarith only [changeSpeed]
  unfold landing
  rw [velocity]
  change p*L+(K-L)/w*(p*L-x+kick p x y)=p*K+((K-L)*(x-p*y))/w
  rw [divergence]
  field_simp [positive.ne']
  ring

theorem landing_y {p K L x y : ℝ} (negative : p<0) (inside : p*y<x) (up : y<L) :
    (landing p K L x y).2=K := by
  unfold landing
  rw [velocity]
  change L+(K-L)/(L-y-p*kick p x y)*(L-y-p*kick p x y)=K
  rw [div_mul_cancel₀ _ (upward negative inside up).ne']
  ring

theorem landing_decreases {p K L₁ L₂ x y : ℝ} (negative : p<0) (inside : p*y<x)
    (up : y<L₁) (height : L₁<L₂) (before : L₂<K) :
    (landing p K L₂ x y).1<(landing p K L₁ x y).1 := by
  rw [landing_x _ _ _ _ _ negative inside (up.trans height),landing_x _ _ _ _ _ negative inside up]
  apply add_lt_add_right
  have positive := upward negative inside (up.trans height)
  apply (div_lt_div_of_pos_right _ positive).trans_le
    (div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (height.trans before).le)
      (sub_nonneg.mpr inside.le)) (upward negative inside up) (by linarith only [height]))
  exact mul_lt_mul_of_pos_right (sub_lt_sub_left height K) (sub_pos.mpr inside)

theorem cross_near_x (p H L x y : ℝ) (up : y<L) :
    (cross_near p H L x y).1=p*H+(L-H)*(x-p*y)/(L-y) := by
  dsimp [cross_near,advance]
  field_simp [(sub_pos.mpr up).ne']
  ring

private theorem horizontal_min {m : Mirror} {H : ℝ} {z : Point}
    (line : base m H) (hit : z ∈ m.reflectingSegment) :
    min m.startPoint.1 m.endPoint.1<z.1 := by
  obtain ⟨t,lo,hi,point⟩ := hit
  have eq : z.1=m.startPoint.1+t*(m.endPoint.1-m.startPoint.1) := congrArg Prod.fst point
  have different : m.startPoint.1≠m.endPoint.1 :=
    fun h => m.nondegenerate (Prod.ext h (line.1.trans line.2.symm))
  rcases lt_or_gt_of_ne different with order | order
  · rw [min_eq_left order.le,eq]
    exact lt_add_of_pos_right _ (mul_pos lo (sub_pos.mpr order))
  · rw [min_eq_right order.le,eq]
    have positive := mul_pos (sub_pos.mpr hi) (sub_pos.mpr order)
    nlinarith only [positive]

/-- The launch through the near mirror's transparent left endpoint
determines the last direction in the left gap fan. -/
noncomputable def boundary (p H x y endpoint : ℝ) : ℝ :=
  ((x-p*y)*H-(endpoint-p*H)*y)/((x-p*y)-(endpoint-p*H))

private theorem boundary_bounds {p H K x y e : ℝ} (lo : y<H) (order : H<K) (left : p*y<x)
    (offset : p*H<e) (inside : e<(cross_near p H K x y).1) :
    H<boundary p H x y e ∧ boundary p H x y e<K ∧
      (cross_near p H (boundary p H x y e) x y).1=e ∧
      ∀ L : ℝ, H≤L → L≤boundary p H x y e → (cross_near p H L x y).1≤e := by
  let d := x-p*y
  let m := e-p*H
  let b := boundary p H x y e
  have hk : 0<K-y := sub_pos.mpr (lo.trans order)
  rw [cross_near_x _ _ _ _ _ (lo.trans order)] at inside
  have before : m*(K-y)<(K-H)*d := (lt_div_iff₀ hk).mp (by dsimp [m,d]; linarith only [inside])
  have dh : 0<d := sub_pos.mpr left
  have mh : 0<m := sub_pos.mpr offset
  have less : m<d := by
    by_contra! h
    have a := mul_le_mul_of_nonneg_right h hk.le
    have a' := mul_pos dh (sub_pos.mpr lo)
    nlinarith only [a,a',before]
  have db : 0<d-m := sub_pos.mpr less
  have eq : b*(d-m)=d*H-m*y := div_mul_cancel₀ _ db.ne'
  have bLo : H<b := by
    by_contra! h
    have a := mul_le_mul_of_nonneg_right h db.le
    have a' := mul_pos mh (sub_pos.mpr lo)
    nlinarith only [a,a',eq]
  have bHi : b<K := by
    by_contra! h
    have a := mul_le_mul_of_nonneg_right h db.le
    nlinarith only [a,before,eq]
  refine ⟨bLo,bHi,?_,?_⟩
  · rw [cross_near_x _ _ _ _ _ (lo.trans bLo)]
    have equals : (b-H)*d/(b-y)=m :=
      (div_eq_iff (sub_pos.mpr (lo.trans bLo)).ne').mpr (by nlinarith only [eq])
    change p*H+(b-H)*d/(b-y)=e
    rw [equals]
    dsimp [m]
    ring
  intro L hL next
  have up := lo.trans_le hL
  rw [cross_near_x _ _ _ _ _ up]
  have h := mul_le_mul_of_nonneg_right next db.le
  have le : (L-H)*d/(L-y)≤m :=
    (div_le_iff₀ (sub_pos.mpr up)).mpr (by nlinarith only [h,eq])
  dsimp [d,m] at le
  linarith only [le]

/-- A hypothetical four-mirror trap must cover the full left gap fan,
including the ray through the transparent endpoint. -/
theorem forced_through_endpoint {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pNeg : p<0) (qPos : 0<q) (height : 0<y)
    (low : y<H) (order : H<K) (left : p*y<x) (right : x<q*y) (obtuse : 1+p*q≤0)
    (indices : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (ac : Disjoint (ms P).closedSegment (ms C).closedSegment)
    (bc : Disjoint (ms Q).closedSegment (ms C).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    let e := min (ms C).startPoint.1 (ms C).endPoint.1
    let b := boundary p H x y e
    H<b ∧ b<K ∧ cross_near p H b x y=(e,H) ∧ ∀ L : ℝ, H≤L → L≤b →
      (p*L,L) ∈ (ms P).reflectingSegment ∧ landing p K L x y ∈ (ms D).reflectingSegment := by
  let e := min (ms C).startPoint.1 (ms C).endPoint.1
  obtain ⟨l,r⟩ := ObtuseCornerReduction.necessary ms P Q C D p q H K x y pNeg qPos height
    low order left right obtuse indices pLine qLine near far trapped
  have inside := ObtuseCornerReduction.near_inside pNeg qPos height low order left right near ac bc l r
  have edge := (ObtuseCornerReduction.horizontal_closed near e).mpr ⟨le_rfl,
    (min_le_left _ _).trans (le_max_left _ _)⟩
  have pEdge : p*H<e := (inside (e,H) edge).1
  have endBlocked : e<(cross_near p H K x y).1 := horizontal_min near l.2.1
  obtain ⟨a,b,atEnd,stays⟩ := boundary_bounds low order left pEdge endBlocked
  have support : ObtuseCornerDrift.Supports ms p q H K := by
    intro i
    rcases indices i with rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inl pLine))
    · exact .inr (.inr (.inr qLine))
    · exact .inl near
    · exact .inr (.inl far)
  refine ⟨a,b,Prod.ext atEnd (crossed_near (low.trans a)),?_⟩
  intro L hL next
  have gap (j : Fin n) (onH : base (ms j) H) : cross_near p H L x y ∉ (ms j).reflectingSegment := by
    intro mem
    rcases indices j with rfl | rfl | rfl | rfl
    · exact ObtuseCornerReduction.side_not_base pLine onH
    · exact ObtuseCornerReduction.side_not_base qLine onH
    · exact (horizontal_min near mem).not_ge (stays L hL next)
    · exact order.ne (onH.1.symm.trans far.1)
  have blocked : ¬Escapes ms (aim p L x y) := by
    intro escapes
    exact trapped ⟨(p*L-x,L-y),fun eq => (sub_pos.mpr (low.trans_le hL)).ne'
      (congrArg Prod.snd eq),escapes⟩
  obtain ⟨⟨i,onLeft,hitLeft⟩,⟨j,onFar,hitFar⟩⟩ :=
    forced ms p q H K L x y pNeg qPos height low hL (next.trans_lt b) left right obtuse support gap blocked
  constructor
  · rcases indices i with rfl | rfl | rfl | rfl
    · exact hitLeft
    · exact (ObtuseCornerReduction.slopes_distinct onLeft qLine (pNeg.trans qPos).ne).elim
    · exact (ObtuseCornerReduction.side_not_base onLeft near).elim
    · exact (ObtuseCornerReduction.side_not_base onLeft far).elim
  · rcases indices j with rfl | rfl | rfl | rfl
    · exact (ObtuseCornerReduction.side_not_base pLine onFar).elim
    · exact (ObtuseCornerReduction.side_not_base qLine onFar).elim
    · exact (order.ne (near.1.symm.trans onFar.1)).elim
    · exact hitFar

open ObtuseCornerReduction (flip flip_point flip_vector flip_line flip_base flip_turn)

private theorem flip_corner (q L : ℝ) : flip.point (q*L,L)=(-q*L,L) := by
  rw [flip_point]
  apply Prod.ext <;> dsimp <;> ring

private theorem flip_outgoing (q L x y : ℝ) :
    flip.vector (outgoing q L x y)=outgoing (-q) L (-x) y := by
  unfold outgoing
  rw [flip_turn]
  congr 1
  ring

private theorem flip_landing (q K L x y : ℝ) :
    flip.point (landing q K L x y)=landing (-q) K L (-x) y := by
  have vector := flip_outgoing q L x y
  have vertical : (outgoing q L x y).2=(outgoing (-q) L (-x) y).2 := by
    rw [←vector,flip_vector]
  unfold landing
  rw [MirrorFrame.map_advance,flip_corner,vector,vertical]

/-- An escape from the first far reflection of a right-gap launch
certifies escape from the original source as well. -/
theorem escape_of_right_return {n : ℕ} (ms : Fin n → Mirror) (p q H K L x y : ℝ)
    (pneg : p<0) (qpos : 0<q) (above : 0<y) (below : y<H)
    (near : H≤L) (far : L<K) (left : p*y<x) (right : x<q*y)
    (obtuse : 1+p*q≤0) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (gap : ∀ j, base (ms j) H → cross_near q H L x y ∉ (ms j).reflectingSegment)
    (escapes : Escapes ms (returned q K L x y)) : Escapes ms (aim q L x y) := by
  let copies := fun j => flip.mirror (ms j)
  have support : ObtuseCornerDrift.Supports copies (-q) (-p) H K := by
    intro j
    rcases cover j with h | h | h | h
    · exact .inl (flip_base h)
    · exact .inr (.inl (flip_base h))
    · exact .inr (.inr (.inr (flip_line h)))
    · exact .inr (.inr (.inl (flip_line h)))
  have aimVector : flip.vector (q*L-x,L-y)=(-q*L-(-x),L-y) := by
    rw [flip_vector]
    apply Prod.ext <;> dsimp <;> ring
  have aimMap : flip.ray (aim q L x y)=aim (-q) L (-x) y := by
    change (⟨flip.point (x,y),flip.vector (q*L-x,L-y)⟩ : Ray)=_
    rw [flip_point,aimVector]
    rfl
  have crossMap : flip.point (cross_near q H L x y)=cross_near (-q) H L (-x) y := by
    unfold cross_near
    rw [MirrorFrame.map_advance,flip_point,aimVector]
  have missing j (h : base (copies j) H) :
      cross_near (-q) H L (-x) y ∉ (copies j).reflectingSegment := by
    intro hit
    have orig : base (ms j) H := by
      change (flip.point (ms j).startPoint).2=H ∧ (flip.point (ms j).endPoint).2=H at h
      change (ms j).startPoint.2=H ∧ (ms j).endPoint.2=H
      simpa only [flip_point] using h
    rw [←crossMap] at hit
    exact gap j orig ((MirrorFrame.map_reflectingSegment flip _ _).mp hit)
  have returnMap : flip.ray (returned q K L x y)=returned (-q) K L (-x) y := by
    let v := outgoing q L x y
    let w := outgoing (-q) L (-x) y
    have vector : (-v.1,v.2)=w := by
      have e := flip_outgoing q L x y
      rw [flip_vector] at e
      exact e
    have vx := congrArg Prod.fst vector
    have vy := congrArg Prod.snd vector
    change -v.1=w.1 at vx
    change v.2=w.2 at vy
    change (⟨flip.point (landing q K L x y),flip.vector (v.1,-v.2)⟩ : Ray)=_
    rw [flip_landing,flip_vector]
    change (⟨landing (-q) K L (-x) y,(-v.1,-v.2)⟩ : Ray)=⟨_,(w.1,-w.2)⟩
    rw [vx,vy]
  by_contra trapped
  have blocked : ¬Escapes copies (aim (-q) L (-x) y) := by
    rw [←aimMap]
    exact fun h => trapped ((MirrorFrame.map_escapes_iff flip ms _).mp h)
  have held := (forced_return copies (-q) (-p) H K L (-x) y (neg_neg_of_pos qpos)
    (neg_pos.mpr pneg) above below near far (by linarith only [right]) (by linarith only [left])
    (by nlinarith only [obtuse]) support missing blocked).2.2
  apply held
  rw [←returnMap]
  exact (MirrorFrame.map_escapes_iff flip ms _).mpr escapes

private theorem flip_boundary (q H x y e : ℝ) :
    boundary (-q) H (-x) y (-e)=boundary q H x y e := by
  unfold boundary
  rw [show -x - -q*y= -(x-q*y) by ring,show -e - -q*H= -(e-q*H) by ring]
  rw [show -(x-q*y)*H - -(e-q*H)*y= -((x-q*y)*H-(e-q*H)*y) by ring,
      show -(x-q*y) - -(e-q*H)= -((x-q*y)-(e-q*H)) by ring,neg_div_neg_eq]

/-- The entire right gap fan gives the corresponding contacts on the
right inclined mirror and the far horizontal mirror. -/
theorem forced_through_right_endpoint {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pNeg : p<0) (qPos : 0<q) (height : 0<y)
    (low : y<H) (order : H<K) (left : p*y<x) (right : x<q*y) (obtuse : 1+p*q≤0)
    (indices : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (ac : Disjoint (ms P).closedSegment (ms C).closedSegment)
    (bc : Disjoint (ms Q).closedSegment (ms C).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    let e := max (ms C).startPoint.1 (ms C).endPoint.1
    let b := boundary q H x y e
    H<b ∧ b<K ∧ ∀ L : ℝ, H≤L → L≤b →
      (q*L,L) ∈ (ms Q).reflectingSegment ∧ landing q K L x y ∈ (ms D).reflectingSegment := by
  have blocked : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes (fun i => flip.mirror (ms i)) ⟨(-x,y),v⟩ := by
    rw [←flip_point (x,y),MirrorFrame.map_source_escape_iff]
    exact trapped
  have permuted i : i=Q ∨ i=P ∨ i=C ∨ i=D := by
    rcases indices i with e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e)
  have fans := forced_through_endpoint (fun i => flip.mirror (ms i)) Q P C D (-q) (-p) H K (-x) y
    (neg_neg_of_pos qPos) (neg_pos.mpr pNeg) height low order
    (by linarith only [right]) (by linarith only [left]) (by nlinarith only [obtuse]) permuted
    (flip_line qLine) (flip_line pLine) (flip_base near) (flip_base far)
    ((MirrorFrame.map_disjoint flip _ _).mpr bc) ((MirrorFrame.map_disjoint flip _ _).mpr ac) blocked
  dsimp only at fans ⊢
  have edge : min (flip.mirror (ms C)).startPoint.1 (flip.mirror (ms C)).endPoint.1=
      -max (ms C).startPoint.1 (ms C).endPoint.1 := by
    change min (flip.point (ms C).startPoint).1 (flip.point (ms C).endPoint).1=_
    rw [flip_point,flip_point]
    exact min_neg_neg _ _
  rw [edge,flip_boundary] at fans
  refine ⟨fans.1,fans.2.1,?_⟩
  intro L lo hi
  obtain ⟨contact,farContact⟩ := fans.2.2.2 L lo hi
  exact ⟨(MirrorFrame.map_reflectingSegment flip _ _).mp (by rwa [flip_corner]),
    (MirrorFrame.map_reflectingSegment flip _ _).mp (by rwa [flip_landing])⟩

end OMA.S_mo_286155.ObtuseGapFan

/- ObtuseFarReturn -/

namespace OMA.S_mo_286155.ObtuseFarReturn

open TrapezoidBase

/-- Horizontal separation from the left support decreases at this rate
after the far mirror sends the ray toward the apex. -/
noncomputable def drive (p X B : ℝ) : ℝ := -(X+p*B)

noncomputable def flight (p d X B : ℝ) : ℝ := d/drive p X B

noncomputable def contactHeight (p K d X B : ℝ) : ℝ := K-flight p d X B*B

noncomputable def lift (p X B : ℝ) : Point := AcuteCapRates.turn p X (-B)

noncomputable def nextOffset (p d X B : ℝ) : ℝ := d*B/(lift p X B).2

theorem lift_side_rate (p X B : ℝ) :
    (lift p X B).1-p*(lift p X B).2=
      drive p X B := by
  let J := AcuteCapRates.kick p X (-B)
  have h := AcuteCapRates.kick_eq p X (-B)
  change J*(1+p*p)=2*(p*(-B)-X) at h
  change X+J-p*(-B-p*J)= -(X+p*B)
  nlinarith only [h]

private theorem kinematics {p q X B : ℝ} (negative : p<0) (positive : 0<q)
    (wide : 1+p*q≤0) (down : 0<B) (noRight : X+q*B≤0) :
    0<drive p X B ∧ B≤(lift p X B).2 ∧
    (lift p X B).1-p*(lift p X B).2=drive p X B ∧
    (lift p X B).1-q*(lift p X B).2≤0 := by
  let J := AcuteCapRates.kick p X (-B)
  let U := drive p X B
  have drivePositive : 0<U := by
    dsimp [U,drive]
    linarith only [noRight,mul_pos (sub_pos.mpr (negative.trans positive)) down]
  have same : p*(-B)-X=U := by dsimp [U,drive]; ring
  have kickEq := AcuteCapRates.kick_eq p X (-B)
  rw [same] at kickEq
  change J*(1+p*p)=2*U at kickEq
  have kickPositive : 0<J := by
    dsimp [J,AcuteCapRates.kick]
    rw [same]
    exact div_pos (mul_pos (by norm_num) drivePositive) (AcuteCapRates.denom_pos p)
  have gain : 0≤p*X-B := by
    have flip := mul_nonneg_of_nonpos_of_nonpos negative.le noRight
    have spacing := mul_nonpos_of_nonpos_of_nonneg wide down.le
    nlinarith only [flip,spacing]
  have liftBounds : B≤-B-p*J := by
    have scaled : (-B-p*J-B)*(1+p*p)=2*(p*X-B) := by
      have h := congrArg (fun z : ℝ => p*z) kickEq
      dsimp [U,drive] at h
      nlinarith only [h]
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right (by rw [mul_comm,scaled]; linarith only [gain])
      (AcuteCapRates.denom_pos p)
  refine ⟨drivePositive,liftBounds,lift_side_rate p X B,?_⟩
  change X+J-q*(-B-p*J)≤0
  nlinarith only [noRight,mul_nonpos_of_nonneg_of_nonpos kickPositive.le wide]

/-- Above the nearer mirror, an inward return from the left can only
move the next far contact toward the left corner. -/
theorem offset_nonincreasing {p q d X B : ℝ} (negative : p<0) (positive : 0<q)
    (wide : 1+p*q≤0) (down : 0<B) (offset : 0<d) (noRight : X+q*B≤0) :
    0<nextOffset p d X B ∧ nextOffset p d X B≤d ∧
    nextOffset p d X B*(lift p X B).2=d*B := by
  have vertical := (kinematics negative positive wide down noRight).2.1
  have up := down.trans_le vertical
  exact ⟨div_pos (mul_pos offset down) up,
    (div_le_iff₀ up).mpr (mul_le_mul_of_nonneg_left vertical offset.le),
    div_mul_cancel₀ _ up.ne'⟩

private theorem minimum_gain {p q X B : ℝ} (noRight : X+q*B≤0) :
    X+(2*(q-p)/(1+p*p))*B≤(lift p X B).1 := by
  let scale := 1+p*p
  have good : 0<scale := AcuteCapRates.denom_pos p
  have bound : 2*(q-p)*B/scale≤2*(p*(-B)-X)/scale := by
    apply div_le_div_of_nonneg_right _ good.le
    linarith only [noRight]
  change X+(2*(q-p)/scale)*B≤X+2*(p*(-B)-X)/scale
  rw [div_mul_eq_mul_div]
  exact add_le_add_right bound X

/-- An explicit bound on any chain of far returns which stays in the
left branch, using the initial direction alone. -/
theorem branch_bound (p q : ℝ) (negative : p<0) (positive : 0<q) (wide : 1+p*q≤0)
    (v : ℕ → Point) (N : ℕ) (down : 0<(v 0).2)
    (recurs : ∀ i<N, v (i+1)=lift p (v i).1 (v i).2)
    (stays : ∀ i≤N, (v i).1+q*(v i).2≤0) :
    (N : ℝ)≤ (-(v 0).1-q*(v 0).2)/((2*(q-p)/(1+p*p))*(v 0).2) := by
  let c := 2*(q-p)/(1+p*p)
  let b := (v 0).2
  let a := (v 0).1
  have cPos : 0<c := div_pos (mul_pos (by norm_num) (sub_pos.mpr (negative.trans positive)))
    (AcuteCapRates.denom_pos p)
  have claim (i : ℕ) (limit : i≤N) : b≤(v i).2 ∧ a+(i : ℝ)*(c*b)≤(v i).1 := by
    induction i with
    | zero => simp [a,b]
    | succ i ih =>
      have earlier : i<N := Nat.lt_of_succ_le limit
      obtain ⟨vb,va⟩ := ih earlier.le
      have noRight := stays i earlier.le
      have climbs := (kinematics negative positive wide (down.trans_le vb) noRight).2.1
      have gain := minimum_gain (p := p) noRight
      change (v i).1+c*(v i).2≤(lift p (v i).1 (v i).2).1 at gain
      rw [recurs i earlier]
      refine ⟨vb.trans climbs,?_⟩
      rw [Nat.cast_succ]
      nlinarith only [gain,va,mul_le_mul_of_nonneg_left vb cPos.le]
  obtain ⟨vb,va⟩ := claim N le_rfl
  change (N : ℝ)≤(-a-q*b)/(c*b)
  apply (le_div_iff₀ (mul_pos cPos down)).mpr
  nlinarith only [va,stays N le_rfl,mul_le_mul_of_nonneg_left vb positive.le]

/-- A trapped ray reflected downward from the far horizontal mirror
must hit the indicated left contact and then return to the far mirror,
if the left contact is above the nearer mirror and the direction cannot
approach the right support. The resulting ray starts the next return. -/
theorem forced {n : ℕ} (ms : Fin n → Mirror) (p q H K d X B : ℝ)
    (negative : p<0) (positive : 0<q) (wide : 1+p*q≤0)
    (hH : 0<H) (down : 0<B) (offset : 0<d) (inside : p*K+d<q*K)
    (noRight : X+q*B≤0) (aboveNear : H<contactHeight p K d X B)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (trapped : ¬Escapes ms ⟨(p*K+d,K),(X,-B)⟩) :
    (∃ i, side (ms i) p 0 ∧
      (p*contactHeight p K d X B,contactHeight p K d X B) ∈ (ms i).reflectingSegment) ∧
    (∃ j, base (ms j) K ∧ (p*K+nextOffset p d X B,K) ∈ (ms j).reflectingSegment) ∧
    ¬Escapes ms ⟨(p*K+nextOffset p d X B,K),((lift p X B).1,-(lift p X B).2)⟩ := by
  let U := drive p X B
  let T := flight p d X B
  let M := contactHeight p K d X B
  let W := lift p X B
  let S := (K-M)/W.2
  let r : Ray := ⟨(p*K+d,K),(X,-B)⟩
  let next : Ray := ⟨(p*M,M),W⟩
  obtain ⟨uPos,vertical,fromLeft,toRight⟩ :=
    kinematics negative positive wide down noRight
  change 0<U at uPos
  change B≤W.2 at vertical
  change W.1-p*W.2=U at fromLeft
  change W.1-q*W.2≤0 at toRight
  have up : 0<W.2 := down.trans_le vertical
  have tPos : 0<T := div_pos offset uPos
  have timeMul : T*U=d := div_mul_cancel₀ _ uPos.ne'
  have mDef : M=K-T*B := rfl
  have hM : 0<M := hH.trans aboveNear
  have mK : M<K := by rw [mDef]; linarith only [mul_pos tPos down]
  have atLeft : advance r.origin r.direction T=(p*M,M) := by
    apply Prod.ext
    · change p*K+d+T*X=p*(K-T*B)
      change T*(-(X+p*B))=d at timeMul
      nlinarith only [timeMul]
    · change K+T*(-B)=K-T*B
      ring
  have only_left {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t) : side (ms i) p 0 ∧ t=T := by
    rcases cover i with h | h | h | h
    · have hh := base_hit h hit
      change K+t*(-B)=H at hh
      have after : T<t := by
        by_contra! le
        have h' := mul_le_mul_of_nonneg_right le down.le
        change H<K-T*B at aboveNear
        linarith only [h',hh,aboveNear]
      have leftOf : d-t*U<0 := by
        have prod := mul_lt_mul_of_pos_right after uPos
        linarith only [timeMul,prod]
      have bound := nearInside i h _ hit.2.1
      change p*H<p*K+d+t*X at bound
      rw [←hh] at bound
      change d-t*(-(X+p*B))<0 at leftOf
      exfalso
      nlinarith only [leftOf,bound]
    · have hh := base_hit h hit
      change K+t*(-B)=K at hh
      exfalso
      linarith only [hh,mul_pos hit.1 down]
    · have loc := side_hit h hit
      change p*K+d+t*X=p*(K+t*(-B))+0 at loc
      refine ⟨h,?_⟩
      apply (eq_div_iff uPos.ne').mpr
      change t*(-(X+p*B))=d
      nlinarith only [loc]
    · have loc := side_hit h hit
      change p*K+d+t*X=q*(K+t*(-B))+0 at loc
      exfalso
      nlinarith only [loc,inside,mul_nonpos_of_nonneg_of_nonpos hit.1.le noRight]
  have leftHit : ∃ i, Hit r (ms i) T := by
    by_contra! absent
    apply trapped
    refine .free r (fun e => (neg_ne_zero.mpr down.ne') (congrArg Prod.snd e)) ?_
    intro i t h
    exact absent i ((only_left h).2 ▸ h)
  obtain ⟨i,hit⟩ := leftHit
  have leftLine := (only_left hit).1
  have reflect : reflected (ms i) r.direction=W :=
    AcuteCapRates.reflection leftLine X (-B)
  have blocked : ¬Escapes ms next := by
    intro exits
    exact trapped (.bounce r i T hit (fun _ _ early h => early.ne (only_left h).2)
      (by rwa [atLeft,reflect]))
  have only_far {j : Fin n} {s : ℝ} (hit' : Hit next (ms j) s) :
      base (ms j) K ∧ s=S := by
    rcases cover j with h | h | h | h
    · have loc := base_hit h hit'
      change M+s*W.2=H at loc
      exfalso
      linarith only [aboveNear,loc,mul_pos hit'.1 up]
    · have loc := base_hit h hit'
      change M+s*W.2=K at loc
      exact ⟨h,(eq_div_iff up.ne').mpr (by linarith only [loc])⟩
    · have loc := side_hit h hit'
      change p*M+s*W.1=p*(M+s*W.2)+0 at loc
      exfalso
      nlinarith only [loc, mul_pos hit'.1 uPos, congrArg (fun z : ℝ => s*z) fromLeft]
    · have loc := side_hit h hit'
      change p*M+s*W.1=q*(M+s*W.2)+0 at loc
      exfalso
      nlinarith only [loc,mul_lt_mul_of_pos_right (negative.trans positive) hM,
        mul_nonpos_of_nonneg_of_nonpos hit'.1.le toRight]
  have farHit : ∃ j, Hit next (ms j) S := by
    by_contra! absent
    apply blocked
    refine .free next (fun e => up.ne' (congrArg Prod.snd e)) ?_
    intro j s h
    exact absent j ((only_far h).2 ▸ h)
  obtain ⟨j,hit'⟩ := farHit
  have farLine := (only_far hit').1
  have product : S*W.2=K-M := div_mul_cancel₀ _ up.ne'
  have area : (K-M)*U=d*B := by
    rw [mDef]
    calc
      (K-(K-T*B))*U=T*U*B := by ring
      _=d*B := by rw [timeMul]
  have atFar : advance next.origin next.direction S=(p*K+nextOffset p d X B,K) := by
    apply Prod.ext
    · change p*M+S*W.1=p*K+d*B/W.2
      have scale : S*U=d*B/W.2 := by
        apply (eq_div_iff up.ne').mpr
        calc
          S*U*W.2=(S*W.2)*U := by ring
          _=d*B := by rw [product,area]
      have xv : W.1=p*W.2+U := by linarith only [fromLeft]
      rw [xv, mul_add, ←mul_left_comm p S W.2, product, scale]
      ring
    · change M+S*W.2=K
      rw [product]
      ring
  refine ⟨⟨i,leftLine,atLeft ▸ hit.2.1⟩,⟨j,farLine,atFar ▸ hit'.2.1⟩,?_⟩
  intro exits
  apply blocked
  refine .bounce next j S hit' (fun _ _ early h => early.ne (only_far h).2) ?_
  change Escapes ms ⟨advance next.origin next.direction S,reflected (ms j) (W.1,W.2)⟩
  rwa [atFar,reflected_base farLine]

/-- The product of left offset and vertical speed at the first far
reflection is affine in the height aimed at through the near gap. -/
theorem gap_moment (p K L x y : ℝ) (negative : p<0) (inside : p*y<x) (up : y<L) :
    ((ObtuseGapFan.landing p K L x y).1-p*K)*(ObtuseGapFan.outgoing p L x y).2 =
      (K-L)*(x-p*y) := by
  rw [ObtuseGapFan.landing_x p K L x y negative inside up, ObtuseGapFan.velocity]
  change (p*K+(K-L)*(x-p*y)/(L-y-p*ObtuseGapFan.kick p x y)-p*K)*
      (L-y-p*ObtuseGapFan.kick p x y)=(K-L)*(x-p*y)
  rw [add_sub_cancel_left,div_mul_cancel₀ _ (ObtuseGapFan.upward negative inside up).ne']

/-- Only the side with the greater absolute slope can enter this branch
immediately after a gap launch and its first far reflection. -/
theorem same_side_requires_larger_slope {p q L x y : ℝ} (negative : p<0)
    (inside : p*y<x) (up : y<L)
    (noRight : let w := ObtuseGapFan.outgoing p L x y; w.1+q*w.2≤0) : q< -p := by
  let J := ObtuseGapFan.kick p x y
  let W := ObtuseGapFan.outgoing p L x y
  let D := 1+p*p
  have dPos := AcuteCapRates.denom_pos p
  have kickEq : J*D=2*(x-p*y) := div_mul_cancel₀ _ dPos.ne'
  have scaled : (W.1+q*W.2)*D=(p+q)*(L-y)*D+(x-p*y)*(1-p*p-2*p*q) := by
    dsimp [W]
    rw [ObtuseGapFan.velocity]
    have h := congrArg (fun z : ℝ => (1-p*q)*z) kickEq
    change ((p*L-x+J)+q*(L-y-p*J))*D= _
    dsimp [D] at h ⊢
    nlinarith only [h]
  by_contra! wrong
  have parallel : 0≤p+q := by linarith only [wrong]
  have wide := mul_nonneg_of_nonpos_of_nonpos negative.le (neg_nonpos.mpr parallel)
  have coeff : 0<1-p*p-2*p*q := by nlinarith only [wide,mul_self_nonneg p]
  have equation := mul_nonpos_of_nonpos_of_nonneg noRight dPos.le
  change (W.1+q*W.2)*D≤0 at equation
  rw [scaled] at equation
  have first := mul_nonneg (mul_nonneg parallel (sub_nonneg.mpr up.le)) dPos.le
  have second := mul_pos (sub_pos.mpr inside) coeff
  exact (not_lt_of_ge equation) (add_pos_of_nonneg_of_pos first second)

theorem lift_speed (p X B : ℝ) :
    (lift p X B).2*(1+p*p)=2*p*X+(p*p-1)*B := by
  let J := AcuteCapRates.kick p X (-B)
  have h := congrArg (fun z : ℝ => p*z) (AcuteCapRates.kick_eq p X (-B))
  change (-B-p*J)*(1+p*p)=_
  change p*(J*(1+p*p))=p*(2*(p*(-B)-X)) at h
  nlinarith only [h]

/-- Within the selected gap branch, the second far contact also moves
toward the left corner as the initial aim rises. -/
theorem second_landing_decreases {p q K L₁ L₂ x y : ℝ} (negative : p<0) (positive : 0<q)
    (wide : 1+p*q≤0) (inside : p*y<x) (up : y<L₁) (order : L₁<L₂) (below : L₂<K)
    (first : let w := ObtuseGapFan.outgoing p L₁ x y; w.1+q*w.2≤0)
    (second : let w := ObtuseGapFan.outgoing p L₂ x y; w.1+q*w.2≤0) :
    let v₁ := ObtuseGapFan.outgoing p L₁ x y
    let v₂ := ObtuseGapFan.outgoing p L₂ x y
    (K-L₂)*(x-p*y)/(lift p v₂.1 v₂.2).2 < (K-L₁)*(x-p*y)/(lift p v₁.1 v₁.2).2 := by
  let W (L : ℝ) := ObtuseGapFan.outgoing p L x y
  let V (L : ℝ) := (lift p (W L).1 (W L).2).2
  change (W L₁).1+q*(W L₁).2≤0 at first
  change (W L₂).1+q*(W L₂).2≤0 at second
  have bPos {L : ℝ} (h : y<L) : 0<(W L).2 := by
    dsimp [W]
    rw [ObtuseGapFan.velocity]
    exact ObtuseGapFan.upward negative inside h
  have va : 0<V L₁ := (bPos up).trans_le
    (kinematics negative positive wide (bPos up) first).2.1
  have vb : 0<V L₂ := (bPos (up.trans order)).trans_le
    (kinematics negative positive wide (bPos (up.trans order)) second).2.1
  have dominant := same_side_requires_larger_slope negative inside up first
  have square : 1<p*p := by
    nlinarith only [wide,mul_lt_mul_of_neg_left dominant negative]
  have bDiff : (W L₂).2-(W L₁).2=L₂-L₁ := by
    dsimp only [W]
    rw [ObtuseGapFan.velocity,ObtuseGapFan.velocity]
    dsimp
    ring
  have xDiff : (W L₂).1-(W L₁).1=p*(L₂-L₁) := by
    dsimp only [W]
    rw [ObtuseGapFan.velocity,ObtuseGapFan.velocity]
    dsimp
    ring
  have vRise : V L₁<V L₂ := by
    apply lt_of_mul_lt_mul_right _ (AcuteCapRates.denom_pos p).le
    change V L₁*(1+p*p)<V L₂*(1+p*p)
    have a := congrArg (fun t : ℝ => (p*p-1)*t) bDiff
    have b := congrArg (fun t : ℝ => (2*p)*t) xDiff
    have gain := mul_pos (show 0<3*p*p-1 by linarith only [square]) (sub_pos.mpr order)
    nlinarith only [a,b,gain,lift_speed p (W L₁).1 (W L₁).2,lift_speed p (W L₂).1 (W L₂).2]
  change (K-L₂)*(x-p*y)/V L₂ < (K-L₁)*(x-p*y)/V L₁
  exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (sub_lt_sub_left order K)
    (sub_pos.mpr inside)) vb).trans_le
    (div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (order.trans below).le)
      (sub_nonneg.mpr inside.le)) va vRise.le)

/-- The first horizontal reflection of a gap ray starts strictly inside the wedge. -/
theorem gap_state (p q K L x y : ℝ) (negative : p<0) (positive : 0<q)
    (above : 0<y) (yL : y<L) (far : L<K) (left : p*y<x) (wide : 1+p*q≤0) :
    let w := ObtuseGapFan.outgoing p L x y
    let d := (ObtuseGapFan.landing p K L x y).1-p*K
    0<w.2 ∧ 0<d ∧ p*K+d<q*K ∧ (p*K+d,K)=ObtuseGapFan.landing p K L x y := by
  let W := ObtuseGapFan.outgoing p L x y
  let d := (ObtuseGapFan.landing p K L x y).1-p*K
  let T := (K-L)/W.2
  obtain ⟨up,_,insideRight⟩ := ObtuseCornerEscape.near_rates p q L x y negative positive wide yL left
  change 0<W.2 at up
  change W.1<q*W.2 at insideRight
  have moment : d*W.2=(K-L)*(x-p*y) := gap_moment p K L x y negative left yL
  have offset : 0<d := by
    apply pos_of_mul_pos_left _ up.le
    rw [moment]
    exact mul_pos (sub_pos.mpr far) (sub_pos.mpr left)
  have tPositive : 0<T := div_pos (sub_pos.mpr far) up
  have tProduct : T*W.2=K-L := div_mul_cancel₀ _ up.ne'
  have rightOfLanding : p*K+d<q*K := by
    have a : p*K+d=p*L+T*W.1 := by
      dsimp [d,ObtuseGapFan.landing,T,advance,W]
      ring
    rw [a]
    have b := mul_lt_mul_of_pos_left insideRight tPositive
    have c := mul_lt_mul_of_pos_right (negative.trans positive) (above.trans yL)
    have e := congrArg (fun z : ℝ => q*z) tProduct
    nlinarith only [b,c,e]
  refine ⟨up,offset,rightOfLanding,?_⟩
  apply Prod.ext
  · change p*K+((ObtuseGapFan.landing p K L x y).1-p*K)=_
    ring
  · exact (ObtuseGapFan.landing_y negative left yL).symm

/-- For a gap launch, two affine inequalities select the branch that
returns directly to the far mirror after the next left reflection. -/
theorem forced_after_gap {n : ℕ} (ms : Fin n → Mirror) (p q H K L x y : ℝ)
    (negative : p<0) (positive : 0<q) (above : 0<y) (below : y<H)
    (near : H≤L) (far : L<K) (left : p*y<x) (right : x<q*y) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (gap : ∀ j, base (ms j) H → ObtuseGapFan.cross_near p H L x y ∉ (ms j).reflectingSegment)
    (trapped : ¬Escapes ms (ObtuseGapFan.aim p L x y))
    (noRight : let w := ObtuseGapFan.outgoing p L x y; w.1+q*w.2≤0)
    (aboveNear : let w := ObtuseGapFan.outgoing p L x y;
      (K-L)*(x-p*y)<(K-H)*drive p w.1 w.2) :
    let w := ObtuseGapFan.outgoing p L x y
    let d := (ObtuseGapFan.landing p K L x y).1-p*K
    (∃ i, side (ms i) p 0 ∧
      (p*contactHeight p K d w.1 w.2,contactHeight p K d w.1 w.2) ∈ (ms i).reflectingSegment) ∧
    (∃ j, base (ms j) K ∧ (p*K+(K-L)*(x-p*y)/(lift p w.1 w.2).2,K) ∈
      (ms j).reflectingSegment) := by
  let W := ObtuseGapFan.outgoing p L x y
  let d := (ObtuseGapFan.landing p K L x y).1-p*K
  have yL := below.trans_le near
  obtain ⟨up,offset,rightOfLanding,align⟩ := gap_state p q K L x y negative positive above yL far left wide
  change W.1+q*W.2≤0 at noRight
  change (K-L)*(x-p*y)<(K-H)*drive p W.1 W.2 at aboveNear
  have moment : d*W.2=(K-L)*(x-p*y) := gap_moment p K L x y negative left yL
  have uPos := (kinematics negative positive wide up noRight).1
  have aboveContact : H<contactHeight p K d W.1 W.2 := by
    have tMul := div_mul_cancel₀ d uPos.ne'
    have belowGap : flight p d W.1 W.2*W.2<K-H := by
      apply (lt_of_mul_lt_mul_right _ uPos.le)
      calc
        (flight p d W.1 W.2*W.2)*drive p W.1 W.2 = d*W.2 := by
          rw [mul_right_comm]
          exact congrArg (fun z : ℝ => z*W.2) tMul
        _ < (K-H)*drive p W.1 W.2 := moment ▸ aboveNear
    dsimp [contactHeight]
    linarith only [belowGap]
  have blocked := (ObtuseGapFan.forced_return ms p q H K L x y negative positive above below near far
    left right wide cover gap trapped).2.2
  have noEscape : ¬Escapes ms ⟨(p*K+d,K),(W.1,-W.2)⟩ := by
    rw [align]
    exact blocked
  obtain ⟨wall,cap,_⟩ := forced ms p q H K d W.1 W.2 negative positive wide (above.trans below)
    up offset rightOfLanding noRight aboveContact cover nearInside noEscape
  refine ⟨wall,?_⟩
  simpa only [nextOffset,moment] using cap

end OMA.S_mo_286155.ObtuseFarReturn

/- ObtuseFarDescent -/

namespace OMA.S_mo_286155.ObtuseFarDescent

open TrapezoidBase

noncomputable def levelPoint (h K Z X B : ℝ) : Point :=
  advance (Z,K) (X,-B) ((K-h)/B)

theorem level_height (h K Z X B : ℝ) (down : 0<B) :
    (levelPoint h K Z X B).2=h := by
  dsimp [levelPoint,advance]
  rw [mul_neg,div_mul_cancel₀ _ down.ne']
  ring

theorem level_margin (a h K Z X B : ℝ) (down : 0<B) :
    ((levelPoint h K Z X B).1-a*h)*B=(Z-a*K)*B+(K-h)*(X+a*B) := by
  have t := div_mul_cancel₀ (K-h) down.ne'
  dsimp [levelPoint,advance]
  have same := congrArg (fun r : ℝ => X*r) t
  nlinarith only [same]

/-- In the gap fan both slopes' signed distances at a fixed descending
level have affine numerators in the initial aim height. -/
theorem gap_margin (a h p K L x y : ℝ) (negative : p<0) (inside : p*y<x) (up : y<L) :
    let w := ObtuseGapFan.outgoing p L x y
    let Z := (ObtuseGapFan.landing p K L x y).1
    ((levelPoint h K Z w.1 w.2).1-a*h)*w.2 =
      (p-a)*K*w.2+(K-L)*(x-p*y)+(K-h)*(w.1+a*w.2) := by
  let W := ObtuseGapFan.outgoing p L x y
  let Z := (ObtuseGapFan.landing p K L x y).1
  have pos : 0<W.2 := by
    dsimp only [W]
    rw [ObtuseGapFan.velocity]
    exact ObtuseGapFan.upward negative inside up
  have moment : (Z-p*K)*W.2=(K-L)*(x-p*y) :=
    ObtuseFarReturn.gap_moment p K L x y negative inside up
  change ((levelPoint h K Z W.1 W.2).1-a*h)*W.2=_
  rw [level_margin a h K Z W.1 W.2 pos]
  nlinarith only [moment]

/-- A gap shot on a supporting line of absolute slope at least one
crosses that line before the near level on the first far descent. -/
theorem steep_gap_descent_outside (p H K L x y : ℝ) (negative : p<0) (steep : 1≤p*p)
    (inside : p*y<x) (up : y<L) (near : H≤L) (far : L<K) :
    let w := ObtuseGapFan.outgoing p L x y
    let Z := (ObtuseGapFan.landing p K L x y).1
    (levelPoint H K Z w.1 w.2).1<p*H := by
  let W := ObtuseGapFan.outgoing p L x y
  let Z := (ObtuseGapFan.landing p K L x y).1
  let J := ObtuseGapFan.kick p x y
  let d := x-p*y
  have den : 0<W.2 := by
    dsimp only [W]
    rw [ObtuseGapFan.velocity]
    exact ObtuseGapFan.upward negative inside up
  have jPos : 0<J := div_pos (mul_pos (by norm_num) (sub_pos.mpr inside))
    (AcuteCapRates.denom_pos p)
  have a := gap_margin p H p K L x y negative inside up
  change ((levelPoint H K Z W.1 W.2).1-p*H)*W.2 =
    (p-p)*K*W.2+(K-L)*d+(K-H)*(W.1+p*W.2) at a
  have rate : W.1+p*W.2=2*p*(L-y)-d+(1-p*p)*J := by
    dsimp only [W]
    rw [ObtuseGapFan.velocity]
    change p*L-x+J+p*(L-y-p*J)=2*p*(L-y)-d+(1-p*p)*J
    dsimp [d]
    ring
  rw [sub_self,zero_mul,zero_mul,zero_add,rate] at a
  have h := mul_pos (by norm_num : 0<(2:ℝ)) (sub_pos.mpr up)
  have term : 2*p*(L-y)+(1-p*p)*J<0 := by
    have b := mul_neg_of_neg_of_pos negative h
    linarith only [show 2*p*(L-y)<0 by nlinarith only [b],
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr steep) jPos.le]
  have total : ((levelPoint H K Z W.1 W.2).1-p*H)*W.2<0 := by
    rw [a]
    have c := mul_neg_of_pos_of_neg (sub_pos.mpr (near.trans_lt far)) term
    have e := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr near) (sub_pos.mpr inside).le
    change (H-L)*d≤0 at e
    nlinarith only [c,e]
  change (levelPoint H K Z W.1 W.2).1<p*H
  exact sub_neg.mp (neg_of_mul_neg_left total den.le)

private theorem positive_before {a b T t : ℝ} (nonnegative : 0≤t) (before : t≤T)
    (start : 0<a) (finish : 0<a+T*b) : 0<a+t*b := by
  by_cases slope : 0≤b
  · linarith only [start,mul_nonneg nonnegative slope]
  · linarith only [finish,mul_le_mul_of_nonpos_right before (le_of_not_ge slope)]

/-- If the unreflected descent starts and ends strictly inside the
wedge, the only possible hit through the near level is on the near
horizontal mirror, at the unreflected crossing point. -/
theorem interior_prefix {n : ℕ} (ms : Fin n → Mirror) (p q H K Z X B : ℝ)
    (down : 0<B) (pastLeft : p*K<Z) (pastRight : Z<q*K)
    (nearLeft : p*H<(levelPoint H K Z X B).1) (nearRight : (levelPoint H K Z X B).1<q*H)
    (cover : ObtuseCornerDrift.Supports ms p q H K) {i : Fin n} {t : ℝ}
    (before : t≤(K-H)/B) (hit : Hit ⟨(Z,K),(X,-B)⟩ (ms i) t) :
    base (ms i) H ∧ t=(K-H)/B := by
  let T := (K-H)/B
  let r : Ray := ⟨(Z,K),(X,-B)⟩
  change t≤T at before
  change Hit r (ms i) t at hit
  have hT : K+T*(-B)=H := level_height H K Z X B down
  rcases cover i with h | h | h | h
  · have loc := base_hit h hit
    change K+t*(-B)=H at loc
    exact ⟨h,(eq_div_iff down.ne').mpr (by linarith only [loc])⟩
  · have loc := base_hit h hit
    change K+t*(-B)=K at loc
    exfalso
    linarith only [loc,mul_pos hit.1 down]
  · have loc := side_hit h hit
    change Z+t*X=p*(K+t*(-B))+0 at loc
    change p*H<Z+T*X at nearLeft
    rw [←hT] at nearLeft
    have finish : 0<(Z-p*K)+T*(X+p*B) := by nlinarith only [nearLeft]
    have good := positive_before hit.1.le before (sub_pos.mpr pastLeft) finish
    exfalso
    nlinarith only [good,loc]
  · have loc := side_hit h hit
    change Z+t*X=q*(K+t*(-B))+0 at loc
    change Z+T*X<q*H at nearRight
    rw [←hT] at nearRight
    have finish : 0<(q*K-Z)+T*(-(X+q*B)) := by nlinarith only [nearRight]
    have good := positive_before hit.1.le before (sub_pos.mpr pastRight) finish
    exfalso
    nlinarith only [good,loc]

/-- Crossing the interior of the wedge through an aperture in the
near mirror transfers the escape question to the exact near-level state. -/
theorem through_near_gap {n : ℕ} (ms : Fin n → Mirror) (p q H K Z X B : ℝ)
    (levels : H<K) (down : 0<B) (pastLeft : p*K<Z) (pastRight : Z<q*K)
    (nearLeft : p*H<(levelPoint H K Z X B).1) (nearRight : (levelPoint H K Z X B).1<q*H)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (gap : ∀ i, base (ms i) H → levelPoint H K Z X B ∉ (ms i).reflectingSegment)
    (after : Escapes ms ⟨levelPoint H K Z X B,(X,-B)⟩) :
    Escapes ms ⟨(Z,K),(X,-B)⟩ := by
  apply ObtuseCornerEscape.extend ms (Z,K) (X,-B) ((K-H)/B)
    (div_nonneg (sub_nonneg.mpr levels.le) down.le) _ after
  intro i t early h
  obtain ⟨line,time⟩ := interior_prefix ms p q H K Z X B down pastLeft pastRight nearLeft nearRight cover early h
  apply gap i line
  have on := h.2.1
  change advance (Z,K) (X,-B) t ∈ _ at on
  rw [time] at on
  exact on

/-- If a descending ray from the far mirror is at or left of the near
corner when it reaches the near level, it crosses the left support at
that level or earlier. Every other possible hit is below the apex. -/
theorem left_passage {n : ℕ} (ms : Fin n → Mirror) (p q H K d X B : ℝ)
    (order : p<q) (hH : 0<H) (levels : H<K) (down : 0<B)
    (offset : 0<d) (inside : p*K+d<q*K)
    (across : d*B≤(K-H)*ObtuseFarReturn.drive p X B)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1) :
    let t := ObtuseFarReturn.flight p d X B
    let m := ObtuseFarReturn.contactHeight p K d X B
    let r : Ray := ⟨(p*K+d,K),(X,-B)⟩
    0<t ∧ H≤m ∧ advance r.origin r.direction t=(p*m,m) ∧
      ∀ i u, Hit r (ms i) u →
        (side (ms i) p 0 ∧ u=t) ∨ (side (ms i) q 0 ∧ (advance r.origin r.direction u).2<0) := by
  let U := ObtuseFarReturn.drive p X B
  let T := ObtuseFarReturn.flight p d X B
  let M := ObtuseFarReturn.contactHeight p K d X B
  let r : Ray := ⟨(p*K+d,K),(X,-B)⟩
  have uPos : 0<U := pos_of_mul_pos_right ((mul_pos offset down).trans_le across)
    (sub_pos.mpr levels).le
  have time : 0<T := div_pos offset uPos
  have tu : T*U=d := div_mul_cancel₀ _ uPos.ne'
  have hDef : M=K-T*B := rfl
  have hM : H≤M := by
    have h : T*B≤K-H := by
      apply le_of_mul_le_mul_right _ uPos
      calc
        (T*B)*U=(T*U)*B := by ring
        _ ≤ (K-H)*U := by rw [tu]; exact across
    linarith only [hDef,h]
  have positive := hH.trans_le hM
  have leftAt : advance r.origin r.direction T=(p*M,M) := by
    apply Prod.ext
    · change p*K+d+T*X=p*(K-T*B)
      change T*(-(X+p*B))=d at tu
      nlinarith only [tu]
    · change K+T*(-B)=K-T*B
      ring
  refine ⟨time,hM,leftAt,?_⟩
  intro i t hit
  rcases cover i with onH | onK | onP | onQ
  · have h := base_hit onH hit
    change K+t*(-B)=H at h
    have after : T≤t := by
      by_contra! early
      have vol := mul_lt_mul_of_pos_right early down
      linarith only [h,hDef,hM,vol]
    have leftOf : d-t*U≤0 := by
      linarith only [tu,mul_le_mul_of_nonneg_right after uPos.le]
    have place := nearInside i onH _ hit.2.1
    change p*H<p*K+d+t*X at place
    rw [←h] at place
    change d-t*(-(X+p*B))≤0 at leftOf
    exfalso
    nlinarith only [place,leftOf]
  · have h := base_hit onK hit
    change K+t*(-B)=K at h
    exfalso
    linarith only [h,mul_pos hit.1 down]
  · have loc := side_hit onP hit
    change p*K+d+t*X=p*(K+t*(-B))+0 at loc
    refine .inl ⟨onP,(eq_div_iff uPos.ne').mpr ?_⟩
    change t*(-(X+p*B))=d
    nlinarith only [loc]
  · have loc := side_hit onQ hit
    change p*K+d+t*X=q*(K+t*(-B))+0 at loc
    have stop : p*K+d+T*X=p*M := congrArg Prod.fst leftAt
    have notYet : p*K+d+T*X<q*(K-T*B) := by
      rw [stop,←hDef]
      exact mul_lt_mul_of_pos_right order positive
    have rate : 0<X+q*B := by
      by_contra! nonpos
      nlinarith only [loc,inside,mul_nonpos_of_nonneg_of_nonpos hit.1.le nonpos]
    have after : T<t := by
      by_contra! earlier
      nlinarith only [loc,notYet,mul_le_mul_of_nonneg_right earlier rate.le]
    have leftOf : d-t*U<0 := by
      linarith only [tu,mul_lt_mul_of_pos_right after uPos]
    refine .inr ⟨onQ,?_⟩
    change K+t*(-B)<0
    by_contra! no
    change d-t*(-(X+p*B))<0 at leftOf
    nlinarith only [loc,leftOf,mul_nonneg (sub_nonneg.mpr order.le) no]

/-- If the right mirror stays above the apex, a ray passing through the
left support before the nearer level escapes unless that point reflects.
The direction after that first hit must still be trapped. -/
theorem left_required {n : ℕ} (ms : Fin n → Mirror) (p q H K d X B : ℝ)
    (order : p<q) (hH : 0<H) (levels : H<K) (down : 0<B)
    (offset : 0<d) (inside : p*K+d<q*K)
    (across : d*B≤(K-H)*ObtuseFarReturn.drive p X B)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (trapped : ¬Escapes ms ⟨(p*K+d,K),(X,-B)⟩) :
    let t := ObtuseFarReturn.flight p d X B
    let m := ObtuseFarReturn.contactHeight p K d X B
    let r : Ray := ⟨(p*K+d,K),(X,-B)⟩
    ∃ i, side (ms i) p 0 ∧ (p*m,m) ∈ (ms i).reflectingSegment ∧
      ObtuseWedgePhase.First ms r i t ∧
      ¬Escapes ms ⟨(p*m,m), ObtuseFarReturn.lift p X B⟩ := by
  let T := ObtuseFarReturn.flight p d X B
  let M := ObtuseFarReturn.contactHeight p K d X B
  let r : Ray := ⟨(p*K+d,K),(X,-B)⟩
  obtain ⟨_,_,here,split⟩ := left_passage ms p q H K d X B
    order hH levels down offset inside across cover nearInside
  have only {i : Fin n} {t : ℝ} (h : Hit r (ms i) t) : side (ms i) p 0 ∧ t=T := by
    rcases split i t h with relevant | ⟨other,low⟩
    · exact relevant
    · exact (not_lt_of_gt (rightAbove i other _ h.2.1) low).elim
  have hit : ∃ i, Hit r (ms i) T := by
    by_contra! absent
    apply trapped
    exact .free r (fun h => (neg_ne_zero.mpr down.ne') (congrArg Prod.snd h))
      (fun i t h => absent i ((only h).2 ▸ h))
  obtain ⟨i,h⟩ := hit
  have onP := (only h).1
  have first : ObtuseWedgePhase.First ms r i T :=
    ⟨h,fun j t early ht => early.ne (only ht).2⟩
  refine ⟨i,onP,here ▸ h.2.1,first,?_⟩
  intro exits
  apply trapped
  refine .bounce r i T first.1 first.2 ?_
  change Escapes ms ⟨advance r.origin r.direction T,reflected (ms i) (X,-B)⟩
  rw [here,AcuteCapRates.reflection onP]
  exact exits

/-- The apex-holder can send a descending ray back to the far mirror
even when the incoming direction was approaching the opposite support.
An upward, inward reflection on the apex-holder determines an exact next
far contact, whose absence forces escape. -/
theorem second_far_required {n : ℕ} (ms : Fin n → Mirror) (p q H K d X B : ℝ)
    (order : p<q) (hH : 0<H) (levels : H<K) (down : 0<B)
    (offset : 0<d) (inside : p*K+d<q*K)
    (across : d*B≤(K-H)*ObtuseFarReturn.drive p X B)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (trapped : ¬Escapes ms ⟨(p*K+d,K),(X,-B)⟩)
    (up : 0<(ObtuseFarReturn.lift p X B).2)
    (afterRight : (ObtuseFarReturn.lift p X B).1≤q*(ObtuseFarReturn.lift p X B).2) :
    ∃ j, base (ms j) K ∧
      (p*K+ObtuseFarReturn.nextOffset p d X B,K) ∈ (ms j).reflectingSegment := by
  let U := ObtuseFarReturn.drive p X B
  let T := ObtuseFarReturn.flight p d X B
  let M := ObtuseFarReturn.contactHeight p K d X B
  let W := ObtuseFarReturn.lift p X B
  let f := (K-M)/W.2
  let next : Ray := ⟨(p*M,M),W⟩
  obtain ⟨_,mH,_,_⟩ := left_passage ms p q H K d X B order hH levels down offset inside across cover nearInside
  obtain ⟨_,_,_,_,blocked⟩ := left_required ms p q H K d X B order hH levels down offset inside across
    cover nearInside rightAbove trapped
  have uPos : 0<U := pos_of_mul_pos_right ((mul_pos offset down).trans_le across) (sub_pos.mpr levels).le
  have tMul : T*U=d := div_mul_cancel₀ _ uPos.ne'
  have upLeft : W.1-p*W.2=U := ObtuseFarReturn.lift_side_rate p X B
  change 0<W.2 at up
  change W.1≤q*W.2 at afterRight
  have mPos : 0<M := hH.trans_le mH
  have fMul : f*W.2=K-M := div_mul_cancel₀ _ up.ne'
  have area : (K-M)*U=d*B := by
    change (K-(K-T*B))*U=d*B
    calc
      _=T*U*B := by ring
      _=d*B := by rw [tMul]
  have happens {i : Fin n} {t : ℝ} (hit : Hit next (ms i) t) : base (ms i) K ∧ t=f := by
    rcases cover i with a | a | a | a
    · have same := base_hit a hit
      change M+t*W.2=H at same
      exfalso
      linarith only [mH,same,mul_pos hit.1 up]
    · have same := base_hit a hit
      change M+t*W.2=K at same
      exact ⟨a,(eq_div_iff up.ne').mpr (by linarith only [same])⟩
    · have same := side_hit a hit
      change p*M+t*W.1=p*(M+t*W.2)+0 at same
      exfalso
      nlinarith only [same,mul_pos hit.1 uPos,congrArg (fun z : ℝ => t*z) upLeft]
    · have same := side_hit a hit
      change p*M+t*W.1=q*(M+t*W.2)+0 at same
      exfalso
      nlinarith only [same,mul_lt_mul_of_pos_right order mPos,
        mul_le_mul_of_nonneg_left afterRight hit.1.le]
  have hit : ∃ j, Hit next (ms j) f := by
    by_contra! absent
    apply blocked
    exact .free next (fun e => up.ne' (congrArg Prod.snd e)) (fun i t h => absent i ((happens h).2 ▸ h))
  obtain ⟨j,h⟩ := hit
  have whereAt : advance next.origin next.direction f=(p*K+ObtuseFarReturn.nextOffset p d X B,K) := by
    apply Prod.ext
    · change p*M+f*W.1=p*K+d*B/W.2
      have x := (eq_div_iff up.ne').mpr (show f*U*W.2=d*B by rw [mul_right_comm,fMul,area])
      have same : f*W.1=p*(f*W.2)+f*U := by
        have eq := congrArg (fun z : ℝ => f*z) upLeft
        nlinarith only [eq]
      rw [same,fMul,x]
      ring
    · change M+f*W.2=K
      rw [fMul]
      ring
  exact ⟨j,(happens h).1,whereAt ▸ h.2.1⟩

/-- The inclined segment on the other side stays entirely above the
apex if it reaches a positive height and is disjoint from the segment
which contains the apex. -/
theorem positive_from_apex {A D : Mirror} {q H : ℝ} (line : side D q 0)
    (apex : (0,0) ∈ A.closedSegment) (disjoint : Disjoint A.closedSegment D.closedSegment)
    (high : 0<H) (reaches : (q*H,H) ∈ D.closedSegment) :
    ∀ z ∈ D.closedSegment, 0<z.2 := by
  let point := advance D.startPoint D.tangent
  have onLine (t : ℝ) : (point t).1=q*(point t).2 := by
    dsimp [point,advance,Mirror.tangent]
    rw [line.1,line.2]
    ring
  intro z membership
  by_contra! low
  obtain ⟨s,s0,s1,sz⟩ := membership
  obtain ⟨t,t0,t1,th⟩ := reaches
  change z=point s at sz
  change (q*H,H)=point t at th
  let c := H/(H-z.2)
  have den : 0<H-z.2 := sub_pos.mpr (low.trans_lt high)
  have c0 : 0≤c := div_nonneg high.le den.le
  have c1 : c≤1 := (div_le_one den).mpr (by linarith only [low])
  have cMul : c*(H-z.2)=H := div_mul_cancel₀ _ den.ne'
  let u := (1-c)*t+c*s
  have u0 : 0≤u := add_nonneg (mul_nonneg (sub_nonneg.mpr c1) t0) (mul_nonneg c0 s0)
  have u1 : u≤1 := by
    have h₁ := mul_le_mul_of_nonneg_left t1 (sub_nonneg.mpr c1)
    have h₂ := mul_le_mul_of_nonneg_left s1 c0
    dsimp only [u]
    linarith only [h₁,h₂]
  have height : (point u).2=(1-c)*(point t).2+c*(point s).2 := by
    dsimp [point,u,advance]
    ring
  rw [←th,←sz] at height
  have zero : (point u).2=0 := by nlinarith only [height,cMul]
  have here : (0,0) ∈ D.closedSegment := by
    refine ⟨u,u0,u1,Prod.ext ?_ zero.symm⟩
    change 0=(point u).1
    rw [onLine,zero,mul_zero]
  exact Set.disjoint_left.mp disjoint apex here

/-- A left gap launch that crosses the left support on the downward
leg at or above the near height requires that exact reflecting contact,
even without a restriction on the direction of the following reflection. -/
theorem gap_left_required {n : ℕ} (ms : Fin n → Mirror) (p q H K L x y : ℝ)
    (negative : p<0) (positive : 0<q) (above : 0<y) (below : y<H)
    (near : H≤L) (far : L<K) (left : p*y<x) (right : x<q*y) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (gap : ∀ j, base (ms j) H → ObtuseGapFan.cross_near p H L x y ∉ (ms j).reflectingSegment)
    (trapped : ¬Escapes ms (ObtuseGapFan.aim p L x y))
    (crosses : let w := ObtuseGapFan.outgoing p L x y;
      (K-L)*(x-p*y)≤(K-H)*ObtuseFarReturn.drive p w.1 w.2) :
    let w := ObtuseGapFan.outgoing p L x y
    let d := (ObtuseGapFan.landing p K L x y).1-p*K
    let m := ObtuseFarReturn.contactHeight p K d w.1 w.2
    ∃ i, side (ms i) p 0 ∧ (p*m,m) ∈ (ms i).reflectingSegment ∧
      ¬Escapes ms ⟨(p*m,m),ObtuseFarReturn.lift p w.1 w.2⟩ := by
  let W := ObtuseGapFan.outgoing p L x y
  let d := (ObtuseGapFan.landing p K L x y).1-p*K
  have yL := below.trans_le near
  obtain ⟨up,offset,inside,align⟩ := ObtuseFarReturn.gap_state p q K L x y negative positive above yL far left wide
  have moment : d*W.2=(K-L)*(x-p*y) := ObtuseFarReturn.gap_moment p K L x y negative left yL
  have blocked := (ObtuseGapFan.forced_return ms p q H K L x y negative positive above below near far
    left right wide cover gap trapped).2.2
  have noEscape : ¬Escapes ms ⟨(p*K+d,K),(W.1,-W.2)⟩ := by
    rw [align]
    exact blocked
  have across : d*W.2≤(K-H)*ObtuseFarReturn.drive p W.1 W.2 := by rwa [moment]
  obtain ⟨i,line,point,_,after⟩ := left_required ms p q H K d W.1 W.2 (negative.trans positive)
    (above.trans below) (near.trans_lt far) up offset inside across cover nearInside rightAbove noEscape
  exact ⟨i,line,point,after⟩

/-- A missing second far contact certifies escape for a gap launch
when the apex-side reflection goes upward and into the wedge. -/
theorem escape_if_second_far_gap {n : ℕ} (ms : Fin n → Mirror) (p q H K L x y : ℝ)
    (negative : p<0) (positive : 0<q) (above : 0<y) (below : y<H)
    (near : H≤L) (far : L<K) (left : p*y<x) (right : x<q*y) (wide : 1+p*q≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (gap : ∀ j, base (ms j) H → ObtuseGapFan.cross_near p H L x y ∉ (ms j).reflectingSegment)
    (crosses : let w := ObtuseGapFan.outgoing p L x y;
      (K-L)*(x-p*y)≤(K-H)*ObtuseFarReturn.drive p w.1 w.2)
    (returns : let w := ObtuseGapFan.outgoing p L x y; let v := ObtuseFarReturn.lift p w.1 w.2;
      0<v.2 ∧ v.1≤q*v.2)
    (misses : let w := ObtuseGapFan.outgoing p L x y; let v := ObtuseFarReturn.lift p w.1 w.2;
      ∀ j, base (ms j) K → (p*K+(K-L)*(x-p*y)/v.2,K) ∉ (ms j).reflectingSegment) :
    Escapes ms (ObtuseGapFan.aim p L x y) := by
  by_contra trapped
  let W := ObtuseGapFan.outgoing p L x y
  let d := (ObtuseGapFan.landing p K L x y).1-p*K
  have yL := below.trans_le near
  obtain ⟨up,offset,inside,align⟩ := ObtuseFarReturn.gap_state p q K L x y negative positive above yL far left wide
  have moment : d*W.2=(K-L)*(x-p*y) := ObtuseFarReturn.gap_moment p K L x y negative left yL
  have blocked := (ObtuseGapFan.forced_return ms p q H K L x y negative positive above below near far
    left right wide cover gap trapped).2.2
  have noEscape : ¬Escapes ms ⟨(p*K+d,K),(W.1,-W.2)⟩ := by
    rw [align]
    exact blocked
  have across : d*W.2≤(K-H)*ObtuseFarReturn.drive p W.1 W.2 := by rwa [moment]
  obtain ⟨j,line,contact⟩ := second_far_required ms p q H K d W.1 W.2 (negative.trans positive)
    (above.trans below) (near.trans_lt far) up offset inside across cover nearInside rightAbove noEscape
    returns.1 returns.2
  exact misses j line (by simpa only [ObtuseFarReturn.nextOffset,moment] using contact)

end OMA.S_mo_286155.ObtuseFarDescent

/- ObtuseLowerExit -/

namespace OMA.S_mo_286155.ObtuseLowerExit

open TrapezoidBase

/-- The horizontal separation from the support at height h on the straight
continuation, multiplied by the downward speed. -/
noncomputable def margin (k h H Z X B : ℝ) : ℝ :=
  (Z-k*H)*B+(H-h)*(X+k*B)

/-- A straight descent through the near gap preserves the signed
margin at any later level. -/
theorem margin_transfer (k h H K Z X B : ℝ) (down : 0<B) :
    margin k h H (ObtuseFarDescent.levelPoint H K Z X B).1 X B=margin k h K Z X B := by
  have atNear := ObtuseFarDescent.level_margin k H K Z X B down
  unfold margin
  nlinarith only [atNear]

/-- When the right lower endpoint is missed and the apex-level crossing
is to the right of the apex, the only possible hit below the near level
is on the left support at negative height. -/
theorem only_below {n : ℕ} (ms : Fin n → Mirror) (p q H K ell Z X B : ℝ)
    (levels : H<K) (down : 0<B) (left : p*H<Z) (right : Z<q*H)
    (apex : 0<Z*B+H*X) (missRight : margin q ell H Z X B≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    {i : Fin n} {t : ℝ} (hit : Hit ⟨(Z,H),(X,-B)⟩ (ms i) t) :
    side (ms i) p 0 ∧ H+t*(-B)<0 ∧ t*ObtuseFarReturn.drive p X B=Z-p*H ∧
      0<ObtuseFarReturn.drive p X B := by
  rcases cover i with onH | onK | onP | onQ
  · have atH := base_hit onH hit
    change H+t*(-B)=H at atH
    linarith only [atH,mul_pos hit.1 down]
  · have atK := base_hit onK hit
    change H+t*(-B)=K at atK
    linarith only [atK,levels,mul_pos hit.1 down]
  · let U := ObtuseFarReturn.drive p X B
    have atP := side_hit onP hit
    change Z+t*X=p*(H+t*(-B))+0 at atP
    have hitEq : t*U=Z-p*H := by
      dsimp [U,ObtuseFarReturn.drive]
      nlinarith only [atP]
    have uPos := pos_of_mul_pos_right (show 0<t*U by rw [hitEq]; exact sub_pos.mpr left) hit.1.le
    refine ⟨onP,?_,hitEq,uPos⟩
    by_contra! beforeApex
    have timeBound : t*B≤H := by linarith only [beforeApex]
    have gain := mul_le_mul_of_nonneg_right timeBound uPos.le
    have product := congrArg (fun v : ℝ => v*B) hitEq
    dsimp [U,ObtuseFarReturn.drive] at gain product
    nlinarith only [gain,product,apex]
  · have atQ := side_hit onQ hit
    change Z+t*X=q*(H+t*(-B))+0 at atQ
    have rate : 0<X+q*B := by
      by_contra! no
      nlinarith only [right,atQ,mul_nonpos_of_nonneg_of_nonpos hit.1.le no]
    have rightY := rightHigh i onQ _ hit.2.1
    change ell<H+t*(-B) at rightY
    have timeBound : t*B<H-ell := by linarith only [rightY]
    have gain := mul_lt_mul_of_pos_right timeBound rate
    have value : t*(X+q*B)=q*H-Z := by nlinarith only [atQ]
    have product := congrArg (fun v : ℝ => v*B) value
    dsimp [margin] at missRight
    nlinarith only [gain,product,missRight]

/-- A nonnegative signed margin at the bottom of the left mirror
certifies that the remaining downward ray has no hits at all. This
includes the equality case of its transparent lower endpoint. -/
theorem clear_if_left_margin {n : ℕ} (ms : Fin n → Mirror) (p q H K ell lam Z X B : ℝ)
    (levels : H<K) (down : 0<B) (left : p*H<Z) (right : Z<q*H)
    (apex : 0<Z*B+H*X) (missRight : margin q ell H Z X B≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    (leftHigh : ∀ i, side (ms i) p 0 → ∀ z ∈ (ms i).reflectingSegment, lam<z.2)
    (missLeft : 0≤margin p lam H Z X B) :
    ∀ i t, ¬Hit ⟨(Z,H),(X,-B)⟩ (ms i) t := by
  intro i t hit
  obtain ⟨line,_,equation,uPos⟩ := only_below ms p q H K ell Z X B
    levels down left right apex missRight cover rightHigh hit
  have contact := leftHigh i line _ hit.2.1
  change lam<H+t*(-B) at contact
  have timeBound : t*B<H-lam := by linarith only [contact]
  have gain := mul_lt_mul_of_pos_right timeBound uPos
  have both := congrArg (fun v : ℝ => v*B) equation
  dsimp [ObtuseFarReturn.drive] at gain both
  dsimp [margin] at missLeft
  nlinarith only [gain,both,missLeft]

/-- A nonascending reflection below the apex leaves every mirror behind. -/
theorem escape_if_nonascending {n : ℕ} (ms : Fin n → Mirror) (p q H K ell Z X B : ℝ)
    (levels : H<K) (nonnegative : 0≤ell) (below : ell<H)
    (down : 0<B) (left : p*H<Z) (right : Z<q*H)
    (apex : 0<Z*B+H*X) (missRight : margin q ell H Z X B≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    (angle : 2*p*X+(p*p-1)*B≤0) :
    EscapesWithinOne ms ⟨(Z,H),(X,-B)⟩ := by
  let r : Ray := ⟨(Z,H),(X,-B)⟩
  let U := ObtuseFarReturn.drive p X B
  let W := ObtuseFarReturn.lift p X B
  have alone {i : Fin n} {t : ℝ} (h : Hit r (ms i) t) :=
    only_below ms p q H K ell Z X B levels down left right apex missRight cover rightHigh h
  by_cases existsHit : ∃ i t, Hit r (ms i) t
  · obtain ⟨i,t,hit⟩ := existsHit
    obtain ⟨onLine,low,eq,uPos⟩ := alone hit
    let point := advance r.origin r.direction t
    have pointX : point.1=p*point.2 := by simpa [point] using side_hit onLine hit
    have pointY : point.2<0 := low
    have reflected_eq : reflected (ms i) r.direction=W := AcuteCapRates.reflection onLine X (-B)
    have rate : W.1-p*W.2=U := ObtuseFarReturn.lift_side_rate p X B
    have not_up : W.2≤0 := by
      apply nonpos_of_mul_nonpos_right _ (AcuteCapRates.denom_pos p)
      change (1+p*p)*W.2≤0
      rw [mul_comm]
      rw [ObtuseFarReturn.lift_speed]
      exact angle
    refine .bounce r i t hit ?_ ?_ ?_
    · intro j s early other
      exact early.ne (mul_right_cancel₀ uPos.ne' ((alone other).2.2.1.trans eq.symm))
    · rw [reflected_eq]
      intro stopped
      rw [stopped] at rate
      simp at rate
      linarith only [rate,uPos]
    · rw [reflected_eq]
      intro j s nextHit
      have drop := mul_nonpos_of_nonneg_of_nonpos nextHit.1.le not_up
      rcases cover j with onH | onK | onP | onQ
      · have atH := base_hit onH nextHit
        change point.2+s*W.2=H at atH
        linarith only [atH,pointY,drop,nonnegative,below]
      · have atK := base_hit onK nextHit
        change point.2+s*W.2=K at atK
        linarith only [atK,pointY,drop,nonnegative,below,levels]
      · have atP := side_hit onP nextHit
        change point.1+s*W.1=p*(point.2+s*W.2)+0 at atP
        have inwards := congrArg (fun v : ℝ => s*v) rate
        nlinarith only [atP,inwards,pointX,mul_pos nextHit.1 uPos]
      · have high := rightHigh j onQ _ nextHit.2.1
        change ell<point.2+s*W.2 at high
        linarith only [high,nonnegative,pointY,drop]
  · exact .free r (fun h => (neg_ne_zero.mpr down.ne') (congrArg Prod.snd h))
      (fun i t h => existsHit ⟨i,t,h⟩)

open ObtuseCornerReduction (flip flip_point flip_vector flip_line flip_base)

/-- An ascending reflection below the apex also escapes when its
horizontal component outruns the right support. -/
theorem escape_if_outward {n : ℕ} (ms : Fin n → Mirror) (p q H K ell Z X B : ℝ)
    (negative : p<0) (positive : 0<q) (hH : 0<H) (levels : H<K)
    (down : 0<B) (left : p*H<Z) (right : Z<q*H)
    (apex : 0<Z*B+H*X) (missRight : margin q ell H Z X B≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    (up : 0<(ObtuseFarReturn.lift p X B).2)
    (outward : q*(ObtuseFarReturn.lift p X B).2<(ObtuseFarReturn.lift p X B).1) :
    Escapes ms ⟨(Z,H),(X,-B)⟩ := by
  let r : Ray := ⟨(Z,H),(X,-B)⟩
  let U := ObtuseFarReturn.drive p X B
  let W := ObtuseFarReturn.lift p X B
  have alone {i : Fin n} {t : ℝ} (h : Hit r (ms i) t) :=
    only_below ms p q H K ell Z X B levels down left right apex missRight cover rightHigh h
  by_cases existsHit : ∃ i t, Hit r (ms i) t
  · obtain ⟨i,t,hit⟩ := existsHit
    obtain ⟨onLine,low,eq,uPos⟩ := alone hit
    let z := advance r.origin r.direction t
    have zx : z.1=p*z.2 := by simpa [z] using side_hit onLine hit
    have zy : z.2<0 := low
    have rate : W.1-p*W.2=U := ObtuseFarReturn.lift_side_rate p X B
    have reflection : reflected (ms i) r.direction=W := AcuteCapRates.reflection onLine X (-B)
    refine .bounce r i t hit (fun j s early ht => ?_) ?_
    · exact early.ne (mul_right_cancel₀ uPos.ne' ((alone ht).2.2.1.trans eq.symm))
    · change Escapes ms ⟨z,reflected (ms i) r.direction⟩
      rw [reflection]
      apply (MirrorFrame.map_escapes_iff flip ms _).mp
      change Escapes (fun j => flip.mirror (ms j)) ⟨flip.point z,flip.vector W⟩
      rw [flip_point,flip_vector]
      have supports : ObtuseCornerDrift.Supports (fun j => flip.mirror (ms j)) (-q) (-p) H K := by
        intro j
        rcases cover j with a | a | a | a
        · exact .inl (flip_base a)
        · exact .inr (.inl (flip_base a))
        · exact .inr (.inr (.inr (flip_line a)))
        · exact .inr (.inr (.inl (flip_line a)))
      apply ObtuseCornerDrift.escape _ (-q) (-p) H K W.1 W.2
        (neg_neg_of_pos positive) (neg_pos.mpr negative) hH levels up
        (by simpa only [neg_neg] using outward) supports
      refine ⟨?_,?_,.inr (.inr ⟨?_,?_⟩),le_rfl,?_⟩
      · change -z.1<0
        rw [zx]
        exact neg_neg_of_pos (mul_pos_of_neg_of_neg negative zy)
      · change -z.1≤-q*z.2
        rw [zx,neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonpos_right (negative.trans positive).le zy.le)
      · change -z.1=(-p)*z.2
        rw [zx,neg_mul]
      · change -W.1<(-p)*W.2
        nlinarith only [rate,uPos]
      · exact ⟨by linarith only [up],le_rfl⟩
  · exact .free r (fun h => (neg_ne_zero.mpr down.ne') (congrArg Prod.snd h))
      (fun i t h => existsHit ⟨i,t,h⟩)

/-- If the missed-endpoint branch is still trapped, it must hit the
left mirror below the apex and reflect toward the positive wedge. -/
theorem trapped_constraints {n : ℕ} (ms : Fin n → Mirror) (p q H K ell lam Z X B : ℝ)
    (negative : p<0) (positive : 0<q) (levels : H<K) (nonnegative : 0≤ell) (below : ell<H)
    (down : 0<B) (left : p*H<Z) (right : Z<q*H)
    (apex : 0<Z*B+H*X) (missRight : margin q ell H Z X B≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    (leftHigh : ∀ i, side (ms i) p 0 → ∀ z ∈ (ms i).reflectingSegment, lam<z.2)
    (trapped : ¬Escapes ms ⟨(Z,H),(X,-B)⟩) :
    let w := ObtuseFarReturn.lift p X B
    margin p lam H Z X B<0 ∧ 0<w.2 ∧ w.1≤q*w.2 := by
  have leftHit : margin p lam H Z X B<0 := by
    by_contra! missed
    exact trapped (.free _ (fun h => (neg_ne_zero.mpr down.ne') (congrArg Prod.snd h))
      (clear_if_left_margin ms p q H K ell lam Z X B levels down left right apex missRight
        cover rightHigh leftHigh missed))
  have up : 0<(ObtuseFarReturn.lift p X B).2 := by
    by_contra! notUp
    have bound := mul_nonpos_of_nonpos_of_nonneg notUp (AcuteCapRates.denom_pos p).le
    rw [ObtuseFarReturn.lift_speed] at bound
    exact trapped (escape_if_nonascending ms p q H K ell Z X B levels nonnegative below down
      left right apex missRight cover rightHigh bound).escapes
  refine ⟨leftHit,up,?_⟩
  by_contra! outward
  exact trapped (escape_if_outward ms p q H K ell Z X B negative positive (nonnegative.trans_lt below) levels
    down left right apex missRight cover rightHigh up outward)

/-- Conditions at the two lower endpoints can be tested directly on the
state at the far level whenever the path clears the near horizontal mirror. -/
theorem escape_from_far {n : ℕ} (ms : Fin n → Mirror) (p q H K ell lam Z X B : ℝ)
    (negative : p<0) (positive : 0<q) (levels : H<K) (nonnegative : 0≤ell) (below : ell<H)
    (down : 0<B) (pastLeft : p*K<Z) (pastRight : Z<q*K)
    (nearLeft : p*H<(ObtuseFarDescent.levelPoint H K Z X B).1)
    (nearRight : (ObtuseFarDescent.levelPoint H K Z X B).1<q*H)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (gap : ∀ i, base (ms i) H → ObtuseFarDescent.levelPoint H K Z X B ∉ (ms i).reflectingSegment)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    (leftHigh : ∀ i, side (ms i) p 0 → ∀ z ∈ (ms i).reflectingSegment, lam<z.2)
    (apex : 0<Z*B+K*X) (missRight : margin q ell K Z X B≤0)
    (exits : let w := ObtuseFarReturn.lift p X B;
      0≤margin p lam K Z X B ∨ w.2≤0 ∨ q*w.2<w.1) :
    Escapes ms ⟨(Z,K),(X,-B)⟩ := by
  let s := ObtuseFarDescent.levelPoint H K Z X B
  apply ObtuseFarDescent.through_near_gap ms p q H K Z X B levels down pastLeft pastRight
    nearLeft nearRight cover gap
  change Escapes ms ⟨s,(X,-B)⟩
  have atH : s.2=H := ObtuseFarDescent.level_height H K Z X B down
  have same : s=(s.1,H) := Prod.ext rfl atH
  rw [same]
  by_contra trapped
  have a := margin_transfer 0 0 H K Z X B down
  have above : 0<s.1*B+H*X := by
    dsimp [margin,s] at a ⊢
    linarith only [a,apex]
  have miss : margin q ell H s.1 X B≤0 := by
    rwa [margin_transfer q ell H K Z X B down]
  obtain ⟨saw,up,inward⟩ := trapped_constraints ms p q H K ell lam s.1 X B negative positive levels
    nonnegative below down nearLeft nearRight above miss cover rightHigh leftHigh trapped
  change margin p lam H (ObtuseFarDescent.levelPoint H K Z X B).1 X B<0 at saw
  rw [margin_transfer p lam H K Z X B down] at saw
  rcases exits with clear | flat | outward
  · exact clear.not_gt saw
  · exact flat.not_gt up
  · exact inward.not_gt outward

end OMA.S_mo_286155.ObtuseLowerExit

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

/- ObtuseExteriorReturn -/

namespace OMA.S_mo_286155.ObtuseExteriorReturn

open TrapezoidBase ObtuseWedgePhase

/-- The exterior sector to the right of both inclined supports. -/
def Outside (p q : ℝ) (z : Point) : Prop :=
  0≤sideValue p z ∧ 0≤sideValue q z

/-- An unobstructed inward crossing of an inclined support. Time zero
allows a ray already at the crossing to start along the inward direction. -/
def InwardCrossing {n : ℕ} (ms : Fin n → Mirror) (k : ℝ) (r : Ray) : Prop :=
  ∃ s : ℝ, 0≤s ∧
    sideValue k (advance r.origin r.direction s)=0 ∧ sideValue k r.direction<0 ∧
    0<(advance r.origin r.direction s).1 ∧ ∀ i t, t≤s → ¬Hit r (ms i) t

/-- An actual finite first-hit path outside the wedge ending when the ray
crosses a tilted support without reflecting. -/
inductive UntilCrossing {n : ℕ} (ms : Fin n → Mirror) (p q k : ℝ) : ℕ → Ray → Prop
  | crosses {N r} (aperture : InwardCrossing ms k r) : UntilCrossing ms p q k N r
  | bounce {N r i t} (first : First ms r i t) (outside : Outside p q (advance r.origin r.direction t))
      (tail : UntilCrossing ms p q k N (afterHit r (ms i) t)) : UntilCrossing ms p q k (N+1) r

theorem exterior_reflection {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (cover : ObtuseCornerDrift.Supports ms p q H K) {r : Ray} {i : Fin n} {t : ℝ}
    (whereAt : Outside p q r.origin) (hit : Hit r (ms i) t) :
    r.direction.1≤(afterHit r (ms i) t).direction.1 := by
  have along {h : ℝ} (line : base (ms i) h) : r.direction.1≤(afterHit r (ms i) t).direction.1 := by
    have f := reflected_base line r.direction.1 r.direction.2
    rw [Prod.eta] at f
    change r.direction.1≤(reflected (ms i) r.direction).1
    rw [f]
  rcases cover i with h | h | h | h
  · exact along h
  · exact along h
  · exact ObtuseReturnPressure.horizontal_nondecrease h whereAt.1 hit
  · exact ObtuseReturnPressure.horizontal_nondecrease h whereAt.2 hit

private theorem crossing_of_first_outside {n : ℕ} (ms : Fin n → Mirror) (p q : ℝ)
    {r : Ray} {i : Fin n} {t : ℝ} (whereAt : Outside p q r.origin)
    (origin : 0<r.origin.1) (moving : 0<r.direction.1) (first : First ms r i t)
    (outside : ¬Outside p q (advance r.origin r.direction t)) :
    ∃ k, (k=p ∨ k=q) ∧ InwardCrossing ms k r := by
  have crosses (k : ℝ) (start : 0≤sideValue k r.origin)
      (past : sideValue k (advance r.origin r.direction t)<0) : InwardCrossing ms k r := by
    rw [sideValue_advance] at past
    have negRate : sideValue k r.direction<0 := by
      by_contra! other
      linarith only [start,past,mul_nonneg first.1.1.le other]
    let s := sideValue k r.origin/(- sideValue k r.direction)
    have den := neg_pos.mpr negRate
    have s0 : 0≤s := div_nonneg start den.le
    have before : s<t := by
      apply (div_lt_iff₀ den).mpr
      linarith only [past]
    have point : sideValue k (advance r.origin r.direction s)=0 := by
      have e : s*(- sideValue k r.direction)=sideValue k r.origin := div_mul_cancel₀ _ den.ne'
      rw [sideValue_advance]
      linarith only [e]
    have xpos : 0<(advance r.origin r.direction s).1 := by
      dsimp [advance]
      linarith only [origin,mul_nonneg s0 moving.le]
    exact ⟨s,s0,point,negRate,xpos,fun j u early => first.2 j u (early.trans_lt before)⟩
  by_cases onP : 0≤sideValue p (advance r.origin r.direction t)
  · have past : sideValue q (advance r.origin r.direction t)<0 := by
      by_contra! remains
      exact outside ⟨onP,remains⟩
    exact ⟨q,.inr rfl,crosses q whereAt.2 past⟩
  · exact ⟨p,.inl rfl,crosses p whereAt.1 (lt_of_not_ge onP)⟩

/-- At fixed nonzero speed and with a positive lower bound on horizontal
velocity, a ray can stay in the right exterior only for a bounded number
of reflections. It must escape or cross an inclined support. -/
theorem uniform_exit {n : ℕ} (ms : Fin n → Mirror) (p q H K E A : ℝ)
    (energy : 0<E) (rightward : 0<A)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ N, ∀ r : Ray, Outside p q r.origin → 0<r.origin.1 → A≤r.direction.1 →
      dot r.direction r.direction=E → EscapesWithin ms N r ∨ (∃ k, (k=p ∨ k=q) ∧ UntilCrossing ms p q k N r) := by
  obtain ⟨δ,δpos,gap⟩ := MirrorSeparation.finite ms distinct disjoint
  obtain ⟨R,Rnonneg,box⟩ := UnboundedCell.mirror_box ms (0,0)
  let dt := δ/(2*(1+E))
  let step := dt*A
  have dtPos : 0<dt := div_pos δpos (show 0<2*(1+E) by linarith only [energy])
  have stepPos : 0<step := mul_pos dtPos rightward
  have move {v : Point} (h : A≤v.1) : v≠(0,0) :=
    fun eq => (rightward.trans_le h).ne' (congrArg Prod.fst eq)
  have upper {z : Point} {i : Fin n} (h : z ∈ (ms i).reflectingSegment) : z.1≤R := by
    have b := (box i z h).1
    simp only [sub_zero] at b
    exact (abs_le.mp b).2
  have grow {r : Ray} {t : ℝ} {j i : Fin n}
      (here : r.origin ∈ (ms j).reflectingSegment) (hit : Hit r (ms i) t)
      (velocity : A≤r.direction.1) (kept : dot r.direction r.direction=E) :
      r.origin.1+step≤(advance r.origin r.direction t).1 := by
    have enough : dt≤t := ObtuseReturnPressure.flight_lower_bound ms energy gap here hit kept
    have gain := mul_le_mul enough velocity rightward.le hit.1.le
    dsimp only [advance,step]
    linarith only [gain]
  have phase (N : ℕ) (r : Ray) (whereAt : Outside p q r.origin) (ox : 0<r.origin.1)
      (velocity : A≤r.direction.1) (kept : dot r.direction r.direction=E)
      (here : ∃ j, r.origin ∈ (ms j).reflectingSegment)
      (credit : R<r.origin.1+(N:ℝ)*step) :
      EscapesWithin ms N r ∨ (∃ k, (k=p ∨ k=q) ∧ UntilCrossing ms p q k N r) := by
    induction N generalizing r with
    | zero =>
      refine .inl (.free 0 r (move velocity) ?_)
      intro i t hit
      have last := upper hit.2.1
      change r.origin.1+t*r.direction.1≤R at last
      simp at credit
      linarith only [last,credit,mul_pos hit.1 (rightward.trans_le velocity)]
    | succ N ih =>
      rcases next_contact ms r with ⟨i,t,first⟩ | empty
      · by_cases stays : Outside p q (advance r.origin r.direction t)
        · obtain ⟨j,atMirror⟩ := here
          have enough := grow atMirror first.1 velocity kept
          have exactEnergy := (ObtuseReturnPressure.conserve_motion (ms i) r.direction).trans kept
          have nextSpeed := velocity.trans (exterior_reflection ms p q H K cover whereAt first.1)
          rw [Nat.cast_succ] at credit
          have newPos : 0<(advance r.origin r.direction t).1 := by
            linarith only [ox,enough,stepPos]
          have budget : R<(advance r.origin r.direction t).1+(N:ℝ)*step := by
            nlinarith only [enough,credit]
          rcases ih (afterHit r (ms i) t) stays newPos nextSpeed exactEnergy ⟨i,first.1.2.1⟩ budget with escape | ⟨k,which,cross⟩
          · exact .inl (.bounce _ _ _ _ first.1 first.2 escape)
          · exact .inr ⟨k,which,.bounce first stays cross⟩
        · obtain ⟨k,which,cut⟩ := crossing_of_first_outside ms p q whereAt ox (rightward.trans_le velocity) first stays
          exact .inr ⟨k,which,.crosses cut⟩
      · exact .inl (.free _ _ (move velocity) empty)
  obtain ⟨N,large⟩ := exists_nat_gt (R/step)
  have enough := (div_lt_iff₀ stepPos).mp large
  refine ⟨N+1,?_⟩
  intro r whereAt ox velocity kept
  rcases next_contact ms r with ⟨i,t,first⟩ | empty
  · by_cases stays : Outside p q (advance r.origin r.direction t)
    · have newPos : 0<(advance r.origin r.direction t).1 := by
        dsimp [advance]
        linarith only [ox,mul_pos first.1.1 (rightward.trans_le velocity)]
      rcases phase N (afterHit r (ms i) t) stays newPos
        (velocity.trans (exterior_reflection ms p q H K cover whereAt first.1))
        ((ObtuseReturnPressure.conserve_motion (ms i) r.direction).trans kept) ⟨i,first.1.2.1⟩
        (by change R<(advance r.origin r.direction t).1+(N:ℝ)*step; linarith only [enough,newPos]) with escape | ⟨k,which,cross⟩
      · exact .inl (.bounce _ _ _ _ first.1 first.2 escape)
      · exact .inr ⟨k,which,.bounce first stays cross⟩
    · obtain ⟨k,which,cut⟩ := crossing_of_first_outside ms p q whereAt ox (rightward.trans_le velocity) first stays
      exact .inr ⟨k,which,.crosses cut⟩
  · exact .inl (.free _ _ (move velocity) empty)

/-- A rightward ray that crosses the left support out of the exterior
must continue downward below the apex and escape. -/
theorem left_crossing_escapes {n : ℕ} (ms : Fin n → Mirror) (p q H K ell : ℝ)
    (pneg : p<0) (levels : H<K) (nonnegative : 0≤ell) (below : ell<H)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    {N : ℕ} {r : Ray} (path : UntilCrossing ms p q p N r) :
    Outside p q r.origin → 0<r.direction.1 → Escapes ms r := by
  induction path with
  | @crosses _ a aperture =>
    intro _ vx
    obtain ⟨s,s0,on,approach,pointX,clear⟩ := aperture
    let z := advance a.origin a.direction s
    have loc : z.1=p*z.2 := sub_eq_zero.mp on
    have low : z.2<0 := by
      by_contra! high
      change 0<z.1 at pointX
      rw [loc] at pointX
      exact pointX.not_ge (mul_nonpos_of_nonpos_of_nonneg pneg.le high)
    have downward : a.direction.2<0 := by
      by_contra! opposed
      dsimp [sideValue] at approach
      linarith only [vx,approach,mul_nonpos_of_nonpos_of_nonneg pneg.le opposed]
    apply ObtuseCornerEscape.extend ms a.origin a.direction s s0 clear
    refine .free _ (fun h => vx.ne' (congrArg Prod.fst h)) ?_
    intro j t hit
    have drop := mul_neg_of_pos_of_neg hit.1 downward
    rcases cover j with h | h | h | h
    · have atH := base_hit h hit
      change z.2+t*a.direction.2=H at atH
      linarith only [low,drop,nonnegative,below,atH]
    · have atK := base_hit h hit
      change z.2+t*a.direction.2=K at atK
      linarith only [low,drop,nonnegative,below,levels,atK]
    · have onAgain := at_point h hit
      change sideValue p (advance z a.direction t)=0 at onAgain
      rw [sideValue_advance,on,zero_add] at onAgain
      linarith only [onAgain,mul_neg_of_pos_of_neg hit.1 approach]
    · have high := rightHigh j h _ hit.2.1
      change ell<z.2+t*a.direction.2 at high
      linarith only [low,drop,nonnegative,high]
  | bounce first out _ ih =>
    intro start vx
    exact .bounce _ _ _ first.1 first.2 (ih out (vx.trans_le
      (exterior_reflection ms p q H K cover start first.1)))

theorem right_crossing_rises {n : ℕ} {ms : Fin n → Mirror} {q : ℝ} {r : Ray}
    (qpos : 0<q) (rightward : 0<r.direction.1) (aperture : InwardCrossing ms q r) :
    0<r.direction.2 := by
  obtain ⟨_,_,_,approach,_,_⟩ := aperture
  by_contra! down
  dsimp [sideValue] at approach
  linarith only [approach,rightward,mul_nonpos_of_nonneg_of_nonpos qpos.le down]

/-- After a nonrightward rising reflection, the horizontal component
increases and the upward speed exceeds the former downward speed. -/
theorem nonrightward_lift_gain (p X B : ℝ) (down : 0<B)
    (drive : 0<ObtuseFarReturn.drive p X B) (up : 0<(ObtuseFarReturn.lift p X B).2)
    (notRight : (ObtuseFarReturn.lift p X B).1≤0) :
    X<(ObtuseFarReturn.lift p X B).1 ∧ B<(ObtuseFarReturn.lift p X B).2 := by
  let U := ObtuseFarReturn.drive p X B
  let W := ObtuseFarReturn.lift p X B
  let J := AcuteCapRates.kick p X (-B)
  change 0<U at drive
  change 0<W.2 at up
  change W.1≤0 at notRight
  have jPos : 0<J := by
    change 0<2*(p*(-B)-X)/(1+p*p)
    have eq : p*(-B)-X=U := by dsimp [U,ObtuseFarReturn.drive]; ring
    rw [eq]
    exact div_pos (mul_pos (by norm_num) drive) (AcuteCapRates.denom_pos p)
  have toRight : X<W.1 := by change X<X+J; linarith only [jPos]
  refine ⟨toRight,?_⟩
  · have energy := ObtuseCornerDrift.turn_sq p (X,-B)
    change W.1*W.1+W.2*W.2=X*X+(-B)*(-B) at energy
    have gap := mul_neg_of_pos_of_neg (sub_pos.mpr toRight) (show W.1+X<0 by linarith only [toRight,notRight])
    by_contra! bad
    have orders := mul_nonneg (sub_nonneg.mpr bad) (show 0≤B+W.2 by linarith only [down,up])
    nlinarith only [gap,orders,energy]

/-- If the return from below the apex still points left or vertically,
it crosses the right support below its lower endpoint. -/
theorem below_crossing_height (p q H ell Z X B m : ℝ)
    (pneg : p<0) (qpos : 0<q) (nonnegative : 0≤ell) (down : 0<B) (low : m<0)
    (apex : 0<Z*B+H*X) (missRight : ObtuseLowerExit.margin q ell H Z X B≤0)
    (drive : 0<ObtuseFarReturn.drive p X B)
    (depth : (-m)*ObtuseFarReturn.drive p X B=Z*B+H*X)
    (up : 0<(ObtuseFarReturn.lift p X B).2) (notRight : (ObtuseFarReturn.lift p X B).1≤0) :
    let w := ObtuseFarReturn.lift p X B
    let t := ((p-q)*m)/(q*w.2-w.1)
    let h := m+t*w.2
    0<t ∧ 0<h ∧ h<ell ∧ advance (p*m,m) w t=(q*h,h) := by
  let U := ObtuseFarReturn.drive p X B
  let W := ObtuseFarReturn.lift p X B
  let D := q*W.2-W.1
  let t := ((p-q)*m)/D
  let h := m+t*W.2
  change 0<U at drive
  change (-m)*U=Z*B+H*X at depth
  change 0<W.2 at up
  change W.1≤0 at notRight
  obtain ⟨toRight,more⟩ := nonrightward_lift_gain p X B down drive up notRight
  have xNeg := toRight.trans_le notRight
  have dPos : 0<D := by dsimp only [D]; linarith only [mul_pos qpos up,notRight]
  have away : W.1-p*W.2=U := ObtuseFarReturn.lift_side_rate p X B
  have tPos : 0<t := div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (pneg.trans qpos)) low) dPos
  have hit : t*D=(p-q)*m := div_mul_cancel₀ _ dPos.ne'
  have loc : advance (p*m,m) W t=(q*h,h) := by
    apply Prod.ext
    · change p*m+t*W.1=q*(m+t*W.2)
      dsimp only [D] at hit
      nlinarith only [hit]
    · rfl
  have product : h*D=(-m)*U := by
    have e₁ := congrArg (fun r : ℝ => W.2*r) hit
    have e₂ := congrArg (fun r : ℝ => m*r) away
    dsimp [h,D] at e₁ ⊢
    nlinarith only [e₁,e₂]
  have above : 0<h := pos_of_mul_pos_left (by rw [product]; exact mul_pos (neg_pos.mpr low) drive) dPos.le
  have endpoint : Z*B+H*X≤ell*(X+q*B) := by
    dsimp [ObtuseLowerExit.margin] at missRight
    nlinarith only [missRight]
  have ellPos : 0<ell := by
    by_contra! bad
    have zero := le_antisymm bad nonnegative
    rw [zero,zero_mul] at endpoint
    exact apex.not_ge endpoint
  have before : h<ell := by
    apply lt_of_mul_lt_mul_right _ dPos.le
    rw [product,depth]
    apply endpoint.trans_lt
    have changeRate : X+q*B<D := by
      dsimp only [D]
      linarith only [xNeg,notRight,mul_lt_mul_of_pos_left more qpos]
    exact mul_lt_mul_of_pos_left changeRate ellPos
  exact ⟨tPos,above,before,loc⟩

/-- At an initial point on a right mirror, the ray leaves that mirror
toward the exterior or along its support. -/
def RightOriginSafe {n : ℕ} (ms : Fin n → Mirror) (q : ℝ) (r : Ray) : Prop :=
  ∀ i, side (ms i) q 0 → r.origin ∈ (ms i).reflectingSegment → 0≤sideValue q r.direction

private theorem safe_after_exterior_hit {n : ℕ} (ms : Fin n → Mirror) (q : ℝ)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {r : Ray} {i : Fin n} {t : ℝ} (outside : 0≤sideValue q r.origin) (hit : Hit r (ms i) t) :
    RightOriginSafe ms q (afterHit r (ms i) t) := by
  intro j line there
  have same : i=j := by
    by_contra different
    exact Set.disjoint_left.mp (disjoint i j different) (MirrorSeparation.reflecting_closed hit.2.1)
      (MirrorSeparation.reflecting_closed there)
  subst j
  have cross := at_point line hit
  rw [sideValue_advance] at cross
  have arrives : sideValue q r.direction≤0 := by
    by_contra! other
    linarith only [outside,cross,mul_pos hit.1 other]
  change 0≤sideValue q (reflected (ms i) r.direction)
  rw [own_turn line]
  exact neg_nonneg.mpr arrives

/-- A finite physical path to an inward right crossing with positive
vertical velocity and increasing separation from the left support. -/
def CrossingArrival {n : ℕ} (ms : Fin n → Mirror) (p q : ℝ) (r : Ray) : Prop :=
  ∃ (word : List (Fin n)) (a : Ray), MirrorWordUnfold.Follows ms word r a ∧
    InwardCrossing ms q a ∧ 0<a.direction.2 ∧ 0<sideValue p a.direction ∧ RightOriginSafe ms q a

theorem rightward_arrival {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {N : ℕ} {r : Ray} (path : UntilCrossing ms p q q N r) :
    Outside p q r.origin → 0<r.direction.1 → RightOriginSafe ms q r → CrossingArrival ms p q r := by
  induction path with
  | @crosses _ a aperture =>
    intro _ vx safe
    have up := right_crossing_rises qpos vx aperture
    refine ⟨[],a,.nil _,aperture,up,?_,safe⟩
    dsimp [sideValue]
    linarith only [vx,mul_neg_of_neg_of_pos pneg up]
  | bounce first outside _ ih =>
    intro start vx _
    have speed := vx.trans_le (exterior_reflection ms p q H K cover start first.1)
    have safe := safe_after_exterior_hit ms q disjoint start.2 first.1
    obtain ⟨word,a,tail,cross,up,left,terminal⟩ := ih outside speed safe
    exact ⟨_::word,a,.hit first tail,cross,up,left,terminal⟩

/-- A trapped ray in the lower missed-right-endpoint branch must return through an unobstructed inclined crossing.
The sequence from its below-apex reflection to that crossing is finite. -/
theorem trapped_lower_inward {n : ℕ} (ms : Fin n → Mirror) (p q H K ell Z X B : ℝ)
    (pneg : p<0) (qpos : 0<q)
    (levels : H<K) (nonnegative : 0≤ell) (below : ell<H)
    (down : 0<B) (left : p*H<Z) (right : Z<q*H)
    (apex : 0<Z*B+H*X) (rightGap : ObtuseLowerExit.margin q ell H Z X B≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬Escapes ms ⟨(Z,H),(X,-B)⟩) :
    let r : Ray := ⟨(Z,H),(X,-B)⟩
    ∃ i t N, First ms r i t ∧ side (ms i) p 0 ∧ (advance r.origin r.direction t).2<0 ∧
      UntilCrossing ms p q q N (afterHit r (ms i) t) ∧ CrossingArrival ms p q (afterHit r (ms i) t) := by
  let r : Ray := ⟨(Z,H),(X,-B)⟩
  let W := ObtuseFarReturn.lift p X B
  have upward : 0<W.2 := by
    by_contra! bad
    have bound := mul_nonpos_of_nonpos_of_nonneg bad (AcuteCapRates.denom_pos p).le
    change (ObtuseFarReturn.lift p X B).2*(1+p*p)≤0 at bound
    rw [ObtuseFarReturn.lift_speed] at bound
    exact trapped (ObtuseLowerExit.escape_if_nonascending ms p q H K ell Z X B levels nonnegative below
      down left right apex rightGap cover rightHigh bound).escapes
  have positive_phase (a : Ray) (out : Outside p q a.origin) (ox : 0<a.origin.1)
      (vx : 0<a.direction.1) (blocked : ¬Escapes ms a) : ∃ N, UntilCrossing ms p q q N a := by
    have moving : a.direction≠(0,0) := fun h => vx.ne' (congrArg Prod.fst h)
    have e := ObtusePhaseTermination.energy_positive moving
    obtain ⟨N,path⟩ := uniform_exit ms p q H K (dot a.direction a.direction) a.direction.1 e vx
      cover distinct disjoint
    rcases path a out ox le_rfl rfl with clear | ⟨k,which,other⟩
    · exact (blocked clear.escapes).elim
    · rcases which with hk | hk
      · subst k
        exact (blocked (left_crossing_escapes ms p q H K ell pneg levels nonnegative below cover
          rightHigh other out vx)).elim
      · subst k
        exact ⟨N,other⟩
  rcases next_contact ms r with ⟨i,t,first⟩ | clear
  · obtain ⟨line,low,eq,uPos⟩ := ObtuseLowerExit.only_below ms p q H K ell Z X B
      levels down left right apex rightGap cover rightHigh first.1
    let U := ObtuseFarReturn.drive p X B
    let m := H+t*(-B)
    let a : Ray := ⟨(p*m,m),W⟩
    have hitEq : (advance r.origin r.direction t).1=p*m := by
      have here := side_hit line first.1
      have height : (advance r.origin r.direction t).2=m := rfl
      rw [height,add_zero] at here
      exact here
    have pointEq : advance r.origin r.direction t=(p*m,m) := Prod.ext hitEq rfl
    have reflect : reflected (ms i) r.direction=W := AcuteCapRates.reflection line X (-B)
    have state : afterHit r (ms i) t=a := by
      dsimp [afterHit]
      rw [pointEq,reflect]
    have blocked : ¬Escapes ms a := by
      intro exits
      have follows : Escapes ms (afterHit r (ms i) t) := by rw [state]; exact exits
      exact trapped (.bounce r i t first.1 first.2 follows)
    have exterior : Outside p q a.origin := by
      change 0≤p*m-p*m ∧ 0≤p*m-q*m
      constructor
      · linarith
      · linarith only [mul_le_mul_of_nonpos_right (pneg.trans qpos).le low.le]
    have aPos : 0<a.origin.1 := mul_pos_of_neg_of_neg pneg low
    have safe : RightOriginSafe ms q a := by
      intro j rightLine member
      have tall := rightHigh j rightLine a.origin member
      change ell<m at tall
      exact (not_lt_of_ge (low.le.trans nonnegative) tall).elim
    have follow : ∃ N, UntilCrossing ms p q q N a ∧ CrossingArrival ms p q a := by
      by_cases rightward : 0<W.1
      · obtain ⟨N,path⟩ := positive_phase a exterior aPos rightward blocked
        exact ⟨N,path,rightward_arrival ms p q H K pneg qpos cover disjoint path exterior rightward safe⟩
      · have nonpos : W.1≤0 := le_of_not_gt rightward
        have product : (-m)*U=Z*B+H*X := by
          have product := congrArg (fun v : ℝ => v*B) eq
          dsimp [m,U,ObtuseFarReturn.drive] at product ⊢
          nlinarith only [product]
        have leftRate : W.1-p*W.2=U := ObtuseFarReturn.lift_side_rate p X B
        let f := ((p-q)*m)/(q*W.2-W.1)
        let h := m+f*W.2
        obtain ⟨fPos,hPos,hLow,atRight⟩ := below_crossing_height p q H ell Z X B m
          pneg qpos nonnegative down low apex rightGap uPos product upward nonpos
        change advance a.origin a.direction f=(q*h,h) at atRight
        have aperture : InwardCrossing ms q a := by
          refine ⟨f,fPos.le,?_,?_,?_,?_⟩
          · rw [atRight]
            simp [sideValue]
          · change W.1-q*W.2<0
            linarith only [nonpos,mul_pos qpos upward]
          · rw [atRight]
            exact mul_pos qpos hPos
          · intro j s earlier hit
            have depth : m+s*W.2≤h := by
              dsimp only [h]
              linarith only [mul_le_mul_of_nonneg_right earlier upward.le]
            rcases cover j with b | b | b | b
            · have atH := base_hit b hit
              change m+s*W.2=H at atH
              linarith only [depth,hLow,below,atH]
            · have atK := base_hit b hit
              change m+s*W.2=K at atK
              linarith only [depth,hLow,below,levels,atK]
            · have atP := side_hit b hit
              change p*m+s*W.1=p*(m+s*W.2)+0 at atP
              have z := congrArg (fun v : ℝ => s*v) leftRate
              nlinarith only [atP,z,mul_pos hit.1 uPos]
            · have whereAt := rightHigh j b _ hit.2.1
              change ell<m+s*W.2 at whereAt
              linarith only [hLow,depth,whereAt]
        have leavesLeft : 0<sideValue p a.direction := by
          change 0<W.1-p*W.2
          rw [leftRate]
          exact uPos
        exact ⟨0,.crosses aperture,[],a,.nil _,aperture,upward,leavesLeft,safe⟩
    obtain ⟨N,path,arrival⟩ := follow
    exact ⟨i,t,N,first,line,low,state.symm ▸ path,state.symm ▸ arrival⟩
  · exact (trapped (.free r (fun h => (neg_ne_zero.mpr down.ne') (congrArg Prod.snd h)) clear)).elim

theorem trapped_lower_reentry {n : ℕ} (ms : Fin n → Mirror) (p q H K ell Z X B : ℝ)
    (pneg : p<0) (qpos : 0<q)
    (levels : H<K) (nonnegative : 0≤ell) (below : ell<H)
    (down : 0<B) (left : p*H<Z) (right : Z<q*H)
    (apex : 0<Z*B+H*X) (rightGap : ObtuseLowerExit.margin q ell H Z X B≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬Escapes ms ⟨(Z,H),(X,-B)⟩) :
    let r : Ray := ⟨(Z,H),(X,-B)⟩
    ∃ i t N, First ms r i t ∧ side (ms i) p 0 ∧ (advance r.origin r.direction t).2<0 ∧
      UntilCrossing ms p q q N (afterHit r (ms i) t) := by
  obtain ⟨i,t,N,first,line,low,path,_⟩ := trapped_lower_inward ms p q H K ell Z X B
    pneg qpos levels nonnegative below down left right apex rightGap cover rightHigh distinct disjoint trapped
  exact ⟨i,t,N,first,line,low,path⟩

end OMA.S_mo_286155.ObtuseExteriorReturn

/- ObtuseHorizontalReentry -/

namespace OMA.S_mo_286155.ObtuseHorizontalReentry

open TrapezoidBase ObtuseWedgePhase ObtuseExteriorReturn MirrorWordUnfold

noncomputable def projection (q h c : ℝ) (v : Point) : Point :=
  (q*h+(c-h)/v.2*v.1,c)

private theorem step_add (z v : Point) (s t : ℝ) :
    advance z v (s+t)=advance (advance z v s) v t := by
  apply Prod.ext <;> dsimp [advance] <;> ring

private theorem projection_eq {r : Ray} {s q h c : ℝ}
    (atCross : advance r.origin r.direction s=(q*h,h)) (up : 0<r.direction.2) :
    advance r.origin r.direction (s+(c-h)/r.direction.2)=projection q h c r.direction := by
  rw [step_add,atCross]
  apply Prod.ext
  · rfl
  · change h+(c-h)/r.direction.2*r.direction.2=c
    rw [div_mul_cancel₀ _ up.ne']
    ring

private theorem base_transverse {m : Mirror} {h : ℝ} {v : Point}
    (line : base m h) (up : 0<v.2) :
    v.1*m.tangent.2≠v.2*m.tangent.1 := by
  have flat : m.tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
  have nonzero : m.tangent.1≠0 := by
    intro equal
    exact m.nondegenerate (Prod.ext (sub_eq_zero.mp equal).symm (line.1.trans line.2.symm))
  rw [flat,mul_zero]
  exact (mul_ne_zero up.ne' nonzero).symm

/-- After an unobstructed rising crossing on the right, with the ray
moving away from the left support, the only possible hits are the
literal horizontal contacts above the crossing. -/
theorem hits_iff {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (order : p<q) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (r : Ray) (s h : ℝ) (s0 : 0≤s) (height : 0<h)
    (atCross : advance r.origin r.direction s=(q*h,h))
    (up : 0<r.direction.2) (left : 0<sideValue p r.direction) (right : sideValue q r.direction<0)
    (gap : ∀ j u, u≤s → ¬Hit r (ms j) u) (i : Fin n) (t : ℝ) :
    Hit r (ms i) t ↔
      ∃ c, (base (ms i) H ∧ c=H ∨ base (ms i) K ∧ c=K) ∧ h<c ∧
        t=s+(c-h)/r.direction.2 ∧ projection q h c r.direction ∈ (ms i).reflectingSegment := by
  constructor
  · intro hit
    have later : s<t := lt_of_not_ge (fun early => gap i t early hit)
    have p0 : 0<sideValue p (advance r.origin r.direction s) := by
      rw [atCross]
      exact sub_pos.mpr (mul_lt_mul_of_pos_right order height)
    have q0 : sideValue q (advance r.origin r.direction s)=0 := by
      rw [atCross]
      simp [sideValue]
    have next_point : advance r.origin r.direction t=advance (q*h,h) r.direction (t-s) := by
      rw [←atCross,←step_add]
      ring_nf
    have eligible {c : ℝ} (line : base (ms i) c)
        (sideOf : base (ms i) H ∧ c=H ∨ base (ms i) K ∧ c=K) :
        ∃ d, (base (ms i) H ∧ d=H ∨ base (ms i) K ∧ d=K) ∧ h<d ∧
          t=s+(d-h)/r.direction.2 ∧ projection q h d r.direction ∈ (ms i).reflectingSegment := by
      have loc := base_hit line hit
      rw [next_point] at loc
      change h+(t-s)*r.direction.2=c at loc
      have higher : h<c := by linarith only [loc,mul_pos (sub_pos.mpr later) up]
      have clock : t-s=(c-h)/r.direction.2 := (eq_div_iff up.ne').mpr (by linarith only [loc])
      have actualT : t=s+(c-h)/r.direction.2 := by linarith only [clock]
      have meet := hit.2.1
      rw [actualT,projection_eq atCross up] at meet
      exact Exists.intro c ⟨sideOf,higher,actualT,meet⟩
    rcases cover i with line | line | line | line
    · exact eligible line (.inl ⟨line,rfl⟩)
    · exact eligible line (.inr ⟨line,rfl⟩)
    · have nz := at_point line hit
      rw [next_point,sideValue_advance] at nz
      have pos := mul_pos (sub_pos.mpr later) left
      rw [atCross] at p0
      exfalso
      linarith only [p0,pos,nz]
    · have nz := at_point line hit
      rw [next_point,sideValue_advance] at nz
      have neg := mul_neg_of_pos_of_neg (sub_pos.mpr later) right
      rw [atCross] at q0
      exfalso
      linarith only [q0,neg,nz]
  · rintro ⟨c,sideOf,higher,rfl,contact⟩
    have line : base (ms i) c := by
      rcases sideOf with ⟨line,rfl⟩ | ⟨line,rfl⟩ <;> exact line
    refine ⟨add_pos_of_nonneg_of_pos s0 (div_pos (sub_pos.mpr higher) up),?_,base_transverse line up⟩
    rw [projection_eq atCross up]
    exact contact

theorem inclined_transverse {m : Mirror} {q : ℝ} {v : Point}
    (line : side m q 0) (nonparallel : sideValue q v≠0) :
    v.1*m.tangent.2≠v.2*m.tangent.1 := by
  have tangent : m.tangent.1=q*m.tangent.2 := by
    dsimp [Mirror.tangent]
    rw [line.1,line.2]
    ring
  have nz : m.tangent.2≠0 := by
    intro zero
    have vx : m.tangent.1=0 := by rw [tangent,zero,mul_zero]
    exact m.nondegenerate (Prod.ext (sub_eq_zero.mp vx).symm (sub_eq_zero.mp zero).symm)
  intro parallel
  rw [tangent] at parallel
  have e : (v.1-q*v.2)*m.tangent.2=0 := by nlinarith only [parallel]
  exact nonparallel ((mul_eq_zero.mp e).resolve_right nz)

/-- The crossing itself is outside the reflecting interior, including
when it occurs immediately after a reflection on a disjoint mirror. -/
theorem opening_at_crossing {n : ℕ} (ms : Fin n → Mirror) (q : ℝ) (r : Ray) (s : ℝ)
    (s0 : 0≤s) (incoming : sideValue q r.direction<0)
    (gap : ∀ j u, u≤s → ¬Hit r (ms j) u) (safe : RightOriginSafe ms q r) :
    ∀ j, side (ms j) q 0 → advance r.origin r.direction s ∉ (ms j).reflectingSegment := by
  intro j line member
  rcases lt_or_eq_of_le s0 with pos | zero
  · exact gap j s le_rfl ⟨pos,member,inclined_transverse line incoming.ne⟩
  · have start : r.origin ∈ (ms j).reflectingSegment := by
      rw [←zero] at member
      simpa [advance] using member
    exact incoming.not_ge (safe j line start)

/-- A trapped re-entering ray first hits one of the horizontal mirrors,
at the projected point, and its crossing is strictly below the far level. -/
def ReturnsToHorizontal {n : ℕ} (ms : Fin n → Mirror) (q H K : ℝ) (r : Ray) : Prop :=
  ∃ (s h c : ℝ) (i : Fin n) (t : ℝ), 0≤s ∧ 0<h ∧ h<c ∧ h<K ∧
    advance r.origin r.direction s=(q*h,h) ∧
    (∀ j, side (ms j) q 0 → (q*h,h) ∉ (ms j).reflectingSegment) ∧
    (base (ms i) H ∧ c=H ∨ base (ms i) K ∧ c=K) ∧
    t=s+(c-h)/r.direction.2 ∧ First ms r i t ∧
    advance r.origin r.direction t=projection q h c r.direction ∧
    ¬Escapes ms (afterHit r (ms i) t)

theorem trapped_hits_horizontal {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (order : p<q) (qpos : 0<q) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K) (r : Ray)
    (crosses : InwardCrossing ms q r) (up : 0<r.direction.2) (left : 0<sideValue p r.direction)
    (safe : RightOriginSafe ms q r)
    (trapped : ¬Escapes ms r) : ReturnsToHorizontal ms q H K r := by
  obtain ⟨s,s0,atLine,right,xpos,gap⟩ := crosses
  let z := advance r.origin r.direction s
  let h := z.2
  have eq : z.1=q*h := sub_eq_zero.mp atLine
  have hpos : 0<h := by
    change 0<z.1 at xpos
    rw [eq] at xpos
    exact pos_of_mul_pos_right xpos qpos.le
  have atCross : advance r.origin r.direction s=(q*h,h) := Prod.ext eq rfl
  have opens := opening_at_crossing ms q r s s0 right gap safe
  rw [atCross] at opens
  rcases next_contact ms r with ⟨i,t,first⟩ | clear
  · obtain ⟨c,line,higher,clock,_⟩ :=
      (hits_iff ms p q H K order cover r s h s0 hpos atCross up left right gap i t).mp first.1
    have farBound : c≤K := by
      rcases line with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact levels.le
      · exact le_rfl
    refine ⟨s,h,c,i,t,s0,hpos,higher,higher.trans_le farBound,atCross,opens,line,clock,first,?_,?_⟩
    · rw [clock,projection_eq atCross up]
    · exact fun path => trapped (.bounce r i t first.1 first.2 path)
  · exact (trapped (.free r (fun h => up.ne' (congrArg Prod.snd h)) clear)).elim

private theorem follows_trapped {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)} {r a : Ray}
    (path : Follows ms word r a) : ¬Escapes ms r → ¬Escapes ms a := by
  induction path with
  | nil => exact id
  | hit first _ ih =>
    intro trapped
    exact ih (fun tail => trapped (.bounce _ _ _ first.1 first.2 tail))

/-- In the lower missed-endpoint branch the finite re-entry path must
lead straight to a horizontal mirror after crossing the right support. -/
theorem trapped_lower_next_horizontal {n : ℕ} (ms : Fin n → Mirror) (p q H K ell Z X B : ℝ)
    (pneg : p<0) (qpos : 0<q) (levels : H<K) (nonnegative : 0≤ell) (below : ell<H)
    (down : 0<B) (left : p*H<Z) (right : Z<q*H)
    (apex : 0<Z*B+H*X) (rightGap : ObtuseLowerExit.margin q ell H Z X B≤0)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, ell<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬Escapes ms ⟨(Z,H),(X,-B)⟩) :
    let r : Ray := ⟨(Z,H),(X,-B)⟩
    ∃ (i : Fin n) (t : ℝ) (w : List (Fin n)) (a : Ray),
      First ms r i t ∧ side (ms i) p 0 ∧ (advance r.origin r.direction t).2<0 ∧
      Follows ms w (afterHit r (ms i) t) a ∧ ReturnsToHorizontal ms q H K a := by
  obtain ⟨i,t,_,first,line,low,_,w,a,path,crosses,up,away,safe⟩ :=
    trapped_lower_inward ms p q H K ell Z X B pneg qpos levels nonnegative below
      down left right apex rightGap cover rightHigh distinct disjoint trapped
  have stays := follows_trapped path (fun tail => trapped (.bounce _ i t first.1 first.2 tail))
  exact ⟨i,t,w,a,first,line,low,path,
    trapped_hits_horizontal ms p q H K (pneg.trans qpos) qpos levels cover a crosses up away safe stays⟩

theorem inclined_interior {m : Mirror} {q h : ℝ} (line : side m q 0)
    (above : min m.startPoint.2 m.endPoint.2<h) (below : h<max m.startPoint.2 m.endPoint.2) :
    (q*h,h) ∈ m.reflectingSegment := by
  let a := m.startPoint.2
  let b := m.endPoint.2
  have ne : b≠a := by
    intro eq
    apply m.nondegenerate
    apply Prod.ext _ eq.symm
    rw [line.1,line.2]
    change q*a+0=q*b+0
    rw [eq]
  let u := (h-a)/(b-a)
  have balance : u*(b-a)=h-a := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have bounds : 0<u ∧ u<1 := by
    change min a b<h at above
    change h<max a b at below
    rcases lt_or_gt_of_ne ne with falls | rises
    · rw [min_eq_right falls.le] at above
      rw [max_eq_left falls.le] at below
      have den := sub_neg.mpr falls
      exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr below) den,
        (div_lt_iff_of_neg den).mpr (by linarith only [above])⟩
    · rw [min_eq_left rises.le] at above
      rw [max_eq_right rises.le] at below
      have den := sub_pos.mpr rises
      exact ⟨div_pos (sub_pos.mpr above) den,(div_lt_one den).mpr (by linarith only [below])⟩
  refine ⟨u,bounds.1,bounds.2,Prod.ext ?_ ?_⟩
  · change q*h=m.startPoint.1+u*(m.endPoint.1-m.startPoint.1)
    rw [line.1,line.2]
    have product := congrArg (fun z : ℝ => q*z) balance
    change q*(u*(b-a))=q*(h-a) at product
    change q*h=q*a+0+u*((q*b+0)-(q*a+0))
    nlinarith only [product]
  · change h=a+u*(b-a)
    linarith only [balance]

/-- If the right mirror reaches the far height, re-entry in a trap
must be through its lower aperture or its transparent lower endpoint. -/
theorem only_lower_opening_when_top_reaches_far {n : ℕ} (ms : Fin n → Mirror) (q H K : ℝ)
    (r : Ray) (j : Fin n) (line : side (ms j) q 0)
    (top : K≤max (ms j).startPoint.2 (ms j).endPoint.2)
    (path : ReturnsToHorizontal ms q H K r) :
    ∃ s h : ℝ, 0≤s ∧ 0<h ∧ h≤min (ms j).startPoint.2 (ms j).endPoint.2 ∧
      advance r.origin r.direction s=(q*h,h) := by
  obtain ⟨s,h,_,_,_,s0,hpos,_,below,atCross,openAt,_⟩ := path
  refine ⟨s,h,s0,hpos,?_,atCross⟩
  by_contra! inside
  exact openAt j line (inclined_interior line inside (below.trans_le top))

/-- On a direct ascent from below the apex with nonpositive horizontal
velocity, the return to the departure height lies farther left. -/
theorem direct_return_moves_left (p H Z X B m : ℝ)
    (hH : 0<H) (down : 0<B) (apex : 0<Z*B+H*X)
    (drive : 0<ObtuseFarReturn.drive p X B)
    (depth : (-m)*ObtuseFarReturn.drive p X B=Z*B+H*X)
    (up : 0<(ObtuseFarReturn.lift p X B).2) (nonright : (ObtuseFarReturn.lift p X B).1≤0) :
    let w := ObtuseFarReturn.lift p X B
    (advance (p*m,m) w ((H-m)/w.2)).1<Z := by
  let W := ObtuseFarReturn.lift p X B
  let T := (H-m)/W.2
  obtain ⟨gain,rise⟩ := nonrightward_lift_gain p X B down drive up nonright
  change 0<W.2 at up
  have xNeg : X<0 := gain.trans_le nonright
  have zPos : 0<Z := pos_of_mul_pos_left
    (by linarith only [apex,mul_neg_of_pos_of_neg hH xNeg]) down.le
  have altitude : T*W.2=H-m := div_mul_cancel₀ _ up.ne'
  have pRate : W.1-p*W.2=ObtuseFarReturn.drive p X B := ObtuseFarReturn.lift_side_rate p X B
  have relation : (p*m+T*W.1)*W.2=Z*B+H*(X+W.1) := by
    have d := congrArg (fun y : ℝ => W.1*y) altitude
    have e := congrArg (fun y : ℝ => m*y) pRate
    nlinarith only [d,e,depth]
  change p*m+T*W.1<Z
  apply lt_of_mul_lt_mul_right _ up.le
  rw [relation]
  have further := mul_lt_mul_of_pos_left rise zPos
  have direction := mul_neg_of_pos_of_neg hH (by linarith only [xNeg,nonright] : X+W.1<0)
  linarith only [further,direction]

private theorem direct_gain {p X B : ℝ} (notRight : X≤0) :
    X+(-2*p/(1+p*p))*B≤(ObtuseFarReturn.lift p X B).1 := by
  change X+(-2*p/(1+p*p))*B≤X+2*(p*(-B)-X)/(1+p*p)
  rw [div_mul_eq_mul_div]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (AcuteCapRates.denom_pos p).le
  nlinarith only [notRight]

/-- The direct below-apex branch cannot repeat forever while each
horizontal departure remains nonrightward. -/
theorem direct_branch_bound (p : ℝ) (negative : p<0) (v : ℕ → Point) (N : ℕ)
    (rises : ∀ i≤N, 0<(v i).2) (remains : ∀ i≤N, (v i).1≤0)
    (recurs : ∀ i<N, v (i+1)=ObtuseFarReturn.lift p (v i).1 (v i).2) :
    (N:ℝ)≤(-(v 0).1)/((-2*p/(1+p*p))*(v 0).2) := by
  let c := -2*p/(1+p*p)
  let a := (v 0).1
  let b := (v 0).2
  have cPos : 0<c := div_pos (by linarith only [negative]) (AcuteCapRates.denom_pos p)
  have bPos : 0<b := rises 0 (Nat.zero_le N)
  have track (i : ℕ) (bound : i≤N) : b≤(v i).2 ∧ a+(i:ℝ)*(c*b)≤(v i).1 := by
    induction i with
    | zero => simp [a,b]
    | succ i ih =>
      have before : i<N := Nat.lt_of_succ_le bound
      obtain ⟨vb,va⟩ := ih before.le
      have left := remains i before.le
      have down := rises i before.le
      have drive : 0<ObtuseFarReturn.drive p (v i).1 (v i).2 := by
        dsimp [ObtuseFarReturn.drive]
        linarith only [left,mul_neg_of_neg_of_pos negative down]
      have up := rises (i+1) bound
      have nonright := remains (i+1) bound
      rw [recurs i before] at up nonright ⊢
      have rate := (nonrightward_lift_gain p _ _ down drive up nonright).2
      have step := direct_gain (p := p) (B := (v i).2) left
      change (v i).1+c*(v i).2≤(ObtuseFarReturn.lift p (v i).1 (v i).2).1 at step
      refine ⟨vb.trans rate.le,?_⟩
      rw [Nat.cast_succ]
      nlinarith only [step,va,mul_le_mul_of_nonneg_left vb cPos.le]
  have final := (track N le_rfl).2.trans (remains N le_rfl)
  change (N:ℝ)≤(-a)/(c*b)
  exact (le_div_iff₀ (mul_pos cPos bPos)).mpr (by linarith only [final])

end OMA.S_mo_286155.ObtuseHorizontalReentry

/- ObtuseRightApproach -/

namespace OMA.S_mo_286155.ObtuseRightApproach

open TrapezoidBase ObtuseWedgePhase ObtuseHorizontalReentry

noncomputable def downHeight (q h c Y V : ℝ) : ℝ :=
  h+2*Y*(c-h)/(q*V+Y)

noncomputable def downTime (q h c Y V : ℝ) : ℝ :=
  (q*c-(projection q h c (Y,V)).1)/(q*V+Y)

noncomputable def descending (q h c Y V : ℝ) : Ray :=
  ⟨projection q h c (Y,V),(Y,-V)⟩

/-- After a rightward re-entry and a horizontal reflection, the straight
descent crosses the right support higher than the re-entry point. -/
theorem crossing (q h c Y V : ℝ) (qpos : 0<q) (rise : h<c)
    (vy : 0<V) (vx : 0<Y) (inward : Y<q*V) :
    let a := descending q h c Y V
    let t := downTime q h c Y V
    let d := downHeight q h c Y V
    0<t ∧ h<d ∧ d<c ∧ d=c-t*V ∧
      (q*V+Y)*d=(projection q h c (Y,V)).1*V+c*Y ∧
      advance a.origin a.direction t=(q*d,d) := by
  let a := descending q h c Y V
  let Z := (projection q h c (Y,V)).1
  let D := q*V+Y
  let t := downTime q h c Y V
  let d := downHeight q h c Y V
  have Dpos : 0<D := add_pos (mul_pos qpos vy) vx
  have height_product : (c-h)/V*V=c-h := div_mul_cancel₀ _ vy.ne'
  have ZV : Z*V=q*h*V+(c-h)*Y := by
    have f := congrArg (fun s : ℝ => Y*s) height_product
    change (q*h+(c-h)/V*Y)*V=q*h*V+(c-h)*Y
    nlinarith only [f]
  have gap : 0<q*c-Z := by
    apply pos_of_mul_pos_left _ vy.le
    have positive := mul_pos (sub_pos.mpr rise) (sub_pos.mpr inward)
    nlinarith only [ZV,positive]
  have tPos : 0<t := div_pos gap Dpos
  have time : t*D=q*c-Z := div_mul_cancel₀ _ Dpos.ne'
  have dPos : h<d := lt_add_of_pos_right _
    (div_pos (mul_pos (mul_pos (by norm_num) vx) (sub_pos.mpr rise)) Dpos)
  have matchHeight : d=c-t*V := by
    apply mul_right_cancel₀ Dpos.ne'
    have dProd : d*D=h*D+2*Y*(c-h) := by
      change (h+2*Y*(c-h)/D)*D=h*D+2*Y*(c-h)
      rw [add_mul,div_mul_cancel₀ _ Dpos.ne']
    have scaled := congrArg (fun f : ℝ => V*f) time
    dsimp [D] at dProd scaled ⊢
    nlinarith only [dProd,scaled,ZV]
  have dBefore : d<c := by rw [matchHeight]; linarith only [mul_pos tPos vy]
  have moment : D*d=Z*V+c*Y := by
    rw [matchHeight]
    have scaled := congrArg (fun f : ℝ => V*f) time
    dsimp [D] at scaled ⊢
    nlinarith only [scaled]
  refine ⟨tPos,dPos,dBefore,matchHeight,moment,?_⟩
  apply Prod.ext
  · change Z+t*Y=q*d
    rw [matchHeight]
    dsimp [D] at time
    nlinarith only [time]
  · change c+t*(-V)=d
    rw [matchHeight]
    ring

/-- If the descending contact lies on the reflecting right segment,
it is the first hit, provided a possibly intervening near-level
crossing is open. The extra test is needed only after a far reflection. -/
theorem first_on_right {n : ℕ} (ms : Fin n → Mirror) (p q H K h c Y V : ℝ)
    (pneg : p<0) (qpos : 0<q) (levels : H<K)
    (cap : c=H ∨ c=K) (height : 0<h) (before : h<c)
    (vy : 0<V) (vx : 0<Y) (inward : Y<q*V)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearGap : ∀ j, base (ms j) H → c=K → downHeight q h c Y V<H →
      ObtuseFarDescent.levelPoint H c (projection q h c (Y,V)).1 Y V ∉ (ms j).reflectingSegment)
    (i : Fin n) (line : side (ms i) q 0)
    (member : (q*downHeight q h c Y V,downHeight q h c Y V) ∈ (ms i).reflectingSegment) :
    First ms (descending q h c Y V) i (downTime q h c Y V) := by
  let a := descending q h c Y V
  let t := downTime q h c Y V
  let d := downHeight q h c Y V
  let Z := (projection q h c (Y,V)).1
  obtain ⟨tPos,higher,_,dDef,_,atRight⟩ := crossing q h c Y V qpos before vy vx inward
  change 0<t at tPos
  change d=c-t*V at dDef
  change advance a.origin a.direction t=(q*d,d) at atRight
  have trans : sideValue q (Y,-V)≠0 := by
    have positive : 0<Y+q*V := add_pos vx (mul_pos qpos vy)
    change Y-q*(-V)≠0
    linarith only [positive]
  have xPos : 0<Z := add_pos (mul_pos qpos height)
    (mul_pos (div_pos (sub_pos.mpr before) vy) vx)
  have cK : c≤K := cap.elim (fun eq => eq ▸ levels.le) (fun eq => eq ▸ le_rfl)
  refine ⟨⟨tPos,atRight.symm ▸ member,inclined_transverse line trans⟩,?_⟩
  intro j s early hit
  have depth : d<c+s*(-V) := by
    have changeTime := mul_lt_mul_of_pos_right early vy
    linarith only [dDef,changeTime]
  rcases cover j with horiz | horiz | oblique | oblique
  · have loc := base_hit horiz hit
    change c+s*(-V)=H at loc
    rcases cap with near | far
    · linarith only [loc,near,mul_pos hit.1 vy]
    · apply nearGap j horiz far (depth.trans_le (by rw [loc]))
      have clock : s=(c-H)/V := (eq_div_iff vy.ne').mpr (by linarith only [loc])
      have meets := hit.2.1
      change advance (Z,c) (Y,-V) s∈_ at meets
      rw [clock] at meets
      exact meets
  · have loc := base_hit horiz hit
    change c+s*(-V)=K at loc
    linarith only [loc,cK,mul_pos hit.1 vy]
  · have loc := side_hit oblique hit
    change Z+s*Y=p*(c+s*(-V))+0 at loc
    have above := (height.trans higher).trans depth
    have leftNeg := mul_neg_of_neg_of_pos pneg above
    linarith only [loc,xPos,leftNeg,mul_pos hit.1 vx]
  · have loc := side_hit oblique hit
    change Z+s*Y=q*(c+s*(-V))+0 at loc
    have tloc := congrArg Prod.fst atRight
    change Z+t*Y=q*d at tloc
    rw [dDef] at tloc
    have dom := mul_pos (sub_pos.mpr early) (add_pos vx (mul_pos qpos vy))
    nlinarith only [loc,tloc,dom]

/-- A downward approach to an inclined mirror with slope at most one
reverses the positive horizontal component. -/
theorem shallow_reverses {m : Mirror} {q Y V : ℝ} (line : side m q 0)
    (qpos : 0<q) (shallow : q*q≤1) (vx : 0<Y) (vy : 0<V) :
    (reflected m (Y,-V)).1<0 := by
  rw [AcuteCapRates.reflection line]
  let J := AcuteCapRates.kick q Y (-V)
  have ej : J*(1+q*q)=2*(q*(-V)-Y) := AcuteCapRates.kick_eq q Y (-V)
  have calcX : (Y+J)*(1+q*q)=(q*q-1)*Y-2*q*V := by nlinarith only [ej]
  have negative := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr shallow) vx.le
  have term := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) qpos) vy
  have prod : (Y+J)*(1+q*q)<0 := by rw [calcX]; linarith only [negative,term]
  exact neg_of_mul_neg_left prod (AcuteCapRates.denom_pos q).le

/-- A rightward upward crossing at the transparent lower endpoint,
followed by a near horizontal bounce, reaches the interior of the
right mirror on descent. For a shallow right support it turns left. -/
theorem lower_endpoint_then_near_reverses {n : ℕ} (ms : Fin n → Mirror) (p q H K Y V : ℝ)
    (pneg : p<0) (qpos : 0<q) (shallow : q*q≤1) (levels : H<K)
    (vy : 0<V) (vx : 0<Y) (inward : Y<q*V)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (i : Fin n) (line : side (ms i) q 0)
    (positive : 0<min (ms i).startPoint.2 (ms i).endPoint.2)
    (low : min (ms i).startPoint.2 (ms i).endPoint.2<H)
    (high : H≤max (ms i).startPoint.2 (ms i).endPoint.2) :
    let h := min (ms i).startPoint.2 (ms i).endPoint.2
    First ms (descending q h H Y V) i (downTime q h H Y V) ∧
      (afterHit (descending q h H Y V) (ms i) (downTime q h H Y V)).direction.1<0 := by
  let h := min (ms i).startPoint.2 (ms i).endPoint.2
  obtain ⟨_,above,below,_,_,_⟩ := crossing q h H Y V qpos low vy vx inward
  have contact := inclined_interior line above (below.trans_le high)
  refine ⟨first_on_right ms p q H K h H Y V pneg qpos levels (.inl rfl) positive low
    vy vx inward cover (fun _ _ eq => (levels.ne eq).elim) i line contact,?_⟩
  exact shallow_reverses line qpos shallow vx vy

private theorem rightward_lift_gain (p Y V : ℝ) (vy : 0<V) (vx : 0<Y)
    (drive : 0<ObtuseFarReturn.drive p Y V) (up : 0<(ObtuseFarReturn.lift p Y V).2) :
    Y<(ObtuseFarReturn.lift p Y V).1 ∧ (ObtuseFarReturn.lift p Y V).2<V := by
  let W := ObtuseFarReturn.lift p Y V
  let J := AcuteCapRates.kick p Y (-V)
  have kick : 0<J := by
    unfold J AcuteCapRates.kick
    apply div_pos _ (AcuteCapRates.denom_pos p)
    dsimp [ObtuseFarReturn.drive] at drive
    linarith only [drive]
  have gain : Y<W.1 := by change Y<Y+J; linarith only [kick]
  refine ⟨gain,?_⟩
  have energy := ObtuseCornerDrift.turn_sq p (Y,-V)
  change W.1*W.1+W.2*W.2=Y*Y+(-V)*(-V) at energy
  have addX : 0<W.1+Y := add_pos (vx.trans gain) vx
  have increases := mul_pos (sub_pos.mpr gain) addX
  by_contra! noDecrease
  have grows := mul_nonneg (sub_nonneg.mpr noDecrease) (add_nonneg up.le vy.le)
  nlinarith only [increases,grows,energy]

noncomputable def nextDirectHeight (p q h c Y V : ℝ) : ℝ :=
  (q*V+Y)*downHeight q h c Y V/
    (q*(ObtuseFarReturn.lift p Y V).2-(ObtuseFarReturn.lift p Y V).1)

/-- A second direct rightward re-entry rises by a positive amount
bounded below in terms of the earlier height and velocity. -/
theorem direct_reentry_gap_grows (p q h c Y V : ℝ) (qpos : 0<q) (height : 0<h) (above : h<c)
    (vy : 0<V) (vx : 0<Y) (inward : Y<q*V)
    (drive : 0<ObtuseFarReturn.drive p Y V) (up : 0<(ObtuseFarReturn.lift p Y V).2)
    (returns : (ObtuseFarReturn.lift p Y V).1<q*(ObtuseFarReturn.lift p Y V).2) :
    h+2*Y*h/(q*V)<nextDirectHeight p q h c Y V := by
  let W := ObtuseFarReturn.lift p Y V
  let D := q*W.2-W.1
  let a := 2*Y*h/(q*V)
  have product : 0<q*V := mul_pos qpos vy
  have aPos : 0<a := div_pos (mul_pos (mul_pos (by norm_num) vx) height) product
  have aEq : a*(q*V)=2*Y*h := div_mul_cancel₀ _ product.ne'
  obtain ⟨yGain,vDrop⟩ := rightward_lift_gain p Y V vy vx drive up
  have smaller : D<q*V-Y := by
    dsimp only [D]
    linarith only [mul_lt_mul_of_pos_left vDrop qpos,yGain]
  have dPos : 0<D := sub_pos.mpr returns
  obtain ⟨_,higher,_,_,_,_⟩ := crossing q h c Y V qpos above vy vx inward
  change h+a<(q*V+Y)*downHeight q h c Y V/D
  apply (lt_div_iff₀ dPos).mpr
  calc
    (h+a)*D < (h+a)*(q*V-Y) := mul_lt_mul_of_pos_left smaller (add_pos height aPos)
    _ < (q*V+Y)*h := by nlinarith only [aEq,mul_pos aPos vx]
    _ < (q*V+Y)*downHeight q h c Y V := mul_lt_mul_of_pos_left higher (add_pos product vx)

/-- The direct height formula is the straight-line right crossing of
the actual reflected ray from the left support below the apex. -/
theorem direct_reentry_geometry {m : Mirror} (p q h c Y V t : ℝ)
    (pneg : p<0) (qpos : 0<q) (above : h<c)
    (vy : 0<V) (vx : 0<Y) (inward : Y<q*V)
    (line : side m p 0) (hit : Hit (descending q h c Y V) m t) (low : c-t*V<0)
    (returns : (ObtuseFarReturn.lift p Y V).1<q*(ObtuseFarReturn.lift p Y V).2) :
    let a := afterHit (descending q h c Y V) m t
    let d := nextDirectHeight p q h c Y V
    ∃ u : ℝ, 0<u ∧ advance a.origin a.direction u=(q*d,d) := by
  let r := descending q h c Y V
  let z := (projection q h c (Y,V)).1
  let M := c-t*V
  let W := ObtuseFarReturn.lift p Y V
  let U := ObtuseFarReturn.drive p Y V
  let D := q*W.2-W.1
  let a := afterHit r m t
  let u := (p-q)*M/D
  let d := nextDirectHeight p q h c Y V
  have loc := side_hit line hit
  change z+t*Y=p*(c+t*(-V))+0 at loc
  have start : advance r.origin r.direction t=(p*M,M) := by
    apply Prod.ext
    · change z+t*Y=p*(c-t*V)
      nlinarith only [loc]
    · change c+t*(-V)=c-t*V
      ring
  have reflect : a.direction=W := AcuteCapRates.reflection line Y (-V)
  have rate : W.1-p*W.2=U := ObtuseFarReturn.lift_side_rate p Y V
  have den : 0<D := sub_pos.mpr returns
  have uPos : 0<u := div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (pneg.trans qpos)) low) den
  have uD : u*D=(p-q)*M := div_mul_cancel₀ _ den.ne'
  have hitP : t*U=z-p*c := by dsimp [U,ObtuseFarReturn.drive]; nlinarith only [loc]
  have invariant : (-M)*U=z*V+c*Y := by
    have scaled := congrArg (fun x : ℝ => V*x) hitP
    dsimp [M,U,ObtuseFarReturn.drive] at scaled ⊢
    nlinarith only [scaled]
  have dProd : d*D=(q*V+Y)*downHeight q h c Y V := div_mul_cancel₀ _ den.ne'
  obtain ⟨_,_,_,_,moment,_⟩ := crossing q h c Y V qpos above vy vx inward
  have clockHeight : M+u*W.2=d := by
    apply mul_right_cancel₀ den.ne'
    rw [dProd,moment,←invariant]
    have scaled := congrArg (fun x : ℝ => W.2*x) uD
    have relation := congrArg (fun x : ℝ => M*x) rate
    dsimp only [D] at scaled ⊢
    nlinarith only [scaled,relation]
  refine ⟨u,uPos,?_⟩
  change advance (advance r.origin r.direction t) a.direction u=(q*d,d)
  rw [start,reflect]
  apply Prod.ext
  · change p*M+u*W.1=q*d
    rw [←clockHeight]
    dsimp only [D] at uD
    nlinarith only [uD]
  · exact clockHeight

/-- A chain of direct rightward returns cannot remain in a bounded
lower aperture. The increment is bounded below by the first state. -/
theorem direct_positive_chain_bound (p q limit : ℝ) (qpos : 0<q)
    (h cap : ℕ → ℝ) (v : ℕ → Point) (N : ℕ)
    (range : ∀ i≤N, 0<h i ∧ h i≤limit)
    (moving : ∀ i≤N, 0<(v i).1 ∧ 0<(v i).2 ∧ (v i).1<q*(v i).2)
    (above : ∀ i<N, h i<cap i)
    (drive : ∀ i<N, 0<ObtuseFarReturn.drive p (v i).1 (v i).2)
    (velocity : ∀ i<N, v (i+1)=ObtuseFarReturn.lift p (v i).1 (v i).2)
    (height : ∀ i<N, h (i+1)=nextDirectHeight p q (h i) (cap i) (v i).1 (v i).2) :
    (N:ℝ)≤(limit-h 0)/(2*(v 0).1*h 0/(q*(v 0).2)) := by
  let a := 2*(v 0).1*h 0/(q*(v 0).2)
  have aPos : 0<a := div_pos
    (mul_pos (mul_pos (by norm_num) (moving 0 (Nat.zero_le N)).1) (range 0 (Nat.zero_le N)).1)
    (mul_pos qpos (moving 0 (Nat.zero_le N)).2.1)
  have track (i : ℕ) (within : i≤N) : h 0+(i:ℝ)*a≤h i ∧ (v 0).1≤(v i).1 ∧ (v i).2≤(v 0).2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have earlier : i<N := Nat.lt_of_succ_le within
      obtain ⟨prior,horiz,vert⟩ := ih earlier.le
      obtain ⟨vx,vy,inward⟩ := moving i earlier.le
      have up := (moving (i+1) within).2.1
      have inside := (moving (i+1) within).2.2
      rw [velocity i earlier] at up inside
      obtain ⟨gain,drop⟩ := rightward_lift_gain p _ _ vy vx (drive i earlier) up
      have shift := direct_reentry_gap_grows p q (h i) (cap i) (v i).1 (v i).2 qpos
        (range i earlier.le).1 (above i earlier) vy vx inward (drive i earlier) up inside
      have hOrder : h 0≤h i := by
        have add := mul_nonneg (Nat.cast_nonneg i) aPos.le
        linarith only [prior,add]
      have incr : a≤2*(v i).1*h i/(q*(v i).2) := by
        have numerator := mul_le_mul (mul_le_mul_of_nonneg_left horiz (show 0≤(2:ℝ) by norm_num))
          hOrder (range 0 (Nat.zero_le N)).1.le (mul_nonneg (by norm_num) vx.le)
        calc
          a≤2*(v i).1*h i/(q*(v 0).2) :=
            div_le_div_of_nonneg_right numerator (mul_pos qpos (moving 0 (Nat.zero_le N)).2.1).le
          _≤2*(v i).1*h i/(q*(v i).2) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) vx.le)
            (range i earlier.le).1.le) (mul_pos qpos vy) (mul_le_mul_of_nonneg_left vert qpos.le)
      rw [velocity i earlier]
      refine ⟨?_,horiz.trans gain.le,drop.le.trans vert⟩
      rw [Nat.cast_succ,height i earlier]
      nlinarith only [prior,incr,shift]
  have last := (track N le_rfl).1.trans (range N le_rfl).2
  exact (le_div_iff₀ aPos).mpr (by linarith only [last])
end OMA.S_mo_286155.ObtuseRightApproach

#print axioms OMA.S_mo_286155.ObtuseRightApproach.crossing
#print axioms OMA.S_mo_286155.ObtuseRightApproach.first_on_right
#print axioms OMA.S_mo_286155.ObtuseRightApproach.shallow_reverses
#print axioms OMA.S_mo_286155.ObtuseRightApproach.lower_endpoint_then_near_reverses
#print axioms OMA.S_mo_286155.ObtuseRightApproach.direct_reentry_gap_grows
#print axioms OMA.S_mo_286155.ObtuseRightApproach.direct_reentry_geometry
#print axioms OMA.S_mo_286155.ObtuseRightApproach.direct_positive_chain_bound
