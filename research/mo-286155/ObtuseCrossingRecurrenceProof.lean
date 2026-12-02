import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Every hypothetical trapped ray crosses the separator recurrently

The source cannot launch a ray that eventually reflects only on the parallel mirrors.
See ObtuseSwitchPosition.md for the geometry and ObtuseSectionTransport.md for the crossing formulas.

Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `lake env lean ObtuseCrossingRecurrenceProof.lean` in a project with these dependencies.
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

theorem positive_horizontal_speed {m : Mirror} {h t : ℝ} {r : Ray}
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

noncomputable def slopes {n : ℕ} (ms : Fin n → Mirror) (k : ℕ) : List ℝ :=
  (words n k).flatMap fun initialWord => (words n k).map fun block =>
    (direction ms initialWord block).2/(direction ms initialWord block).1

/-- The ray follows a finite initial word and then repeats a nonempty word
indefinitely under the original first-hit rule. -/
def EventuallyRepeats {n : ℕ} (ms : Fin n → Mirror) (r : Ray) : Prop :=
  ∃ (initialWord block : List (Fin n)) (orbit : ℕ → Ray),
    block≠[] ∧ Follows ms initialWord r (orbit 0) ∧
      ∀ k, Follows ms block (orbit k) (orbit (k+1))

/-- A slope outside the finite lists of periodic candidates has no
eventually repeating itinerary. -/
theorem nonrepeating_of_avoids_chart {n : ℕ} (ms : Fin n → Mirror) (source : Point)
    (horizontal x : ℝ) (nonzero : horizontal≠0)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (missing : ∀ k, x ∉ (slopes ms k).map (fun u => horizontal*u)) :
    ¬EventuallyRepeats ms ⟨source,(horizontal,x)⟩ := by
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
      obtain ⟨_,c,pos,velocity⟩ := after_first_block ms i j initialWord middle ⟨source,(horizontal,x)⟩
        (different i j unequal) (disjoint i j unequal) orbit repeats beginning
      let block := j::(middle++[i])
      let d := direction ms initialWord block
      have vx : horizontal=c*d.1 := congrArg Prod.fst velocity
      have vy : x=c*d.2 := congrArg Prod.snd velocity
      have nz : d.1≠0 := by
        intro z
        rw [z,mul_zero] at vx
        exact nonzero vx
      have eq : x=horizontal*(d.2/d.1) := by
        rw [←mul_div_assoc]
        apply (eq_div_iff nz).mpr
        rw [vx,vy]
        ring
      let k := max initialWord.length block.length
      apply missing k
      rw [eq]
      refine List.mem_map.mpr ⟨d.2/d.1,?_,rfl⟩
      apply List.mem_flatMap.mpr
      refine ⟨initialWord,mem_words k initialWord (le_max_left _ _),?_⟩
      apply List.mem_map.mpr
      exact ⟨block,mem_words k block (le_max_right _ _),rfl⟩

theorem nonrepeating_of_avoids {n : ℕ} (ms : Fin n → Mirror) (source : Point) (x : ℝ)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (missing : ∀ k, x ∉ slopes ms k) :
    ¬EventuallyRepeats ms ⟨source,(1,x)⟩ := by
  apply nonrepeating_of_avoids_chart ms source 1 x one_ne_zero different disjoint
  intro k member
  obtain ⟨u,belongs,eq⟩ := List.mem_map.mp member
  rw [one_mul] at eq
  exact missing k (eq ▸ belongs)

/-- From every source there is a direction with no eventually repeating
mirror itinerary. Hence an arrangement trapping every direction must
support genuinely aperiodic trapped rays. -/
theorem exists_nonrepeating {n : ℕ} (ms : Fin n → Mirror) (source : Point)
    (lo hi : ℝ) (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ x : ℝ, lo<x ∧ x<hi ∧ ¬ EventuallyRepeats ms ⟨source,(1,x)⟩ := by
  obtain ⟨x,lower,upper,missing⟩ := avoid_finite_lists (slopes ms) lo hi width
  exact ⟨x,lower,upper,nonrepeating_of_avoids ms source x different disjoint missing⟩

/-- Infinitely many exact first-hit reflections, with every successor
state obtained by specular reflection at the recorded first hit. -/
def HasInfinitePath {n : ℕ} (ms : Fin n → Mirror) (r : Ray) : Prop :=
  ∃ (path : ℕ → Ray) (index : ℕ → Fin n) (time : ℕ → ℝ),
    path 0=r ∧ ∀ k,
      ObtuseWedgePhase.First ms (path k) (index k) (time k) ∧
      path (k+1)=afterHit (path k) (ms (index k)) (time k)

theorem infinite_path {n : ℕ} (ms : Fin n → Mirror) (r : Ray)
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

/- MirrorHorizontalTurns -/

namespace OMA.S_mo_286155.MirrorHorizontalTurns

open TrapezoidBase ObtuseWedgePhase MirrorWordAvoidance MirrorWordUnfold

/-- A small positive threshold below which both horizontal components
of a reflection on an inclined support cannot lie. -/
noncomputable def threshold (k E : ℝ) : ℝ :=
  E* |k| / (2*(1+E)*(|k| + (2+k*k)))

private theorem threshold_pos {k E : ℝ} (nonzero : k≠0) (positive : 0<E) :
    0<threshold k E := by
  have a : 0 < |k| := abs_pos.mpr nonzero
  have b : 0 < |k| + (2+k*k) := by linarith only [a,mul_self_nonneg k]
  exact div_pos (mul_pos positive a)
    (mul_pos (by linarith only [positive] : 0<2*(1+E)) b)

theorem tilted_changes_small_component {m : Mirror} {k E : ℝ} {v : Point}
    (line : side m k 0) (nonzero : k≠0) (positive : 0<E)
    (energy : dot v v=E) (incoming : |v.1|≤threshold k E)
    (outgoing : |(reflected m v).1|≤threshold k E) : False := by
  let e := threshold k E
  let M := 1+E
  let D := 1+k*k
  let C := 2+k*k
  let J := AcuteCapRates.kick k v.1 v.2
  have mPos : 0<M := by dsimp [M]; linarith only [positive]
  have dPos : 0<D := AcuteCapRates.denom_pos k
  have kPos : 0 < |k| := abs_pos.mpr nonzero
  have formula := AcuteCapRates.reflection line v.1 v.2
  rw [Prod.eta] at formula
  have shifted : (reflected m v).1=v.1+J := congrArg Prod.fst formula
  have smallJ : |J|≤2*e := by
    have e' : J=(reflected m v).1-v.1 := by linarith only [shifted]
    rw [e']
    exact (abs_sub _ _).trans (by linarith only [incoming,outgoing])
  have kickEq : J*D=2*(k*v.2-v.1) := AcuteCapRates.kick_eq k v.1 v.2
  have sum : 2*k*v.2=J*D+2*v.1 := by linarith only [kickEq]
  have force : |k| * |v.2|≤C*e := by
    have twice : 2* |k| * |v.2|≤2*(C*e) := by
      calc
        2* |k| * |v.2|= |2*k*v.2| := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        _= |J*D+2*v.1| := by rw [sum]
        _≤ |J*D| + |2*v.1| := abs_add_le _ _
        _= |J| * D+2* |v.1| := by rw [abs_mul,abs_mul,abs_of_pos dPos,abs_of_pos (by norm_num : (0:ℝ)<2)]
        _≤2*e*D+2*e := add_le_add (mul_le_mul_of_nonneg_right smallJ dPos.le)
          (mul_le_mul_of_nonneg_left incoming (by norm_num))
        _=2*(C*e) := by dsimp [C,D]; ring
    linarith only [twice]
  have abs_square (x : ℝ) : |x| * |x|=x*x := by
    rw [←abs_mul,abs_of_nonneg (mul_self_nonneg x)]
  obtain ⟨boundX,boundY⟩ := ObtusePhaseTermination.speed_bound energy
  have total : E≤M*(|v.1| + |v.2|) := by
    have x := mul_le_mul_of_nonneg_right boundX (abs_nonneg v.1)
    have y := mul_le_mul_of_nonneg_right boundY (abs_nonneg v.2)
    rw [abs_square] at x y
    dsimp [dot] at energy
    dsimp only [M]
    nlinarith only [x,y,energy]
  have weighted : E* |k|≤M*(|k| + C)*e := by
    calc
      E* |k|≤(M*(|v.1| + |v.2|))* |k| := mul_le_mul_of_nonneg_right total kPos.le
      _=M*(|k| * |v.1| + |k| * |v.2|) := by ring
      _≤M*(|k| * e+C*e) := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left incoming kPos.le) force) mPos.le
      _=M*(|k| + C)*e := by ring
  have den : 0<2*M*(|k| + C) := mul_pos (mul_pos (by norm_num) mPos)
    (by dsimp [C]; linarith only [kPos,mul_self_nonneg k])
  have scale : e*(2*M*(|k| + C))=E* |k| := div_mul_cancel₀ _ den.ne'
  nlinarith only [weighted,scale,mul_pos positive kPos]

/-- A specified initial horizontal sign cannot hold for every segment
of an infinite first-hit orbit. -/
theorem cannot_keep_sign {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pNonzero : p≠0) (qNonzero : q≠0) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (sgn : ℝ) (sign : sgn=1 ∨ sgn= -1)
    (same : ∀ k, 0<sgn*(r k).direction.1) : False := by
  let E := dot (r 0).direction (r 0).direction
  have moving : (r 0).direction≠(0,0) := by
    intro h
    have hz : (r 0).direction.1=0 := congrArg Prod.fst h
    have positive := same 0
    rw [hz,mul_zero] at positive
    exact (lt_irrefl 0) positive
  have positive : 0<E := ObtusePhaseTermination.energy_positive moving
  have energy (k : ℕ) : dot (r k).direction (r k).direction=E := by
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [(steps j).2]
      exact (ObtuseReturnPressure.conserve_motion (ms (i j)) (r j).direction).trans ih
  obtain ⟨δ,δpos,gap⟩ := MirrorSeparation.finite ms distinct disjoint
  obtain ⟨R,_,box⟩ := UnboundedCell.mirror_box ms (0,0)
  let dt := δ/(2*(1+E))
  have dtPos : 0<dt := div_pos δpos (show 0<2*(1+E) by linarith only [positive])
  let z (k : ℕ) := sgn*(r (k+1)).origin.1
  let v (k : ℕ) := sgn*(r (k+1)).direction.1
  have positive_v (k : ℕ) : 0<v k := same (k+1)
  have absolute (k : ℕ) : |(r (k+1)).direction.1|=v k := by
    rcases sign with hh | hh
    · have h := same (k+1)
      rw [hh,one_mul] at h
      dsimp [v]
      rw [hh,one_mul,abs_of_pos h]
    · have h := same (k+1)
      rw [hh,neg_one_mul] at h
      dsimp [v]
      rw [hh,neg_one_mul,abs_of_neg (neg_pos.mp h)]
  have atMirror (k : ℕ) : (r (k+1)).origin ∈ (ms (i k)).reflectingSegment := by
    rw [(steps k).2]
    exact (steps k).1.1.2.1
  have upper (k : ℕ) : z k≤R := by
    have points := (box (i k) (r (k+1)).origin (atMirror k)).1
    simp only [sub_zero] at points
    rcases sign with hh | hh
    · exact le_trans (by dsimp [z]; rw [hh,one_mul]; exact le_abs_self _) points
    · exact le_trans (by dsimp [z]; rw [hh,neg_one_mul]; exact neg_le_abs _) points
  have progress (k : ℕ) : z k+dt*v k≤z (k+1) := by
    have time := ObtuseReturnPressure.flight_lower_bound ms positive gap (atMirror k)
      (steps (k+1)).1.1 (energy (k+1))
    have gain := mul_le_mul_of_nonneg_right time (positive_v k).le
    dsimp only [z]
    rw [(steps (k+1)).2]
    change sgn*(r (k+1)).origin.1+dt*v k≤
      sgn*((r (k+1)).origin.1+t (k+1)*(r (k+1)).direction.1)
    dsimp only [v] at gain ⊢
    nlinarith only [gain]
  have growing : Monotone z := monotone_nat_of_le_succ (fun k =>
    (le_add_of_nonneg_right (mul_nonneg dtPos.le (positive_v k).le)).trans (progress k))
  let S := Set.range z
  have bounded : BddAbove S := ⟨R, by rintro _ ⟨k,rfl⟩; exact upper k⟩
  have nonempty : S.Nonempty := ⟨z 0,0,rfl⟩
  have ceiling (k : ℕ) : z k≤sSup S := le_csSup bounded ⟨k,rfl⟩
  have settles (c : ℝ) (cpos : 0<c) : ∃ j, ∀ k≥j, v k<c := by
    have close : sSup S-dt*c<sSup S := sub_lt_self _ (mul_pos dtPos cpos)
    obtain ⟨_,⟨j,rfl⟩,near⟩ := exists_lt_of_lt_csSup nonempty close
    refine ⟨j,fun k later => ?_⟩
    by_contra! large
    have extra := mul_le_mul_of_nonneg_left large dtPos.le
    have order := growing later
    linarith only [near,extra,order,progress k,ceiling (k+1)]
  let e := min (threshold p E) (threshold q E)
  have ePos : 0<e := lt_min (threshold_pos pNonzero positive) (threshold_pos qNonzero positive)
  obtain ⟨j,small⟩ := settles e ePos
  have constant (k : ℕ) (later : j≤k) : v (k+1)=v k := by
    have h := cover (i (k+1))
    have incoming := (small k later).le
    have outgoing := (small (k+1) (later.trans (Nat.le_succ k))).le
    rw [←absolute k] at incoming
    rw [←absolute (k+1),(steps (k+1)).2] at outgoing
    have flat {h : ℝ} (line : base (ms (i (k+1))) h) : v (k+1)=v k := by
      have turn := reflected_base line (r (k+1)).direction.1 (r (k+1)).direction.2
      rw [Prod.eta] at turn
      dsimp only [v]
      rw [(steps (k+1)).2]
      change sgn*(reflected (ms (i (k+1))) (r (k+1)).direction).1=_
      rw [turn]
    rcases h with a | a | a | a
    · exact flat a
    · exact flat a
    · exact (tilted_changes_small_component a pNonzero positive (energy (k+1))
        (incoming.trans (min_le_left _ _)) (outgoing.trans (min_le_left _ _))).elim
    · exact (tilted_changes_small_component a qNonzero positive (energy (k+1))
        (incoming.trans (min_le_right _ _)) (outgoing.trans (min_le_right _ _))).elim
  have stays (m : ℕ) : v (j+m)=v j := by
    induction m with
    | zero => simp
    | succ m ih => exact (constant (j+m) (Nat.le_add_right _ _)).trans ih
  obtain ⟨k,late⟩ := settles (v j) (positive_v j)
  have contradiction := late (j+k) (Nat.le_add_left _ _)
  rw [stays] at contradiction
  exact (lt_irrefl _) contradiction

/-- Late in every infinite exact orbit, there are horizontal components
of both weak signs. -/
theorem late_signs {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pNonzero : p≠0) (qNonzero : q≠0) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (N : ℕ) : (∃ k≥N, (r k).direction.1≤0) ∧ (∃ k≥N, 0≤(r k).direction.1) := by
  have cut (sgn : ℝ) (sign : sgn=1 ∨ sgn= -1) : ∃ k≥N, sgn*(r k).direction.1≤0 := by
    by_contra! absent
    have shifted (j : ℕ) : First ms (r (N+j)) (i (N+j)) (t (N+j)) ∧
        r (N+(j+1))=afterHit (r (N+j)) (ms (i (N+j))) (t (N+j)) := by
      simpa only [Nat.add_succ,Nat.add_zero] using steps (N+j)
    exact cannot_keep_sign ms p q H K pNonzero qNonzero cover distinct disjoint
      (fun j => r (N+j)) (fun j => i (N+j)) (fun j => t (N+j)) shifted sgn sign
      (fun j => absent (N+j) (Nat.le_add_right _ _))
  obtain ⟨k,hk,neg⟩ := cut 1 (.inl rfl)
  obtain ⟨j,hj,pos⟩ := cut (-1) (.inr rfl)
  exact ⟨⟨k,hk,by simpa only [one_mul] using neg⟩,
    ⟨j,hj,by simpa only [neg_one_mul,neg_nonpos] using pos⟩⟩

/-- A rightward infinite ray starting in the positive half-plane on
the right of the apex support must end its first rightward phase at
the interior face of the right tilted mirror. -/
theorem first_right_turn_at_inside {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (near : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rightHigh : ∀ j, side (ms j) q 0 → ∀ z ∈ (ms j).reflectingSegment, 0<z.2)
    (distinct : ∀ j k, j≠k → MirrorSeparation.DistinctSupports (ms j) (ms k))
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (origin : 0<(r 0).origin.1) (originSide : 0≤sideValue p (r 0).origin)
    (moving : 0<(r 0).direction.1) :
    ∃ k, (∀ j≤k, 0<(r j).direction.1) ∧ (r (k+1)).direction.1≤0 ∧
      side (ms (i k)) q 0 ∧ sideValue q (r k).origin<0 := by
  obtain ⟨j,_,turn⟩ := (late_signs ms p q H K pneg.ne qpos.ne' cover distinct disjoint r i t steps 0).1
  have existsTurn : ∃ k, (r k).direction.1≤0 := ⟨j,turn⟩
  classical
  let J := Nat.find existsTurn
  have turnAt : (r J).direction.1≤0 := Nat.find_spec existsTurn
  have earlier (j : ℕ) (h : j<J) : 0<(r j).direction.1 := lt_of_not_ge (Nat.find_min existsTurn h)
  cases eq : J with
  | zero =>
    rw [eq] at turnAt
    exact (moving.not_ge turnAt).elim
  | succ k =>
    rw [eq] at turnAt
    have forward (j : ℕ) (bound : j≤k) : 0<(r j).direction.1 := by
      apply earlier j
      rw [eq]
      omega
    have east (j : ℕ) (bound : j≤k) : 0<(r j).origin.1 := by
      induction j with
      | zero => exact origin
      | succ j ih =>
        have past : j≤k := by omega
        rw [(steps j).2]
        change 0<(r j).origin.1+t j*(r j).direction.1
        exact add_pos (ih past) (mul_pos (steps j).1.1.1 (forward j past))
    have insideP : 0≤sideValue p (r k).origin := by
      cases k with
      | zero => exact originSide
      | succ j =>
        have ox := east (j+1) le_rfl
        rw [(steps j).2] at ox ⊢
        let z := advance (r j).origin (r j).direction (t j)
        change 0<z.1 at ox
        change 0≤z.1-p*z.2
        have h := (steps j).1.1
        have here (up : 0<z.2) : 0≤z.1-p*z.2 :=
          (sub_pos.mpr ((mul_neg_of_neg_of_pos pneg up).trans ox)).le
        rcases cover (i j) with line | line | line | line
        · exact here ((base_hit line h).symm ▸ near)
        · exact here ((base_hit line h).symm ▸ near.trans levels)
        · exact (at_point line h).ge
        · exact here (rightHigh _ line z h.2.1)
    refine ⟨k,forward,turnAt,?_⟩
    have h := (steps k).1.1
    have contradiction (gain : (r k).direction.1≤(afterHit (r k) (ms (i k)) (t k)).direction.1) :
        False := by
      rw [(steps k).2] at turnAt
      exact (forward k le_rfl).not_ge (gain.trans turnAt)
    have base_gain {l : ℝ} (line : base (ms (i k)) l) :
        (r k).direction.1≤(afterHit (r k) (ms (i k)) (t k)).direction.1 := by
      have eq' := reflected_base line (r k).direction.1 (r k).direction.2
      rw [Prod.eta] at eq'
      change (r k).direction.1≤(reflected (ms (i k)) (r k).direction).1
      rw [eq']
    rcases cover (i k) with line | line | line | line
    · exact (contradiction (base_gain line)).elim
    · exact (contradiction (base_gain line)).elim
    · exact (contradiction (ObtuseReturnPressure.horizontal_nondecrease line insideP h)).elim
    · refine ⟨line,?_⟩
      by_contra! exterior
      exact contradiction (ObtuseReturnPressure.horizontal_nondecrease line exterior h)

private noncomputable def vertical_slope {n : ℕ} (ms : Fin n → Mirror) (horizontal : ℝ) (w : List (Fin n)) : ℝ :=
  let A := wordLinear (w.map ms)
  (-horizontal*A.a) / A.b

private noncomputable def vertical_slopes {n : ℕ} (ms : Fin n → Mirror) (horizontal : ℝ) (N : ℕ) : List ℝ :=
  (words n N).map (vertical_slope ms horizontal)

theorem nonvertical_of_avoids {n : ℕ} {ms : Fin n → Mirror} {s : Point} {horizontal x : ℝ}
    (nonzeroX : horizontal≠0) {w : List (Fin n)} {finish : Ray} (follows : Follows ms w ⟨s,(horizontal,x)⟩ finish)
    (missing : ∀ N, x ∉ vertical_slopes ms horizontal N) : finish.direction.1≠0 := by
  intro vertical
  let A := wordLinear (w.map ms)
  have direction := (unfolded follows).1
  have u := congrArg Prod.fst direction
  have v := congrArg Prod.snd direction
  change A.a*finish.direction.1-A.sign*A.b*finish.direction.2=horizontal at u
  change A.b*finish.direction.1+A.sign*A.a*finish.direction.2=x at v
  rw [vertical,mul_zero,zero_sub] at u
  rw [vertical,mul_zero,zero_add] at v
  have nonzero : A.b≠0 := by
    intro zero
    rw [zero,mul_zero,zero_mul,neg_zero] at u
    exact nonzeroX u.symm
  have slope : x=vertical_slope ms horizontal w := by
    change x= (-horizontal*A.a)/A.b
    apply (eq_div_iff nonzero).mpr
    rw [←v]
    nlinarith only [congrArg (fun y : ℝ => A.a*y) u]
  apply missing w.length
  rw [slope]
  exact List.mem_map.mpr ⟨w,mem_words _ _ le_rfl,rfl⟩

/-- Every open interval of launch slopes contains an escape, or an
infinite nonrepeating ray that moves in both horizontal directions
arbitrarily late and never becomes vertical. -/
theorem escapes_or_aperiodic_turns {n : ℕ} (ms : Fin n → Mirror) (source : Point)
    (p q H K horizontal lo hi : ℝ) (nonzeroX : horizontal≠0) (width : lo<hi)
    (pNonzero : p≠0) (qNonzero : q≠0) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ x : ℝ, lo<x ∧ x<hi ∧ (Escapes ms ⟨source,(horizontal,x)⟩ ∨
      (¬EventuallyRepeats ms ⟨source,(horizontal,x)⟩ ∧ ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
        r 0=⟨source,(horizontal,x)⟩ ∧
        (∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) ∧
        (∀ k, (r k).direction.1≠0) ∧ (∀ N, (∃ k≥N, (r k).direction.1<0) ∧
          (∃ k≥N, 0<(r k).direction.1)))) := by
  obtain ⟨x,xlo,xhi,avoids⟩ := avoid_finite_lists (fun k => (slopes ms k).map (fun u => horizontal*u)++vertical_slopes ms horizontal k) lo hi width
  have avoidsRepeats k : x ∉ (slopes ms k).map (fun u => horizontal*u) := fun h => avoids k (List.mem_append.mpr (.inl h))
  have avoidsVertical k : x ∉ vertical_slopes ms horizontal k := fun h => avoids k (List.mem_append.mpr (.inr h))
  refine ⟨x,xlo,xhi,?_⟩
  by_cases escapes : Escapes ms ⟨source,(horizontal,x)⟩
  · exact .inl escapes
  · have moving : (horizontal,x)≠(0,0) := fun e => nonzeroX (congrArg Prod.fst e)
    obtain ⟨r,i,t,initial,steps⟩ := infinite_path ms ⟨source,(horizontal,x)⟩ moving escapes
    have finiteWord (k : ℕ) : ∃ w, Follows ms w ⟨source,(horizontal,x)⟩ (r k) := by
      induction k with
      | zero => rw [initial]; exact ⟨[],.nil _⟩
      | succ k ih =>
        obtain ⟨word,prior⟩ := ih
        have next : Follows ms [i k] (r k) (r (k+1)) := by
          rw [(steps k).2]
          exact .hit (steps k).1 (.nil _)
        exact ⟨word++[i k],follows_append prior next⟩
    have nonvertical (k : ℕ) : (r k).direction.1≠0 := by
      obtain ⟨_,word⟩ := finiteWord k
      exact nonvertical_of_avoids nonzeroX word avoidsVertical
    refine .inr ⟨nonrepeating_of_avoids_chart ms source horizontal x nonzeroX distinct disjoint avoidsRepeats,
      r,i,t,initial,steps,nonvertical,?_⟩
    intro N
    obtain ⟨⟨k,hk,neg⟩,⟨j,hj,pos⟩⟩ :=
      late_signs ms p q H K pNonzero qNonzero cover distinct disjoint r i t steps N
    exact ⟨⟨k,hk,lt_of_le_of_ne neg (nonvertical k)⟩,
      ⟨j,hj,lt_of_le_of_ne pos (nonvertical j).symm⟩⟩

end OMA.S_mo_286155.MirrorHorizontalTurns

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

/- ObtuseFourReturns -/

namespace OMA.S_mo_286155.ObtuseFourReturns

open TrapezoidBase MirrorSeparation

private theorem horizontal_tangent {a : Mirror} {h : ℝ} (atBase : base a h) :
    a.tangent.2=0 ∧ a.tangent.1≠0 := by
  have level : a.endPoint.2=a.startPoint.2 := atBase.2.trans atBase.1.symm
  refine ⟨sub_eq_zero.mpr level,?_⟩
  intro zero
  exact a.nondegenerate (Prod.ext (sub_eq_zero.mp zero).symm level.symm)

private theorem incline_tangent {a : Mirror} {p : ℝ} (onSide : side a p 0) :
    a.tangent.1=p*a.tangent.2 ∧ a.tangent.2≠0 := by
  have e : a.endPoint.1-a.startPoint.1=p*(a.endPoint.2-a.startPoint.2) := by
    rw [onSide.1,onSide.2]
    ring
  refine ⟨e,?_⟩
  intro zero
  have y : a.endPoint.2=a.startPoint.2 := sub_eq_zero.mp zero
  exact a.nondegenerate (Prod.ext (by rw [onSide.1,onSide.2,y]) y.symm)

private theorem horizontal_pair {a b : Mirror} {h k : ℝ}
    (first : base a h) (second : base b k) (distinct : h≠k) :
    DistinctSupports a b := by
  apply Or.inr
  obtain ⟨flat,nonzero⟩ := horizontal_tangent second
  have e : b.signedSide a.startPoint= -(h-k)*b.tangent.1 := by
    dsimp [Mirror.signedSide]
    rw [first.1,second.1,flat]
    ring
  rw [e]
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr distinct)) nonzero

private theorem horizontal_incline {a b : Mirror} {h k : ℝ}
    (first : base a h) (second : side b k 0) : DistinctSupports a b := by
  apply Or.inl
  obtain ⟨flat,horiz⟩ := horizontal_tangent first
  obtain ⟨_,vert⟩ := incline_tangent second
  unfold Mirror.sideRate
  rw [flat,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero vert horiz)

private theorem incline_horizontal {a b : Mirror} {k h : ℝ}
    (first : side a k 0) (second : base b h) : DistinctSupports a b := by
  apply Or.inl
  obtain ⟨_,vert⟩ := incline_tangent first
  obtain ⟨flat,horiz⟩ := horizontal_tangent second
  unfold Mirror.sideRate
  rw [flat,zero_mul,sub_zero]
  exact mul_ne_zero horiz vert

private theorem incline_pair {a b : Mirror} {p q : ℝ}
    (first : side a p 0) (second : side b q 0) (distinct : p≠q) :
    DistinctSupports a b := by
  apply Or.inl
  obtain ⟨x,ya⟩ := incline_tangent first
  obtain ⟨w,yb⟩ := incline_tangent second
  have e : a.sideRate b.tangent=(q-p)*a.tangent.2*b.tangent.2 := by
    unfold Mirror.sideRate
    rw [x,w]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr distinct.symm) ya) yb

/-- Distinct indexed mirrors on the four normalized supporting lines
have distinct supports. -/
theorem distinct_layout {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K : ℝ) (levels : H<K) (slopes : p<q)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K) :
    ∀ i j, i≠j → DistinctSupports (ms i) (ms j) := by
  intro i j ne
  rcases complete i with rfl | rfl | rfl | rfl <;>
    rcases complete j with rfl | rfl | rfl | rfl
  all_goals first
  | exact (ne rfl).elim
  | exact horizontal_pair nearLine farLine levels.ne
  | exact horizontal_pair farLine nearLine levels.ne.symm
  | exact horizontal_incline nearLine pLine
  | exact horizontal_incline nearLine qLine
  | exact horizontal_incline farLine pLine
  | exact horizontal_incline farLine qLine
  | exact incline_horizontal pLine nearLine
  | exact incline_horizontal qLine nearLine
  | exact incline_horizontal pLine farLine
  | exact incline_horizontal qLine farLine
  | exact incline_pair pLine qLine slopes.ne
  | exact incline_pair qLine pLine slopes.ne.symm

/-- For four disjoint segments on two distinct horizontal and two distinct
inclined lines, any nonescaping ray has arbitrarily many horizontal hits
from the apex side. Either inclined segment may reflect at the apex. -/
theorem trapped_approaches {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K : ℝ) (near : 0≤H) (order : H<K) (slopes : p<q)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (count : ℕ) (r : Ray) (moving : r.direction≠(0,0)) (trapped : ¬Escapes ms r) :
    ObtuseReturnPressure.Approaches ms H K count r := by
  have supported : ObtuseCornerDrift.Supports ms p q H K := by
    intro i
    rcases complete i with rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inl pLine))
    · exact .inr (.inr (.inr qLine))
    · exact .inl nearLine
    · exact .inr (.inl farLine)
  have different := distinct_layout ms P Q C D p q H K order slopes complete pLine qLine nearLine farLine
  exact ObtuseReturnPressure.trapped_approaches ms p q H K (dot r.direction r.direction)
    near (near.trans order.le) (ObtusePhaseTermination.energy_positive moving)
    supported different disjoint count r rfl trapped

end OMA.S_mo_286155.ObtuseFourReturns

/- ObtuseLeftExit -/

namespace OMA.S_mo_286155.ObtuseLeftExit

open TrapezoidBase ObtuseWedgePhase

/-- A ray entering the widening wedge across its left support above
the far mirror escapes. -/
theorem inward_at_or_above_far {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hK : 0<K) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (high : K≤r.origin.2) (onLeft : sideValue p r.origin=0)
    (inward : 0<sideValue p r.direction) (up : 0≤r.direction.2) : Escapes ms r := by
  have never_horizontal {a : Ray} (altitude : K≤a.origin.2) (rising : 0≤a.direction.2)
      {i : Fin n} {t : ℝ} (hit : Hit a (ms i) t)
      (line : base (ms i) H ∨ base (ms i) K) : False := by
    rcases line with h | h
    · have loc := base_hit h hit
      have up := positive_horizontal_speed h hit rising
      change a.origin.2+t*a.direction.2=H at loc
      linarith only [altitude,levels,loc,mul_pos hit.1 up]
    · have loc := base_hit h hit
      have up := positive_horizontal_speed h hit rising
      change a.origin.2+t*a.direction.2=K at loc
      linarith only [altitude,loc,mul_pos hit.1 up]
  have phase := after_left ms p q H K r (pneg.trans qpos) wide cover (hK.trans_le high) onLeft inward
  cases phase with
  | clear moving clear => exact .free _ moving clear
  | horizontal first line => exact (never_horizontal high up first.1 line).elim
  | @inclined _ _ i t first walls tail =>
    have line : side (ms i) q 0 := by
      rcases walls with pLine | qLine
      · have atP := at_point pLine first.1
        rw [sideValue_advance,onLeft,zero_add] at atP
        exact ((mul_pos first.1.1 inward).ne' atP).elim
      · exact qLine
    have right : sideValue q r.origin<0 := by
      dsimp [sideValue] at onLeft ⊢
      linarith only [onLeft,mul_lt_mul_of_pos_right (pneg.trans qpos) (hK.trans_le high)]
    have atQ := at_point line first.1
    rw [sideValue_advance] at atQ
    have approaches : 0<sideValue q r.direction := by
      by_contra! wrong
      linarith only [atQ,right,mul_nonpos_of_nonneg_of_nonpos first.1.1.le wrong]
    have kick : AcuteCapRates.kick q r.direction.1 r.direction.2<0 := by
      dsimp [sideValue] at approaches
      unfold AcuteCapRates.kick
      exact div_neg_of_neg_of_pos (by linarith only [approaches]) (AcuteCapRates.denom_pos q)
    have newUp : 0<(afterHit r (ms i) t).direction.2 := by
      have v := AcuteCapRates.reflection line r.direction.1 r.direction.2
      rw [Prod.eta] at v
      change 0<(reflected (ms i) r.direction).2
      rw [v]
      dsimp [AcuteCapRates.turn]
      linarith only [up,mul_neg_of_pos_of_neg qpos kick]
    have newHigh : K≤(afterHit r (ms i) t).origin.2 := by
      change K≤r.origin.2+t*r.direction.2
      linarith only [high,mul_nonneg first.1.1.le up]
    refine .bounce r i t first.1 first.2 ?_
    cases tail with
    | clear move empty => exact .free _ move empty
    | horizontal next straight => exact (never_horizontal newHigh newUp.le next.1 straight).elim

theorem inward_above_far {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hK : 0<K) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (high : K<r.origin.2) (onLeft : sideValue p r.origin=0)
    (inward : 0<sideValue p r.direction) (up : 0≤r.direction.2) : Escapes ms r :=
  inward_at_or_above_far ms p q H K r pneg qpos wide hK levels cover high.le onLeft inward up

/-- A far-mirror reflection on the left exterior with upward velocity. -/
def FarRise (p K : ℝ) (r : Ray) : Prop :=
  r.origin.2=K ∧ sideValue p r.origin<0 ∧ 0<r.direction.2

/-- An outward ray on the left can remain trapped only by reflecting
off the far horizontal mirror from above. -/
theorem outward_requires_far {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (hH : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (onLeft : sideValue p r.origin≤0)
    (outward : sideValue p r.direction<0) (trapped : ¬Escapes ms r) :
    ∃ i t, First ms r i t ∧ base (ms i) K ∧ K<r.origin.2 ∧
      FarRise p K (afterHit r (ms i) t) ∧ ¬Escapes ms (afterHit r (ms i) t) := by
  have moving : r.direction≠(0,0) := by
    intro zero
    simp [sideValue,zero] at outward
  have remains {t : ℝ} (time : 0<t) : sideValue p (advance r.origin r.direction t)<0 := by
    rw [sideValue_advance]
    linarith only [onLeft,mul_neg_of_pos_of_neg time outward]
  have require {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t) : base (ms i) K := by
    have exterior := remains hit.1
    rcases cover i with h | h | h | h
    · have y := base_hit h hit
      have x := nearInside i h _ hit.2.1
      dsimp [sideValue] at exterior
      rw [y] at exterior
      linarith only [exterior,x]
    · exact h
    · have zero := at_point h hit
      exact (exterior.ne zero).elim
    · have height := rightAbove i h _ hit.2.1
      have x := side_hit h hit
      dsimp [sideValue] at exterior
      nlinarith only [exterior,x,mul_lt_mul_of_pos_right (pneg.trans qpos) height]
  rcases next_contact ms r with ⟨i,t,first⟩ | empty
  · let z := advance r.origin r.direction t
    let a := afterHit r (ms i) t
    have hit := first.1
    have line := require hit
    have loc : z.2=K := base_hit line hit
    have stays := remains hit.1
    have transform := reflected_base line r.direction.1 r.direction.2
    rw [Prod.eta] at transform
    have tail : ¬Escapes ms a := fun escape => trapped (.bounce r i t hit first.2 escape)
    have down : r.direction.2<0 := by
      by_contra! notDown
      have up := positive_horizontal_speed line hit notDown
      have bias : -p*r.direction.2 < -r.direction.1 := by
        dsimp [sideValue] at outward
        nlinarith only [outward]
      have zLeft : z.1≤p*z.2 := (sub_neg.mp stays).le
      have bx : z.1<0 := by rw [loc] at zLeft; exact zLeft.trans_lt (mul_neg_of_neg_of_pos pneg (hH.trans levels))
      apply tail
      change Escapes ms ⟨z,reflected (ms i) r.direction⟩
      rw [transform]
      exact ObtuseCornerDrift.escape ms p q H K (-r.direction.1) r.direction.2 pneg qpos hH
        levels up bias cover z _ ⟨bx,zLeft,.inr (.inl loc),by rw [neg_neg],⟨le_rfl,by linarith only [up]⟩⟩
    have high : K<r.origin.2 := by
      change r.origin.2+t*r.direction.2=K at loc
      linarith only [loc,mul_neg_of_pos_of_neg hit.1 down]
    have rise : 0<a.direction.2 := by
      change 0<(reflected (ms i) r.direction).2
      rw [transform]
      exact neg_pos.mpr down
    exact ⟨i,t,first,line,high,⟨base_hit line hit,stays,rise⟩,tail⟩
  · exact (trapped (.free r moving empty)).elim

/-- After a far reflection in the left exterior, a trapped ray must
hit the left inclined mirror above the far level. Passing inward instead
would put it in the widening wedge above both horizontal mirrors. -/
theorem far_rise_requires_left {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hK : 0<K) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (rising : FarRise p K r) (trapped : ¬Escapes ms r) :
    ∃ i t, First ms r i t ∧ side (ms i) p 0 ∧ K<(afterHit r (ms i) t).origin.2 ∧
      sideValue p (afterHit r (ms i) t).origin=0 ∧ sideValue p (afterHit r (ms i) t).direction<0 ∧
      ¬Escapes ms (afterHit r (ms i) t) := by
  obtain ⟨atK,left,up⟩ := rising
  rcases next_contact ms r with ⟨i,t,first⟩ | empty
  · have hit := first.1
    have high : K<(advance r.origin r.direction t).2 := by
      dsimp [advance]
      linarith only [atK,mul_pos hit.1 up]
    have pMirror : side (ms i) p 0 := by
      rcases cover i with h | h | h | h
      · have loc := base_hit h hit
        linarith only [loc,levels,high]
      · exact (high.ne' (base_hit h hit)).elim
      · exact h
      · exfalso
        have qLoc := side_hit h hit
        have wasLeft := sideValue_advance p r.origin r.direction t
        have endsInside : 0<sideValue p (advance r.origin r.direction t) := by
          dsimp [sideValue]
          nlinarith only [qLoc,mul_lt_mul_of_pos_right (pneg.trans qpos) (hK.trans high)]
        have progress : 0<sideValue p r.direction := by
          by_contra! wrong
          linarith only [endsInside,wasLeft,left,mul_nonpos_of_nonneg_of_nonpos hit.1.le wrong]
        let s := -sideValue p r.origin / sideValue p r.direction
        have sPos : 0<s := div_pos (neg_pos.mpr left) progress
        have before : s<t := (div_lt_iff₀ progress).mpr (by linarith only [endsInside,wasLeft])
        let z := advance r.origin r.direction s
        have atP : sideValue p z=0 := by
          have rel : s*sideValue p r.direction= -sideValue p r.origin := div_mul_cancel₀ _ progress.ne'
          rw [sideValue_advance]
          linarith only [rel]
        have clear : ∀ j u, u≤s → ¬Hit r (ms j) u := fun j u hu => first.2 j u (hu.trans_lt before)
        apply trapped
        apply ObtuseCornerEscape.extend ms r.origin r.direction s sPos.le clear
        apply inward_above_far ms p q H K ⟨z,r.direction⟩ pneg qpos wide hK levels cover _ atP progress up.le
        dsimp [z,advance]
        linarith only [atK,mul_pos sPos up]
    have on := at_point pMirror hit
    have comesIn : 0<sideValue p r.direction := by
      have v := on
      rw [sideValue_advance] at v
      by_contra! wrong
      linarith only [v,left,mul_nonpos_of_nonneg_of_nonpos hit.1.le wrong]
    have leaves : sideValue p (afterHit r (ms i) t).direction<0 := by
      change sideValue p (reflected (ms i) r.direction)<0
      rw [own_turn pMirror]
      exact neg_neg_of_pos comesIn
    exact ⟨i,t,first,pMirror,high,on,leaves,fun tail => trapped (.bounce _ _ _ hit first.2 tail)⟩
  · exact (trapped (.free r (fun eq => up.ne' (congrArg Prod.snd eq)) empty)).elim

private noncomputable def cornerProjection (p K : ℝ) (r : Ray) : ℝ :=
  dot (r.origin.1-p*K,r.origin.2-K) r.direction

private theorem before_reflection {p K E t : ℝ} {r : Ray}
    (energy : dot r.direction r.direction=E) :
    dot ((advance r.origin r.direction t).1-p*K,(advance r.origin r.direction t).2-K) r.direction =
      cornerProjection p K r+t*E := by
  rw [←energy]
  dsimp [dot,advance,cornerProjection]
  ring

private theorem progress_at_left {m : Mirror} {p K E t : ℝ} {r : Ray}
    (line : side m p 0) (hit : Hit r m t) (energy : dot r.direction r.direction=E) :
    cornerProjection p K (afterHit r m t)=cornerProjection p K r+t*E := by
  let z := advance r.origin r.direction t
  let w : Point := (z.1-p*K,z.2-K)
  have eq := at_point line hit
  have shifted : sideValue p w=0 := by
    dsimp [sideValue,w] at *
    nlinarith only [eq]
  have preserve := (ObtusePhaseTermination.radial_reflection line r.direction w shifted).1
  change dot w (reflected m r.direction)=cornerProjection p K r+t*E
  rw [preserve]
  exact before_reflection energy

private theorem progress_at_far {m : Mirror} {p K E t : ℝ} {r : Ray}
    (line : base m K) (hit : Hit r m t) (energy : dot r.direction r.direction=E) :
    cornerProjection p K (afterHit r m t)=cornerProjection p K r+t*E := by
  let z := advance r.origin r.direction t
  have location : z.2=K := base_hit line hit
  have reflectedV := reflected_base line r.direction.1 r.direction.2
  rw [Prod.eta] at reflectedV
  change dot (z.1-p*K,z.2-K) (reflected m r.direction)=_
  rw [reflectedV]
  have grow := before_reflection (p := p) (K := K) (t := t) energy
  change dot (z.1-p*K,z.2-K) r.direction=_ at grow
  rw [location,sub_self] at grow ⊢
  simpa only [dot,zero_mul,add_zero] using grow

/-- A ray that moves out through the left support, or starts already
outside moving farther away from it, escapes. This holds at every height. -/
theorem outward_escapes {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hH : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (onLeft : sideValue p r.origin≤0) (outward : sideValue p r.direction<0) : Escapes ms r := by
  by_contra trapped
  have hK := hH.trans levels
  let E := dot r.direction r.direction
  have moving : r.direction≠(0,0) := by
    intro zero
    simp [sideValue,zero] at outward
  have energy : 0<E := ObtusePhaseTermination.energy_positive moving
  obtain ⟨δ,δpos,gap⟩ := MirrorSeparation.finite ms distinct disjoint
  obtain ⟨R,Rpos,box⟩ := UnboundedCell.mirror_box ms (p*K,K)
  let C := 2*R*(1+E)
  let dt := δ/(2*(1+E))
  let step := dt*E
  have dtPos : 0<dt := div_pos δpos (show 0<2*(1+E) by linarith only [energy])
  have stepPos : 0<step := mul_pos dtPos energy
  have upper {a : Ray} {i : Fin n} (here : a.origin ∈ (ms i).reflectingSegment)
      (kept : dot a.direction a.direction=E) : cornerProjection p K a≤C := by
    have ⟨x,y⟩ := box i a.origin here
    have ⟨vx,vy⟩ := ObtusePhaseTermination.speed_bound kept
    change |a.origin.1-p*K|≤R at x
    change |a.origin.2-K|≤R at y
    have bx := mul_le_mul x vx (abs_nonneg _) Rpos
    have by' := mul_le_mul y vy (abs_nonneg _) Rpos
    rw [←abs_mul,abs_le] at bx by'
    dsimp [cornerProjection,dot,C]
    linarith only [bx.2,by'.2]
  have induction_step (N : ℕ) (a : Ray) (rise : FarRise p K a)
      (still : ¬Escapes ms a) (kept : dot a.direction a.direction=E)
      (atMirror : ∃ i, a.origin ∈ (ms i).reflectingSegment)
      (budget : C<cornerProjection p K a+(N:ℝ)*step) : False := by
    induction N generalizing a with
    | zero =>
      obtain ⟨i,here⟩ := atMirror
      have enough := upper here kept
      simp at budget
      linarith only [budget,enough]
    | succ N ih =>
      obtain ⟨i,t,firstP,lineP,_,onP,leave,stillP⟩ :=
        far_rise_requires_left ms p q H K a pneg qpos wide hK levels cover rise still
      let b := afterHit a (ms i) t
      obtain ⟨j,s,firstK,lineK,_,back,stillK⟩ := outward_requires_far ms p q H K b
        pneg qpos hH levels cover nearInside rightAbove onP.le leave stillP
      obtain ⟨prev,here⟩ := atMirror
      have enough := ObtuseReturnPressure.flight_lower_bound ms energy gap here firstP.1 kept
      have keptP : dot b.direction b.direction=E :=
        (ObtuseReturnPressure.conserve_motion (ms i) a.direction).trans kept
      have keptK : dot (afterHit b (ms j) s).direction (afterHit b (ms j) s).direction=E :=
        (ObtuseReturnPressure.conserve_motion (ms j) b.direction).trans keptP
      have addP := progress_at_left (K := K) lineP firstP.1 kept
      have addK := progress_at_far (p := p) lineK firstK.1 keptP
      have gain : step≤t*E := mul_le_mul_of_nonneg_right enough energy.le
      rw [Nat.cast_succ] at budget
      apply ih (afterHit b (ms j) s) back stillK keptK ⟨j,firstK.1.2.1⟩
      change cornerProjection p K b=cornerProjection p K a+t*E at addP
      rw [addK,addP]
      nlinarith only [gain,budget,mul_pos firstK.1.1 energy]
  obtain ⟨i,t,first,line,_,rise,tail⟩ := outward_requires_far ms p q H K r pneg qpos hH levels
    cover nearInside rightAbove onLeft outward trapped
  let a := afterHit r (ms i) t
  have kept : dot a.direction a.direction=E := ObtuseReturnPressure.conserve_motion (ms i) r.direction
  obtain ⟨N,large⟩ := exists_nat_gt ((C-cornerProjection p K a)/step)
  have enough := (div_lt_iff₀ stepPos).mp large
  exact induction_step N a rise tail kept ⟨i,first.1.2.1⟩ (by linarith only [enough])

/-- A reflection from the outer side of the left inclined mirror
cannot appear in a trapped first-hit trajectory. -/
theorem left_outer_reflection_escapes {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hH : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {r : Ray} {i : Fin n} {t : ℝ} (first : First ms r i t)
    (line : side (ms i) p 0) (fromLeft : sideValue p r.origin<0) : Escapes ms r := by
  have point := at_point line first.1
  have arrives : 0<sideValue p r.direction := by
    have rel := point
    rw [sideValue_advance] at rel
    by_contra! wrong
    linarith only [rel,fromLeft,mul_nonpos_of_nonneg_of_nonpos first.1.1.le wrong]
  have leaves : sideValue p (afterHit r (ms i) t).direction<0 := by
    change sideValue p (reflected (ms i) r.direction)<0
    rw [own_turn line]
    exact neg_neg_of_pos arrives
  exact .bounce r i t first.1 first.2 (outward_escapes ms p q H K _ pneg qpos wide hH levels cover
    nearInside rightAbove distinct disjoint point.le leaves)

/-- A trapped ray starting in the closed right half-plane of the left
support stays in that half-plane until its next hit. -/
theorem trapped_stays_right {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hH : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (r : Ray) (t : ℝ) (t0 : 0≤t) (start : 0≤sideValue p r.origin)
    (clearPrefix : ∀ i s, s<t → ¬Hit r (ms i) s) (trapped : ¬Escapes ms r) :
    0≤sideValue p (advance r.origin r.direction t) := by
  by_contra! far
  rw [sideValue_advance] at far
  have rate : sideValue p r.direction<0 := by
    by_contra! wrong
    linarith only [far,start,mul_nonneg t0 wrong]
  let s := sideValue p r.origin/(-sideValue p r.direction)
  have den : 0< -sideValue p r.direction := neg_pos.mpr rate
  have s0 : 0≤s := div_nonneg start den.le
  have before : s<t := (div_lt_iff₀ den).mpr (by linarith only [far])
  have ap : sideValue p (advance r.origin r.direction s)=0 := by
    have rel : s*(-sideValue p r.direction)=sideValue p r.origin := div_mul_cancel₀ _ den.ne'
    rw [sideValue_advance]
    linarith only [rel]
  apply trapped
  apply ObtuseCornerEscape.extend ms r.origin r.direction s s0 (fun i u hu => clearPrefix i u (hu.trans_lt before))
  exact outward_escapes ms p q H K ⟨advance r.origin r.direction s,r.direction⟩ pneg qpos wide hH levels
    cover nearInside rightAbove distinct disjoint ap.le rate

/-- With no inside contact on the right tilted mirror, a hit from the
trapped half-plane cannot decrease the horizontal velocity. -/
theorem horizontal_nondecrease_except_right {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (cover : ObtuseCornerDrift.Supports ms p q H K) {r : Ray} {i : Fin n} {t : ℝ}
    (start : 0≤sideValue p r.origin) (hit : Hit r (ms i) t)
    (outsideRight : ¬(side (ms i) q 0 ∧ sideValue q r.origin<0)) :
    r.direction.1≤(afterHit r (ms i) t).direction.1 := by
  have same {h : ℝ} (line : base (ms i) h) : r.direction.1≤(afterHit r (ms i) t).direction.1 := by
    have turn := reflected_base line r.direction.1 r.direction.2
    rw [Prod.eta] at turn
    change r.direction.1≤(reflected (ms i) r.direction).1
    rw [turn]
  rcases cover i with h | h | h | h
  · exact same h
  · exact same h
  · exact ObtuseReturnPressure.horizontal_nondecrease h start hit
  · exact ObtuseReturnPressure.horizontal_nondecrease h
      (le_of_not_gt (fun bad => outsideRight ⟨h,bad⟩)) hit

/-- First-hit continuation preserves trapping and the left half-plane
constraint. -/
theorem trapped_starts_right {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hH : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (start : 0≤sideValue p (r 0).origin) (trapped : ¬Escapes ms (r 0)) :
    ∀ k, 0≤sideValue p (r k).origin ∧ ¬Escapes ms (r k) := by
  have preserved (k : ℕ) : 0≤sideValue p (r k).origin ∧ ¬Escapes ms (r k) := by
    induction k with
    | zero => exact ⟨start,trapped⟩
    | succ k ih =>
      obtain ⟨first,after⟩ := steps k
      rw [after]
      refine ⟨?_,fun tail => ih.2 (.bounce _ _ _ first.1 first.2 tail)⟩
      exact trapped_stays_right ms p q H K pneg qpos wide hH levels cover nearInside rightAbove distinct disjoint
        _ _ first.1.1.le ih.1 first.2 ih.2
  exact preserved

/-- An infinite trapped itinerary that travels in both horizontal
directions arbitrarily late must hit the right tilted mirror from the
inside arbitrarily late. -/
theorem late_right_inside_hits {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hH : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (start : 0≤sideValue p (r 0).origin) (trapped : ¬Escapes ms (r 0))
    (turns : ∀ N, (∃ j≥N, 0<(r j).direction.1) ∧ (∃ j≥N, (r j).direction.1<0)) :
    ∀ N, ∃ j≥N, side (ms (i j)) q 0 ∧ sideValue q (r j).origin<0 := by
  have preserved := trapped_starts_right ms p q H K pneg qpos wide hH levels cover nearInside
    rightAbove distinct disjoint r i t steps start trapped
  intro N
  by_contra excluded
  have absent (j : ℕ) (later : N≤j) : ¬(side (ms (i j)) q 0 ∧ sideValue q (r j).origin<0) :=
    fun hit => excluded ⟨j,later,hit⟩
  have mono : Monotone (fun k : ℕ => (r (N+k)).direction.1) := by
    apply monotone_nat_of_le_succ
    intro k
    change (r (N+k)).direction.1≤(r ((N+k)+1)).direction.1
    rw [(steps (N+k)).2]
    exact horizontal_nondecrease_except_right ms p q H K cover (preserved (N+k)).1 (steps (N+k)).1.1
      (absent (N+k) (Nat.le_add_right _ _))
  obtain ⟨j,jN,positive⟩ := (turns N).1
  obtain ⟨k,kj,negative⟩ := (turns j).2
  have confirmed := mono (show j-N≤k-N by omega)
  change (r (N+(j-N))).direction.1≤(r (N+(k-N))).direction.1 at confirmed
  rw [show N+(j-N)=j by omega,show N+(k-N)=k by omega] at confirmed
  exact (positive.trans_le confirmed).not_ge negative.le

/-- In every launch arc from the trapped half-plane, there is an
escaping direction or an infinite nonrepeating itinerary with arbitrarily
late inside hits on the right tilted mirror. -/
theorem escapes_or_right_inside_hits {n : ℕ} (ms : Fin n → Mirror) (source : Point)
    (p q H K horizontal lo hi : ℝ) (axis : horizontal≠0) (interval : lo<hi)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hH : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (start : 0≤sideValue p source) :
    ∃ x : ℝ, lo<x ∧ x<hi ∧ (Escapes ms ⟨source,(horizontal,x)⟩ ∨
      (¬MirrorWordAvoidance.EventuallyRepeats ms ⟨source,(horizontal,x)⟩ ∧
        ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨source,(horizontal,x)⟩ ∧
          (∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) ∧
          ∀ N, ∃ k≥N, side (ms (i k)) q 0 ∧ sideValue q (r k).origin<0)) := by
  obtain ⟨x,above,below,choice⟩ := MirrorHorizontalTurns.escapes_or_aperiodic_turns ms source
    p q H K horizontal lo hi axis interval pneg.ne qpos.ne' cover distinct disjoint
  refine ⟨x,above,below,?_⟩
  by_cases clear : Escapes ms ⟨source,(horizontal,x)⟩
  · exact .inl clear
  · rcases choice with exits | ⟨repeats,r,i,t,atOrigin,steps,_,signs⟩
    · exact (clear exits).elim
    · have inPlane : 0≤sideValue p (r 0).origin := by rw [atOrigin]; exact start
      have trapped : ¬Escapes ms (r 0) := by rw [atOrigin]; exact clear
      exact .inr ⟨repeats,r,i,t,atOrigin,steps,
        late_right_inside_hits ms p q H K pneg qpos wide hH levels cover nearInside rightAbove distinct disjoint
          r i t steps inPlane trapped (fun N => ⟨(signs N).2,(signs N).1⟩)⟩

/-- Mirror placement forced by a hypothetical trap in the normalized
case with the apex covered by the left mirror. -/
theorem forced_layout_full {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (height : 0<y) (below : y<H) (levels : H<K)
    (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    ObtuseCornerDrift.Supports ms p q H K ∧
    (∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j)) ∧
    (∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1 ∧ z.1<q*H) ∧
    (∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2) ∧
    (∀ i, side (ms i) q 0 → i=Q) := by
  have slopes := (pneg.trans qpos).ne
  have pq : P≠Q := by
    intro eq
    subst Q
    exact ObtuseCornerReduction.slopes_distinct pLine qLine slopes
  have pc : P≠C := by
    intro eq
    subst C
    exact ObtuseCornerReduction.side_not_base pLine nearLine
  have qc : Q≠C := by
    intro eq
    subst C
    exact ObtuseCornerReduction.side_not_base qLine nearLine
  obtain ⟨leftContacts,rightContacts⟩ := ObtuseCornerReduction.necessary ms P Q C D p q H K x y
    pneg qpos height below levels left right wide complete pLine qLine nearLine farLine trapped
  have nearShape := ObtuseCornerReduction.near_inside pneg qpos height below levels left right
    nearLine (disjoint P C pc) (disjoint Q C qc) leftContacts rightContacts
  have nearInside (i : Fin n) (line : base (ms i) H) (z : Point)
      (mem : z ∈ (ms i).reflectingSegment) : p*H<z.1 ∧ z.1<q*H := by
    rcases complete i with rfl | rfl | rfl | rfl
    · exact (ObtuseCornerReduction.side_not_base pLine line).elim
    · exact (ObtuseCornerReduction.side_not_base qLine line).elim
    · exact nearShape z (MirrorSeparation.reflecting_closed mem)
    · exact (levels.ne (line.1.symm.trans farLine.1)).elim
  have rightIndex (i : Fin n) (line : side (ms i) q 0) : i=Q := by
    rcases complete i with rfl | rfl | rfl | rfl
    · exact (ObtuseCornerReduction.slopes_distinct pLine line slopes).elim
    · rfl
    · exact (ObtuseCornerReduction.side_not_base line nearLine).elim
    · exact (ObtuseCornerReduction.side_not_base line farLine).elim
  have rightShape := ObtuseFarDescent.positive_from_apex qLine (MirrorSeparation.reflecting_closed apex)
    (disjoint P Q pq) (height.trans below) (MirrorSeparation.reflecting_closed rightContacts.1)
  have rightAbove (i : Fin n) (line : side (ms i) q 0) (z : Point)
      (mem : z ∈ (ms i).reflectingSegment) : 0<z.2 := by
    obtain rfl := rightIndex i line
    exact rightShape z (MirrorSeparation.reflecting_closed mem)
  have cover : ObtuseCornerDrift.Supports ms p q H K := by
    intro i
    rcases complete i with rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inl pLine))
    · exact .inr (.inr (.inr qLine))
    · exact .inl nearLine
    · exact .inr (.inl farLine)
  have different := ObtuseFourReturns.distinct_layout ms P Q C D p q H K levels (pneg.trans qpos)
    complete pLine qLine nearLine farLine
  exact ⟨cover,different,nearInside,rightAbove,rightIndex⟩

theorem forced_layout {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (height : 0<y) (below : y<H) (levels : H<K)
    (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    ObtuseCornerDrift.Supports ms p q H K ∧
    (∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j)) ∧
    (∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1) ∧
    (∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2) ∧
    (∀ i, side (ms i) q 0 → i=Q) := by
  obtain ⟨cover,different,nearFull,rightAbove,index⟩ := forced_layout_full ms P Q C D p q H K x y
    pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  exact ⟨cover,different,fun i h z mem => (nearFull i h z mem).1,rightAbove,index⟩

/-- For the original normalized four-mirror case, trapping every launch
forces an infinite nonrepeating sequence of inside hits on the right
mirror in every open launch arc. -/
theorem every_arc_recurs_on_right {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y horizontal lo hi : ℝ) (axis : horizontal≠0) (interval : lo<hi)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (height : 0<y) (below : y<H) (levels : H<K)
    (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    ∃ u : ℝ, lo<u ∧ u<hi ∧ ¬MirrorWordAvoidance.EventuallyRepeats ms ⟨(x,y),(horizontal,u)⟩ ∧
      ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨(x,y),(horizontal,u)⟩ ∧
        (∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) ∧
        ∀ N, ∃ k≥N, i k=Q ∧ sideValue q (r k).origin<0 := by
  obtain ⟨cover,different,nearInside,rightAbove,rightIndex⟩ := forced_layout ms P Q C D p q H K x y
    pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  obtain ⟨u,uLo,uHi,alternative⟩ := escapes_or_right_inside_hits ms (x,y) p q H K horizontal lo hi
    axis interval pneg qpos wide (height.trans below) levels cover nearInside rightAbove different disjoint
    (sub_pos.mpr left).le
  rcases alternative with exits | ⟨noRepeat,r,i,t,origin,steps,recurs⟩
  · exact (trapped ⟨(horizontal,u),fun eq => axis (congrArg Prod.fst eq),exits⟩).elim
  · refine ⟨u,uLo,uHi,noRepeat,r,i,t,origin,steps,?_⟩
    intro N
    obtain ⟨k,later,line,fromInside⟩ := recurs N
    exact ⟨k,later,rightIndex (i k) line,fromInside⟩

end OMA.S_mo_286155.ObtuseLeftExit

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

theorem interior_lower {m : Mirror} {ℓ : ℝ} (bound : LowerEndpoint m ℓ)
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

theorem base_transverse {m : Mirror} {h : ℝ} {v : Point}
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

/- ObtuseUpperInterior -/

namespace OMA.S_mo_286155.ObtuseUpperInterior

open TrapezoidBase ObtuseWedgePhase
open ObtuseCornerReduction (flip flip_point flip_vector flip_line flip_base)

/-- The widening escape criterion on the right boundary, including
the far level itself. -/
theorem inward_right_at_or_above_far {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hK : 0<K) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (high : K≤r.origin.2) (onRight : sideValue q r.origin=0)
    (inward : sideValue q r.direction<0) (up : 0≤r.direction.2) : Escapes ms r := by
  have mapped : ObtuseCornerDrift.Supports (fun i => flip.mirror (ms i)) (-q) (-p) H K := by
    intro i
    rcases cover i with a | a | a | a
    · exact .inl (flip_base a)
    · exact .inr (.inl (flip_base a))
    · exact .inr (.inr (.inr (flip_line a)))
    · exact .inr (.inr (.inl (flip_line a)))
  apply (MirrorFrame.map_escapes_iff flip ms r).mp
  apply ObtuseLeftExit.inward_at_or_above_far _ (-q) (-p) H K (flip.ray r)
    (neg_neg_of_pos qpos) (neg_pos.mpr pneg) (by nlinarith only [wide]) hK levels mapped
  · change K≤(flip.point r.origin).2
    rwa [flip_point]
  · change sideValue (-q) (flip.point r.origin)=0
    rw [flip_point]
    dsimp [sideValue] at onRight ⊢
    linarith only [onRight]
  · change 0<sideValue (-q) (flip.vector r.direction)
    rw [flip_vector]
    dsimp [sideValue] at inward ⊢
    linarith only [inward]
  · change 0≤(flip.vector r.direction).2
    rwa [flip_vector]

theorem rate_ne_of_hit {m : Mirror} {k t : ℝ} {r : Ray}
    (line : side m k 0) (hit : Hit r m t) : sideValue k r.direction≠0 := by
  intro parallel
  have tangent : m.tangent.1=k*m.tangent.2 := by
    dsimp [Mirror.tangent]
    rw [line.1,line.2]
    ring
  apply hit.2.2
  rw [tangent]
  dsimp [sideValue] at parallel
  have scaled := congrArg (fun x : ℝ => x*m.tangent.2) parallel
  nlinarith only [scaled]

private theorem ascending_away_left {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hK : 0<K) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    {r : Ray} {i : Fin n} {t : ℝ} (first : First ms r i t) (line : side (ms i) p 0)
    (left : 0≤sideValue p r.origin) (high : K≤(advance r.origin r.direction t).2)
    (up : 0≤r.direction.2) : Escapes ms r := by
  have hit := first.1
  have position := at_point line hit
  have approach := position
  rw [sideValue_advance] at approach
  have neg : sideValue p r.direction<0 := by
    apply lt_of_le_of_ne _ (rate_ne_of_hit line hit)
    by_contra! plus
    linarith only [approach,left,mul_pos hit.1 plus]
  let after := afterHit r (ms i) t
  have newIn : 0<sideValue p after.direction := by
    change 0<sideValue p (reflected (ms i) r.direction)
    rw [own_turn line]
    exact neg_pos.mpr neg
  have ascends : 0<after.direction.2 := by
    have turn := AcuteCapRates.reflection line r.direction.1 r.direction.2
    rw [Prod.eta] at turn
    change 0<(reflected (ms i) r.direction).2
    rw [turn]
    have kick : 0<AcuteCapRates.kick p r.direction.1 r.direction.2 := by
      unfold AcuteCapRates.kick
      dsimp [sideValue] at neg
      exact div_pos (by linarith only [neg]) (AcuteCapRates.denom_pos p)
    dsimp [AcuteCapRates.turn]
    linarith only [up,mul_neg_of_neg_of_pos pneg kick]
  exact .bounce r i t hit first.2 (ObtuseLeftExit.inward_at_or_above_far ms p q H K after
    pneg qpos wide hK levels cover high position newIn ascends.le)

private theorem ascending_away_right {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hK : 0<K) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    {r : Ray} {i : Fin n} {t : ℝ} (first : First ms r i t) (line : side (ms i) q 0)
    (inside : sideValue q r.origin<0) (high : K≤(advance r.origin r.direction t).2)
    (up : 0≤r.direction.2) : Escapes ms r := by
  have hit := first.1
  have position := at_point line hit
  have approach := position
  rw [sideValue_advance] at approach
  have pos : 0<sideValue q r.direction := by
    by_contra! bad
    linarith only [inside,approach,mul_nonpos_of_nonneg_of_nonpos hit.1.le bad]
  let after := afterHit r (ms i) t
  have newIn : sideValue q after.direction<0 := by
    change sideValue q (reflected (ms i) r.direction)<0
    rw [own_turn line]
    exact neg_neg_of_pos pos
  have ascends : 0<after.direction.2 := by
    have turn := AcuteCapRates.reflection line r.direction.1 r.direction.2
    rw [Prod.eta] at turn
    change 0<(reflected (ms i) r.direction).2
    rw [turn]
    have kick : AcuteCapRates.kick q r.direction.1 r.direction.2<0 := by
      unfold AcuteCapRates.kick
      dsimp [sideValue] at pos
      exact div_neg_of_neg_of_pos (by linarith only [pos]) (AcuteCapRates.denom_pos q)
    dsimp [AcuteCapRates.turn]
    linarith only [up,mul_neg_of_pos_of_neg qpos kick]
  exact .bounce r i t hit first.2 (inward_right_at_or_above_far ms p q H K after
    pneg qpos wide hK levels cover high position newIn ascends.le)

/-- A reflection strictly above the far level leaves the ray on the
right support and heading toward its exterior. -/
def HighState (q K : ℝ) (r : Ray) : Prop :=
  K<r.origin.2 → sideValue q r.origin=0 ∧ 0<sideValue q r.direction

/-- A trapped high hit on the left support or the inside of the right
support is impossible, and an exterior right hit preserves the high-state
condition for the next flight. -/
theorem high_contact_rules {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hK : 0<K) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    {r : Ray} {i : Fin n} {t : ℝ} (first : First ms r i t)
    (trapped : ¬Escapes ms r) (left : 0≤sideValue p r.origin) (exterior : HighState q K r) :
    (side (ms i) p 0 → (advance r.origin r.direction t).2<K) ∧
    (side (ms i) q 0 → sideValue q r.origin<0 → (advance r.origin r.direction t).2<K) ∧
    HighState q K (afterHit r (ms i) t) := by
  let z := advance r.origin r.direction t
  have high_rules (h : K≤z.2) : ¬side (ms i) p 0 ∧ (side (ms i) q 0 → 0<sideValue q r.origin) := by
    by_cases startsHigh : K<r.origin.2
    · obtain ⟨on,away⟩ := exterior startsHigh
      have right : 0<sideValue q z := by
        dsimp only [z]
        rw [sideValue_advance,on,zero_add]
        exact mul_pos first.1.1 away
      constructor
      · intro line
        have pos := side_hit line first.1
        dsimp [sideValue,z] at right
        have order := mul_lt_mul_of_pos_right (pneg.trans qpos) (hK.trans_le h)
        linarith only [pos,order,right]
      · intro line
        exact (right.ne' (at_point line first.1)).elim
    · have canRise : 0≤r.direction.2 := by
        change K≤r.origin.2+t*r.direction.2 at h
        by_contra! down
        linarith only [h,le_of_not_gt startsHigh,mul_neg_of_pos_of_neg first.1.1 down]
      constructor
      · intro line
        exact trapped (ascending_away_left ms p q H K pneg qpos wide hK levels cover first line left h canRise)
      · intro line
        have loc := at_point line first.1
        rw [sideValue_advance] at loc
        by_contra! notExternal
        have notInternal : ¬sideValue q r.origin<0 := fun inside =>
          trapped (ascending_away_right ms p q H K pneg qpos wide hK levels cover first line inside h canRise)
        have originZero := le_antisymm notExternal (le_of_not_gt notInternal)
        rw [originZero,zero_add] at loc
        exact mul_ne_zero first.1.1.ne' (rate_ne_of_hit line first.1) loc
  refine ⟨fun line => lt_of_not_ge (fun h => (high_rules h).1 line),
    fun line inside => lt_of_not_ge (fun h => (inside.not_ge ((high_rules h).2 line).le)),?_⟩
  intro rises
  change K<z.2 at rises
  have line : side (ms i) q 0 := by
    rcases cover i with h | h | h | h
    · have loc := base_hit h first.1
      linarith only [loc,levels,rises]
    · exact (rises.ne' (base_hit h first.1)).elim
    · exact ((high_rules rises.le).1 h).elim
    · exact h
  have sideQ := at_point line first.1
  have relation := sideQ
  rw [sideValue_advance] at relation
  have fromOutside := (high_rules rises.le).2 line
  have approaching : sideValue q r.direction<0 := by
    by_contra! outward
    linarith only [relation,fromOutside,mul_nonneg first.1.1.le outward]
  refine ⟨sideQ,?_⟩
  change 0<sideValue q (reflected (ms i) r.direction)
  rw [own_turn line]
  exact neg_pos.mpr approaching

/-- The part of any physical flight strictly above the far level stays
on the exterior side of the right support in a trapped trajectory. -/
theorem flight_above_stays_outside {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hH : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (r : Ray) (t : ℝ) (t0 : 0≤t) (left : 0≤sideValue p r.origin)
    (exterior : HighState q K r) (trapped : ¬Escapes ms r)
    (clear : ∀ i u, u≤t → ¬Hit r (ms i) u) (above : K<(advance r.origin r.direction t).2) :
    0≤sideValue q (advance r.origin r.direction t) := by
  let z := advance r.origin r.direction t
  by_cases startsHigh : K<r.origin.2
  · obtain ⟨on,away⟩ := exterior startsHigh
    rw [sideValue_advance,on,zero_add]
    exact mul_nonneg t0 away.le
  · by_contra! inside
    have up : 0<r.direction.2 := by
      change K<r.origin.2+t*r.direction.2 at above
      by_contra! down
      linarith only [above,le_of_not_gt startsHigh,mul_nonpos_of_nonneg_of_nonpos t0 down]
    have onLeft : 0≤sideValue p z :=
      ObtuseLeftExit.trapped_stays_right ms p q H K pneg qpos wide hH levels cover nearInside rightAbove
        distinct disjoint r t t0 left (fun i u early => clear i u early.le) trapped
    apply trapped
    apply ObtuseCornerEscape.extend ms r.origin r.direction t t0 clear
    change Escapes ms ⟨z,r.direction⟩
    rcases lt_or_eq_of_le onLeft with past | on
    · exact escape_beyond ms p q H K ⟨z,r.direction⟩ pneg qpos wide cover ((hH.trans levels).trans above)
        past inside up.le (fun stop => up.ne' (congrArg Prod.snd stop)) (levels.le.trans above.le) above.le
    · have point : sideValue p z=0 := on.symm
      rcases lt_trichotomy (sideValue p r.direction) 0 with outward | tangent | inward
      · exact ObtuseLeftExit.outward_escapes ms p q H K ⟨z,r.direction⟩ pneg qpos wide hH levels
          cover nearInside rightAbove distinct disjoint point.le outward
      · refine .free _ (fun stop => up.ne' (congrArg Prod.snd stop)) ?_
        intro i s hit
        let w := advance z r.direction s
        have tall : K<w.2 := by
          change K<z.2+s*r.direction.2
          linarith only [above,mul_pos hit.1 up]
        have onP : sideValue p w=0 := by
          dsimp only [w]
          rw [sideValue_advance,point,tangent,mul_zero,add_zero]
        rcases cover i with line | line | line | line
        · have loc := base_hit line hit
          change w.2=H at loc
          linarith only [loc,tall,levels]
        · exact tall.ne' (base_hit line hit)
        · exact rate_ne_of_hit line hit tangent
        · have loc := side_hit line hit
          change w.1=q*w.2+0 at loc
          dsimp [sideValue] at onP
          linarith only [loc,onP,mul_lt_mul_of_pos_right (pneg.trans qpos) ((hH.trans levels).trans tall)]
      · exact ObtuseLeftExit.inward_at_or_above_far ms p q H K ⟨z,r.direction⟩ pneg qpos wide
          (hH.trans levels) levels cover above.le point inward up.le

/-- The segment and contact bounds apply to every state of an infinite
first-hit itinerary launched at or below the far level. -/
theorem trapped_contact_bounds {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (hH : 0<H) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearInside : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (left : 0≤sideValue p (r 0).origin) (below : (r 0).origin.2≤K) (trapped : ¬Escapes ms (r 0)) :
    ∀ k, (side (ms (i k)) p 0 → (advance (r k).origin (r k).direction (t k)).2<K) ∧
      (side (ms (i k)) q 0 → sideValue q (r k).origin<0 → (advance (r k).origin (r k).direction (t k)).2<K) ∧
      (∀ s, 0≤s → s<t k → K<(advance (r k).origin (r k).direction s).2 →
        0≤sideValue q (advance (r k).origin (r k).direction s)) := by
  have state (k : ℕ) : 0≤sideValue p (r k).origin ∧ ¬Escapes ms (r k) ∧ HighState q K (r k) := by
    induction k with
    | zero => exact ⟨left,trapped,fun h => (h.not_ge below).elim⟩
    | succ k ih =>
      obtain ⟨first,after⟩ := steps k
      rw [after]
      refine ⟨?_,fun tail => ih.2.1 (.bounce _ _ _ first.1 first.2 tail),?_⟩
      · exact ObtuseLeftExit.trapped_stays_right ms p q H K pneg qpos wide hH levels cover
          nearInside rightAbove distinct disjoint _ _ first.1.1.le ih.1 first.2 ih.2.1
      · exact (high_contact_rules ms p q H K pneg qpos wide (hH.trans levels) levels cover first
          ih.2.1 ih.1 ih.2.2).2.2
  intro k
  obtain ⟨left,blocked,high⟩ := state k
  obtain ⟨lf,rt,_⟩ := high_contact_rules ms p q H K pneg qpos wide (hH.trans levels) levels cover
    (steps k).1 blocked left high
  refine ⟨lf,rt,?_⟩
  intro s s0 before tall
  exact flight_above_stays_outside ms p q H K pneg qpos wide hH levels cover nearInside rightAbove
    distinct disjoint (r k) s s0 left high blocked
    (fun j u le => (steps k).1.2 j u (le.trans_lt before)) tall

/-- Above the far level, a ray leaving the right support toward the
exterior at nonnegative vertical speed has no subsequent hits. -/
theorem high_right_outward_is_clear {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) (r : Ray)
    (slopes : p<q) (levels : H<K) (hK : 0<K) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (high : K≤r.origin.2) (onRight : sideValue q r.origin=0)
    (away : 0<sideValue q r.direction) (up : 0≤r.direction.2) : Escapes ms r := by
  refine .free r (fun zero => by simp [zero,sideValue] at away) ?_
  intro i t hit
  have h : K≤(advance r.origin r.direction t).2 := by
    dsimp [advance]
    linarith only [high,mul_nonneg hit.1.le up]
  have out : 0<sideValue q (advance r.origin r.direction t) := by
    rw [sideValue_advance,onRight,zero_add]
    exact mul_pos hit.1 away
  rcases cover i with line | line | line | line
  · have loc := base_hit line hit
    linarith only [loc,h,levels]
  · have loc := base_hit line hit
    change r.origin.2+t*r.direction.2=K at loc
    linarith only [loc,high,mul_pos hit.1 (positive_horizontal_speed line hit up)]
  · have loc := side_hit line hit
    dsimp [sideValue] at out
    linarith only [loc,out,mul_lt_mul_of_pos_right slopes (hK.trans_le h)]
  · exact out.ne' (at_point line hit)

/-- A ray arriving rightward and upward at a high exterior contact on a
shallow right support escapes after the reflection. -/
theorem shallow_high_contact_escapes {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (slopes : p<q) (qpos : 0<q) (shallow : q*q≤1) (levels : H<K) (hK : 0<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    {r : Ray} {i : Fin n} {t : ℝ} (first : First ms r i t) (line : side (ms i) q 0)
    (outside : 0<sideValue q r.origin) (high : K≤(advance r.origin r.direction t).2)
    (vx : 0≤r.direction.1) (vy : 0≤r.direction.2) : Escapes ms r := by
  have h := at_point line first.1
  have approach := h
  rw [sideValue_advance] at approach
  have neg : sideValue q r.direction<0 := by
    by_contra! away
    linarith only [approach,outside,mul_nonneg first.1.1.le away]
  let a := afterHit r (ms i) t
  have awake : 0<sideValue q a.direction := by
    change 0<sideValue q (reflected (ms i) r.direction)
    rw [own_turn line]
    exact neg_pos.mpr neg
  have rising : 0≤a.direction.2 := by
    let J := AcuteCapRates.kick q r.direction.1 r.direction.2
    have kick : J*(1+q*q)=2*(q*r.direction.2-r.direction.1) := AcuteCapRates.kick_eq _ _ _
    have turn := AcuteCapRates.reflection line r.direction.1 r.direction.2
    rw [Prod.eta] at turn
    change 0≤(reflected (ms i) r.direction).2
    rw [turn]
    change 0≤r.direction.2-q*J
    have scaled : (r.direction.2-q*J)*(1+q*q)=(1-q*q)*r.direction.2+2*q*r.direction.1 := by
      have f := congrArg (fun a : ℝ => q*a) kick
      nlinarith only [f]
    apply nonneg_of_mul_nonneg_right _ (AcuteCapRates.denom_pos q)
    rw [mul_comm,scaled]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr shallow) vy)
      (mul_nonneg (mul_nonneg (by norm_num) qpos.le) vx)
  exact .bounce r i t first.1 first.2
    (high_right_outward_is_clear ms p q H K a slopes levels hK cover high h awake rising)

theorem above_lower_height {m : Mirror} {q : ℝ} {z : Point}
    (line : side m q 0) (mem : z ∈ m.reflectingSegment) :
    min m.startPoint.2 m.endPoint.2<z.2 := by
  let a := m.startPoint.2
  let b := m.endPoint.2
  have different : a≠b := by
    intro eq
    apply m.nondegenerate (Prod.ext ?_ eq)
    rw [line.1,line.2]
    change q*a+0=q*b+0
    rw [eq]
  apply ObtuseEndpointEscape.interior_lower _ mem
  rcases lt_or_gt_of_ne different with ab | ba
  · refine .inl ⟨(min_eq_left ab.le).symm,?_⟩
    change min a b<b
    rwa [min_eq_left ab.le]
  · refine .inr ⟨(min_eq_right ba.le).symm,?_⟩
    change min a b<a
    rwa [min_eq_right ba.le]

/-- In a hypothetical trap in the normalized four-mirror case, every
open launch arc contains a nonrepeating ray with arbitrarily late inside
right-mirror hits strictly between its lower endpoint and the far level. -/
theorem every_arc_recurs_below_far {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y horizontal lo hi : ℝ) (axis : horizontal≠0) (interval : lo<hi)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (height : 0<y) (below : y<H) (levels : H<K)
    (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    ∃ u : ℝ, lo<u ∧ u<hi ∧ ¬MirrorWordAvoidance.EventuallyRepeats ms ⟨(x,y),(horizontal,u)⟩ ∧
      ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨(x,y),(horizontal,u)⟩ ∧
        (∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) ∧
        ∀ N, ∃ k≥N, i k=Q ∧ sideValue q (r k).origin<0 ∧
          min (ms Q).startPoint.2 (ms Q).endPoint.2<(advance (r k).origin (r k).direction (t k)).2 ∧
          (advance (r k).origin (r k).direction (t k)).2<K := by
  obtain ⟨cover,different,nearInside,rightAbove,_⟩ := ObtuseLeftExit.forced_layout ms P Q C D p q H K x y
    pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  obtain ⟨u,uLo,uHi,nonrepeat,r,i,t,initial,steps,recurs⟩ :=
    ObtuseLeftExit.every_arc_recurs_on_right ms P Q C D p q H K x y horizontal lo hi axis interval
      pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  have start : 0≤sideValue p (r 0).origin := by
    rw [initial]
    exact (sub_pos.mpr left).le
  have startHeight : (r 0).origin.2≤K := by
    rw [initial]
    exact (below.trans levels).le
  have blocked : ¬Escapes ms (r 0) := by
    rw [initial]
    exact fun exits => trapped ⟨(horizontal,u),fun e => axis (congrArg Prod.fst e),exits⟩
  have bound := trapped_contact_bounds ms p q H K pneg qpos wide (height.trans below) levels cover
    nearInside rightAbove different disjoint r i t steps start startHeight blocked
  refine ⟨u,uLo,uHi,nonrepeat,r,i,t,initial,steps,?_⟩
  intro N
  obtain ⟨k,late,which,inside⟩ := recurs N
  have line : side (ms (i k)) q 0 := by rw [which]; exact qLine
  have lower := above_lower_height line (steps k).1.1.2.1
  rw [which] at lower
  exact ⟨k,late,which,inside,lower,(bound k).2.1 line inside⟩

/-- If the right tilted segment extends above the far level in a trap,
the far horizontal mirror lies strictly inside the right support. -/
theorem high_right_implies_far_inside {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (top : K<max (ms Q).startPoint.2 (ms Q).endPoint.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    ∀ z ∈ (ms D).closedSegment, z.1<q*K := by
  obtain ⟨l,r⟩ := ObtuseCornerReduction.necessary ms P Q C D p q H K x y pneg qpos
    height below levels left right wide complete pLine qLine nearLine farLine trapped
  have lower : min (ms Q).startPoint.2 (ms Q).endPoint.2<H := above_lower_height qLine r.1
  have corner := ObtuseHorizontalReentry.inclined_interior qLine (lower.trans levels) top
  have qd : Q≠D := by
    intro same
    subst D
    exact ObtuseCornerReduction.side_not_base qLine farLine
  have missing : (q*K,K) ∉ (ms D).closedSegment := fun z =>
    Set.disjoint_left.mp (disjoint Q D qd) (MirrorSeparation.reflecting_closed corner) z
  let z := ObtuseGapFan.landing p K H x y
  have atFar : z.2=K := ObtuseGapFan.landing_y pneg left below
  have inFar : z ∈ (ms D).closedSegment := MirrorSeparation.reflecting_closed l.2.2
  have cornerX : z.1<q*K := by
    have ⟨_,_,h,_⟩ := ObtuseFarReturn.gap_state p q K H x y pneg qpos height below levels left wide
    change p*K+(z.1-p*K)<q*K at h
    linarith only [h]
  have same : (z.1,K)=z := Prod.ext rfl atFar.symm
  have minBound := ((ObtuseCornerReduction.horizontal_closed farLine z.1).mp (same.symm ▸ inFar)).1
  have maxBound : max (ms D).startPoint.1 (ms D).endPoint.1<q*K := by
    by_contra! large
    exact missing ((ObtuseCornerReduction.horizontal_closed farLine (q*K)).mpr
      ⟨minBound.trans cornerX.le,large⟩)
  intro w hw
  have yK : w.2=K := by
    obtain ⟨s,_,_,eq⟩ := hw
    rw [eq]
    simp [advance,Mirror.tangent,farLine.1,farLine.2]
  have equal : (w.1,K)=w := Prod.ext rfl yK.symm
  exact ((ObtuseCornerReduction.horizontal_closed farLine w.1).mp (equal.symm ▸ hw)).2.trans_lt maxBound

end OMA.S_mo_286155.ObtuseUpperInterior

/- ObtuseShallowCeiling -/

namespace OMA.S_mo_286155.ObtuseShallowCeiling

open TrapezoidBase ObtuseWedgePhase ObtuseUpperInterior

private theorem no_second_on_support {m : Mirror} {p t : ℝ} {r : Ray}
    (line : side m p 0) (start : sideValue p r.origin=0) : ¬Hit r m t := by
  intro hit
  have reaches := at_point line hit
  rw [sideValue_advance,start,zero_add] at reaches
  exact mul_ne_zero hit.1.ne' (rate_ne_of_hit line hit) reaches

/-- If both legs of a left-mirror turn move left, the next right contact
is lower than the origin of the first leg whenever that origin lies
on or inside the right support. -/
theorem two_legs_stay_lower {m a : Mirror} {p q t u : ℝ} {r : Ray}
    (qpos : 0<q) (pLine : side m p 0) (qLine : side a q 0)
    (left : 0≤sideValue p r.origin) (right : sideValue q r.origin≤0)
    (first : Hit r m t) (second : Hit (afterHit r m t) a u)
    (negative : (afterHit r m t).direction.1<0) :
    (advance (afterHit r m t).origin (afterHit r m t).direction u).2<r.origin.2 := by
  let next := afterHit r m t
  let z := advance next.origin next.direction u
  have older : r.direction.1<0 :=
    (ObtuseReturnPressure.horizontal_nondecrease pLine left first).trans_lt negative
  have xLess : z.1<r.origin.1 := by
    change r.origin.1+t*r.direction.1+u*next.direction.1<r.origin.1
    linarith only [mul_neg_of_pos_of_neg first.1 older,mul_neg_of_pos_of_neg second.1 negative]
  have atQ : z.1=q*z.2+0 := side_hit qLine second
  have who : z.1<q*r.origin.2 := xLess.trans_le (sub_nonpos.mp right)
  rw [atQ,add_zero] at who
  exact lt_of_mul_lt_mul_left who qpos.le

/-- A below-apex left reflection whose next right contact is at least
as high as the first leg's origin has a lower bound on its rightward
velocity relative to its upward velocity. -/
theorem two_legs_high_requires_slope {m a : Mirror} {p q t u : ℝ} {r : Ray}
    (slope : p<q) (pLine : side m p 0) (qLine : side a q 0)
    (start : 0<r.origin.2) (inside : sideValue q r.origin≤0)
    (first : Hit r m t) (under : (advance r.origin r.direction t).2<0)
    (second : Hit (afterHit r m t) a u)
    (high : r.origin.2≤(advance (afterHit r m t).origin (afterHit r m t).direction u).2) :
    (afterHit r m t).direction.2 ≤ -p*(afterHit r m t).direction.1 := by
  let c := r.origin.2
  let Z := r.origin.1
  let X := r.direction.1
  let B := -r.direction.2
  let m₀ := (advance r.origin r.direction t).2
  let a₀ := afterHit r m t
  let Y := a₀.direction.1
  let V := a₀.direction.2
  let h := (advance a₀.origin a₀.direction u).2
  let D := q*V-Y
  let J := AcuteCapRates.kick p X (-B)
  have fromP := side_hit pLine first
  have fromQ := side_hit qLine second
  change Z+t*X=p*m₀+0 at fromP
  change a₀.origin.1+u*Y=q*h+0 at fromQ
  have leftX : a₀.origin.1=p*m₀ := by
    change Z+t*X=p*m₀
    exact fromP.trans (add_zero _)
  rw [leftX] at fromQ
  have mEq : m₀=c-t*B := by dsimp [m₀,c,B,advance]; ring
  have hEq : h=m₀+u*V := rfl
  have down : 0<B := by
    by_contra! no
    linarith only [mEq,under,start,mul_nonpos_of_nonneg_of_nonpos first.1.le no]
  have tQ : u*D=(p-q)*m₀ := by
    have scaleHeight := congrArg (fun z : ℝ => q*z) hEq
    dsimp only [D]
    nlinarith only [fromQ,scaleHeight]
  have dPos : 0<D := pos_of_mul_pos_right
    (by rw [tQ]; exact mul_pos_of_neg_of_neg (sub_neg.mpr slope) under) second.1.le
  have rate : Y-p*V=B*p*(-1)-X := by
    have turn := own_turn pLine r.direction
    change Y-p*V= -(X-p*r.direction.2) at turn
    have dy : r.direction.2 = -B := (neg_neg _).symm
    rw [dy] at turn
    linarith only [turn]
  have amount : h*D=Z*B+c*X := by
    have time := congrArg (fun z : ℝ => V*z) tQ
    have ref := congrArg (fun z : ℝ => m₀*z) rate
    have atP : t*(-(X+p*B))=Z-p*c := by
      have scaleHeight := congrArg (fun z : ℝ => p*z) mEq
      nlinarith only [fromP,scaleHeight]
    have moment := congrArg (fun z : ℝ => B*z) atP
    dsimp only [D] at time ⊢
    rw [hEq]
    have rel : (m₀+u*V)*(q*V-Y)= -m₀*(-(X+p*B)) := by nlinarith only [time,ref]
    rw [rel]
    have hm := congrArg (fun z : ℝ => z*(X+p*B)) mEq
    nlinarith only [hm,moment]
  have compare : D≤q*B+X := by
    apply le_of_mul_le_mul_left _ start
    calc
      c*D≤h*D := mul_le_mul_of_nonneg_right high dPos.le
      _=Z*B+c*X := amount
      _≤c*(q*B+X) := by
        have leftOf := mul_le_mul_of_nonneg_right (sub_nonpos.mp inside) down.le
        nlinarith only [leftOf]
  have incident : ((X,-B) : Point)=r.direction := Prod.ext rfl (neg_neg _)
  have turn := (congrArg (reflected m) incident).symm.trans (AcuteCapRates.reflection pLine X (-B))
  have xEq : Y=X+J := congrArg Prod.fst turn
  have yEq : V= -B-p*J := congrArg Prod.snd turn
  have jEq : J*(1+p*p)=2*(p*(-B)-X) := AcuteCapRates.kick_eq p X (-B)
  have scaled : (q*B+X-D)*(1+p*p)=2*(q-p)*(-p*Y-V) := by
    dsimp only [D]
    rw [xEq,yEq]
    have f := congrArg (fun z : ℝ => (1+p*q)*z) jEq
    nlinarith only [f]
  have result : 0≤ -p*Y-V := nonneg_of_mul_nonneg_right
    (by rw [←scaled]; exact mul_nonneg (sub_nonneg.mpr compare) (AcuteCapRates.denom_pos p).le)
    (mul_pos (by norm_num) (sub_pos.mpr slope))
  exact sub_nonneg.mp result

/-- The angle inequality makes a high outside reflection upward once
the previous below-apex contact forces this incident velocity ratio. -/
theorem high_right_angle_escapes {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (angle : 0≤2*q+p*(q*q-1)) (hK : 0<K) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    {r : Ray} {i : Fin n} {t : ℝ} (first : First ms r i t) (line : side (ms i) q 0)
    (outside : 0<sideValue q r.origin) (high : K≤(advance r.origin r.direction t).2)
    (up : 0≤r.direction.2) (ratio : r.direction.2≤ -p*r.direction.1) : Escapes ms r := by
  have hit := first.1
  have onRight := at_point line hit
  have loc := onRight
  rw [sideValue_advance] at loc
  have back : sideValue q r.direction<0 := by
    by_contra! away
    linarith only [loc,outside,mul_nonneg hit.1.le away]
  have vx : 0≤r.direction.1 := by
    by_contra! left
    have bad := mul_neg_of_pos_of_neg (neg_pos.mpr pneg) left
    linarith only [up,ratio,bad]
  let a := afterHit r (ms i) t
  have away : 0<sideValue q a.direction := by
    change 0<sideValue q (reflected (ms i) r.direction)
    rw [own_turn line]
    exact neg_pos.mpr back
  have rising : 0≤a.direction.2 := by
    let J := AcuteCapRates.kick q r.direction.1 r.direction.2
    have ej : J*(1+q*q)=2*(q*r.direction.2-r.direction.1) := AcuteCapRates.kick_eq _ _ _
    have reflectedV := AcuteCapRates.reflection line r.direction.1 r.direction.2
    rw [Prod.eta] at reflectedV
    change 0≤(reflected (ms i) r.direction).2
    rw [reflectedV]
    change 0≤r.direction.2-q*J
    have scaled : (r.direction.2-q*J)*(1+q*q)=2*q*r.direction.1+(1-q*q)*r.direction.2 := by
      have f := congrArg (fun x : ℝ => q*x) ej
      nlinarith only [f]
    apply nonneg_of_mul_nonneg_right _ (AcuteCapRates.denom_pos q)
    rw [mul_comm,scaled]
    by_cases shallow : q*q≤1
    · exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) qpos.le) vx)
        (mul_nonneg (sub_nonneg.mpr shallow) up)
    · have h := mul_le_mul_of_nonneg_left ratio (sub_nonneg.mpr (le_of_not_ge shallow))
      have a := mul_nonneg angle vx
      nlinarith only [h,a]
  exact .bounce r i t hit first.2 (high_right_outward_is_clear ms p q H K a
    (pneg.trans qpos) levels hK cover high onRight away rising)

/-- The outgoing ray can descend and still escape if its distance from
the left support is nondecreasing and both caps lie inside the right support. -/
theorem high_right_support_escapes {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q)
    (angle : 0≤(q*q-1)*(1-p*p)-4*p*q) (hK : 0<K) (levels : H<K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearRight : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, z.1<q*H)
    (farRight : ∀ i, base (ms i) K → ∀ z ∈ (ms i).reflectingSegment, z.1<q*K)
    {r : Ray} {i : Fin n} {t : ℝ} (first : First ms r i t) (line : side (ms i) q 0)
    (outside : 0<sideValue q r.origin) (high : K≤(advance r.origin r.direction t).2)
    (up : 0≤r.direction.2) (ratio : r.direction.2≤ -p*r.direction.1) : Escapes ms r := by
  by_cases upward : 0≤2*q+p*(q*q-1)
  · exact high_right_angle_escapes ms p q H K pneg qpos upward hK levels cover
      first line outside high up ratio
  have vx : 0≤r.direction.1 := by
    by_contra! left
    linarith only [up,ratio,mul_neg_of_pos_of_neg (neg_pos.mpr pneg) left]
  let a := afterHit r (ms i) t
  have onRight : sideValue q a.origin=0 := at_point line first.1
  have loc := at_point line first.1
  rw [sideValue_advance] at loc
  have back : sideValue q r.direction<0 := by
    by_contra! away
    linarith only [loc,outside,mul_nonneg first.1.1.le away]
  have qAway : 0<sideValue q a.direction := by
    change 0<sideValue q (reflected (ms i) r.direction)
    rw [own_turn line]
    exact neg_pos.mpr back
  have pOrigin : 0<sideValue p a.origin := by
    have positive := mul_pos (sub_pos.mpr (pneg.trans qpos)) (hK.trans_le high)
    change 0<a.origin.1-p*a.origin.2
    change a.origin.1-q*a.origin.2=0 at onRight
    change 0<(q-p)*a.origin.2 at positive
    linarith only [onRight,positive]
  have pAway : 0≤sideValue p a.direction := by
    let J := AcuteCapRates.kick q r.direction.1 r.direction.2
    have ej : J*(1+q*q)=2*(q*r.direction.2-r.direction.1) := AcuteCapRates.kick_eq _ _ _
    have turned := AcuteCapRates.reflection line r.direction.1 r.direction.2
    rw [Prod.eta] at turned
    change 0≤sideValue p (reflected (ms i) r.direction)
    rw [turned]
    change 0≤r.direction.1+J-p*(r.direction.2-q*J)
    have scaled : (r.direction.1+J-p*(r.direction.2-q*J))*(1+q*q)=
        (q*q-1-2*p*q)*r.direction.1+(2*q+p*(q*q-1))*r.direction.2 := by
      have multiply := congrArg (fun z : ℝ => (1+p*q)*z) ej
      nlinarith only [multiply]
    apply nonneg_of_mul_nonneg_right _ (AcuteCapRates.denom_pos q)
    rw [mul_comm,scaled]
    have lower := mul_le_mul_of_nonpos_left ratio (le_of_not_ge upward)
    have good := mul_nonneg angle vx
    nlinarith only [lower,good]
  refine .bounce r i t first.1 first.2 (.free a (fun still => by simp [still,sideValue] at qAway) ?_)
  intro j s hit
  let z := advance a.origin a.direction s
  have out : 0<sideValue q z := by
    change 0<sideValue q (advance a.origin a.direction s)
    rw [sideValue_advance,onRight,zero_add]
    exact mul_pos hit.1 qAway
  rcases cover j with onH | onK | onP | onQ
  · have atH : z.2=H := base_hit onH hit
    have inside := nearRight j onH z hit.2.1
    change 0<z.1-q*z.2 at out
    rw [atH] at out
    linarith only [out,inside]
  · have atK : z.2=K := base_hit onK hit
    have inside := farRight j onK z hit.2.1
    change 0<z.1-q*z.2 at out
    rw [atK] at out
    linarith only [out,inside]
  · have atP := at_point onP hit
    rw [sideValue_advance] at atP
    linarith only [atP,pOrigin,mul_nonneg hit.1.le pAway]
  · exact out.ne' (at_point onQ hit)

private theorem bounded_flight {r : Ray} {s t K : ℝ} (initial : r.origin.2≤K)
    (last : (advance r.origin r.direction t).2≤K) (s0 : 0≤s) (before : s≤t) :
    (advance r.origin r.direction s).2≤K := by
  change r.origin.2+s*r.direction.2≤K
  change r.origin.2+t*r.direction.2≤K at last
  by_cases up : 0≤r.direction.2
  · linarith only [last,mul_le_mul_of_nonneg_right before up]
  · linarith only [initial,mul_nonpos_of_nonneg_of_nonpos s0 (le_of_not_ge up)]

theorem reflecting_below_top {m : Mirror} {q : ℝ} {z : Point}
    (line : side m q 0) (mem : z ∈ m.reflectingSegment) :
    z.2<max m.startPoint.2 m.endPoint.2 := by
  let a := m.startPoint.2
  let b := m.endPoint.2
  have different : a≠b := by
    intro same
    apply m.nondegenerate (Prod.ext ?_ same)
    rw [line.1,line.2]
    change q*a+0=q*b+0
    rw [same]
  obtain ⟨s,s0,s1,point⟩ := mem
  have y : z.2=a+s*(b-a) := congrArg Prod.snd point
  change z.2<max a b
  rcases lt_or_gt_of_ne different with up | down
  · rw [max_eq_right up.le]
    have remains := mul_pos (sub_pos.mpr s1) (sub_pos.mpr up)
    nlinarith only [y,remains]
  · rw [max_eq_left down.le]
    linarith only [y,mul_neg_of_pos_of_neg s0 (sub_neg.mpr down)]

/-- With both horizontal mirrors inside the right support, a trapped
trajectory beginning inside and below the far level cannot have a high
contact on the right mirror if the corresponding exterior ray escapes. -/
theorem confined_contacts_of_exterior_escape {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (hH : 0<H) (levels : H<K) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearLeft : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (nearRight : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, z.1<q*H)
    (farRight : ∀ i, base (ms i) K → ∀ z ∈ (ms i).reflectingSegment, z.1<q*K)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (highEscape : ∀ (r : Ray) (i : Fin n) (t : ℝ), First ms r i t → side (ms i) q 0 →
      0<sideValue q r.origin → K≤(advance r.origin r.direction t).2 →
      0≤r.direction.2 → r.direction.2≤ -p*r.direction.1 → Escapes ms r)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (left : 0≤sideValue p (r 0).origin) (right : sideValue q (r 0).origin≤0)
    (positive : 0<(r 0).origin.2) (low : (r 0).origin.2≤K) (trapped : ¬Escapes ms (r 0)) :
    ∀ k, (advance (r k).origin (r k).direction (t k)).2≤K ∧
      (side (ms (i k)) q 0 → (advance (r k).origin (r k).direction (t k)).2<K) := by
  have keep := ObtuseLeftExit.trapped_starts_right ms p q H K pneg qpos wide hH levels
    cover nearLeft rightAbove distinct disjoint r i t steps left trapped
  have prior_state (k : ℕ) (pHit : side (ms (i k)) p 0) :
      0<(r k).origin.2 ∧ sideValue q (r k).origin≤0 := by
    cases k with
    | zero => exact ⟨positive,right⟩
    | succ j =>
      obtain ⟨first,after⟩ := steps j
      have old := first.1
      let z := advance (r j).origin (r j).direction (t j)
      have same : (r (j+1)).origin=z := congrArg Ray.origin after
      rw [same]
      rcases cover (i j) with line | line | line | line
      · have place := nearRight _ line z old.2.1
        have height : z.2=H := base_hit line old
        refine ⟨height.symm ▸ hH,?_⟩
        dsimp [sideValue]
        rw [height]
        exact (sub_neg.mpr place).le
      · have place := farRight _ line z old.2.1
        have height : z.2=K := base_hit line old
        refine ⟨height.symm ▸ hH.trans levels,?_⟩
        dsimp [sideValue]
        rw [height]
        exact (sub_neg.mpr place).le
      · have onP : sideValue p (r (j+1)).origin=0 := same.symm ▸ at_point line old
        exact (no_second_on_support pHit onP (steps (j+1)).1.1).elim
      · exact ⟨rightAbove (i j) line z old.2.1,(at_point line old).le⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have height_start (j : ℕ) (earlier : j≤k) : (r j).origin.2≤K := by
      cases j with
      | zero => exact low
      | succ b =>
        rw [(steps b).2]
        exact (ih b (Nat.lt_of_succ_le earlier)).1
    have first := (steps k).1
    have lowNow := height_start k le_rfl
    have rules := high_contact_rules ms p q H K pneg qpos wide (hH.trans levels) levels cover
      first (keep k).2 (keep k).1 (fun high => (high.not_ge lowNow).elim)
    have qBound (onQ : side (ms (i k)) q 0) : (advance (r k).origin (r k).direction (t k)).2<K := by
      by_contra! tall
      have nonneg : 0≤sideValue q (r k).origin := by
        by_contra! inQ
        exact (rules.2.1 onQ inQ).not_ge tall
      have q0 := at_point onQ first.1
      have external : 0<sideValue q (r k).origin := by
        apply lt_of_le_of_ne nonneg
        intro eq
        exact no_second_on_support onQ eq.symm first.1
      have up : 0≤(r k).direction.2 := by
        change K≤(r k).origin.2+t k*(r k).direction.2 at tall
        by_contra! down
        linarith only [tall,lowNow,mul_neg_of_pos_of_neg first.1.1 down]
      cases k with
      | zero => exact external.not_ge right
      | succ j =>
        obtain ⟨pFirst,after⟩ := steps j
        let z := advance (r j).origin (r j).direction (t j)
        have same : (r (j+1)).origin=z := congrArg Ray.origin after
        have zRight : 0<sideValue q z := same ▸ external
        have leftLine : side (ms (i j)) p 0 := by
          rcases cover (i j) with line | line | line | line
          · have atH : z.2=H := base_hit line pFirst.1
            have x := nearRight _ line z pFirst.1.2.1
            dsimp [sideValue] at zRight
            rw [atH] at zRight
            linarith only [zRight,x]
          · have atK : z.2=K := base_hit line pFirst.1
            have x := farRight _ line z pFirst.1.2.1
            dsimp [sideValue] at zRight
            rw [atK] at zRight
            linarith only [zRight,x]
          · exact line
          · exact (zRight.ne' (at_point line pFirst.1)).elim
        have belowApex : z.2<0 := by
          have onLine := side_hit leftLine pFirst.1
          change z.1=p*z.2+0 at onLine
          dsimp [sideValue] at zRight
          by_contra! aboveApex
          linarith only [onLine,zRight,mul_nonneg (sub_nonneg.mpr (pneg.trans qpos).le) aboveApex]
        have hitQ : Hit (afterHit (r j) (ms (i j)) (t j)) (ms (i (j+1))) (t (j+1)) := by
          rw [←after]
          exact first.1
        have higher : (r j).origin.2≤(advance (afterHit (r j) (ms (i j)) (t j)).origin
            (afterHit (r j) (ms (i j)) (t j)).direction (t (j+1))).2 := by
          rw [←after]
          exact (height_start j (Nat.le_succ _)).trans tall
        obtain ⟨positive,inside⟩ := prior_state j leftLine
        have ratio := two_legs_high_requires_slope (pneg.trans qpos) leftLine onQ
          positive inside pFirst.1 belowApex hitQ higher
        rw [←after] at ratio
        exact (keep (j+1)).2 (highEscape _ _ _ first onQ external tall up ratio)
    refine ⟨?_,qBound⟩
    rcases cover (i k) with line | line | line | line
    · exact (base_hit line first.1).le.trans levels.le
    · exact (base_hit line first.1).le
    · exact (rules.1 line).le
    · exact (qBound line).le

theorem confined_contacts {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ)
    (pneg : p<0) (qpos : 0<q) (angle : 0≤2*q+p*(q*q-1) ∨ 0≤(q*q-1)*(1-p*p)-4*p*q)
    (wide : 1+p*q≤0)
    (hH : 0<H) (levels : H<K) (cover : ObtuseCornerDrift.Supports ms p q H K)
    (nearLeft : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, p*H<z.1)
    (nearRight : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, z.1<q*H)
    (farRight : ∀ i, base (ms i) K → ∀ z ∈ (ms i).reflectingSegment, z.1<q*K)
    (rightAbove : ∀ i, side (ms i) q 0 → ∀ z ∈ (ms i).reflectingSegment, 0<z.2)
    (distinct : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (left : 0≤sideValue p (r 0).origin) (right : sideValue q (r 0).origin≤0)
    (positive : 0<(r 0).origin.2) (low : (r 0).origin.2≤K) (trapped : ¬Escapes ms (r 0)) :
    ∀ k, (advance (r k).origin (r k).direction (t k)).2≤K ∧
      (side (ms (i k)) q 0 → (advance (r k).origin (r k).direction (t k)).2<K) := by
  apply confined_contacts_of_exterior_escape ms p q H K pneg qpos wide hH levels cover
    nearLeft nearRight farRight rightAbove distinct disjoint _ r i t steps left right positive low trapped
  intro a j s first line external tall up ratio
  rcases angle with upward | outward
  · exact high_right_angle_escapes ms p q H K pneg qpos upward (hH.trans levels)
      levels cover first line external tall up ratio
  · exact high_right_support_escapes ms p q H K pneg qpos outward (hH.trans levels)
      levels cover nearRight farRight first line external tall up ratio

/-- In the normalized four-mirror case with high exterior escapes,
any trapped first-hit itinerary stays at or below the far level. All
its tilted reflections occur strictly below that level. -/
theorem trap_confined_of_exterior_escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q)
    (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (highEscape : ObtuseCornerDrift.Supports ms p q H K →
      (∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, z.1<q*H) →
      (∀ i, base (ms i) K → ∀ z ∈ (ms i).reflectingSegment, z.1<q*K) →
      ∀ (r : Ray) (i : Fin n) (t : ℝ), First ms r i t → side (ms i) q 0 →
      0<sideValue q r.origin → K≤(advance r.origin r.direction t).2 →
      0≤r.direction.2 → r.direction.2≤ -p*r.direction.1 → Escapes ms r)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ k, (∀ s, 0≤s → s≤t k → (advance (r k).origin (r k).direction s).2≤K) ∧
      ((side (ms (i k)) p 0 ∨ side (ms (i k)) q 0) → (advance (r k).origin (r k).direction (t k)).2<K) := by
  obtain ⟨cover,distinct,nearFull,rightAbove,rightIndex⟩ := ObtuseLeftExit.forced_layout_full
    ms P Q C D p q H K x y pneg qpos wide height below levels left right complete pLine qLine
      nearLine farLine apex disjoint trapped
  have nearLeft j h z mem := (nearFull j h z mem).1
  have nearRight j h z mem := (nearFull j h z mem).2
  have pStart : 0≤sideValue p (r 0).origin := by rw [origin]; exact (sub_pos.mpr left).le
  have qStart : sideValue q (r 0).origin≤0 := by rw [origin]; exact (sub_neg.mpr right).le
  have hStart : (r 0).origin.2≤K := by rw [origin]; exact (below.trans levels).le
  have moving : (r 0).direction≠(0,0) := by
    intro still
    have transverse := (steps 0).1.1.2.2
    simp [still] at transverse
  have blocked : ¬Escapes ms (r 0) := by
    intro escape
    apply trapped
    refine ⟨(r 0).direction,moving,?_⟩
    rw [←origin]
    simpa only [show (⟨(r 0).origin,(r 0).direction⟩ : Ray)=r 0 by cases r 0; rfl] using escape
  have globalBounds := trapped_contact_bounds ms p q H K pneg qpos wide (height.trans below) levels
    cover nearLeft rightAbove distinct disjoint r i t steps pStart hStart blocked
  have actual (k : ℕ) : (advance (r k).origin (r k).direction (t k)).2≤K ∧
      (side (ms (i k)) q 0 → (advance (r k).origin (r k).direction (t k)).2<K) := by
    by_cases taller : K<max (ms Q).startPoint.2 (ms Q).endPoint.2
    · have farLeft := high_right_implies_far_inside ms P Q C D p q H K x y pneg qpos wide
        height below levels left right complete pLine qLine nearLine farLine taller disjoint trapped
      have farRight (j : Fin n) (line : base (ms j) K) (z : Point)
          (mem : z ∈ (ms j).reflectingSegment) : z.1<q*K := by
        rcases complete j with rfl | rfl | rfl | rfl
        · exact (ObtuseCornerReduction.side_not_base pLine line).elim
        · exact (ObtuseCornerReduction.side_not_base qLine line).elim
        · exact (levels.ne (nearLine.1.symm.trans line.1)).elim
        · exact farLeft z (MirrorSeparation.reflecting_closed mem)
      exact confined_contacts_of_exterior_escape ms p q H K pneg qpos wide (height.trans below) levels cover
        nearLeft nearRight farRight rightAbove distinct disjoint (highEscape cover nearRight farRight)
        r i t steps pStart qStart (by rw [origin]; exact height) hStart blocked k
    · have qBound (line : side (ms (i k)) q 0) : (advance (r k).origin (r k).direction (t k)).2<K := by
        have top := reflecting_below_top line (steps k).1.1.2.1
        rw [rightIndex (i k) line] at top
        exact top.trans_le (le_of_not_gt taller)
      refine ⟨?_,qBound⟩
      rcases cover (i k) with line | line | line | line
      · exact (base_hit line (steps k).1.1).le.trans levels.le
      · exact (base_hit line (steps k).1.1).le
      · exact ((globalBounds k).1 line).le
      · exact (qBound line).le
  intro k
  have firstHeight : (r k).origin.2≤K := by
    cases k with
    | zero => exact hStart
    | succ j => rw [(steps j).2]; exact (actual j).1
  refine ⟨fun s s0 before => bounded_flight firstHeight (actual k).1 s0 before,?_⟩
  rintro (line | line)
  · exact (globalBounds k).1 line
  · exact (actual k).2 line

theorem angle_trap_confined {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q)
    (angle : 0≤2*q+p*(q*q-1) ∨ 0≤(q*q-1)*(1-p*p)-4*p*q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ k, (∀ s, 0≤s → s≤t k → (advance (r k).origin (r k).direction s).2≤K) ∧
      ((side (ms (i k)) p 0 ∨ side (ms (i k)) q 0) → (advance (r k).origin (r k).direction (t k)).2<K) := by
  apply trap_confined_of_exterior_escape ms P Q C D p q H K x y pneg qpos wide height below levels
    left right complete pLine qLine nearLine farLine apex disjoint trapped _ r i t origin steps
  intro cover nearRight farRight a j s first line external tall up ratio
  rcases angle with upward | outward
  · exact high_right_angle_escapes ms p q H K pneg qpos upward (height.trans (below.trans levels))
      levels cover first line external tall up ratio
  · exact high_right_support_escapes ms p q H K pneg qpos outward (height.trans (below.trans levels))
      levels cover nearRight farRight first line external tall up ratio

theorem shallow_trap_confined {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (shallow : q*q≤1) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ k, (∀ s, 0≤s → s≤t k → (advance (r k).origin (r k).direction s).2≤K) ∧
      ((side (ms (i k)) p 0 ∨ side (ms (i k)) q 0) → (advance (r k).origin (r k).direction (t k)).2<K) := by
  have angle : 0≤2*q+p*(q*q-1) := by
    have extra := mul_nonneg_of_nonpos_of_nonpos pneg.le (sub_nonpos.mpr shallow)
    linarith only [extra,qpos]
  exact angle_trap_confined ms P Q C D p q H K x y pneg qpos (.inl angle) wide height below levels
    left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps

end OMA.S_mo_286155.ObtuseShallowCeiling

/- ObtuseRadialCeiling -/

namespace OMA.S_mo_286155.ObtuseRadialCeiling

open TrapezoidBase ObtuseWedgePhase ObtusePhaseTermination

private def exteriorPhase (p q K : ℝ) (r : Ray) : Prop :=
  0 ≤ dot r.origin r.direction ∧
  (1+q*q)*K*K ≤ dot r.origin r.origin ∧
  ((sideValue q r.origin=0 ∧ K≤r.origin.2 ∧ 0<sideValue q r.direction) ∨
   (sideValue p r.origin=0 ∧ r.origin.2<0 ∧ 0<sideValue p r.direction))

private theorem distance_grows {r : Ray} {s : ℝ} (time : 0<s)
    (radial : 0≤dot r.origin r.direction) (moving : r.direction≠(0,0)) :
    dot r.origin r.origin <
      dot (advance r.origin r.direction s) (advance r.origin r.direction s) := by
  have growth : dot (advance r.origin r.direction s) (advance r.origin r.direction s) =
      dot r.origin r.origin+2*s*dot r.origin r.direction+s*s*dot r.direction r.direction := by
    simp only [advance,dot]
    ring
  rw [growth]
  linarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) time.le) radial,
    mul_pos (mul_pos time time) (energy_positive moving)]

private theorem continues_outward {m : Mirror} {p t : ℝ} {r : Ray}
    (line : side m p 0) (hit : Hit r m t) (radial : 0≤dot r.origin r.direction) :
    0≤dot (afterHit r m t).origin (afterHit r m t).direction := by
  let z := advance r.origin r.direction t
  have conserved := (radial_reflection line r.direction z (at_point line hit)).1
  have growth : dot z r.direction=dot r.origin r.direction+t*dot r.direction r.direction := by
    simp only [z,advance,dot]
    ring
  change 0≤dot z (reflected m r.direction)
  rw [conserved,growth]
  exact add_nonneg radial (mul_nonneg hit.1.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))

private theorem high_on_right {r : Ray} {p q K s : ℝ} (slopes : p<q) (hK : 0<K)
    (onP : sideValue p r.origin=0) (pAway : 0<sideValue p r.direction)
    (radial : 0≤dot r.origin r.direction) (radius : (1+q*q)*K*K≤dot r.origin r.origin)
    (spos : 0<s) (onQ : sideValue q (advance r.origin r.direction s)=0) :
    K<(advance r.origin r.direction s).2 := by
  let z := advance r.origin r.direction s
  have pSide : 0<sideValue p z := by
    change 0<sideValue p (advance r.origin r.direction s)
    rw [sideValue_advance,onP,zero_add]
    exact mul_pos spos pAway
  have qCoord : z.1=q*z.2 := sub_eq_zero.mp onQ
  have positive : 0<z.2 := by
    change 0<z.1-p*z.2 at pSide
    rw [qCoord,←sub_mul] at pSide
    exact pos_of_mul_pos_right pSide (sub_nonneg.mpr slopes.le)
  have moving : r.direction≠(0,0) := fun still => by simp [still,sideValue] at pAway
  have far := radius.trans_lt (distance_grows spos radial moving)
  change (1+q*q)*K*K<z.1*z.1+z.2*z.2 at far
  rw [qCoord] at far
  by_contra! low
  have square := mul_le_mul low low positive.le hK.le
  have bound := mul_le_mul_of_nonneg_left square (AcuteCapRates.denom_pos q).le
  nlinarith only [far,bound]

private theorem cap_missed {r : Ray} {p q K t c : ℝ} (slopes : p<q) (hK : 0<K)
    (state : exteriorPhase p q K r) (time : 0<t)
    (atLevel : (advance r.origin r.direction t).2=c) (below : c≤K)
    (inside : sideValue q (advance r.origin r.direction t)<0) : False := by
  obtain ⟨radial,radius,atQ | atP⟩ := state
  · rw [sideValue_advance,atQ.1,zero_add] at inside
    exact lt_asymm inside (mul_pos time atQ.2.2)
  · obtain ⟨onP,low,pAway⟩ := atP
    have out : 0<sideValue q r.origin := by
      change 0<r.origin.1-q*r.origin.2
      rw [sub_eq_zero.mp onP,←sub_mul]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr slopes) low
    rw [sideValue_advance] at inside
    have rate : sideValue q r.direction<0 := by
      by_contra! nonneg
      linarith only [inside,out,mul_nonneg time.le nonneg]
    let s := sideValue q r.origin / (-sideValue q r.direction)
    have spos : 0<s := div_pos out (neg_pos.mpr rate)
    have before : s<t := (div_lt_iff₀ (neg_pos.mpr rate)).mpr (by linarith only [inside])
    have onQ : sideValue q (advance r.origin r.direction s)=0 := by
      rw [sideValue_advance]
      have cross := (div_mul_cancel₀ (sideValue q r.origin) (neg_ne_zero.mpr rate.ne))
      change s*(-sideValue q r.direction)=sideValue q r.origin at cross
      linarith only [cross]
    have above := high_on_right slopes hK onP pAway radial radius spos onQ
    have rising : 0<r.direction.2 := by
      change K<r.origin.2+s*r.direction.2 at above
      by_contra! falling
      linarith only [above,low,hK,mul_nonpos_of_nonneg_of_nonpos spos.le falling]
    change r.origin.2+t*r.direction.2=c at atLevel
    change K<r.origin.2+s*r.direction.2 at above
    linarith only [above,atLevel,below,mul_lt_mul_of_pos_right before rising]

private theorem exterior_phase_escapes {n : ℕ} {ms : Fin n → Mirror} {p q H K : ℝ}
    (slopes : p<q) (levels : H<K) (hK : 0<K)
    (nearRight : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, z.1<q*H)
    (farRight : ∀ i, base (ms i) K → ∀ z ∈ (ms i).reflectingSegment, z.1<q*K)
    {r : Ray} {N : ℕ} (path : UntilHorizontal ms p q H K N r)
    (state : exteriorPhase p q K r) : Escapes ms r := by
  induction path with
  | clear moving free => exact .free _ moving free
  | horizontal first cap =>
    have hit := first.1
    rcases cap with onH | onK
    · have h := base_hit onH hit
      have inside := nearRight _ onH _ hit.2.1
      exact (cap_missed slopes hK state hit.1 h levels.le (sub_neg.mpr (h.symm ▸ inside))).elim
    · have h := base_hit onK hit
      have inside := farRight _ onK _ hit.2.1
      exact (cap_missed slopes hK state hit.1 h le_rfl (sub_neg.mpr (h.symm ▸ inside))).elim
  | @inclined _ r i t first side _ ih =>
    obtain ⟨radial,radius,atQ | atP⟩ := state
    · obtain ⟨onQ,high,qAway⟩ := atQ
      have hit := first.1
      let z := advance r.origin r.direction t
      have exterior : 0<sideValue q z := by
        change 0<sideValue q (advance r.origin r.direction t)
        rw [sideValue_advance,onQ,zero_add]
        exact mul_pos hit.1 qAway
      rcases side with onP | onRight
      · have pOn := at_point onP hit
        have under : z.2<0 := by
          change 0<z.1-q*z.2 at exterior
          have x : z.1=p*z.2 := sub_eq_zero.mp pOn
          rw [x,←sub_mul] at exterior
          exact neg_of_mul_pos_right exterior (sub_nonpos.mpr slopes.le)
        have starting : 0<sideValue p r.origin := by
          rw [sideValue,sub_eq_zero.mp onQ,←sub_mul]
          exact mul_pos (sub_pos.mpr slopes) (hK.trans_le high)
        have approach := pOn
        rw [sideValue_advance] at approach
        have negative : sideValue p r.direction<0 := by
          by_contra! other
          linarith only [approach,starting,mul_nonneg hit.1.le other]
        have away := neg_pos.mpr negative
        rw [←own_turn onP] at away
        have moving : r.direction≠(0,0) := fun still => by simp [still,sideValue] at qAway
        refine .bounce _ _ _ hit first.2 (ih ⟨continues_outward onP hit radial,
          radius.trans (distance_grows hit.1 radial moving).le, .inr ⟨pOn,under,away⟩⟩)
      · exact (exterior.ne' (at_point onRight hit)).elim
    · obtain ⟨onP,low,pAway⟩ := atP
      have hit := first.1
      rcases side with onLeft | onQ
      · have onLine := at_point onLeft hit
        rw [sideValue_advance,onP,zero_add] at onLine
        exact ((mul_pos hit.1 pAway).ne' onLine).elim
      · have qOn := at_point onQ hit
        have high := high_on_right slopes hK onP pAway radial radius hit.1 qOn
        have starting : 0<sideValue q r.origin := by
          rw [sideValue,sub_eq_zero.mp onP,←sub_mul]
          exact mul_pos_of_neg_of_neg (sub_neg.mpr slopes) low
        have approach := qOn
        rw [sideValue_advance] at approach
        have negative : sideValue q r.direction<0 := by
          by_contra! other
          linarith only [approach,starting,mul_nonneg hit.1.le other]
        have away := neg_pos.mpr negative
        rw [←own_turn onQ] at away
        have moving : r.direction≠(0,0) := fun still => by simp [still,sideValue] at pAway
        refine .bounce _ _ _ hit first.2 (ih ⟨continues_outward onQ hit radial,
          radius.trans (distance_grows hit.1 radial moving).le, .inl ⟨qOn,high.le,away⟩⟩)

/-- Without a restriction on the slope pair, a high right exterior
reflection escapes when it has nonnegative outward radial velocity.
The radial bound prevents later tilted reflections from sending it to either cap. -/
theorem high_radial_escapes {n : ℕ} (ms : Fin n → Mirror) (p q H K l : ℝ)
    (slopes : p<q) (levels : H<K) (hK : 0<K) (away : 0<l)
    (cover : ∀ i, base (ms i) H ∨ base (ms i) K ∨ side (ms i) p 0 ∨
      (side (ms i) q 0 ∧ l≤(ms i).startPoint.2 ∧ l≤(ms i).endPoint.2))
    (nearRight : ∀ i, base (ms i) H → ∀ z ∈ (ms i).reflectingSegment, z.1<q*H)
    (farRight : ∀ i, base (ms i) K → ∀ z ∈ (ms i).reflectingSegment, z.1<q*K)
    {r : Ray} {i : Fin n} {t : ℝ} (first : First ms r i t) (onQ : side (ms i) q 0)
    (outside : 0<sideValue q r.origin) (high : K≤(advance r.origin r.direction t).2)
    (radial : 0≤dot (advance r.origin r.direction t) r.direction) : Escapes ms r := by
  let z := advance r.origin r.direction t
  let a := afterHit r (ms i) t
  have qOn : sideValue q z=0 := at_point onQ first.1
  have bound : (1+q*q)*K*K≤dot z z := by
    have above := mul_le_mul high high hK.le (hK.trans_le high).le
    have scaled := mul_le_mul_of_nonneg_left above (AcuteCapRates.denom_pos q).le
    simp only [dot,sub_eq_zero.mp qOn]
    nlinarith only [scaled]
  have approach := qOn
  change sideValue q (advance r.origin r.direction t)=0 at approach
  rw [sideValue_advance] at approach
  have negative : sideValue q r.direction<0 := by
    by_contra! other
    linarith only [approach,outside,mul_nonneg first.1.1.le other]
  have qAway : 0<sideValue q a.direction := by
    change 0<sideValue q (reflected (ms i) r.direction)
    rw [own_turn onQ]
    exact neg_pos.mpr negative
  have out : 0≤dot a.origin a.direction := by
    change 0≤dot z (reflected (ms i) r.direction)
    rw [(radial_reflection onQ r.direction z qOn).1]
    exact radial
  have moving : a.direction≠(0,0) := fun still => by simp [still,sideValue] at qAway
  obtain ⟨N,path⟩ := finite_phase ms p q H K l a slopes away moving cover
  exact .bounce _ _ _ first.1 first.2
    (exterior_phase_escapes slopes levels hK nearRight farRight path ⟨out,bound,.inl ⟨qOn,high,qAway⟩⟩)

/-- In the normalized obtuse case, every trapped first-hit itinerary
confines its flights to the far level for all choices of the slopes. -/
theorem trap_confined {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q)
    (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ k, (∀ s, 0≤s → s≤t k → (advance (r k).origin (r k).direction s).2≤K) ∧
      ((side (ms (i k)) p 0 ∨ side (ms (i k)) q 0) → (advance (r k).origin (r k).direction (t k)).2<K) := by
  have slopes := pneg.trans qpos
  have pq : P≠Q := by
    intro same
    subst Q
    exact ObtuseCornerReduction.slopes_distinct pLine qLine slopes.ne
  obtain ⟨_,reaches⟩ := ObtuseCornerReduction.necessary ms P Q C D p q H K x y
    pneg qpos height below levels left right wide complete pLine qLine nearLine farLine trapped
  have qPositive := ObtuseFarDescent.positive_from_apex qLine (MirrorSeparation.reflecting_closed apex)
    (disjoint P Q pq) (height.trans below) (MirrorSeparation.reflecting_closed reaches.1)
  have startMem : (ms Q).startPoint ∈ (ms Q).closedSegment :=
    ⟨0,le_rfl,by norm_num,by simp [advance]⟩
  have endMem : (ms Q).endPoint ∈ (ms Q).closedSegment := by
    refine ⟨1,by norm_num,le_rfl,Prod.ext ?_ ?_⟩ <;> simp [advance,Mirror.tangent]
  let l := min (ms Q).startPoint.2 (ms Q).endPoint.2
  have lpos : 0<l := lt_min (qPositive _ startMem) (qPositive _ endMem)
  have uniformCover (j : Fin n) : base (ms j) H ∨ base (ms j) K ∨ side (ms j) p 0 ∨
      (side (ms j) q 0 ∧ l≤(ms j).startPoint.2 ∧ l≤(ms j).endPoint.2) := by
    rcases complete j with rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inl pLine))
    · exact .inr (.inr (.inr ⟨qLine,min_le_left _ _,min_le_right _ _⟩))
    · exact .inl nearLine
    · exact .inr (.inl farLine)
  apply ObtuseShallowCeiling.trap_confined_of_exterior_escape ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
    _ r i t origin steps
  intro _ nearRight farRight a j s first onQ outside high up ratio
  have hK := height.trans (below.trans levels)
  have vx : 0≤a.direction.1 := by
    by_contra! negative
    linarith only [up,ratio,mul_neg_of_pos_of_neg (neg_pos.mpr pneg) negative]
  let z := advance a.origin a.direction s
  have qCoord : z.1=q*z.2 := sub_eq_zero.mp (at_point onQ first.1)
  have zy : 0<z.2 := hK.trans_le high
  have radial : 0≤dot z a.direction := by
    simp only [dot,qCoord]
    exact add_nonneg (mul_nonneg (mul_pos qpos zy).le vx) (mul_nonneg zy.le up)
  exact high_radial_escapes ms p q H K l slopes levels hK lpos uniformCover nearRight farRight
    first onQ outside high radial

/-- Every open launch arc in a hypothetical trap contains a nonrepeating
trajectory confined below the far level with recurrent inside right contacts. -/
theorem every_arc_recurs_confined {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y horizontal lo hi : ℝ) (axis : horizontal≠0) (interval : lo<hi)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (height : 0<y) (below : y<H) (levels : H<K)
    (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    ∃ u : ℝ, lo<u ∧ u<hi ∧ ¬MirrorWordAvoidance.EventuallyRepeats ms ⟨(x,y),(horizontal,u)⟩ ∧
      ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨(x,y),(horizontal,u)⟩ ∧
        (∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) ∧
        (∀ k s, 0≤s → s≤t k → (advance (r k).origin (r k).direction s).2≤K) ∧
        ∀ N, ∃ k≥N, i k=Q ∧ sideValue q (r k).origin<0 ∧
          min (ms Q).startPoint.2 (ms Q).endPoint.2<(advance (r k).origin (r k).direction (t k)).2 ∧
          (advance (r k).origin (r k).direction (t k)).2<K := by
  obtain ⟨u,uLo,uHi,nonrepeat,r,i,t,initial,steps,recurs⟩ :=
    ObtuseUpperInterior.every_arc_recurs_below_far ms P Q C D p q H K x y horizontal lo hi
      axis interval pneg qpos wide height below levels left right complete pLine qLine nearLine
      farLine apex disjoint trapped
  have origin : (r 0).origin=(x,y) := congrArg Ray.origin initial
  have confined := trap_confined ms P Q C D p q H K x y pneg qpos wide height below levels
    left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  exact ⟨u,uLo,uHi,nonrepeat,r,i,t,initial,steps,fun k => (confined k).1,recurs⟩

end OMA.S_mo_286155.ObtuseRadialCeiling

/- ObtuseTrapRegion -/

namespace OMA.S_mo_286155.ObtuseTrapRegion

open TrapezoidBase ObtuseWedgePhase

/-- A ray stays on one side of a coordinate limit if all reflections
that can stop its progress toward the limit occur strictly before it. -/
private theorem confined_by_turns {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ) (sign edge : ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (start : sign*(r 0).origin.1<edge)
    (late : ∀ j, ∃ k≥j, sign*(r k).direction.1≤0)
    (atTurn : ∀ k, 0<sign*(r k).direction.1 → sign*(r (k+1)).direction.1≤0 →
      sign*(r (k+1)).origin.1<edge) :
    ∀ k s, 0≤s → s≤t k → sign*(advance (r k).origin (r k).direction s).1<edge := by
  have shift (k : ℕ) : sign*(r (k+1)).origin.1 =
      sign*(r k).origin.1+t k*(sign*(r k).direction.1) := by
    rw [(steps k).2]
    change sign*((r k).origin.1+t k*(r k).direction.1)=_
    ring
  have noOutside (k : ℕ) (outside : edge≤sign*(r k).origin.1)
      (toward : 0<sign*(r k).direction.1) : False := by
    have persists (m : ℕ) : edge≤sign*(r (k+m)).origin.1 ∧ 0<sign*(r (k+m)).direction.1 := by
      induction m with
      | zero => simpa only [Nat.add_zero] using And.intro outside toward
      | succ m ih =>
        change edge≤sign*(r (k+m+1)).origin.1 ∧ 0<sign*(r (k+m+1)).direction.1
        have beyond : edge≤sign*(r (k+m+1)).origin.1 := by
          rw [shift]
          exact ih.1.trans (le_add_of_nonneg_right (mul_nonneg (steps (k+m)).1.1.1.le ih.2.le))
        exact ⟨beyond,lt_of_not_ge fun stop => (atTurn (k+m) ih.2 stop).not_ge beyond⟩
    obtain ⟨j,after,stop⟩ := late k
    have stuck := (persists (j-k)).2
    rw [Nat.add_sub_of_le after] at stuck
    exact stuck.not_ge stop
  have origin (k : ℕ) : sign*(r k).origin.1<edge := by
    induction k with
    | zero => exact start
    | succ k ih =>
      by_contra! outside
      have toward : 0<sign*(r k).direction.1 := by
        by_contra! back
        have dx := mul_nonpos_of_nonneg_of_nonpos (steps k).1.1.1.le back
        linarith only [outside,ih,shift k,dx]
      have next := lt_of_not_ge fun stop => (atTurn k toward stop).not_ge outside
      exact noOutside (k+1) outside next
  intro k s time before
  have coord : sign*(advance (r k).origin (r k).direction s).1 =
      sign*(r k).origin.1+s*(sign*(r k).direction.1) := by
    dsimp only [advance]
    ring
  rw [coord]
  by_cases toward : 0≤sign*(r k).direction.1
  · have progress := mul_le_mul_of_nonneg_right before toward
    linarith only [origin (k+1),shift k,progress]
  · have progress := mul_nonpos_of_nonneg_of_nonpos time (le_of_not_ge toward)
    linarith only [origin k,progress]

private theorem flat_x {m : Mirror} {r : Ray} {h t : ℝ} (line : base m h) :
    (afterHit r m t).direction.1=r.direction.1 := by
  have turn := reflected_base line r.direction.1 r.direction.2
  rw [Prod.eta] at turn
  have eq := congrArg Prod.fst turn
  exact eq

/-- In the normalized remaining case, a hypothetical trap confines every
flight to the triangle bounded by the left support, the far support
and the vertical line through the right mirror's highest usable point.
The vertical side and both far corners are unreachable by such a ray. -/
theorem trap_region {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ k s, 0≤s → s≤t k →
      let z := advance (r k).origin (r k).direction s
      let upper := min K (max (ms Q).startPoint.2 (ms Q).endPoint.2)
      (q*upper)/p<z.2 ∧ z.2≤K ∧ p*z.2≤z.1 ∧ p*K<z.1 ∧ z.1<q*upper := by
  let upper := min K (max (ms Q).startPoint.2 (ms Q).endPoint.2)
  obtain ⟨cover,distinct,nearInside,rightAbove,rightIndex⟩ := ObtuseLeftExit.forced_layout ms P Q C D
    p q H K x y pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  have confined := ObtuseRadialCeiling.trap_confined ms P Q C D p q H K x y pneg qpos wide height below levels
    left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  have start : 0≤sideValue p (r 0).origin := by rw [origin]; exact (sub_pos.mpr left).le
  have blocked : ¬Escapes ms (r 0) := by
    intro escape
    have moving : (r 0).direction≠(0,0) := by
      intro still
      have transverse := (steps 0).1.1.2.2
      simp [still] at transverse
    apply trapped
    refine ⟨(r 0).direction,moving,?_⟩
    rw [←origin]
    simpa only [show (⟨(r 0).origin,(r 0).direction⟩ : Ray)=r 0 by cases r 0; rfl] using escape
  have half := ObtuseLeftExit.trapped_starts_right ms p q H K pneg qpos wide (height.trans below) levels
    cover nearInside rightAbove distinct disjoint r i t steps start blocked
  have late := MirrorHorizontalTurns.late_signs ms p q H K pneg.ne qpos.ne'
    cover distinct disjoint r i t steps
  obtain ⟨_,reaches⟩ := ObtuseCornerReduction.necessary ms P Q C D p q H K x y
    pneg qpos height below levels left right wide complete pLine qLine nearLine farLine trapped
  have high := ObtuseShallowCeiling.reflecting_below_top qLine reaches.1
  have need : y<upper := lt_min (below.trans levels) (below.trans high)
  have east : ∀ k s, 0≤s → s≤t k → (advance (r k).origin (r k).direction s).1<q*upper := by
    have x0 : (1:ℝ)*(r 0).origin.1<q*upper := by
      rw [origin,one_mul]
      exact right.trans (mul_lt_mul_of_pos_left need qpos)
    have stop (k : ℕ) : ∃ j≥k, (1:ℝ)*(r j).direction.1≤0 := by simpa only [one_mul] using (late k).1
    have turn (k : ℕ) (forward : 0<(1:ℝ)*(r k).direction.1)
        (back : (1:ℝ)*(r (k+1)).direction.1≤0) : (1:ℝ)*(r (k+1)).origin.1<q*upper := by
      have inside : side (ms (i k)) q 0 ∧ sideValue q (r k).origin<0 := by
        by_contra outside
        have nondec := ObtuseLeftExit.horizontal_nondecrease_except_right ms p q H K cover
          (half k).1 (steps k).1.1 outside
        rw [←(steps k).2] at nondec
        linarith only [nondec,show 0<(r k).direction.1 by simpa using forward,
          show (r (k+1)).direction.1≤0 by simpa using back]
      rw [one_mul,(steps k).2]
      have xEq := sub_eq_zero.mp (at_point inside.1 (steps k).1.1)
      have top := ObtuseShallowCeiling.reflecting_below_top inside.1 (steps k).1.1.2.1
      rw [rightIndex (i k) inside.1] at top
      change (advance (r k).origin (r k).direction (t k)).1<q*upper
      rw [xEq]
      exact mul_lt_mul_of_pos_left (lt_min ((confined k).2 (.inr inside.1)) top) qpos
    simpa only [one_mul] using confined_by_turns r i t 1 (q*upper) steps x0 stop turn
  have west : ∀ k s, 0≤s → s≤t k → p*K<(advance (r k).origin (r k).direction s).1 := by
    have x0 : (-1:ℝ)*(r 0).origin.1< -(p*K) := by
      rw [origin,neg_one_mul,neg_lt_neg_iff]
      exact (mul_lt_mul_of_neg_left (below.trans levels) pneg).trans left
    have stop (k : ℕ) : ∃ j≥k, (-1:ℝ)*(r j).direction.1≤0 := by
      simpa only [neg_one_mul,neg_nonpos] using (late k).2
    have turn (k : ℕ) (forward : 0<(-1:ℝ)*(r k).direction.1)
        (back : (-1:ℝ)*(r (k+1)).direction.1≤0) : (-1:ℝ)*(r (k+1)).origin.1< -(p*K) := by
      rw [neg_one_mul,neg_lt_neg_iff,(steps k).2]
      let z := advance (r k).origin (r k).direction (t k)
      change p*K<z.1
      have hit := (steps k).1.1
      have needed {h : ℝ} (line : base (ms (i k)) h) : False := by
        have vx := flat_x (r := r k) (t := t k) line
        rw [←(steps k).2] at vx
        linarith only [vx,show (r k).direction.1<0 by simpa using forward,
          show 0≤(r (k+1)).direction.1 by simpa using back]
      rcases cover (i k) with onH | onK | onP | onQ
      · exact (needed onH).elim
      · exact (needed onK).elim
      · have xEq : z.1=p*z.2 := sub_eq_zero.mp (at_point onP hit)
        rw [xEq]
        exact mul_lt_mul_of_neg_left ((confined k).2 (.inl onP)) pneg
      · have xEq : z.1=q*z.2 := sub_eq_zero.mp (at_point onQ hit)
        rw [xEq]
        exact (mul_neg_of_neg_of_pos pneg (height.trans (below.trans levels))).trans
          (mul_pos qpos (rightAbove _ onQ z hit.2.1))
    simpa only [neg_one_mul,neg_lt_neg_iff] using confined_by_turns r i t (-1) (-(p*K)) steps x0 stop turn
  intro k s s0 before
  have bank := ObtuseLeftExit.trapped_stays_right ms p q H K pneg qpos wide (height.trans below) levels
    cover nearInside rightAbove distinct disjoint (r k) s s0 (half k).1
    (fun j u early => (steps k).1.2 j u (early.trans_le before)) (half k).2
  have lower := sub_nonneg.mp bank
  have rightWall := east k s s0 before
  have floor : (q*upper)/p<(advance (r k).origin (r k).direction s).2 :=
    (div_lt_iff_of_neg pneg).mpr (by rw [mul_comm]; exact lower.trans_lt rightWall)
  exact ⟨floor, (confined k).1 s s0 before, lower,
    west k s s0 before, rightWall⟩


private theorem endpoints_y_ne {m : Mirror} {q : ℝ} (line : side m q 0) :
    m.startPoint.2≠m.endPoint.2 := by
  intro same
  apply m.nondegenerate (Prod.ext ?_ same)
  rw [line.1,line.2,same]

private theorem tangent_y_ne {m : Mirror} {q : ℝ} (line : side m q 0) :
    m.tangent.2≠0 := sub_ne_zero.mpr (endpoints_y_ne line).symm

private theorem tilted_interior {m : Mirror} {q : ℝ} {z : Point} (line : side m q 0)
    (onLine : sideValue q z=0) (lo : min m.startPoint.2 m.endPoint.2<z.2)
    (hi : z.2<max m.startPoint.2 m.endPoint.2) : z ∈ m.reflectingSegment := by
  let a := m.startPoint.2
  let b := m.endPoint.2
  let u := (z.2-a)/(b-a)
  have ab : a≠b := endpoints_y_ne line
  have equals : u*(b-a)=z.2-a := div_mul_cancel₀ _ (sub_ne_zero.mpr ab.symm)
  change min a b<z.2 at lo
  change z.2<max a b at hi
  have speed : 0<u ∧ u<1 := by
    rcases lt_or_gt_of_ne ab with up | down
    · rw [min_eq_left up.le] at lo
      rw [max_eq_right up.le] at hi
      have den := sub_pos.mpr up
      exact ⟨div_pos (sub_pos.mpr lo) den,(div_lt_iff₀ den).mpr (by linarith only [hi])⟩
    · rw [min_eq_right down.le] at lo
      rw [max_eq_left down.le] at hi
      have den := sub_neg.mpr down
      exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hi) den,
        (div_lt_iff_of_neg den).mpr (by linarith only [lo])⟩
  have yEq : z.2=(advance m.startPoint m.tangent u).2 := by
    change z.2=a+u*(b-a)
    linarith only [equals]
  have xEq : (advance m.startPoint m.tangent u).1=q*(advance m.startPoint m.tangent u).2 := by
    dsimp [advance,Mirror.tangent]
    rw [line.1,line.2]
    ring
  exact ⟨u,speed.1,speed.2,Prod.ext ((sub_eq_zero.mp onLine).trans ((congrArg (q*·) yEq).trans xEq.symm)) yEq⟩

/-- A transverse passage through the right support without reflection
must use the lower gap, even when the right mirror stops below the far level. -/
theorem unreflected_right_crossing_uses_lower_gap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ k s, 0<s → s<t k →
      sideValue q (advance (r k).origin (r k).direction s)=0 →
      sideValue q (r k).direction≠0 →
      (advance (r k).origin (r k).direction s).2≤min (ms Q).startPoint.2 (ms Q).endPoint.2 := by
  have region := trap_region ms P Q C D p q H K x y pneg qpos wide height below levels
    left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  intro k s time before onLine across
  let z := advance (r k).origin (r k).direction s
  have xEq : z.1=q*z.2 := sub_eq_zero.mp onLine
  have xBound := (region k s time.le before.le).2.2.2.2
  change z.1<q*(min K (max (ms Q).startPoint.2 (ms Q).endPoint.2)) at xBound
  rw [xEq] at xBound
  have top : z.2<max (ms Q).startPoint.2 (ms Q).endPoint.2 :=
    (lt_of_mul_lt_mul_left xBound qpos.le).trans_le (min_le_right _ _)
  by_contra! aboveBottom
  have contact := tilted_interior qLine onLine aboveBottom top
  have yChanging : (ms Q).tangent.2≠0 := tangent_y_ne qLine
  have tilt : (ms Q).tangent.1=q*(ms Q).tangent.2 := by
    dsimp [Mirror.tangent]
    rw [qLine.1,qLine.2]
    ring
  have transverse : (r k).direction.1*(ms Q).tangent.2 ≠
      (r k).direction.2*(ms Q).tangent.1 := by
    intro parallel
    rw [tilt] at parallel
    have cancel := mul_ne_zero across yChanging
    apply cancel
    dsimp [sideValue]
    nlinarith only [parallel]
  exact (steps k).1.2 Q s before ⟨time,contact,transverse⟩

end OMA.S_mo_286155.ObtuseTrapRegion

/- ObtuseExteriorClosure -/

namespace OMA.S_mo_286155.ObtuseExteriorClosure

open TrapezoidBase ObtuseWedgePhase

theorem crosses {r : Ray} {q sign t : ℝ} (nonzero : sign≠0) (time : 0<t)
    (fromSide : sign*sideValue q r.origin<0)
    (toSide : 0<sign*sideValue q (advance r.origin r.direction t)) :
    ∃ s, 0<s ∧ s<t ∧ sideValue q (advance r.origin r.direction s)=0 ∧ sideValue q r.direction≠0 := by
  let A := sign*sideValue q r.origin
  let V := sign*sideValue q r.direction
  have passed : 0<A+t*V := by
    rw [sideValue_advance] at toSide
    dsimp only [A,V]
    nlinarith only [toSide]
  have vp : 0<V := by
    by_contra! no
    linarith only [passed,fromSide,mul_nonpos_of_nonneg_of_nonpos time.le no]
  let s := -A/V
  have early : s<t := (div_lt_iff₀ vp).mpr (by linarith only [passed])
  have goalAt : A+s*V=0 := by
    have prod : s*V= -A := div_mul_cancel₀ _ vp.ne'
    linarith only [prod]
  refine ⟨s,div_pos (neg_pos.mpr fromSide) vp,early,?_,?_⟩
  · rw [sideValue_advance]
    apply (mul_eq_zero.mp ?_).resolve_left nonzero
    dsimp only [A,V] at goalAt
    nlinarith only [goalAt]
  · intro zero
    change 0<sign*sideValue q r.direction at vp
    simp [zero] at vp

private theorem both_supports {z : Point} {p q : ℝ} (slopes : p<q)
    (onP : sideValue p z=0) (onQ : sideValue q z=0) : z.1=0 := by
  have left := sub_eq_zero.mp onP
  have right := sub_eq_zero.mp onQ
  have zero : (p-q)*z.2=0 := by nlinarith only [left,right]
  rw [(mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr slopes.ne),mul_zero] at left
  exact left

private theorem approach_from_outside {r : Ray} {q t : ℝ} (time : 0<t)
    (onLine : sideValue q (advance r.origin r.direction t)=0)
    (outside : 0<sideValue q r.origin) : sideValue q r.direction<0 := by
  rw [sideValue_advance] at onLine
  by_contra! away
  linarith only [onLine,outside,mul_nonneg time.le away]

private theorem outside_before_hit {r : Ray} {q t s : ℝ} (before : s<t)
    (onLine : sideValue q (advance r.origin r.direction t)=0)
    (toward : sideValue q r.direction<0) :
    0<sideValue q (advance r.origin r.direction s) := by
  rw [sideValue_advance] at onLine ⊢
  linarith only [onLine,mul_lt_mul_of_neg_right before toward]

/-- Exterior reflections on the right mirror are impossible in a
hypothetical trap. The exterior can only be entered through the lower
gap. The horizontal velocity is nondecreasing until the ray re-enters. -/
theorem right_hits_are_inside {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ k, side (ms (i k)) q 0 → sideValue q (r k).origin<0 := by
  let ell := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let bound := q*ell
  let z (k : ℕ) (s : ℝ) := advance (r k).origin (r k).direction s
  have slopes := pneg.trans qpos
  obtain ⟨cover,distinct,nearShape,_,rightIndex⟩ :=
    ObtuseLeftExit.forced_layout_full ms P Q C D p q H K x y pneg qpos wide height below levels
      left right complete pLine qLine nearLine farLine apex disjoint trapped
  obtain ⟨_,reaches⟩ := ObtuseCornerReduction.necessary ms P Q C D p q H K x y
    pneg qpos height below levels left right wide complete pLine qLine nearLine farLine trapped
  have pq : P≠Q := by
    intro same
    subst Q
    exact ObtuseCornerReduction.slopes_distinct pLine qLine slopes.ne
  have rightPositive := ObtuseFarDescent.positive_from_apex qLine (MirrorSeparation.reflecting_closed apex)
    (disjoint P Q pq) (height.trans below) (MirrorSeparation.reflecting_closed reaches.1)
  have startPoint : (ms Q).startPoint ∈ (ms Q).closedSegment :=
    ⟨0,le_rfl,by norm_num,by simp [advance]⟩
  have endPoint : (ms Q).endPoint ∈ (ms Q).closedSegment := by
    refine ⟨1,by norm_num,le_rfl,Prod.ext ?_ ?_⟩ <;> simp [advance,Mirror.tangent]
  have positive : 0<bound := mul_pos qpos (lt_min (rightPositive _ startPoint) (rightPositive _ endPoint))
  have region := ObtuseTrapRegion.trap_region ms P Q C D p q H K x y pneg qpos wide height below levels
    left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  have lowerGap := ObtuseTrapRegion.unreflected_right_crossing_uses_lower_gap ms P Q C D p q H K x y
    pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
    r i t origin steps
  have late := MirrorHorizontalTurns.late_signs ms p q H K pneg.ne qpos.ne' cover distinct disjoint r i t steps
  have capIn (k : ℕ) {c : ℝ} (line : base (ms (i k)) c) (cap : c=H ∨ c=K) :
      sideValue q (z k (t k))<0 := by
    have hit := (steps k).1.1
    have yEq : (z k (t k)).2=c := base_hit line hit
    change (z k (t k)).1-q*(z k (t k)).2<0
    rw [yEq]
    rcases cap with rfl | rfl
    · exact sub_neg.mpr (nearShape _ line _ hit.2.1).2
    · exact sub_neg.mpr ((region k (t k) hit.1.le le_rfl).2.2.2.2.trans_le
        (mul_le_mul_of_nonneg_left (min_le_left _ _) qpos.le))
  have stepOrigin (k : ℕ) : (r (k+1)).origin=z k (t k) := congrArg Ray.origin (steps k).2
  have crossing_near (k : ℕ) {s : ℝ} (time : 0<s) (before : s<t k)
      (onLine : sideValue q (z k s)=0) (across : sideValue q (r k).direction≠0) :
      (z k s).1≤bound := by
    change (z k s).1≤q*ell
    rw [sub_eq_zero.mp onLine]
    exact mul_le_mul_of_nonneg_left (lowerGap k s time before onLine across) qpos.le
  have nondecreasing (k : ℕ) (notInside : ¬(side (ms (i k)) q 0 ∧ sideValue q (r k).origin<0)) :
      (r k).direction.1≤(r (k+1)).direction.1 := by
    have bank : 0≤sideValue p (r k).origin := by
      apply sub_nonneg.mpr
      simpa only [advance,zero_mul,add_zero] using (region k 0 le_rfl (steps k).1.1.1.le).2.2.1
    rw [(steps k).2]
    exact ObtuseLeftExit.horizontal_nondecrease_except_right ms p q H K cover bank (steps k).1.1 notInside
  have outsideMovesRight (k : ℕ) : ∀ s, 0≤s → s≤t k → 0<sideValue q (z k s) →
      bound<(z k s).1 → 0<(r k).direction.1 := by
    have earlierOrigin (j : ℕ) (s : ℝ) (s0 : 0≤s) (before : s≤t j)
        (outside : 0<sideValue q (z j s)) (past : bound<(z j s).1)
        (vx : (r j).direction.1≤0) :
        0≤sideValue q (r j).origin ∧ bound<(r j).origin.1 := by
      have x0 : bound<(r j).origin.1 := by
        change bound<(r j).origin.1+s*(r j).direction.1 at past
        linarith only [past,mul_nonpos_of_nonneg_of_nonpos s0 vx]
      refine ⟨?_,x0⟩
      by_contra! interior
      have sPos : 0<s := by
        by_contra! zero
        have same := le_antisymm zero s0
        subst s
        simp only [z,advance,zero_mul,add_zero,Prod.eta] at outside
        exact lt_asymm outside interior
      obtain ⟨u,uPos,beforeS,onLine,transverse⟩ := crosses (sign := 1) one_ne_zero sPos
        (by simpa only [one_mul] using interior) (by simpa only [one_mul] using outside)
      have p := crossing_near j uPos (beforeS.trans_le before) onLine transverse
      change (r j).origin.1+u*(r j).direction.1≤bound at p
      change bound<(r j).origin.1+s*(r j).direction.1 at past
      linarith only [p,past,mul_le_mul_of_nonpos_right beforeS.le vx]
    induction k with
    | zero =>
      intro s s0 before outside past
      by_contra! vx
      have earlier := (earlierOrigin 0 s s0 before outside past vx).1
      rw [origin] at earlier
      exact earlier.not_gt (sub_neg.mpr right)
    | succ j ih =>
      intro s s0 before outside past
      by_contra! vx
      obtain ⟨qSide,xSide⟩ := earlierOrigin (j+1) s s0 before outside past vx
      rw [stepOrigin] at qSide xSide
      let loc := z j (t j)
      have hit := (steps j).1.1
      rcases cover (i j) with onH | onK | onP | onQ
      · exact qSide.not_gt (capIn j onH (.inl rfl))
      · exact qSide.not_gt (capIn j onK (.inr rfl))
      · have str : 0<sideValue q loc := by
          by_contra! onOther
          have axis := both_supports slopes (at_point onP hit) (le_antisymm onOther qSide)
          change bound<loc.1 at xSide
          rw [axis] at xSide
          exact positive.not_gt xSide
        have vOld := ih (t j) hit.1.le le_rfl str xSide
        exact vx.not_gt (vOld.trans_le (nondecreasing j (fun h =>
          ObtuseCornerReduction.slopes_distinct onP h.1 slopes.ne)))
      · have qOn : sideValue q loc=0 := at_point onQ hit
        have qRate : 0<sideValue q (r (j+1)).direction := by
          change 0<sideValue q (advance (r (j+1)).origin (r (j+1)).direction s) at outside
          rw [sideValue_advance,stepOrigin,qOn,zero_add] at outside
          exact pos_of_mul_pos_right outside s0
        rw [(steps j).2] at qRate
        change 0<sideValue q (reflected (ms (i j)) (r j).direction) at qRate
        rw [own_turn onQ] at qRate
        have arrives : sideValue q (r j).direction<0 := neg_pos.mp qRate
        have out0 : 0<sideValue q (r j).origin := by
          rw [sideValue_advance] at qOn
          linarith only [qOn,mul_neg_of_pos_of_neg hit.1 arrives]
        have vOld := (nondecreasing j (fun h => lt_asymm h.2 out0)).trans vx
        have mid : t j/2<t j := by linarith only [hit.1]
        have xMid : bound<(z j (t j/2)).1 := by
          change bound<(r j).origin.1+t j*(r j).direction.1 at xSide
          change bound<(r j).origin.1+(t j/2)*(r j).direction.1
          linarith only [xSide,mul_le_mul_of_nonpos_right mid.le vOld]
        exact vOld.not_gt (ih (t j/2) (by linarith only [hit.1]) mid.le
          (outside_before_hit mid qOn arrives) xMid)
  let Guard (j : ℕ) :=
    bound<(r j).origin.1 ∧ 0<(r j).direction.1 ∧
    (0<sideValue q (r j).origin ∨ (sideValue q (r j).origin=0 ∧ 0<sideValue q (r j).direction))
  have guardStep (j : ℕ) (guard : Guard j) : Guard (j+1) := by
    obtain ⟨x0,vx,out⟩ := guard
    have hit := (steps j).1.1
    have positive_x (s : ℝ) (s0 : 0≤s) : bound<(z j s).1 := by
      change bound<(r j).origin.1+s*(r j).direction.1
      exact x0.trans_le (le_add_of_nonneg_right (mul_nonneg s0 vx.le))
    have endQ : 0≤sideValue q (z j (t j)) := by
      by_contra! negative
      rcases out with out0 | ⟨onQ,rate⟩
      · obtain ⟨s,sPos,earlier,onLine,transverse⟩ := crosses (sign := -1) (by norm_num) hit.1
          (by simpa only [neg_one_mul,neg_lt_zero] using out0)
          (by simpa only [neg_one_mul,neg_pos] using negative)
        exact (positive_x s sPos.le).not_ge (crossing_near j sPos earlier onLine transverse)
      · rw [show z j (t j)=advance (r j).origin (r j).direction (t j) from rfl,
          sideValue_advance,onQ,zero_add] at negative
        exact lt_asymm negative (mul_pos hit.1 rate)
    have startQ : 0≤sideValue q (r j).origin := by
      rcases out with strict | eq
      · exact strict.le
      · exact eq.1.ge
    have nextV := vx.trans_le (nondecreasing j (fun h => startQ.not_gt h.2))
    refine ⟨stepOrigin j ▸ positive_x (t j) hit.1.le,nextV,?_⟩
    rcases cover (i j) with onH | onK | onP | onQ
    · exact (endQ.not_gt (capIn j onH (.inl rfl))).elim
    · exact (endQ.not_gt (capIn j onK (.inr rfl))).elim
    · left
      rw [stepOrigin]
      by_contra! atQ
      have axis := both_supports slopes (at_point onP hit) (le_antisymm atQ endQ)
      have boundHit := positive_x (t j) hit.1.le
      rw [axis] at boundHit
      exact positive.not_gt boundHit
    · have qOn : sideValue q (z j (t j))=0 := at_point onQ hit
      right
      refine ⟨stepOrigin j ▸ qOn,?_⟩
      rcases out with side | ⟨atQ,rate⟩
      · have incoming := approach_from_outside hit.1 qOn side
        rw [(steps j).2]
        change 0<sideValue q (reflected (ms (i j)) (r j).direction)
        rw [own_turn onQ]
        exact neg_pos.mpr incoming
      · rw [show z j (t j)=advance (r j).origin (r j).direction (t j) from rfl,
          sideValue_advance,atQ,zero_add] at qOn
        exact ((mul_pos hit.1 rate).ne' qOn).elim
  have noGuard (j : ℕ) (guard : Guard j) : False := by
    have forever (m : ℕ) : Guard (j+m) := by
      induction m with
      | zero => simpa only [Nat.add_zero] using guard
      | succ m ih =>
        rw [Nat.add_succ]
        exact guardStep (j+m) ih
    obtain ⟨k,later,stop⟩ := (late j).1
    have vx := (forever (k-j)).2.1
    rw [Nat.add_sub_of_le later] at vx
    exact vx.not_ge stop
  intro k onQ
  have hit := (steps k).1.1
  have qOn : sideValue q (z k (t k))=0 := at_point onQ hit
  by_contra! notInside
  have outside : 0<sideValue q (r k).origin := by
    by_contra! nonpos
    have zero := le_antisymm nonpos notInside
    rw [show z k (t k)=advance (r k).origin (r k).direction (t k) from rfl,
      sideValue_advance,zero,zero_add] at qOn
    exact mul_ne_zero hit.1.ne' (ObtuseUpperInterior.rate_ne_of_hit onQ hit) qOn
  have negative := approach_from_outside hit.1 qOn outside
  have qId := rightIndex (i k) onQ
  have low : ell<(z k (t k)).2 := by
    have reflects : z k (t k) ∈ (ms Q).reflectingSegment := by simpa only [←qId] using hit.2.1
    exact ObtuseUpperInterior.above_lower_height qLine reflects
  have past : bound<(z k (t k)).1 := by
    change q*ell<(z k (t k)).1
    rw [sub_eq_zero.mp qOn]
    exact mul_lt_mul_of_pos_left low qpos
  have vx : 0<(r k).direction.1 := by
    by_contra! notRight
    have mid : t k/2<t k := by linarith only [hit.1]
    have xMid : bound<(z k (t k/2)).1 := by
      change bound<(r k).origin.1+t k*(r k).direction.1 at past
      change bound<(r k).origin.1+(t k/2)*(r k).direction.1
      linarith only [past,mul_le_mul_of_nonpos_right mid.le notRight]
    exact notRight.not_gt
      (outsideMovesRight k (t k/2) (by linarith only [hit.1]) mid.le
        (outside_before_hit mid qOn negative) xMid)
  have vxAfter := vx.trans_le (nondecreasing k (fun h => lt_asymm h.2 outside))
  refine noGuard (k+1) ⟨stepOrigin k ▸ past,vxAfter,.inr ⟨stepOrigin k ▸ qOn,?_⟩⟩
  rw [(steps k).2]
  change 0<sideValue q (reflected (ms (i k)) (r k).direction)
  rw [own_turn onQ]
  exact neg_pos.mpr negative

/-- After passing outward through the lower right gap, a trapped ray
has one exterior bounce on the left mirror below the apex. The next
flight passes back through the lower gap and hits a horizontal mirror. -/
theorem single_bounce_excursion {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ k s, 0<s → s<t k → sideValue q (advance (r k).origin (r k).direction s)=0 →
      0<sideValue q (r k).direction →
      side (ms (i k)) p 0 ∧ (r (k+1)).origin.2<0 ∧ 0<(r (k+1)).direction.2 ∧
      (base (ms (i (k+1))) H ∨ base (ms (i (k+1))) K) ∧
      ∃ u, 0<u ∧ u<t (k+1) ∧
        sideValue q (advance (r (k+1)).origin (r (k+1)).direction u)=0 ∧
        (advance (r (k+1)).origin (r (k+1)).direction u).2≤min (ms Q).startPoint.2 (ms Q).endPoint.2 := by
  have allInside := right_hits_are_inside ms P Q C D p q H K x y pneg qpos wide height below
    levels left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  have region := ObtuseTrapRegion.trap_region ms P Q C D p q H K x y pneg qpos wide height below levels
    left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  have lowerGap := ObtuseTrapRegion.unreflected_right_crossing_uses_lower_gap ms P Q C D p q H K x y
    pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
    r i t origin steps
  obtain ⟨cover,_,nearShape,_,_⟩ :=
    ObtuseLeftExit.forced_layout_full ms P Q C D p q H K x y pneg qpos wide height below levels
      left right complete pLine qLine nearLine farLine apex disjoint trapped
  let z (j : ℕ) := advance (r j).origin (r j).direction (t j)
  have capInside (j : ℕ) {c : ℝ} (line : base (ms (i j)) c) (h : c=H ∨ c=K) :
      sideValue q (z j)<0 := by
    have atLevel : (z j).2=c := base_hit line (steps j).1.1
    change (z j).1-q*(z j).2<0
    rw [atLevel]
    rcases h with rfl | rfl
    · exact sub_neg.mpr (nearShape _ line _ (steps j).1.1.2.1).2
    · exact sub_neg.mpr ((region j (t j) (steps j).1.1.1.le le_rfl).2.2.2.2.trans_le
        (mul_le_mul_of_nonneg_left (min_le_left _ _) qpos.le))
  intro k s _ before crossed rate
  have exterior : 0<sideValue q (z k) := by
    change 0<sideValue q (advance (r k).origin (r k).direction (t k))
    rw [sideValue_advance]
    rw [sideValue_advance] at crossed
    linarith only [crossed,mul_lt_mul_of_pos_right before rate]
  have onP : side (ms (i k)) p 0 := by
    rcases cover (i k) with line | line | line | line
    · exact (lt_asymm exterior (capInside k line (.inl rfl))).elim
    · exact (lt_asymm exterior (capInside k line (.inr rfl))).elim
    · exact line
    · exact (exterior.ne' (at_point line (steps k).1.1)).elim
  have pLoc : sideValue p (z k)=0 := at_point onP (steps k).1.1
  have after : (r (k+1)).origin=z k := congrArg Ray.origin (steps k).2
  have under : (r (k+1)).origin.2<0 := by
    rw [after]
    change 0<(z k).1-q*(z k).2 at exterior
    rw [sub_eq_zero.mp pLoc,←sub_mul] at exterior
    exact neg_of_mul_pos_right exterior (sub_nonpos.mpr (pneg.trans qpos).le)
  have out0 : 0<sideValue q (r (k+1)).origin := by rw [after]; exact exterior
  have pZero : sideValue p (r (k+1)).origin=0 := by rw [after]; exact pLoc
  have later := (steps (k+1)).1.1
  have cap : base (ms (i (k+1))) H ∨ base (ms (i (k+1))) K := by
    rcases cover (i (k+1)) with line | line | line | line
    · exact .inl line
    · exact .inr line
    · have contact := at_point line later
      rw [sideValue_advance,pZero,zero_add] at contact
      exact (mul_ne_zero later.1.ne' (ObtuseUpperInterior.rate_ne_of_hit line later) contact).elim
    · exact (lt_asymm out0 (allInside (k+1) line)).elim
  have capHigh : H≤(z (k+1)).2 := by
    rcases cap with line | line
    · exact (base_hit line later).ge
    · exact levels.le.trans (base_hit line later).ge
  have upward : 0<(r (k+1)).direction.2 := by
    change H≤(r (k+1)).origin.2+t (k+1)*(r (k+1)).direction.2 at capHigh
    by_contra! no
    linarith only [capHigh,under,height.trans below,mul_nonpos_of_nonneg_of_nonpos later.1.le no]
  have qEnd : sideValue q (z (k+1))<0 := by
    rcases cap with line | line
    · exact capInside (k+1) line (.inl rfl)
    · exact capInside (k+1) line (.inr rfl)
  obtain ⟨u,time,early,onLine,transverse⟩ := crosses (sign := -1) (by norm_num) later.1
    (by simpa only [neg_one_mul,neg_lt_zero] using out0)
    (by simpa only [neg_one_mul,neg_pos] using qEnd)
  exact ⟨onP,under,upward,cap,u,time,early,onLine,lowerGap (k+1) u time early onLine transverse⟩

end OMA.S_mo_286155.ObtuseExteriorClosure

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

/- ObtusePhaseReduction -/

namespace OMA.S_mo_286155.ObtusePhaseReduction

open TrapezoidBase ObtuseWedgePhase

/-- A finite trajectory with the given number of horizontal reflections.
The prefix may also include inclined reflections. -/
inductive Visits {n : ℕ} (ms : Fin n → Mirror) (p q H K : ℝ) : ℕ → Ray → Prop
  | zero (r : Ray) : Visits ms p q H K 0 r
  | inclined {k r i t} (first : First ms r i t) (onSide : side (ms i) p 0 ∨ side (ms i) q 0)
      (tail : Visits ms p q H K k (afterHit r (ms i) t)) : Visits ms p q H K k r
  | horizontal {k r i t} (first : First ms r i t) (onBase : base (ms i) H ∨ base (ms i) K)
      (tail : Visits ms p q H K k (afterHit r (ms i) t)) : Visits ms p q H K (k+1) r

private theorem trapped_tail {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    {i : Fin n} {t : ℝ} (first : First ms r i t) (trapped : ¬Escapes ms r) :
    ¬Escapes ms (afterHit r (ms i) t) := by
  intro tail
  exact trapped (.bounce _ _ _ first.1 first.2 tail)

private theorem horizontal_moving {m : Mirror} {h t : ℝ} {r : Ray}
    (line : base m h) (hit : Hit r m t) : (afterHit r m t).direction≠(0,0) := by
  obtain ⟨z,⟨x,y⟩⟩ := r
  change reflected m (x,y)≠(0,0)
  rw [reflected_base line]
  intro stop
  have yy : y=0 := neg_eq_zero.mp (congrArg Prod.snd stop)
  apply hit.2.2
  change x*m.tangent.2=y*m.tangent.1
  simp [Mirror.tangent,line.1,line.2,yy]

private theorem visit_successor {n k j : ℕ} {ms : Fin n → Mirror} {r : Ray}
    {p q H K : ℝ} (path : UntilHorizontal ms p q H K j r) (trapped : ¬Escapes ms r)
    (rest : ∀ a : Ray, a.direction≠(0,0) → ¬Escapes ms a → Visits ms p q H K k a) :
    Visits ms p q H K (k+1) r := by
  induction path with
  | clear moving gap => exact (trapped (.free _ moving gap)).elim
  | horizontal first onBase =>
    apply Visits.horizontal first onBase
    have nonzero := onBase.elim (fun line => horizontal_moving line first.1)
      (fun line => horizontal_moving line first.1)
    exact rest _ nonzero (trapped_tail first trapped)
  | inclined first onSide tail ih =>
    exact .inclined first onSide (ih (trapped_tail first trapped))

/-- A trapped trajectory has arbitrarily many horizontal mirror visits when
one of the two inclined mirrors is separated from their common apex. -/
theorem trapped_visits {n : ℕ} (ms : Fin n → Mirror) (p q H K l : ℝ)
    (slopes : p<q) (away : 0<l)
    (cover : ∀ i, base (ms i) H ∨ base (ms i) K ∨ side (ms i) p 0 ∨
      (side (ms i) q 0 ∧ l≤(ms i).startPoint.2 ∧ l≤(ms i).endPoint.2))
    (k : ℕ) (r : Ray) (moving : r.direction≠(0,0)) (trapped : ¬Escapes ms r) :
    Visits ms p q H K k r := by
  induction k generalizing r with
  | zero => exact .zero _
  | succ k ih =>
    obtain ⟨_,path⟩ := ObtusePhaseTermination.finite_phase ms p q H K l r
      slopes away moving cover
    exact visit_successor path trapped ih

private theorem on_apex {m : Mirror} {q : ℝ} (line : side m q 0)
    (apart : m.endPoint.2-m.startPoint.2≠0)
    (bounds : 0≤ -m.startPoint.2/(m.endPoint.2-m.startPoint.2) ∧
      -m.startPoint.2/(m.endPoint.2-m.startPoint.2)≤1) :
    (0,0) ∈ m.closedSegment := by
  let t := -m.startPoint.2/(m.endPoint.2-m.startPoint.2)
  have z : t*(m.endPoint.2-m.startPoint.2)= -m.startPoint.2 := div_mul_cancel₀ _ apart
  have y : 0=m.startPoint.2+t*(m.endPoint.2-m.startPoint.2) := by linarith
  refine ⟨t,bounds.1,bounds.2,Prod.ext ?_ y⟩
  change 0=m.startPoint.1+t*(m.endPoint.1-m.startPoint.1)
  rw [line.1,line.2]
  calc
    0 = q*(m.startPoint.2+t*(m.endPoint.2-m.startPoint.2)) := by rw [←y,mul_zero]
    _ = _ := by ring

theorem positive_side {m : Mirror} {q y : ℝ} (line : side m q 0)
    (pos : 0<y) (spans : ParallelSliceRegion.spansHeight m y)
    (gap : (0,0) ∉ m.closedSegment) :
    0<m.startPoint.2 ∧ 0<m.endPoint.2 := by
  rcases spans with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · refine ⟨?_,pos.trans hi⟩
    by_contra! negative
    have den := sub_pos.mpr (lo.trans hi)
    apply gap (on_apex line den.ne' ⟨div_nonneg (neg_nonneg.mpr negative) den.le,?_⟩)
    apply (div_le_iff₀ den).mpr
    linarith [pos.trans hi]
  · refine ⟨pos.trans hi,?_⟩
    by_contra! negative
    have den := sub_neg.mpr (lo.trans hi)
    apply gap (on_apex line den.ne ⟨?_,?_⟩)
    · apply (le_div_iff_of_neg den).mpr
      linarith [pos.trans hi]
    · apply (div_le_iff_of_neg den).mpr
      linarith

/-- In the four-mirror cap, all directions are trapped only if every
nonzero launch returns to a horizontal mirror arbitrarily many times.
Disjointness and the two horizontal launch directions imply the required
separation of the non-apex inclined mirror. -/
theorem cap_visits {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (slopes : p<q) (height : 0<y)
    (indices : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (disjoint : Disjoint (ms P).closedSegment (ms Q).closedSegment)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (trapped : ∀ v : Point, v≠(0,0) → ¬Escapes ms ⟨(x,y),v⟩)
    (k : ℕ) (v : Point) (moving : v≠(0,0)) :
    Visits ms p q H K k ⟨(x,y),v⟩ := by
  have inSlice := ParallelSliceRegion.in_region_of_all_trapped ms (x,y) P Q
    (by
      intro i
      rcases indices i with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (near.1.trans near.2.symm))
      · exact .inr (.inr (far.1.trans far.2.symm))) trapped
  have closed : (0,0) ∈ (ms P).closedSegment := by
    obtain ⟨t,lo,hi,pt⟩ := apex
    exact ⟨t,lo.le,hi.le,pt⟩
  have gap : (0,0) ∉ (ms Q).closedSegment :=
    fun atApex => Set.disjoint_left.mp disjoint closed atApex
  obtain ⟨lo,hi⟩ := positive_side qLine height inSlice.2.1 gap
  let l := min (ms Q).startPoint.2 (ms Q).endPoint.2
  apply trapped_visits ms p q H K l slopes (lt_min lo hi) _ k ⟨(x,y),v⟩ moving (trapped v moving)
  intro i
  rcases indices i with rfl|rfl|rfl|rfl
  · exact .inr (.inr (.inl pLine))
  · exact .inr (.inr (.inr ⟨qLine,min_le_left _ _,min_le_right _ _⟩))
  · exact .inl near
  · exact .inr (.inl far)

end OMA.S_mo_286155.ObtusePhaseReduction

/- ObtuseLowerGapMap -/

namespace OMA.S_mo_286155.ObtuseLowerGapMap

open TrapezoidBase ObtuseWedgePhase

/-- Signed angular moment about the apex. -/
noncomputable def moment (z v : Point) : ℝ := z.2*v.1-z.1*v.2

theorem moment_on_flight (o v : Point) (t : ℝ) : moment (advance o v t) v=moment o v := by
  dsimp [moment,advance]
  ring

theorem moment_on_support {z v : Point} {q : ℝ} (onLine : sideValue q z=0) :
    moment z v=z.2*sideValue q v := by
  dsimp [moment,sideValue]
  rw [sub_eq_zero.mp onLine]
  ring

theorem moment_after_turn {m : Mirror} {z v : Point} {p : ℝ}
    (line : side m p 0) (onLine : sideValue p z=0) :
    moment z (reflected m v)= -moment z v := by
  rw [moment_on_support onLine,moment_on_support onLine,own_turn line]
  ring

private theorem rates_difference {m : Mirror} {r : Ray} {p q t : ℝ}
    (line : side m p 0) :
    let a := afterHit r m t
    (sideValue q r.direction+sideValue q a.direction)*(1+p*p) =
      -2*(q-p)*(p*r.direction.1+r.direction.2) := by
  let X := r.direction.1
  let Y := r.direction.2
  let J := AcuteCapRates.kick p X Y
  have form := AcuteCapRates.reflection line r.direction.1 r.direction.2
  rw [Prod.eta] at form
  change (sideValue q r.direction+sideValue q (reflected m r.direction))*(1+p*p)=_
  rw [form]
  change ((X-q*Y)+(X+J-q*(Y-p*J)))*(1+p*p)= -2*(q-p)*(p*X+Y)
  have scale := congrArg (fun z : ℝ => (1+p*q)*z) (AcuteCapRates.kick_eq p X Y)
  change (1+p*q)*(J*(1+p*p))=(1+p*q)*(2*(p*Y-X)) at scale
  nlinarith only [scale]

/-- One reflection below the apex maps the outward right crossing to an
inward one. The return height is determined by the incident direction
and the reflection, independently of the horizontal mirror hit next. -/
theorem gap_transfer {m : Mirror} {r : Ray} {p q t s u : ℝ}
    (slopes : p<q) (line : side m p 0) (hit : Hit r m t)
    (outCross : sideValue q (advance r.origin r.direction s)=0)
    (inCross : sideValue q (advance (afterHit r m t).origin (afterHit r m t).direction u)=0)
    (low : (afterHit r m t).origin.2<0) (uPos : 0<u) :
    let a := afterHit r m t
    let h := (advance r.origin r.direction s).2
    let h' := (advance a.origin a.direction u).2
    let N := sideValue q r.direction
    let D := -sideValue q a.direction
    0<D ∧ h'*D=h*N ∧
      (h'-h)*D*(1+p*p)= -2*(q-p)*h*(p*r.direction.1+r.direction.2) := by
  let a := afterHit r m t
  let z := advance r.origin r.direction s
  let w := advance a.origin a.direction u
  let N := sideValue q r.direction
  let D := -sideValue q a.direction
  have onP : sideValue p a.origin=0 := at_point line hit
  have outside : 0<sideValue q a.origin := by
    change 0<a.origin.1-q*a.origin.2
    rw [sub_eq_zero.mp onP,←sub_mul]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr slopes) low
  have dPos : 0<D := by
    change sideValue q (advance a.origin a.direction u)=0 at inCross
    rw [sideValue_advance] at inCross
    apply neg_pos.mpr
    by_contra! nonneg
    linarith only [inCross,outside,mul_nonneg uPos.le nonneg]
  have flip : moment w a.direction= -moment z r.direction := by
    calc
      _ = moment a.origin a.direction := moment_on_flight _ _ _
      _ = -moment a.origin r.direction := moment_after_turn line onP
      _ = -moment z r.direction := by
        change -moment (advance r.origin r.direction t) r.direction =
          -moment (advance r.origin r.direction s) r.direction
        rw [moment_on_flight,moment_on_flight]
  have amount : w.2*D=z.2*N := by
    rw [moment_on_support inCross,moment_on_support outCross] at flip
    dsimp only [D,N]
    linarith only [flip]
  have difference : (N-D)*(1+p*p)= -2*(q-p)*(p*r.direction.1+r.direction.2) := by
    simpa only [N,D,sub_neg_eq_add] using (rates_difference (r := r) (q := q) (t := t) line)
  refine ⟨dPos,amount,?_⟩
  change (w.2-z.2)*D*(1+p*p)= -2*(q-p)*z.2*(p*r.direction.1+r.direction.2)
  calc
    _ = (w.2*D-z.2*D)*(1+p*p) := by ring
    _ = z.2*((N-D)*(1+p*p)) := by rw [amount]; ring
    _ = _ := by rw [difference]; ring

/-- At an outward crossing of the lower endpoint, a return through the
lower gap forces a nonnegative incident component along the left support. -/
theorem endpoint_direction {m : Mirror} {r : Ray} {p q t s u L : ℝ}
    (slopes : p<q) (line : side m p 0) (hit : Hit r m t)
    (outCross : sideValue q (advance r.origin r.direction s)=0)
    (atEndpoint : (advance r.origin r.direction s).2=L) (lPos : 0<L)
    (inCross : sideValue q (advance (afterHit r m t).origin (afterHit r m t).direction u)=0)
    (returnsLower : (advance (afterHit r m t).origin (afterHit r m t).direction u).2≤L)
    (low : (afterHit r m t).origin.2<0) (uPos : 0<u) :
    0≤p*r.direction.1+r.direction.2 := by
  obtain ⟨dPos,_,law⟩ := gap_transfer slopes line hit outCross inCross low uPos
  rw [atEndpoint] at law
  have nonpos := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr returnsLower) dPos.le)
    (AcuteCapRates.denom_pos p).le
  by_contra! contra
  have scale : 0<2*(q-p)*L := mul_pos (mul_pos (by norm_num) (sub_pos.mpr slopes)) lPos
  have strict := mul_pos scale (neg_pos.mpr contra)
  nlinarith only [law,nonpos,strict]

/-- For a hypothetical trap, the whole downward fan aimed through the
lower gap hits the left mirror below the apex, re-enters the gap, and
then hits one of the horizontal mirrors. -/
theorem first_after_lower_shot {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (h : ℝ) (hPos : 0<h) (low : h<y)
    (bottom : h≤min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    let ray : Ray := ⟨(x,y),(q*h-x,h-y)⟩
    ∃ (j k : Fin n) (t s u : ℝ), 1<t ∧ First ms ray j t ∧ side (ms j) p 0 ∧
      let a := afterHit ray (ms j) t
      a.origin.2<0 ∧ 0<a.direction.2 ∧ First ms a k s ∧
      (base (ms k) H ∨ base (ms k) K) ∧ 0<u ∧ u<s ∧
      sideValue q (advance a.origin a.direction u)=0 ∧
      (advance a.origin a.direction u).2≤min (ms Q).startPoint.2 (ms Q).endPoint.2 := by
  have slopes := pneg.trans qpos
  let v : Point := (q*h-x,h-y)
  let initial : Ray := ⟨(x,y),v⟩
  have moving : v≠(0,0) := fun stopped =>
    (sub_neg.mpr low).ne (congrArg Prod.snd stopped)
  obtain ⟨r,i,t,first,steps⟩ := MirrorWordAvoidance.infinite_path ms initial moving
    (fun escape => trapped ⟨v,moving,escape⟩)
  have start : (r 0).origin=(x,y) := congrArg Ray.origin first
  have reaches : advance (r 0).origin (r 0).direction 1=(q*h,h) := by
    rw [first]
    apply Prod.ext <;> dsimp [initial,v,advance] <;> ring
  have qOut : 0<sideValue q (r 0).direction := by
    rw [first]
    change 0<q*h-x-q*(h-y)
    linarith only [right]
  obtain ⟨cover,_,_,_,qIndex⟩ := ObtuseLeftExit.forced_layout ms P Q C D p q H K x y
    pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  have afterTip : 1<t 0 := by
    by_contra! beforeTip
    have hit := (steps 0).1.1
    have tpos := hit.1
    have belowCap {c : ℝ} (line : base (ms (i 0)) c) (higher : y<c) : False := by
      have contact := base_hit line hit
      rw [first] at contact
      change y+t 0*(h-y)=c at contact
      linarith only [higher,contact,mul_neg_of_pos_of_neg tpos (sub_neg.mpr low)]
    rcases cover (i 0) with line | line | line | line
    · exact belowCap line below
    · exact belowCap line (below.trans levels)
    · have onP := at_point line hit
      rw [first] at onP
      change x+t 0*(q*h-x)-p*(y+t 0*(h-y))=0 at onP
      have p0 := mul_nonneg (sub_nonneg.mpr beforeTip) (sub_pos.mpr left).le
      have p1 := mul_pos tpos (mul_pos (sub_pos.mpr slopes) hPos)
      nlinarith only [onP,p0,p1]
    · have onQ := at_point line hit
      have qEnd : sideValue q (advance (r 0).origin (r 0).direction 1)=0 := by
        rw [reaches]
        simp [sideValue]
      rw [sideValue_advance] at onQ qEnd
      have order : (t 0-1)*sideValue q (r 0).direction=0 := by nlinarith only [onQ,qEnd]
      have timeOne := sub_eq_zero.mp ((mul_eq_zero.mp order).resolve_right qOut.ne')
      have contact := hit.2.1
      rw [timeOne,reaches,qIndex _ line] at contact
      exact bottom.not_gt (ObtuseUpperInterior.above_lower_height qLine contact)
  have outCross : sideValue q (advance (r 0).origin (r 0).direction 1)=0 := by
    rw [reaches]
    simp [sideValue]
  obtain ⟨line,under,up,cap,u,uPos,early,inCross,hReturn⟩ :=
    ObtuseExteriorClosure.single_bounce_excursion ms P Q C D p q H K x y pneg qpos wide
      height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
      r i t start steps 0 1 zero_lt_one afterTip outCross qOut
  have alive := (steps 0).2
  rw [alive,first] at under up inCross hReturn
  have firstCap := (steps 1).1
  change First ms (r (0+1)) (i 1) (t 1) at firstCap
  rw [alive,first] at firstCap
  refine ⟨i 0,i 1,t 0,t 1,u,afterTip,?_,line,under,up,firstCap,cap,uPos,early,inCross,hReturn⟩
  simpa only [first] using (steps 0).1

/-- If every launch is trapped, the source must lie at or to the right
of the inward normal to the left support drawn through the right mirror's
lower endpoint. This is stronger than requiring a positive source height. -/
theorem necessary_source_margin {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    0<L ∧ L<y ∧ y-L≤(-p)*(x-q*L) := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  have slopes := pneg.trans qpos
  have pq : P≠Q := by
    intro same
    subst Q
    exact ObtuseCornerReduction.slopes_distinct pLine qLine slopes.ne
  have span := ParallelSliceRegion.in_region_of_all_trapped ms (x,y) P Q
    (by
      intro j
      rcases complete j with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (nearLine.1.trans nearLine.2.symm))
      · exact .inr (.inr (farLine.1.trans farLine.2.symm)))
    (fun v move escapes => trapped ⟨v,move,escapes⟩)
  have low : L<y := by
    rcases span.2.1 with ⟨lo,_⟩ | ⟨lo,_⟩
    · exact (min_le_left _ _).trans_lt lo
    · exact (min_le_right _ _).trans_lt lo
  have noApex : (0,0) ∉ (ms Q).closedSegment := fun hit =>
    Set.disjoint_left.mp (disjoint P Q pq) (MirrorSeparation.reflecting_closed apex) hit
  obtain ⟨e1,e2⟩ := ObtusePhaseReduction.positive_side qLine height span.2.1 noApex
  have Lpos : 0<L := lt_min e1 e2
  obtain ⟨j,_,t,_,u,_,first,line,under,_,_,_,uPos,_,inCross,hReturn⟩ :=
    first_after_lower_shot ms P Q C D p q H K x y pneg qpos wide height below levels left right
      complete pLine qLine nearLine farLine apex disjoint L Lpos low le_rfl trapped
  let ray : Ray := ⟨(x,y),(q*L-x,L-y)⟩
  have crosses : advance ray.origin ray.direction 1=(q*L,L) := by
    apply Prod.ext <;> dsimp [ray,advance] <;> ring
  have outCross : sideValue q (advance ray.origin ray.direction 1)=0 := by
    rw [crosses]
    simp [sideValue]
  have dir := endpoint_direction slopes line first.1 outCross (congrArg Prod.snd crosses)
    Lpos inCross hReturn under uPos
  change 0≤p*(q*L-x)+(L-y) at dir
  exact ⟨Lpos,low,by nlinarith only [dir]⟩

end OMA.S_mo_286155.ObtuseLowerGapMap

/- ObtuseLowerGapFan -/

namespace OMA.S_mo_286155.ObtuseLowerGapFan

open TrapezoidBase ObtuseWedgePhase ObtuseLowerGapMap

noncomputable def turn (p : ℝ) (v : Point) : Point := AcuteCapRates.turn p v.1 v.2

/-- Coordinate on the indicated horizontal level after reflecting the
shot aimed at the right support at height h in the left support. -/
noncomputable def landing (p q x y c h : ℝ) : ℝ :=
  let o := turn p (x,y)
  let v := turn p (q*h-x,h-y)
  o.1+(c-o.2)*(v.1/v.2)

private theorem turn_projection (p : ℝ) (v : Point) :
    p*(turn p v).1+(turn p v).2=p*v.1+v.2 := by
  dsimp [turn,AcuteCapRates.turn]
  ring

private theorem turn_side (p : ℝ) (v : Point) : sideValue p (turn p v)= -sideValue p v := by
  have k := AcuteCapRates.kick_eq p v.1 v.2
  dsimp [sideValue,turn,AcuteCapRates.turn]
  nlinarith only [k]

private theorem basis (p : ℝ) (a b : Point) : (1+p*p)*moment a b =
    (p*a.1+a.2)*sideValue p b-sideValue p a*(p*b.1+b.2) := by
  dsimp [moment,sideValue]
  ring

private theorem turn_moment (p : ℝ) (a b : Point) : moment (turn p a) (turn p b)= -moment a b := by
  apply mul_left_cancel₀ (AcuteCapRates.denom_pos p).ne'
  rw [basis p (turn p a) (turn p b),turn_projection,turn_projection,turn_side,turn_side,
    show (1+p*p)* -moment a b= -((1+p*p)*moment a b) by ring,basis p a b]
  ring

private theorem turn_advance (p : ℝ) (o v : Point) (t : ℝ) :
    turn p (advance o v t)=advance (turn p o) (turn p v) t := by
  apply Prod.ext <;> dsimp [turn,advance,AcuteCapRates.turn,AcuteCapRates.kick] <;>
    field_simp [(AcuteCapRates.denom_pos p).ne'] <;> ring

private theorem turn_fixed {p : ℝ} {z : Point} (onLine : sideValue p z=0) : turn p z=z := by
  have rates : p*z.2-z.1=0 := by rw [sub_eq_zero.mp onLine,sub_self]
  apply Prod.ext <;> simp [turn,AcuteCapRates.turn,AcuteCapRates.kick,rates]

/-- The coordinate formula gives the actual location of a horizontal
contact following the left reflection. -/
theorem actual_landing {m cap : Mirror} {p q x y c h t s : ℝ}
    (leftLine : side m p 0) (capLine : base cap c)
    (first : Hit ⟨(x,y),(q*h-x,h-y)⟩ m t)
    (up : 0<(afterHit ⟨(x,y),(q*h-x,h-y)⟩ m t).direction.2)
    (second : Hit (afterHit ⟨(x,y),(q*h-x,h-y)⟩ m t) cap s) :
    let a := afterHit ⟨(x,y),(q*h-x,h-y)⟩ m t
    advance a.origin a.direction s=(landing p q x y c h,c) := by
  let r : Ray := ⟨(x,y),(q*h-x,h-y)⟩
  let a := afterHit r m t
  let b := turn p r.origin
  let w := turn p r.direction
  have direction : a.direction=w := AcuteCapRates.reflection leftLine _ _
  have origin : a.origin=advance b w t := by
    change advance r.origin r.direction t=_
    rw [←turn_advance]
    exact (turn_fixed (at_point leftLine first)).symm
  have py : 0<w.2 := direction ▸ up
  have hEq : (advance a.origin a.direction s).2=c := base_hit capLine second
  have clock : (t+s)*w.2=c-b.2 := by
    rw [origin,direction] at hEq
    change b.2+t*w.2+s*w.2=c at hEq
    linarith only [hEq]
  apply Prod.ext
  · rw [origin,direction]
    change b.1+t*w.1+s*w.1=b.1+(c-b.2)*(w.1/w.2)
    have clear : (w.1/w.2)*w.2=w.1 := div_mul_cancel₀ _ py.ne'
    have scaled := congrArg (fun j : ℝ => (w.1/w.2)*j) clock
    calc
      b.1+t*w.1+s*w.1 = b.1+(t+s)*((w.1/w.2)*w.2) := by rw [clear]; ring
      _ = b.1+(c-b.2)*(w.1/w.2) := by linarith only [scaled]
  · exact hEq

/-- As the aim rises along the lower aperture, the two possible cap
landings move strictly to the right whenever the return rays rise. -/
theorem landing_increases {p q x y c l h : ℝ}
    (right : x<q*y) (levels : (turn p (x,y)).2<c) (order : l<h)
    (lowUp : 0<(turn p (q*l-x,l-y)).2) (highUp : 0<(turn p (q*h-x,h-y)).2) :
    landing p q x y c l<landing p q x y c h := by
  let A : Point := (q*l-x,l-y)
  let B : Point := (q*h-x,h-y)
  have diff : moment A B = -(h-l)*(q*y-x) := by
    dsimp [moment,A,B]
    ring
  have pos : 0<moment (turn p A) (turn p B) := by
    rw [turn_moment,diff]
    nlinarith only [mul_pos (sub_pos.mpr order) (sub_pos.mpr right)]
  have steer : (turn p A).1/(turn p A).2<(turn p B).1/(turn p B).2 := by
    apply (div_lt_div_iff₀ lowUp highUp).mpr
    dsimp [moment] at pos
    linarith only [pos]
  unfold landing
  have moved := mul_lt_mul_of_pos_left steer (sub_pos.mpr levels)
  linarith only [moved]

/-- The geometric source margin implies the virtual source lies below
the apex, and is strict about the side of the left normal. -/
theorem virtual_source_below {p q x y L : ℝ} (pneg : p<0) (wide : 1+p*q≤0)
    (positive : 0<L) (right : x<q*y)
    (margin : y-L≤(-p)*(x-q*L)) :
    1+p*q<0 ∧ (turn p (x,y)).2< -y := by
  have wall : y+p*x≤(1+p*q)*L := by nlinarith only [margin]
  have strict : 1+p*q<0 := by
    by_contra! nonneg
    have eq := le_antisymm wide nonneg
    have side := mul_lt_mul_of_neg_left right pneg
    have a := congrArg (fun u : ℝ => u*L) eq
    have b := congrArg (fun u : ℝ => u*y) eq
    nlinarith only [wall,side,a,b]
  have source : y+p*x<0 := wall.trans_lt (mul_neg_of_neg_of_pos strict positive)
  have law : ((turn p (x,y)).2+y)*(1+p*p)=2*(y+p*x) := by
    have scaled := congrArg (fun u : ℝ => p*u) (AcuteCapRates.kick_eq p x y)
    dsimp [turn,AcuteCapRates.turn]
    nlinarith only [scaled]
  have prod : ((turn p (x,y)).2+y)*(1+p*p)<0 := law.trans_lt
    (mul_neg_of_pos_of_neg (by norm_num) source)
  have sign := neg_of_mul_neg_left prod (AcuteCapRates.denom_pos p).le
  exact ⟨strict,by linarith only [sign]⟩

/-- In a hypothetical trap the entire fan below the lower endpoint
returns at a lower height. Its candidate horizontal coordinates are
strictly ordered, and the actual next hit uses one of those coordinates. -/
theorem trapped_fan {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    (∀ c, H≤c → StrictMonoOn (landing p q x y c) (Set.Ioc 0 L)) ∧
    ∀ h, 0<h → h≤L →
      let ray : Ray := ⟨(x,y),(q*h-x,h-y)⟩
      ∃ (j k : Fin n) (t s u c : ℝ), First ms ray j t ∧ side (ms j) p 0 ∧
        let a := afterHit ray (ms j) t
        First ms a k s ∧ base (ms k) c ∧ (c=H ∨ c=K) ∧
        advance a.origin a.direction s=(landing p q x y c h,c) ∧
        let z := advance a.origin a.direction u
        0<u ∧ u<s ∧ sideValue q z=0 ∧ 0<z.2 ∧ z.2≤h ∧ (h<L → z.2<h) := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  obtain ⟨Lpos,Lbelow,margin⟩ := necessary_source_margin ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  obtain ⟨obtuse,virtual⟩ := virtual_source_below pneg wide Lpos right margin
  have shots (h : ℝ) (h0 : 0<h) (hL : h≤L) :=
    first_after_lower_shot ms P Q C D p q H K x y pneg qpos wide height below levels left right
      complete pLine qLine nearLine farLine apex disjoint h h0 (hL.trans_lt Lbelow) hL trapped
  have rising (h : ℝ) (h0 : 0<h) (hL : h≤L) : 0<(turn p (q*h-x,h-y)).2 := by
    obtain ⟨j,_,t,_,_,_,_,line,_,up,_⟩ := shots h h0 hL
    have eq := AcuteCapRates.reflection line (q*h-x) (h-y)
    change 0<(reflected (ms j) (q*h-x,h-y)).2 at up
    rw [eq] at up
    exact up
  refine ⟨?_,?_⟩
  · intro c above a amem b bmem lt
    have level : (turn p (x,y)).2<c := virtual.trans
      ((neg_lt_zero.mpr height).trans_le ((height.trans below).le.trans above))
    exact landing_increases right level lt (rising a amem.1 amem.2) (rising b bmem.1 bmem.2)
  · intro h h0 hL
    let ray : Ray := ⟨(x,y),(q*h-x,h-y)⟩
    obtain ⟨j,k,t,s,u,_,first,line,under,up,second,cap,uPos,early,inCross,_⟩ := shots h h0 hL
    let a := afterHit ray (ms j) t
    let z := advance a.origin a.direction u
    have atAim : advance ray.origin ray.direction 1=(q*h,h) := by
      apply Prod.ext <;> dsimp [ray,advance] <;> ring
    have cross : sideValue q (advance ray.origin ray.direction 1)=0 := by
      rw [atAim]; simp [sideValue]
    have nPos : 0<sideValue q ray.direction := by
      change 0<q*h-x-q*(h-y)
      linarith only [right]
    obtain ⟨dPos,amount,law⟩ := gap_transfer (pneg.trans qpos) line first.1 cross inCross under uPos
    rw [atAim] at amount law
    let D := -sideValue q a.direction
    let alpha := p*(q*h-x)+(h-y)
    change 0<D at dPos
    change z.2*D=h*sideValue q ray.direction at amount
    change (z.2-h)*D*(1+p*p)= -2*(q-p)*h*alpha at law
    have product : 0<z.2*D := by rw [amount]; exact mul_pos h0 nPos
    have returns : 0<z.2 := pos_of_mul_pos_left product dPos.le
    have beta : 0≤p*(q*L-x)+(L-y) := by nlinarith only [margin]
    have rel : alpha=p*(q*L-x)+(L-y)+(1+p*q)*(h-L) := by dsimp [alpha]; ring
    have nonneg : 0≤alpha := by
      rw [rel]
      exact add_nonneg beta (mul_nonneg_of_nonpos_of_nonpos obtuse.le (sub_nonpos.mpr hL))
    have strict (earlyAim : h<L) : 0<alpha := by
      rw [rel]
      exact add_pos_of_nonneg_of_pos beta (mul_pos_of_neg_of_neg obtuse (sub_neg.mpr earlyAim))
    have scaled : 0<2*(q-p)*h := mul_pos
      (mul_pos (by norm_num) (sub_pos.mpr (pneg.trans qpos))) h0
    have smaller : z.2≤h := by
      by_contra! higher
      have bad := mul_pos (mul_pos (sub_pos.mpr higher) dPos) (AcuteCapRates.denom_pos p)
      have good := mul_nonneg scaled.le nonneg
      nlinarith only [bad,good,law]
    have drops (earlyAim : h<L) : z.2<h := by
      by_contra! same
      have bad := mul_nonneg (mul_nonneg (sub_nonneg.mpr same) dPos.le)
        (AcuteCapRates.denom_pos p).le
      have good := mul_pos scaled (strict earlyAim)
      nlinarith only [bad,good,law]
    rcases cap with cap | cap
    · exact ⟨j,k,t,s,u,H,first,line,second,cap,.inl rfl,actual_landing line cap first.1 up second.1,
        uPos,early,inCross,returns,smaller,drops⟩
    · exact ⟨j,k,t,s,u,K,first,line,second,cap,.inr rfl,actual_landing line cap first.1 up second.1,
        uPos,early,inCross,returns,smaller,drops⟩

end OMA.S_mo_286155.ObtuseLowerGapFan

/- ObtuseCapDescent -/

namespace OMA.S_mo_286155.ObtuseCapDescent

open TrapezoidBase ObtuseWedgePhase

noncomputable def descending (Z c X B : ℝ) : Ray := ⟨(Z,c),(X,-B)⟩

noncomputable def boundaryTime (a Z c X B : ℝ) : ℝ := (a*c-Z)/(X+a*B)

noncomputable def boundaryHeight (a Z c X B : ℝ) : ℝ := (Z*B+c*X)/(X+a*B)

private theorem affine_before {r : Ray} {a T s : ℝ} (Tpos : 0<T) :
    sideValue a (advance r.origin r.direction s) =
      (1-s/T)*sideValue a r.origin+(s/T)*sideValue a (advance r.origin r.direction T) := by
  have scaled := div_mul_cancel₀ s Tpos.ne'
  rw [sideValue_advance,sideValue_advance]
  have product := congrArg (fun z : ℝ => z*sideValue a r.direction) scaled
  nlinarith only [product]

private theorem side_before {r : Ray} {a T s : ℝ} (Tpos : 0<T) (s0 : 0≤s) (before : s<T)
    (start : 0<sideValue a r.origin) (finish : 0≤sideValue a (advance r.origin r.direction T)) :
    0<sideValue a (advance r.origin r.direction s) := by
  rw [affine_before Tpos]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr ((div_lt_one Tpos).mpr before)) start)
    (mul_nonneg (div_nonneg s0 Tpos.le) finish)

private theorem side_before_neg {r : Ray} {a T s : ℝ} (Tpos : 0<T) (s0 : 0≤s) (before : s<T)
    (start : sideValue a r.origin<0) (finish : sideValue a (advance r.origin r.direction T)≤0) :
    sideValue a (advance r.origin r.direction s)<0 := by
  rw [affine_before Tpos]
  exact add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (sub_pos.mpr ((div_lt_one Tpos).mpr before)) start)
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg s0 Tpos.le) finish)

private theorem boundary_formula {a Z c X B : ℝ} (nonzero : X+a*B≠0) :
    let r := descending Z c X B
    let T := boundaryTime a Z c X B
    let h := boundaryHeight a Z c X B
    h=c-T*B ∧ advance r.origin r.direction T=(a*h,h) := by
  let T := boundaryTime a Z c X B
  let h := boundaryHeight a Z c X B
  have flight : T*(X+a*B)=a*c-Z := div_mul_cancel₀ _ nonzero
  have atHeight : h*(X+a*B)=Z*B+c*X := div_mul_cancel₀ _ nonzero
  have eq : h=c-T*B := by
    apply mul_right_cancel₀ nonzero
    rw [atHeight]
    have scaled := congrArg (fun x : ℝ => x*B) flight
    nlinarith only [scaled]
  refine ⟨eq,Prod.ext ?_ ?_⟩
  · change Z+T*X=a*h
    rw [eq]
    nlinarith only [flight]
  · change c+T*(-B)=h
    linarith only [eq]

/-- Positive horizontal coordinate at apex level selects the right
boundary. Before that crossing the descending ray is inside both supports. -/
theorem right_boundary {p q Z c X B : ℝ} (pq : p<q) (c0 : 0<c) (down : 0<B)
    (left : p*c<Z) (right : Z<q*c) (apex : 0<Z*B+c*X) :
    let r := descending Z c X B
    let T := boundaryTime q Z c X B
    let h := boundaryHeight q Z c X B
    0<T ∧ 0<h ∧ h<c ∧ h=c-T*B ∧ advance r.origin r.direction T=(q*h,h) ∧
      ∀ s, 0≤s → s<T →
        0<sideValue p (advance r.origin r.direction s) ∧ sideValue q (advance r.origin r.direction s)<0 := by
  let r := descending Z c X B
  let T := boundaryTime q Z c X B
  let h := boundaryHeight q Z c X B
  have rate : 0<X+q*B := by
    apply pos_of_mul_pos_left _ c0.le
    nlinarith only [apex,mul_pos (sub_pos.mpr right) down]
  have Tpos : 0<T := div_pos (sub_pos.mpr right) rate
  have hPos : 0<h := div_pos apex rate
  obtain ⟨clock,point⟩ := boundary_formula rate.ne'
  change h=c-T*B at clock
  change advance r.origin r.direction T=(q*h,h) at point
  have finishP : 0≤sideValue p (advance r.origin r.direction T) := by
    rw [point]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right pq.le hPos.le)
  have finishQ : sideValue q (advance r.origin r.direction T)≤0 := by rw [point]; simp [sideValue]
  refine ⟨Tpos,hPos,by linarith only [clock,mul_pos Tpos down],clock,point,?_⟩
  intro s s0 early
  exact ⟨side_before Tpos s0 early (sub_pos.mpr left) finishP,
    side_before_neg Tpos s0 early (sub_neg.mpr right) finishQ⟩

/-- Nonpositive horizontal coordinate at apex level selects the left
boundary, including the exact shot at the apex when the coordinate is zero. -/
theorem left_boundary {p q Z c X B : ℝ} (pq : p<q) (c0 : 0<c) (down : 0<B)
    (left : p*c<Z) (right : Z<q*c) (apex : Z*B+c*X≤0) :
    let r := descending Z c X B
    let T := boundaryTime p Z c X B
    let h := boundaryHeight p Z c X B
    0<T ∧ 0≤h ∧ h<c ∧ h=c-T*B ∧ advance r.origin r.direction T=(p*h,h) ∧
      ∀ s, 0≤s → s<T →
        0<sideValue p (advance r.origin r.direction s) ∧ sideValue q (advance r.origin r.direction s)<0 := by
  let r := descending Z c X B
  let T := boundaryTime p Z c X B
  let h := boundaryHeight p Z c X B
  have rate : X+p*B<0 := by
    apply neg_of_mul_neg_left _ c0.le
    nlinarith only [apex,mul_pos (sub_pos.mpr left) down]
  have Tpos : 0<T := div_pos_of_neg_of_neg (sub_neg.mpr left) rate
  have hPos : 0≤h := (le_div_iff_of_neg rate).mpr (by simpa only [zero_mul] using apex)
  obtain ⟨clock,point⟩ := boundary_formula rate.ne
  change h=c-T*B at clock
  change advance r.origin r.direction T=(p*h,h) at point
  have finishP : 0≤sideValue p (advance r.origin r.direction T) := by rw [point]; simp [sideValue]
  have finishQ : sideValue q (advance r.origin r.direction T)≤0 := by
    rw [point]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right pq.le hPos)
  refine ⟨Tpos,hPos,by linarith only [clock,mul_pos Tpos down],clock,point,?_⟩
  intro s s0 early
  exact ⟨side_before Tpos s0 early (sub_pos.mpr left) finishP,
    side_before_neg Tpos s0 early (sub_neg.mpr right) finishQ⟩

/-- Before the first geometric side crossing, the only possible hit is
at the near level on a descent from the far level. -/
theorem before_boundary {n : ℕ} {ms : Fin n → Mirror} {p q H K Z c X B T : ℝ}
    (levels : H<K) (down : 0<B) (level : c=H ∨ c=K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (inside : ∀ s, 0≤s → s<T →
      let r := descending Z c X B
      0<sideValue p (advance r.origin r.direction s) ∧ sideValue q (advance r.origin r.direction s)<0)
    {j : Fin n} {s : ℝ} (hit : Hit (descending Z c X B) (ms j) s) (early : s<T) :
    base (ms j) H ∧ c=K ∧ s=(K-H)/B := by
  have path := inside s hit.1.le early
  rcases cover j with onH | onK | onP | onQ
  · have loc := base_hit onH hit
    change c+s*(-B)=H at loc
    have higher : H<c := by linarith only [loc,mul_pos hit.1 down]
    have atK : c=K := level.resolve_left higher.ne'
    rw [atK] at loc
    exact ⟨onH,atK,(eq_div_iff down.ne').mpr (by linarith only [loc])⟩
  · have loc := base_hit onK hit
    change c+s*(-B)=K at loc
    have h := level.elim (fun e => e ▸ levels.le) (fun e => e ▸ le_rfl)
    linarith only [loc,h,mul_pos hit.1 down]
  · exact (path.1.ne' (at_point onP hit)).elim
  · exact (path.2.ne (at_point onQ hit)).elim

/-- Exact near-level obstruction test. The endpoint convention is
inherited from reflectingSegment. -/
theorem near_intercepts {n : ℕ} {ms : Fin n → Mirror} {p q H K Z c X B T t : ℝ} {i : Fin n}
    (levels : H<K) (down : 0<B) (level : c=H ∨ c=K)
    (cover : ObtuseCornerDrift.Supports ms p q H K)
    (inside : ∀ s, 0≤s → s<T →
      let r := descending Z c X B
      0<sideValue p (advance r.origin r.direction s) ∧ sideValue q (advance r.origin r.direction s)<0)
    (first : First ms (descending Z c X B) i t) :
    t<T ↔ c=K ∧ (K-H)/B<T ∧
      ∃ j, base (ms j) H ∧ (Z+(K-H)/B*X,H) ∈ (ms j).reflectingSegment := by
  let s := (K-H)/B
  have atLevel (cK : c=K) :
      advance (descending Z c X B).origin (descending Z c X B).direction s=(Z+s*X,H) := by
    refine Prod.ext rfl ?_
    have eq : s*B=K-H := div_mul_cancel₀ _ down.ne'
    change c+s*(-B)=H
    linarith only [eq,cK]
  constructor
  · intro early
    obtain ⟨onH,cK,time⟩ := before_boundary levels down level cover inside first.1 early
    have mem := first.1.2.1
    change t=s at time
    rw [time,atLevel cK] at mem
    have beforeWall : s<T := by rw [←time]; exact early
    exact ⟨cK,beforeWall,i,onH,mem⟩
  · rintro ⟨cK,early,j,onH,mem⟩
    have time : 0<s := div_pos (sub_pos.mpr levels) down
    have transverse := ObtuseHorizontalReentry.base_transverse onH (v := (X,B)) down
    have flip : X*(ms j).tangent.2≠(-B)*(ms j).tangent.1 := by
      have flat : (ms j).tangent.2=0 := by simp [Mirror.tangent,onH.1,onH.2]
      change X*(ms j).tangent.2≠B*(ms j).tangent.1 at transverse
      rw [flat,mul_zero] at transverse ⊢
      intro zero
      exact transverse (by
        have opposite := congrArg (fun a : ℝ => -a) zero
        simpa only [neg_zero,neg_mul,neg_neg] using opposite)
    have hit : Hit (descending Z c X B) (ms j) s := ⟨time,(atLevel cK).symm ▸ mem,flip⟩
    exact (le_of_not_gt (fun before => first.2 j s before hit)).trans_lt early

/-- The sign test at apex level and the near-level obstruction
determine the next event of each downward cap departure in a trap. -/
theorem trapped_descent {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) (Z c X B : ℝ) (departure : r k=descending Z c X B)
    (level : c=H ∨ c=K) (down : 0<B) (inL : p*c<Z) (inR : Z<q*c) :
    ∃ a, (a=p ∧ Z*B+c*X≤0 ∨ a=q ∧ 0<Z*B+c*X) ∧
      let T := boundaryTime a Z c X B
      let h := boundaryHeight a Z c X B
      0<T ∧ 0≤h ∧ h<c ∧ advance (r k).origin (r k).direction T=(a*h,h) ∧
      ((t k<T ∧ base (ms (i k)) H ∧ c=K ∧ t k=(K-H)/B) ∨
       (t k=T ∧ side (ms (i k)) a 0) ∨
       (T<t k ∧ a=q ∧ h≤min (ms Q).startPoint.2 (ms Q).endPoint.2 ∧
        side (ms (i k)) p 0 ∧ (r (k+1)).origin.2<0 ∧
        (base (ms (i (k+1))) H ∨ base (ms (i (k+1))) K))) := by
  have slopes := pneg.trans qpos
  have hH := height.trans below
  have cPos : 0<c := level.elim (fun eq => eq.symm ▸ hH) (fun eq => eq.symm ▸ hH.trans levels)
  have cHigh : c≤K := level.elim (fun eq => eq.symm ▸ levels.le) (fun eq => eq.symm ▸ le_rfl)
  have geometry : ∃ a, (a=p ∧ Z*B+c*X≤0 ∨ a=q ∧ 0<Z*B+c*X) ∧
      let T := boundaryTime a Z c X B
      let h := boundaryHeight a Z c X B
      0<T ∧ 0≤h ∧ h<c ∧ advance (r k).origin (r k).direction T=(a*h,h) ∧
      (a=q → 0<h) ∧
      ∀ s, 0≤s → s<T → 0<sideValue p (advance (r k).origin (r k).direction s) ∧
        sideValue q (advance (r k).origin (r k).direction s)<0 := by
    rw [departure]
    by_cases apexRight : 0<Z*B+c*X
    · obtain ⟨time,positive,below,_,point,path⟩ := right_boundary slopes cPos down inL inR apexRight
      exact ⟨q,.inr ⟨rfl,apexRight⟩,time,positive.le,below,point,fun _ => positive,path⟩
    · obtain ⟨time,nonneg,below,_,point,path⟩ := left_boundary slopes cPos down inL inR (le_of_not_gt apexRight)
      exact ⟨p,.inl ⟨rfl,le_of_not_gt apexRight⟩,time,nonneg,below,point,fun eq => (slopes.ne eq).elim,path⟩
  obtain ⟨a,chosen,Tpos,nonneg,heightLt,point,positive,path⟩ := geometry
  let T := boundaryTime a Z c X B
  let h := boundaryHeight a Z c X B
  have region := ObtuseTrapRegion.trap_region ms P Q C D p q H K x y pneg qpos wide height below levels
    left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  obtain ⟨cover,_,nearShape,rightAbove,_⟩ :=
    ObtuseLeftExit.forced_layout_full ms P Q C D p q H K x y pneg qpos wide height below levels
      left right complete pLine qLine nearLine farLine apex disjoint trapped
  refine ⟨a,chosen,Tpos,nonneg,heightLt,point,?_⟩
  have hit := (steps k).1.1
  rcases lt_trichotomy (t k) T with early | atWall | late
  · have original : Hit (descending Z c X B) (ms (i k)) (t k) := departure ▸ hit
    have path' := path
    rw [departure] at path'
    exact .inl ⟨early,before_boundary levels down level cover path' original early⟩
  · have pos : advance (r k).origin (r k).direction (t k)=(a*h,h) := by
      rw [atWall]
      exact point
    have onWall : side (ms (i k)) a 0 := by
      rcases cover (i k) with onH | onK | onP | onQ
      · have heightEq := base_hit onH hit
        rw [pos] at heightEq
        change h=H at heightEq
        have inside := nearShape _ onH _ hit.2.1
        rw [pos] at inside
        rcases chosen with ⟨eq,_⟩ | ⟨eq,_⟩
        · have sideBound := inside.1
          change p*H<a*h at sideBound
          rw [eq,heightEq] at sideBound
          exact (lt_irrefl _ sideBound).elim
        · have sideBound := inside.2
          change a*h<q*H at sideBound
          rw [eq,heightEq] at sideBound
          exact (lt_irrefl _ sideBound).elim
      · have heightEq := base_hit onK hit
        rw [pos] at heightEq
        change h=K at heightEq
        have impossible : c≤h := by rw [heightEq]; exact cHigh
        exact (heightLt.not_ge impossible).elim
      · rcases chosen with ⟨eq,_⟩ | ⟨eq,_⟩
        · rwa [eq]
        · have on := at_point onP hit
          rw [pos,eq] at on
          change q*h-p*h=0 at on
          exact ((mul_lt_mul_of_pos_right slopes (positive eq)).ne (sub_eq_zero.mp on).symm).elim
      · rcases chosen with ⟨eq,_⟩ | ⟨eq,_⟩
        · have inside := rightAbove _ onQ _ hit.2.1
          rw [pos] at inside
          change 0<h at inside
          have on := at_point onQ hit
          rw [pos,eq] at on
          change p*h-q*h=0 at on
          exact ((mul_lt_mul_of_pos_right slopes inside).ne (sub_eq_zero.mp on)).elim
        · rwa [eq]
    exact .inr (.inl ⟨atWall,onWall⟩)
  · have closure : a=q := by
      rcases chosen with ⟨eq,_⟩ | ⟨eq,_⟩
      · have atBoundary : sideValue p (advance (r k).origin (r k).direction T)=0 := by
          rw [point,eq]
          simp [sideValue]
        have interior : 0<sideValue p (r k).origin := by
          rw [departure]; exact sub_pos.mpr inL
        have f := atBoundary
        rw [sideValue_advance] at f
        have rate : sideValue p (r k).direction<0 := by
          by_contra! invalid
          linarith only [f,interior,mul_nonneg Tpos.le invalid]
        have boundaryHit : 0≤sideValue p (advance (r k).origin (r k).direction (t k)) :=
          sub_nonneg.mpr (region k (t k) hit.1.le le_rfl).2.2.1
        rw [sideValue_advance] at boundaryHit
        linarith only [boundaryHit,f,mul_lt_mul_of_neg_right late rate]
      · exact eq
    have atRight : sideValue q (advance (r k).origin (r k).direction T)=0 := by
      rw [point,closure]
      simp [sideValue]
    have rate : 0<sideValue q (r k).direction := by
      have s := atRight
      rw [sideValue_advance] at s
      have inside : sideValue q (r k).origin<0 := by rw [departure]; exact sub_neg.mpr inR
      by_contra! invalid
      linarith only [s,inside,mul_nonpos_of_nonneg_of_nonpos Tpos.le invalid]
    have low := ObtuseTrapRegion.unreflected_right_crossing_uses_lower_gap ms P Q C D p q H K x y
      pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
      r i t origin steps k T Tpos late atRight rate.ne'
    rw [point] at low
    obtain ⟨line,under,_,cap,_⟩ := ObtuseExteriorClosure.single_bounce_excursion ms P Q C D p q H K x y
      pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
      r i t origin steps k T Tpos late atRight rate
    exact .inr (.inr ⟨late,closure,low,line,under,cap⟩)


/-- The horizontal coordinate after a ray from a virtual source
reflects at height c and descends to another level. -/
noncomputable def descentX (o : Point) (c u h : ℝ) : ℝ :=
  o.1+(2*c-h-o.2)*u

theorem actual_descent_x {o : Point} {Z c X B h : ℝ} (down : 0<B)
    (arrival : Z=o.1+(c-o.2)*(X/B)) :
    let r := descending Z c X B
    advance r.origin r.direction ((c-h)/B)=(descentX o c (X/B) h,h) := by
  have relation := div_mul_cancel₀ (c-h) down.ne'
  apply Prod.ext
  · change Z+(c-h)/B*X=o.1+(2*c-h-o.2)*(X/B)
    rw [arrival]
    field_simp [down.ne']
    <;> ring
  · change c+(c-h)/B*(-B)=h
    linarith only [relation]

/-- Every fixed-height crossing test orders the fan in the same
direction as its slope, both at the nearer mirror and at the apex. -/
theorem descent_x_increases {o : Point} {c h u v : ℝ}
    (below : o.2<c) (level : h≤c) (order : u<v) :
    descentX o c u h<descentX o c v h := by
  have coef : 0<2*c-h-o.2 := by linarith only [below,level]
  have change := mul_lt_mul_of_pos_left order coef
  dsimp only [descentX]
  linarith only [change]

/-- Normalizing the downward speed leaves the side-crossing height
unchanged. The normalized height is a linear fractional function of slope. -/
theorem normalize_boundary_height {o : Point} {a Z c X B : ℝ}
    (down : 0<B) (across : X+a*B≠0) (arrival : Z=o.1+(c-o.2)*(X/B)) :
    boundaryHeight a Z c X B=descentX o c (X/B) 0/(X/B+a) := by
  have b := div_mul_cancel₀ X down.ne'
  have den : X/B+a≠0 := by
    intro zero
    have eq := congrArg (fun k : ℝ => k*B) zero
    rw [add_mul,b,zero_mul] at eq
    exact across eq
  unfold boundaryHeight descentX
  rw [arrival,sub_zero]
  have num : (o.1+(c-o.2)*(X/B))*B+c*X = B*(o.1+(2*c-o.2)*(X/B)) := by
    have scaled := congrArg (fun k : ℝ => c*k) b
    nlinarith only [scaled]
  have denom : X+a*B=B*(X/B+a) := by nlinarith only [b]
  rw [num,denom]
  exact (div_eq_div_iff (mul_ne_zero down.ne' den) den).mpr (by ring)

/-- Among right-crossing slopes on the same cap, a larger slope
crosses the right support strictly higher. -/
theorem right_crossing_increases {o : Point} {q c u v : ℝ}
    (below : o.2<c) (order : u<v) (toward : 0<q+u)
    (inside : o.1+(c-o.2)*u<q*c) :
    descentX o c u 0/(q+u)<descentX o c v 0/(q+v) := by
  have later : 0<q+v := by linarith only [toward,order]
  have factor : 0<q*(2*c-o.2)-o.1 := by
    have coef := mul_pos (sub_pos.mpr below) toward
    nlinarith only [coef,inside]
  apply (div_lt_div_iff₀ toward later).mpr
  have pos := mul_pos (sub_pos.mpr order) factor
  dsimp only [descentX]
  nlinarith only [pos]

/-- Among left-crossing slopes on the same cap, a larger slope
crosses the left support strictly lower. -/
theorem left_crossing_decreases {o : Point} {p c u v : ℝ}
    (below : o.2<c) (order : u<v) (toward : p+v<0)
    (inside : p*c<o.1+(c-o.2)*v) :
    descentX o c v 0/(p+v)<descentX o c u 0/(p+u) := by
  have earlier : p+u<0 := by linarith only [toward,order]
  have factor : 0<o.1-p*(2*c-o.2) := by
    have coef := mul_neg_of_pos_of_neg (sub_pos.mpr below) toward
    nlinarith only [coef,inside]
  have pos := mul_pos (sub_pos.mpr order) factor
  have test : -descentX o c v 0 / -(p+v)< -descentX o c u 0 / -(p+u) := by
    apply (div_lt_div_iff₀ (neg_pos.mpr toward) (neg_pos.mpr earlier)).mpr
    dsimp only [descentX]
    nlinarith only [pos]
  simpa only [neg_div_neg_eq] using test


/-- Connect the unfolded formula to two actual reflections. The
horizontal reflection preserves the steering ratio from the rising leg. -/
theorem after_lower_fan_cap {m cap : Mirror} {p q x y c aim t s : ℝ}
    (leftLine : side m p 0) (capLine : base cap c)
    (first : Hit ⟨(x,y),(q*aim-x,aim-y)⟩ m t)
    (up : 0<(afterHit ⟨(x,y),(q*aim-x,aim-y)⟩ m t).direction.2)
    (second : Hit (afterHit ⟨(x,y),(q*aim-x,aim-y)⟩ m t) cap s) :
    let a := afterHit ⟨(x,y),(q*aim-x,aim-y)⟩ m t
    let b := afterHit a cap s
    let o := ObtuseLowerGapFan.turn p (x,y)
    let u := a.direction.1/a.direction.2
    b=descending (ObtuseLowerGapFan.landing p q x y c aim) c a.direction.1 a.direction.2 ∧
    ∀ h, advance b.origin b.direction ((c-h)/a.direction.2)=(descentX o c u h,h) := by
  let a := afterHit ⟨(x,y),(q*aim-x,aim-y)⟩ m t
  let b := afterHit a cap s
  let o := ObtuseLowerGapFan.turn p (x,y)
  let L := ObtuseLowerGapFan.landing p q x y c aim
  have actual : advance a.origin a.direction s=(L,c) :=
    ObtuseLowerGapFan.actual_landing leftLine capLine first up second
  have direction := reflected_base capLine a.direction.1 a.direction.2
  rw [Prod.eta] at direction
  have shape : b=descending L c a.direction.1 a.direction.2 := by
    change (⟨advance a.origin a.direction s,reflected cap a.direction⟩ : Ray)=_
    rw [actual,direction]
    rfl
  have turned : a.direction=ObtuseLowerGapFan.turn p (q*aim-x,aim-y) :=
    AcuteCapRates.reflection leftLine (q*aim-x) (aim-y)
  have arrival : L=o.1+(c-o.2)*(a.direction.1/a.direction.2) := by rw [turned]; rfl
  refine ⟨shape,fun h => ?_⟩
  change advance b.origin b.direction ((c-h)/a.direction.2)=(descentX o c (a.direction.1/a.direction.2) h,h)
  rw [shape]
  exact actual_descent_x up arrival

/-- Every downward departure from a cap in a hypothetical trap reaches
another horizontal mirror with at most two intervening tilted hits. -/
theorem next_horizontal_within_two {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) (Z c X B : ℝ) (departure : r k=descending Z c X B)
    (level : c=H ∨ c=K) (down : 0<B) (inL : p*c<Z) (inR : Z<q*c) :
    UntilHorizontal ms p q H K 2 (r k) := by
  obtain ⟨cover,_,_,_,_⟩ := ObtuseLeftExit.forced_layout_full ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  obtain ⟨a,which,_,nonnegative,_,wall,early | atWall | gap⟩ :=
    trapped_descent ms P Q C D p q H K x y pneg qpos wide height below levels left right complete
      pLine qLine nearLine farLine apex disjoint trapped r i t origin steps k Z c X B departure level down inL inR
  · exact .horizontal (steps k).1 (.inl early.2.1)
  · obtain ⟨time,line⟩ := atWall
    let h := boundaryHeight a Z c X B
    have z : advance (r k).origin (r k).direction (t k)=(a*h,h) := by rw [time]; exact wall
    by_cases positive : 0<h
    · have pInside : 0<sideValue p (r k).origin := by rw [departure]; exact sub_pos.mpr inL
      have qInside : sideValue q (r k).origin<0 := by rw [departure]; exact sub_neg.mpr inR
      exact first_positive ms p q H K _ (pneg.trans qpos) wide cover pInside qInside (steps k).1
        (by rw [z]; exact positive)
    · have zero : h=0 := le_antisymm (le_of_not_gt positive) nonnegative
      have apexPoint : (r (k+1)).origin=(0,0) := by
        rw [(steps k).2]
        change advance (r k).origin (r k).direction (t k)=(0,0)
        rw [z,zero,mul_zero]
      have cap : base (ms (i (k+1))) H ∨ base (ms (i (k+1))) K := by
        have impossible {a : ℝ} (l : side (ms (i (k+1))) a 0) : False := by
          have next := (steps (k+1)).1.1
          have contact := at_point l next
          rw [sideValue_advance,apexPoint] at contact
          simp only [sideValue,Prod.fst,Prod.snd,mul_zero,sub_zero,zero_add] at contact
          have rate := ObtuseUpperInterior.rate_ne_of_hit l next
          exact mul_ne_zero next.1.ne' rate contact
        rcases cover (i (k+1)) with h | h | l | l
        · exact .inl h
        · exact .inr h
        · exact (impossible l).elim
        · exact (impossible l).elim
      have incl : side (ms (i k)) p 0 ∨ side (ms (i k)) q 0 := by
        rcases which with ⟨eq,_⟩ | ⟨eq,_⟩
        · exact .inl (eq ▸ line)
        · exact .inr (eq ▸ line)
      apply UntilHorizontal.inclined (steps k).1 incl
      rw [←(steps k).2]
      exact .horizontal (steps (k+1)).1 cap
  · apply UntilHorizontal.inclined (steps k).1 (.inl gap.2.2.2.1)
    rw [←(steps k).2]
    exact .horizontal (steps (k+1)).1 gap.2.2.2.2.2

end OMA.S_mo_286155.ObtuseCapDescent

/- ObtuseCapReturnMap -/

namespace OMA.S_mo_286155.ObtuseCapReturnMap

open TrapezoidBase ObtuseWedgePhase ObtuseLowerGapMap MirrorWordUnfold

/-- Horizontal reflections reverse the angular moment and add twice
the horizontal velocity times the reflecting height. -/
theorem moment_at_horizontal {m : Mirror} {r : Ray} {d t : ℝ}
    (line : base m d) (hit : Hit r m t) :
    moment (afterHit r m t).origin (afterHit r m t).direction =
      2*d*r.direction.1-moment r.origin r.direction := by
  let z := advance r.origin r.direction t
  have h : z.2=d := base_hit line hit
  have turn := reflected_base line r.direction.1 r.direction.2
  rw [Prod.eta] at turn
  change moment z (reflected m r.direction)=_
  rw [turn,←moment_on_flight r.origin r.direction t]
  change moment z (r.direction.1,-r.direction.2)=2*d*r.direction.1-moment z r.direction
  unfold moment
  simp only [h]
  ring

/-- The direction changes along a Follows path by the listed physical
reflections. An all-tilted word preserves the moment up to its parity. -/
theorem tilted_word_transport {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)} {r a : Ray}
    (trace : Follows ms w r a)
    (inclined : ∀ i ∈ w, ∃ slope, side (ms i) slope 0) :
    a.direction=w.foldl (fun v i => reflected (ms i) v) r.direction ∧
      moment a.origin a.direction=(-1:ℝ)^w.length*moment r.origin r.direction := by
  induction trace with
  | nil => simp
  | @hit i t rest r stop first tail ih =>
    have allRest : ∀ j ∈ rest, ∃ slope, side (ms j) slope 0 :=
      fun j mem => inclined j (List.mem_cons_of_mem _ mem)
    obtain ⟨direction,invariant⟩ := ih allRest
    obtain ⟨a,line⟩ := inclined i (by simp)
    let z := advance r.origin r.direction t
    have atLine : sideValue a z=0 := at_point line first.1
    have changeSign : moment (afterHit r (ms i) t).origin (afterHit r (ms i) t).direction =
        -moment r.origin r.direction := by
      change moment z (reflected (ms i) r.direction)=_
      rw [moment_after_turn line atLine]
      change -moment (advance r.origin r.direction t) r.direction=_
      rw [moment_on_flight]
    refine ⟨direction,?_⟩
    rw [invariant,changeSign,List.length_cons,pow_succ]
    ring

/-- A cap return has an explicit horizontal coordinate and departing
moment once the intervening tilt word and target level are known. -/
theorem horizontal_return {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {r a : Ray} {i : Fin n} {t d : ℝ}
    (trace : Follows ms w r a) (inclined : ∀ i ∈ w, ∃ slope, side (ms i) slope 0)
    (cap : Hit a (ms i) t) (line : base (ms i) d) :
    let v := w.foldl (fun v i => reflected (ms i) v) r.direction
    let J := moment r.origin r.direction
    let parity := (-1:ℝ)^w.length
    let b := afterHit a (ms i) t
    v.2≠0 ∧
      b.origin=((d*v.1-parity*J)/v.2,d) ∧ b.direction=(v.1,-v.2) ∧
      moment b.origin b.direction=2*d*v.1-parity*J := by
  obtain ⟨vel,invariant⟩ := tilted_word_transport trace inclined
  have vy : a.direction.2≠0 := by
    intro flat
    have level : (ms i).tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
    exact cap.2.2 (by rw [level,flat,mul_zero,zero_mul])
  let z := advance a.origin a.direction t
  have loc : z.2=d := base_hit line cap
  have amount : moment z a.direction=(-1:ℝ)^w.length*moment r.origin r.direction := by
    change moment (advance a.origin a.direction t) a.direction=_
    rw [moment_on_flight,invariant]
  have x : z.1=(d*a.direction.1-(-1:ℝ)^w.length*moment r.origin r.direction)/a.direction.2 := by
    apply (eq_div_iff vy).mpr
    change z.2*a.direction.1-z.1*a.direction.2 = (-1:ℝ)^w.length*moment r.origin r.direction at amount
    rw [loc] at amount
    linarith only [amount]
  have reflect := reflected_base line a.direction.1 a.direction.2
  rw [Prod.eta] at reflect
  have nextMoment : moment (afterHit a (ms i) t).origin (afterHit a (ms i) t).direction =
      2*d*a.direction.1-(-1:ℝ)^w.length*moment r.origin r.direction := by
    rw [moment_at_horizontal line cap,invariant]
  let v := w.foldl (fun v j => reflected (ms j) v) r.direction
  change a.direction=v at vel
  refine ⟨?_,?_,?_,?_⟩
  · change v.2≠0
    rw [←vel]
    exact vy
  · change z=((d*v.1-(-1:ℝ)^w.length*moment r.origin r.direction)/v.2,d)
    rw [←vel]
    exact Prod.ext x loc
  · change reflected (ms i) a.direction=(v.1,-v.2)
    rw [←vel]
    exact reflect
  · change moment (afterHit a (ms i) t).origin (afterHit a (ms i) t).direction =
      2*d*v.1-(-1:ℝ)^w.length*moment r.origin r.direction
    rw [←vel]
    exact nextMoment

/-- A certified budget for reaching a horizontal mirror supplies the
actual finite word once escape is excluded. -/
theorem word_to_horizontal {n k : ℕ} {ms : Fin n → Mirror} {p q H K : ℝ} {r : Ray}
    (path : UntilHorizontal ms p q H K k r) (trapped : ¬Escapes ms r) :
    ∃ (w : List (Fin n)) (a : Ray) (i : Fin n) (t : ℝ), w.length≤k ∧
      Follows ms w r a ∧ (∀ j ∈ w, side (ms j) p 0 ∨ side (ms j) q 0) ∧
      First ms a i t ∧ (base (ms i) H ∨ base (ms i) K) := by
  induction path with
  | clear moving free => exact (trapped (.free _ moving free)).elim
  | horizontal first atCap =>
    exact ⟨[],_,_,_,Nat.zero_le _,.nil _,by simp,first,atCap⟩
  | @inclined k r i t first line _ ih =>
    obtain ⟨w,a,j,s,len,follows,allInclined,next,atCap⟩ :=
      ih (fun escape => trapped (.bounce r i t first.1 first.2 escape))
    refine ⟨i::w,a,j,s,Nat.succ_le_succ len,.hit first follows,?_,next,atCap⟩
    intro l mem
    rcases List.mem_cons.mp mem with same | rest
    · exact same.symm ▸ line
    · exact allInclined l rest

private theorem words_of_length_two {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {w : List (Fin n)} {r a : Ray} (trace : Follows ms w r a) (short : w.length≤2)
    (tilted : ∀ i ∈ w, i=P ∨ i=Q) :
    w=[] ∨ w=[P] ∨ w=[Q] ∨ w=[P,Q] ∨ w=[Q,P] := by
  rcases w with _ | ⟨j,rest⟩
  · exact .inl rfl
  · have first := tilted j (by simp)
    rcases rest with _ | ⟨k,rest⟩
    · rcases first with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
    · have size : rest.length=0 := by simp only [List.length_cons] at short; omega
      have empty : rest=[] := List.length_eq_zero_iff.mp size
      subst rest
      have last := tilted k (by simp)
      have unique : j≠k := by
        intro same
        subst k
        cases trace with
        | hit first tail =>
          cases tail with
          | hit second _ =>
            exact MirrorSeparation.no_immediate_repeat first.1.2.1 second.1
      rcases first with rfl | rfl <;> rcases last with rfl | rfl
      · exact (unique rfl).elim
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr rfl)))
      · exact (unique rfl).elim

/-- From a horizontal departure inside the wedge in a hypothetical
trap, the next horizontal mirror is reached via one of five words.
The formula gives the full next state and its angular moment. -/
theorem every_cap_return {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) (Z c : ℝ) (atCap : (r k).origin=(Z,c)) (level : c=H ∨ c=K)
    (inL : p*c<Z) (inR : Z<q*c) :
    ∃ (w : List (Fin n)) (a : Ray) (j : Fin n) (s d : ℝ),
      (w=[] ∨ w=[P] ∨ w=[Q] ∨ w=[P,Q] ∨ w=[Q,P]) ∧
      Follows ms w (r k) a ∧ First ms a j s ∧ base (ms j) d ∧ (d=H ∨ d=K) ∧
      let v := w.foldl (fun v i => reflected (ms i) v) (r k).direction
      let J := moment (r k).origin (r k).direction
      let parity := (-1:ℝ)^w.length
      let b := afterHit a (ms j) s
      v.2≠0 ∧ b.origin=((d*v.1-parity*J)/v.2,d) ∧
        b.direction=(v.1,-v.2) ∧ moment b.origin b.direction=2*d*v.1-parity*J := by
  obtain ⟨cover,_,_,_,_⟩ :=
    ObtuseLeftExit.forced_layout_full ms P Q C D p q H K x y pneg qpos wide height below
      levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  have moving (j : ℕ) : (r j).direction≠(0,0) := by
    intro zero
    have transverse := (steps j).1.1.2.2
    simp [zero] at transverse
  have blocked : ∀ j, ¬Escapes ms (r j) := by
    intro j
    induction j with
    | zero =>
      intro escape
      have ray : r 0=⟨(x,y),(r 0).direction⟩ := by
        rw [←origin]
      exact trapped ⟨(r 0).direction,moving 0,ray ▸ escape⟩
    | succ l ih =>
      intro escape
      have step := (steps l).2
      rw [step] at escape
      exact ih (.bounce _ _ _ (steps l).1.1 (steps l).1.2 escape)
  have phase : ∃ N≤2, UntilHorizontal ms p q H K N (r k) := by
    by_cases down : (r k).direction.2<0
    · let X := (r k).direction.1
      let B := -(r k).direction.2
      have shape : r k=ObtuseCapDescent.descending Z c X B := by
        have equality : (r k).direction=(X,-B) := Prod.ext rfl (neg_neg _).symm
        calc
          _ = ⟨(r k).origin,(r k).direction⟩ := by cases r k; rfl
          _ = _ := by rw [atCap,equality] <;> rfl
      exact ⟨2,le_rfl,ObtuseCapDescent.next_horizontal_within_two ms P Q C D p q H K
        x y pneg qpos wide height below levels left right complete pLine qLine nearLine farLine
        apex disjoint trapped r i t origin steps k Z c X B shape level (neg_pos.mpr down) inL inR⟩
    · have positive : 0<(r k).origin.2 := by
        rw [atCap]
        rcases level with rfl | rfl
        · exact height.trans below
        · exact height.trans (below.trans levels)
      have pSide : 0<sideValue p (r k).origin := by rw [atCap]; exact sub_pos.mpr inL
      have qSide : sideValue q (r k).origin<0 := by rw [atCap]; exact sub_neg.mpr inR
      exact ⟨1,by decide,forward ms p q H K _ pneg qpos wide cover positive pSide qSide
        (le_of_not_gt down) (moving k)⟩
  obtain ⟨N,budget,path⟩ := phase
  obtain ⟨w,a,j,s,len,trace,tilted,first,last⟩ := word_to_horizontal path (blocked k)
  have indices (l : Fin n) (mem : l ∈ w) : l=P ∨ l=Q := by
    rcases complete l with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · rcases tilted _ mem with line | line <;> exact (ObtuseCornerReduction.side_not_base line nearLine).elim
    · rcases tilted _ mem with line | line <;> exact (ObtuseCornerReduction.side_not_base line farLine).elim
  have short := words_of_length_two trace (len.trans budget) indices
  have support (l : Fin n) (mem : l∈w) : ∃ a, side (ms l) a 0 := by
    rcases tilted l mem with line | line
    · exact ⟨p,line⟩
    · exact ⟨q,line⟩
  rcases last with near | far
  · exact ⟨w,a,j,s,H,short,trace,first,near,.inl rfl,horizontal_return trace support first.1 near⟩
  · exact ⟨w,a,j,s,K,short,trace,first,far,.inr rfl,horizontal_return trace support first.1 far⟩

end OMA.S_mo_286155.ObtuseCapReturnMap

/- ObtuseSingleTiltBound -/

namespace OMA.S_mo_286155.ObtuseSingleTiltBound

open TrapezoidBase ObtuseWedgePhase MirrorWordUnfold

private theorem unit_bounds {v : Point} (unit : dot v v=1) (down : v.2<0) :
    |v.1| ≤ 1 ∧ -v.2≤1 ∧ 1≤|v.1| + (-v.2) := by
  have positive := neg_pos.mpr down
  have square : |v.1| * |v.1| = v.1*v.1 := by
    rw [←abs_mul,abs_of_nonneg (mul_self_nonneg _)]
  have energy : |v.1| * |v.1| + (-v.2)*(-v.2)=1 := by
    rw [square]
    dsimp only [dot] at unit
    nlinarith only [unit]
  have x : |v.1| ≤ 1 := by
    by_contra! out
    nlinarith only [energy,mul_self_nonneg (-v.2),
      mul_pos (sub_pos.mpr out) (add_pos_of_nonneg_of_pos (abs_nonneg v.1) (by norm_num : (0:ℝ)<1))]
  have y : -v.2≤1 := by
    by_contra! out
    nlinarith only [energy,mul_self_nonneg (|v.1|),
      mul_pos (sub_pos.mpr out) (add_pos positive (by norm_num : (0:ℝ)<1))]
  have xSq := mul_le_mul_of_nonneg_left x (abs_nonneg v.1)
  have ySq := mul_le_mul_of_nonneg_left y positive.le
  exact ⟨x,y,by linarith only [energy,xSq,ySq]⟩

private theorem single_tilt_equations {k : ℝ} {v w : Point}
    (step : w=((AcuteCapRates.turn k v.1 v.2).1,-(AcuteCapRates.turn k v.1 v.2).2)) :
    -v.2+(-w.2)=k*(v.1-w.1) ∧
      (1+k*k)*(-w.2)=2*k*v.1+(k*k-1)*(-v.2) := by
  let J := AcuteCapRates.kick k v.1 v.2
  have exactKick : J*(1+k*k)=2*(k*v.2-v.1) := AcuteCapRates.kick_eq _ _ _
  have flip : -w.2=v.2-k*J := by rw [step]; change -(-(v.2-k*J))=_; ring
  have across : w.1=v.1+J := congrArg Prod.fst step
  constructor
  · rw [flip,across]
    ring
  · rw [flip]
    have scale := congrArg (fun a : ℝ => k*a) exactKick
    nlinarith only [scale]

private theorem single_tilt_progress {k : ℝ} {v w : Point}
    (unit : dot v v=1) (down : v.2<0) (nextDown : w.2<0)
    (step : w=((AcuteCapRates.turn k v.1 v.2).1,-(AcuteCapRates.turn k v.1 v.2).2)) :
    2* |k| ≤ (1+k*k+2* |k|)*(k*(v.1-w.1)) := by
  let B := -v.2
  let C := -w.2
  let D := 1+k*k
  have posB : 0<B := neg_pos.mpr down
  have posC : 0<C := neg_pos.mpr nextDown
  have posD : 0<D := AcuteCapRates.denom_pos k
  have ⟨total,vertical⟩ := single_tilt_equations step
  change B+C=k*(v.1-w.1) at total
  change D*C=2*k*v.1+(k*k-1)*B at vertical
  have kBound : |k*k-1| ≤ D := abs_le.mpr
    ⟨by dsimp [D]; linarith only [mul_self_nonneg k],by dsimp [D]; linarith⟩
  have xBound : 2* |k| * |v.1| ≤ D*(B+C) := by
    have turn : 2*k*v.1=D*C-(k*k-1)*B := by linarith only [vertical]
    calc
      2* |k| * |v.1| = |2*k*v.1| := by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      _=|D*C-(k*k-1)*B| := by rw [turn]
      _≤|D*C| + |(k*k-1)*B| := abs_sub _ _
      _=D*C+|k*k-1| * B := by
        rw [abs_of_nonneg (mul_nonneg posD.le posC.le),abs_mul,abs_of_pos posB]
      _≤D*C+D*B := add_le_add le_rfl (mul_le_mul_of_nonneg_right kBound posB.le)
      _=D*(B+C) := by ring
  have unitSum := (unit_bounds unit down).2.2
  have kNonneg : 0≤2* |k| := mul_nonneg (by norm_num) (abs_nonneg k)
  have product := mul_le_mul_of_nonneg_left unitSum kNonneg
  have cGain := mul_nonneg kNonneg posC.le
  rw [←total]
  change 2* |k| ≤ (D+2* |k|)*(B+C)
  change 2* |k| * 1≤2* |k| * (|v.1| + B) at product
  nlinarith only [xBound,product,cGain]

/-- A fixed inclined support cannot supply arbitrarily many consecutive
one-tilt returns between downward cap departures. The bound is independent
of which horizontal level each return reaches. -/
theorem same_tilt_velocity_bound {k : ℝ} (nonzero : k≠0) (v : ℕ → Point) (N : ℕ)
    (unit : ∀ j≤N, dot (v j) (v j)=1) (down : ∀ j≤N, (v j).2<0)
    (step : ∀ j<N, v (j+1)=((AcuteCapRates.turn k (v j).1 (v j).2).1,
      -(AcuteCapRates.turn k (v j).1 (v j).2).2)) :
    (N:ℝ)≤(1+|k|)^2 := by
  let D := 1+k*k+2* |k|
  have C : 0≤D := by dsimp [D]; linarith only [mul_self_nonneg k,abs_nonneg k]
  have gain (n : ℕ) (within : n≤N) :
      2* |k| * (n:ℝ)≤D*k*((v 0).1-(v n).1) := by
    induction n with
    | zero => simp
    | succ j ih =>
      have earlier : j<N := Nat.lt_of_succ_le within
      have moved := single_tilt_progress (unit j earlier.le) (down j earlier.le)
        (down (j+1) within) (step j earlier)
      change 2* |k| ≤ D*(k*((v j).1-(v (j+1)).1)) at moved
      rw [Nat.cast_succ]
      nlinarith only [moved,ih earlier.le]
  have A := (unit_bounds (unit 0 (Nat.zero_le N)) (down 0 (Nat.zero_le N))).1
  have B := (unit_bounds (unit N le_rfl) (down N le_rfl)).1
  have upper : k*((v 0).1-(v N).1)≤2* |k| := by
    calc
      _≤|k*((v 0).1-(v N).1)| := le_abs_self _
      _=|k| * |(v 0).1-(v N).1| := abs_mul _ _
      _≤|k| * (|(v 0).1| + |(v N).1|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg k)
      _≤|k| * 2 := mul_le_mul_of_nonneg_left (by linarith only [A,B]) (abs_nonneg k)
      _=2* |k| := by ring
  have telescope := (gain N le_rfl).trans (by
    have high := mul_le_mul_of_nonneg_left upper C
    nlinarith only [high] : D*k*((v 0).1-(v N).1)≤2* |k| * D)
  have raw : (N:ℝ)≤D := le_of_mul_le_mul_left telescope (mul_pos (by norm_num) (abs_pos.mpr nonzero))
  have equal : D=(1+|k|)^2 := by
    have square : |k| * |k| = k*k := by rw [←abs_mul,abs_of_nonneg (mul_self_nonneg _)]
    dsimp [D]
    nlinarith only [square]
  rw [←equal]
  exact raw

theorem follows_energy {n : ℕ} {ms : Fin n → Mirror} {r a : Ray} {w : List (Fin n)}
    (path : Follows ms w r a) : dot a.direction a.direction=dot r.direction r.direction := by
  induction path with
  | nil => rfl
  | @hit i t w r a first tail ih =>
    exact ih.trans (ObtuseReturnPressure.conserve_motion _ _)

private theorem follows_direction {n : ℕ} {ms : Fin n → Mirror} {r a : Ray} {w : List (Fin n)}
    (path : Follows ms w r a) :
    a.direction=w.foldl (fun v i => reflected (ms i) v) r.direction := by
  induction path with
  | nil => rfl
  | hit _ _ ih => exact ih

private theorem one_tilt_path_velocity {n : ℕ} {ms : Fin n → Mirror} {i j : Fin n} {r a : Ray} {k c : ℝ}
    (left : side (ms i) k 0) (cap : base (ms j) c)
    (path : Follows ms [i,j] r a) :
    a.direction=((AcuteCapRates.turn k r.direction.1 r.direction.2).1,
      -(AcuteCapRates.turn k r.direction.1 r.direction.2).2) := by
  have columns := follows_direction path
  change a.direction=reflected (ms j) (reflected (ms i) r.direction) at columns
  have tilt := AcuteCapRates.reflection left r.direction.1 r.direction.2
  rw [Prod.eta] at tilt
  rw [columns,tilt]
  let w := AcuteCapRates.turn k r.direction.1 r.direction.2
  have turn := reflected_base cap w.1 w.2
  rw [Prod.eta] at turn
  exact turn

/-- The same bound for physical first-hit trajectories with unit launch
speed, one fixed tilted support, and any horizontal mirror on each return. -/
theorem same_tilt_physical_bound {n : ℕ} {ms : Fin n → Mirror} {k : ℝ}
    (nonzero : k≠0) (r : ℕ → Ray) (N : ℕ)
    (unit : dot (r 0).direction (r 0).direction=1)
    (down : ∀ j≤N, (r j).direction.2<0)
    (steps : ∀ j<N, ∃ (a b : Fin n) (c : ℝ), side (ms a) k 0 ∧ base (ms b) c ∧
      Follows ms [a,b] (r j) (r (j+1))) :
    (N:ℝ)≤(1+|k|)^2 := by
  have energy (j : ℕ) (within : j≤N) : dot (r j).direction (r j).direction=1 := by
    induction j with
    | zero => exact unit
    | succ j ih =>
      have before : j<N := Nat.lt_of_succ_le within
      obtain ⟨_,_,_,_,_,path⟩ := steps j before
      exact (follows_energy path).trans (ih before.le)
  apply same_tilt_velocity_bound nonzero (fun j => (r j).direction) N energy down
  intro j before
  obtain ⟨_,_,_,line,cap,path⟩ := steps j before
  exact one_tilt_path_velocity line cap path

end OMA.S_mo_286155.ObtuseSingleTiltBound

/- ObtuseTiltSwitches -/

namespace OMA.S_mo_286155.ObtuseTiltSwitches

open TrapezoidBase ObtuseWedgePhase MirrorWordUnfold

/-- A word of horizontal reflections preserves the horizontal component
and either preserves or reverses the vertical component. -/
theorem horizontal_transport {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)} {r a : Ray}
    (path : Follows ms w r a) (flat : ∀ i ∈ w, ∃ h, base (ms i) h) :
    a.direction.1=r.direction.1 ∧ a.direction.2=(-1:ℝ)^w.length*r.direction.2 := by
  induction path with
  | nil => simp
  | @hit i t rest r a first tail ih =>
    obtain ⟨x,y⟩ := ih (fun j member => flat j (List.mem_cons_of_mem _ member))
    obtain ⟨h,line⟩ := flat i (by simp)
    have turn := reflected_base line r.direction.1 r.direction.2
    rw [Prod.eta] at turn
    have xEq := congrArg Prod.fst turn
    have yEq := congrArg Prod.snd turn
    change (afterHit r (ms i) t).direction.1=r.direction.1 at xEq
    change (afterHit r (ms i) t).direction.2= -r.direction.2 at yEq
    refine ⟨x.trans xEq,?_⟩
    rw [y,yEq,List.length_cons,pow_succ]
    ring

private theorem sign_power (n : ℕ) : (-1:ℝ)^n=1 ∨ (-1:ℝ)^n= -1 := by
  induction n with
  | zero => exact .inl (pow_zero _)
  | succ n ih =>
    rw [pow_succ]
    rcases ih with sign | sign
    · rw [sign,one_mul]
      exact .inr rfl
    · rw [sign]
      norm_num

/-- Successive hits on the same inclined support, with only horizontal
reflections between them, require a descending second arrival. The horizontal
word reverses the incoming vertical component from the first departure. -/
theorem consecutive_same_support {n : ℕ} {ms : Fin n → Mirror} {i : Fin n} {k t : ℝ}
    {r b : Ray} {w : List (Fin n)} (line : side (ms i) k 0)
    (path : Follows ms w (afterHit r (ms i) t) b)
    (flat : ∀ j ∈ w, ∃ h, base (ms j) h)
    (before : 0<k*sideValue k r.direction) (again : 0<k*sideValue k b.direction) :
    let a := afterHit r (ms i) t
    0<a.direction.2 ∧ b.direction.2<0 ∧
      b.direction=((AcuteCapRates.turn k r.direction.1 r.direction.2).1,
        -(AcuteCapRates.turn k r.direction.1 r.direction.2).2) ∧
      (-1:ℝ)^w.length= -1 := by
  let a := afterHit r (ms i) t
  have away : k*sideValue k a.direction<0 := by
    change k*sideValue k (reflected (ms i) r.direction)<0
    rw [own_turn line,mul_neg]
    exact neg_lt_zero.mpr before
  obtain ⟨flatX,flatY⟩ := horizontal_transport path flat
  have reversed : (-1:ℝ)^w.length= -1 := by
    rcases sign_power w.length with fixed | reversed
    · rw [fixed,one_mul] at flatY
      have same : b.direction=a.direction := Prod.ext flatX flatY
      rw [same] at again
      exact (lt_asymm again away).elim
    · exact reversed
  rw [reversed,neg_one_mul] at flatY
  have upward : 0<a.direction.2 := by
    change 0<k*(b.direction.1-k*b.direction.2) at again
    rw [flatX,flatY] at again
    change k*(a.direction.1-k*a.direction.2)<0 at away
    have measured : 0<2*k*k*a.direction.2 := by nlinarith only [again,away]
    exact pos_of_mul_pos_right measured
      (by nlinarith only [mul_self_nonneg k] : 0≤2*k*k)
  have actual : a.direction=AcuteCapRates.turn k r.direction.1 r.direction.2 := by
    change reflected (ms i) r.direction=_
    have defn := AcuteCapRates.reflection line r.direction.1 r.direction.2
    rw [Prod.eta] at defn
    exact defn
  refine ⟨upward,?_ ,?_ ,reversed⟩
  · rw [flatY]
    exact neg_lt_zero.mpr upward
  · rw [←actual]
    exact Prod.ext flatX flatY

/-- A unit-speed streak on one inclined support has at most
one plus the one-tilt return budget in transitions between inclined hits.
The intermediate horizontal word can have arbitrary length. -/
theorem same_support_run_bound {n : ℕ} {ms : Fin n → Mirror} {k : ℝ}
    (nonzero : k≠0) (r : ℕ → Ray) (N : ℕ)
    (energy : dot (r 0).direction (r 0).direction=1)
    (incidence : ∀ j≤N, 0<k*sideValue k (r j).direction)
    (legs : ∀ j<N, ∃ (i : Fin n) (t : ℝ) (w : List (Fin n)),
      First ms (r j) i t ∧ side (ms i) k 0 ∧
      Follows ms w (afterHit (r j) (ms i) t) (r (j+1)) ∧
      (∀ l ∈ w, ∃ h, base (ms l) h)) :
    (N:ℝ)≤1+(1+|k|)^2 := by
  have unit (j : ℕ) (leN : j≤N) : dot (r j).direction (r j).direction=1 := by
    induction j with
    | zero => exact energy
    | succ j ih =>
      have before : j<N := Nat.lt_of_succ_le leN
      obtain ⟨_,_,_,first,_,path,_⟩ := legs j before
      exact (ObtuseSingleTiltBound.follows_energy (Follows.hit first path)).trans (ih before.le)
  have transform (j : ℕ) (ltN : j<N) :
      (r (j+1)).direction.2<0 ∧ (r (j+1)).direction =
        ((AcuteCapRates.turn k (r j).direction.1 (r j).direction.2).1,
          -(AcuteCapRates.turn k (r j).direction.1 (r j).direction.2).2) := by
    obtain ⟨_,_,_,_,line,path,flat⟩ := legs j ltN
    have step := consecutive_same_support line path flat (incidence j ltN.le)
      (incidence (j+1) ltN)
    exact ⟨step.2.1,step.2.2.1⟩
  cases N with
  | zero =>
    have positive := sq_nonneg (1+|k|)
    simp only [Nat.cast_zero]
    linarith only [positive]
  | succ M =>
    have bound := ObtuseSingleTiltBound.same_tilt_velocity_bound nonzero (fun j => (r (j+1)).direction) M
      (fun j leM => unit (j+1) (Nat.succ_le_succ leM))
      (fun j leM => (transform j (Nat.lt_succ_of_le leM)).1)
      (fun j ltM => (transform (j+1) (Nat.succ_lt_succ ltM)).2)
    rw [Nat.cast_succ]
    linarith only [bound]

/-- In the remaining case, both tilted faces are reached from
the side whose specular reflection raises the vertical component. -/
theorem inward_incidence {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ k, (side (ms (i k)) p 0 → 0<p*sideValue p (r k).direction) ∧
      (side (ms (i k)) q 0 → 0<q*sideValue q (r k).direction) := by
  have region := ObtuseTrapRegion.trap_region ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  have inside := ObtuseExteriorClosure.right_hits_are_inside ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  intro k
  have hit := (steps k).1.1
  constructor
  · intro line
    have onRight : 0≤sideValue p (r k).origin := by
      apply sub_nonneg.mpr
      simpa only [advance,zero_mul,add_zero] using (region k 0 le_rfl hit.1.le).2.2.1
    have contact := at_point line hit
    rw [sideValue_advance] at contact
    have rate : sideValue p (r k).direction<0 := by
      apply lt_of_le_of_ne _ (ObtuseUpperInterior.rate_ne_of_hit line hit)
      by_contra! away
      linarith only [contact,onRight,mul_pos hit.1 away]
    exact mul_pos_of_neg_of_neg pneg rate
  · intro line
    have contact := at_point line hit
    rw [sideValue_advance] at contact
    have rate : 0<sideValue q (r k).direction := by
      by_contra! away
      linarith only [contact,inside k line,mul_nonpos_of_nonneg_of_nonpos hit.1.le away]
    exact mul_pos qpos rate

/-- The weighted horizontal component decreases at a tilted reflection
with this incidence sign, and its vertical component increases. -/
theorem upward_tilt {m : Mirror} {r : Ray} {k t : ℝ} (line : side m k 0)
    (incidence : 0<k*sideValue k r.direction) :
    k*((afterHit r m t).direction.1-r.direction.1)<0 ∧
      r.direction.2<(afterHit r m t).direction.2 := by
  let J := AcuteCapRates.kick k r.direction.1 r.direction.2
  have eq : (k*J)*(1+k*k)= -2*(k*sideValue k r.direction) := by
    have scaled := congrArg (fun z : ℝ => k*z) (AcuteCapRates.kick_eq k r.direction.1 r.direction.2)
    change k*(J*(1+k*k))=k*(2*(k*r.direction.2-r.direction.1)) at scaled
    dsimp only [sideValue]
    nlinarith only [scaled]
  have gain := neg_of_mul_neg_left (eq.trans_lt
    (mul_neg_of_neg_of_pos (by norm_num) incidence)) (AcuteCapRates.denom_pos k).le
  have turn := AcuteCapRates.reflection line r.direction.1 r.direction.2
  rw [Prod.eta] at turn
  change k*((reflected m r.direction).1-r.direction.1)<0 ∧
    r.direction.2<(reflected m r.direction).2
  rw [turn]
  change k*((r.direction.1+J)-r.direction.1)<0 ∧ r.direction.2<r.direction.2-k*J
  constructor <;> nlinarith only [gain]

/-- In every open arc, a hypothetical trap must sustain a nonrepeating,
never-vertical ray that revisits each tilted mirror arbitrarily late. -/
theorem every_arc_visits_both {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y horizontal lo hi : ℝ) (axis : horizontal≠0) (interval : lo<hi)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (height : 0<y) (below : y<H) (levels : H<K)
    (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    ∃ u : ℝ, lo<u ∧ u<hi ∧ ¬MirrorWordAvoidance.EventuallyRepeats ms ⟨(x,y),(horizontal,u)⟩ ∧
      ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨(x,y),(horizontal,u)⟩ ∧
        (∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) ∧
        (∀ k, (r k).direction.1≠0) ∧
        ∀ N, (∃ j≥N, i j=P) ∧ (∃ j≥N, i j=Q) := by
  obtain ⟨cover,different,nearInside,rightAbove,rightIndex⟩ :=
    ObtuseLeftExit.forced_layout ms P Q C D p q H K x y pneg qpos wide height below levels
      left right complete pLine qLine nearLine farLine apex disjoint trapped
  obtain ⟨u,uLo,uHi,trace⟩ := MirrorHorizontalTurns.escapes_or_aperiodic_turns ms (x,y) p q H K horizontal lo hi
    axis interval pneg.ne qpos.ne' cover different disjoint
  have moving : (horizontal,u)≠((0,0) : Point) := fun zero => axis (congrArg Prod.fst zero)
  rcases trace with escaped | ⟨nonrepeat,r,i,t,initial,steps,nonvertical,turns⟩
  · exact (trapped ⟨(horizontal,u),moving,escaped⟩).elim
  have start : (r 0).origin=(x,y) := congrArg Ray.origin initial
  have active := inward_incidence ms P Q C D p q H K x y pneg qpos wide height below levels
    left right complete pLine qLine nearLine farLine apex disjoint trapped r i t start steps
  have flat {j : ℕ} {c : ℝ} (line : base (ms (i j)) c) : (r (j+1)).direction.1=(r j).direction.1 := by
    rw [(steps j).2]
    have turn := reflected_base line (r j).direction.1 (r j).direction.2
    rw [Prod.eta] at turn
    have xEq := congrArg Prod.fst turn
    exact xEq
  have falls (j : ℕ) (noLeft : i j≠P) : (r (j+1)).direction.1≤(r j).direction.1 := by
    rcases complete (i j) with left | right | near | far
    · exact (noLeft left).elim
    · have line : side (ms (i j)) q 0 := right.symm ▸ qLine
      have decreases := (upward_tilt (t := t j) line ((active j).2 line)).1
      rw [←(steps j).2] at decreases
      have neg := neg_of_mul_neg_right decreases qpos.le
      exact (sub_neg.mp neg).le
    · exact (flat (near.symm ▸ nearLine)).le
    · exact (flat (far.symm ▸ farLine)).le
  have rises (j : ℕ) (noRight : i j≠Q) : (r j).direction.1≤(r (j+1)).direction.1 := by
    rcases complete (i j) with left | right | near | far
    · have line : side (ms (i j)) p 0 := left.symm ▸ pLine
      have increases := (upward_tilt (t := t j) line ((active j).1 line)).1
      rw [←(steps j).2] at increases
      have neg : 0<(-p)*((r (j+1)).direction.1-(r j).direction.1) := by
        rw [neg_mul]
        exact neg_pos.mpr increases
      exact (sub_pos.mp (pos_of_mul_pos_right neg (neg_nonneg.mpr pneg.le))).le
    · exact (noRight right).elim
    · exact (flat (near.symm ▸ nearLine)).ge
    · exact (flat (far.symm ▸ farLine)).ge
  refine ⟨u,uLo,uHi,nonrepeat,r,i,t,initial,steps,nonvertical,?_⟩
  intro N
  constructor
  · by_contra absent
    have order : Monotone (fun j : ℕ => -(r (N+j)).direction.1) := by
      apply monotone_nat_of_le_succ
      intro j
      exact neg_le_neg (falls (N+j) (fun same => absent ⟨N+j,Nat.le_add_right _ _,same⟩))
    obtain ⟨a,after,neg⟩ := (turns N).1
    obtain ⟨b,later,pos⟩ := (turns a).2
    have before := order (show a-N≤b-N by omega)
    change -(r (N+(a-N))).direction.1≤ -(r (N+(b-N))).direction.1 at before
    rw [Nat.add_sub_of_le after,Nat.add_sub_of_le (after.trans later)] at before
    linarith only [before,neg,pos]
  · by_contra absent
    have order : Monotone (fun j : ℕ => (r (N+j)).direction.1) := by
      apply monotone_nat_of_le_succ
      intro j
      exact rises (N+j) (fun same => absent ⟨N+j,Nat.le_add_right _ _,same⟩)
    obtain ⟨a,after,pos⟩ := (turns N).2
    obtain ⟨b,later,neg⟩ := (turns a).1
    have before := order (show a-N≤b-N by omega)
    change (r (N+(a-N))).direction.1≤(r (N+(b-N))).direction.1 at before
    rw [Nat.add_sub_of_le after,Nat.add_sub_of_le (after.trans later)] at before
    linarith only [before,neg,pos]


theorem horizontal_drift {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)} {r a : Ray}
    (path : Follows ms w r a) (flat : ∀ i ∈ w, ∃ h, base (ms i) h) :
    ∃ T : ℝ, 0≤T ∧ a.origin.1=r.origin.1+T*r.direction.1 := by
  induction path with
  | nil => exact ⟨0,le_rfl,by ring⟩
  | @hit i t rest r a first tail ih =>
    obtain ⟨T,nonneg,point⟩ := ih (fun j mem => flat j (List.mem_cons_of_mem _ mem))
    obtain ⟨h,line⟩ := flat i (by simp)
    have turn := reflected_base line r.direction.1 r.direction.2
    rw [Prod.eta] at turn
    have xEq := congrArg Prod.fst turn
    change (afterHit r (ms i) t).direction.1=r.direction.1 at xEq
    have firstX : (afterHit r (ms i) t).origin.1=r.origin.1+t*r.direction.1 := rfl
    refine ⟨t+T,add_nonneg first.1.1.le nonneg,?_⟩
    rw [point,firstX,xEq]
    ring

/-- The sign of the height change on a same-support return is the sign
of the weighted horizontal velocity immediately after the first tilt. -/
theorem same_support_height_change {n : ℕ} {ms : Fin n → Mirror} {i j : Fin n}
    {r b : Ray} {k t u : ℝ} {w : List (Fin n)}
    (line₁ : side (ms i) k 0) (line₂ : side (ms j) k 0)
    (first : Hit r (ms i) t) (next : Hit b (ms j) u)
    (path : Follows ms w (afterHit r (ms i) t) b)
    (flat : ∀ j ∈ w, ∃ h, base (ms j) h) :
    let a := afterHit r (ms i) t
    let z := advance b.origin b.direction u
    ∃ T : ℝ, 0<T ∧ k*k*(z.2-a.origin.2)=T*(k*a.direction.1) := by
  let a := afterHit r (ms i) t
  let z := advance b.origin b.direction u
  obtain ⟨T,nonneg,posX⟩ := horizontal_drift path flat
  have sameX := (horizontal_transport path flat).1
  change b.origin.1=a.origin.1+T*a.direction.1 at posX
  change b.direction.1=a.direction.1 at sameX
  have atFirst : a.origin.1=k*a.origin.2 := sub_eq_zero.mp (at_point line₁ first)
  have atNext : z.1=k*z.2 := sub_eq_zero.mp (at_point line₂ next)
  have move : k*(z.2-a.origin.2)=(T+u)*a.direction.1 := by
    rw [mul_sub,←atNext,←atFirst]
    change b.origin.1+u*b.direction.1-a.origin.1=(T+u)*a.direction.1
    rw [posX,sameX]
    ring
  refine ⟨T+u,add_pos_of_nonneg_of_pos nonneg next.1,?_⟩
  calc
    k*k*(z.2-a.origin.2)=k*(k*(z.2-a.origin.2)) := by ring
    _=k*((T+u)*a.direction.1) := by rw [move]
    _=_ := by ring

/-- Three visits to the same inclined support separated only by
horizontal reflections cannot make a valley in the contact heights.
After a weak fall, the next return is strictly lower. -/
theorem same_support_no_valley {n : ℕ} {ms : Fin n → Mirror} {i j l : Fin n}
    {r b c : Ray} {k t u s : ℝ} {w w' : List (Fin n)}
    (line₁ : side (ms i) k 0) (line₂ : side (ms j) k 0) (line₃ : side (ms l) k 0)
    (first : Hit r (ms i) t) (next : Hit b (ms j) u) (last : Hit c (ms l) s)
    (path : Follows ms w (afterHit r (ms i) t) b)
    (tail : Follows ms w' (afterHit b (ms j) u) c)
    (flat : ∀ j ∈ w, ∃ h, base (ms j) h) (flat' : ∀ j ∈ w', ∃ h, base (ms j) h)
    (incidence : 0<k*sideValue k b.direction)
    (fall : (advance b.origin b.direction u).2≤(advance r.origin r.direction t).2) :
    (advance c.origin c.direction s).2<(advance b.origin b.direction u).2 := by
  let a := afterHit r (ms i) t
  let z := afterHit b (ms j) u
  obtain ⟨T,Tpos,earlier⟩ := same_support_height_change line₁ line₂ first next path flat
  obtain ⟨U,Upos,later⟩ := same_support_height_change line₂ line₃ next last tail flat'
  change k*k*(z.origin.2-a.origin.2)=T*(k*a.direction.1) at earlier
  change k*k*((advance c.origin c.direction s).2-z.origin.2)=U*(k*z.direction.1) at later
  change z.origin.2≤a.origin.2 at fall
  have before : k*a.direction.1≤0 := by
    by_contra! positive
    have one := mul_pos Tpos positive
    have two := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg k) (sub_nonpos.mpr fall)
    linarith only [earlier,one,two]
  have same := (horizontal_transport path flat).1
  have changeSpeed := (upward_tilt (t := u) line₂ incidence).1
  change k*(z.direction.1-b.direction.1)<0 at changeSpeed
  change b.direction.1=a.direction.1 at same
  have after : k*z.direction.1<0 := by rw [same] at changeSpeed; linarith only [changeSpeed,before]
  have out := mul_neg_of_pos_of_neg Upos after
  by_contra! higher
  change z.origin.2≤(advance c.origin c.direction s).2 at higher
  have heightGain := mul_nonneg (mul_self_nonneg k) (sub_nonneg.mpr higher)
  linarith only [later,out,heightGain]


theorem horizontal_piece {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ j, First ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    (a b : ℕ) (order : a≤b)
    (flat : ∀ j, a≤j → j<b → ∃ h, base (ms (i j)) h) :
    ∃ w : List (Fin n), Follows ms w (r a) (r b) ∧ ∀ l ∈ w, ∃ h, base (ms l) h := by
  induction b generalizing a with
  | zero =>
    have zero : a=0 := Nat.eq_zero_of_le_zero order
    subst a
    exact ⟨[],.nil _,by simp⟩
  | succ b ih =>
    by_cases same : a=b+1
    · subst a
      exact ⟨[],.nil _,by simp⟩
    · have before : a≤b := by omega
      obtain ⟨w,path,within⟩ := ih a before
        (fun j ja jb => flat j ja (jb.trans (Nat.lt_succ_self b)))
      have next : Follows ms [i b] (r b) (r (b+1)) := by
        rw [(steps b).2]
        exact .hit (steps b).1 (.nil _)
      refine ⟨w++[i b],follows_append path next,?_⟩
      intro l mem
      rcases List.mem_append.mp mem with prior | final
      · exact within l prior
      · have name : l=i b := List.mem_singleton.mp final
        subst l
        exact flat b before (Nat.lt_succ_self b)

/-- The same-support streak bound applies directly to an indexed first-hit
itinerary even if the number of horizontal reflections between visits varies. -/
theorem indexed_same_support_run_bound {n : ℕ} {ms : Fin n → Mirror} {k : ℝ}
    (nonzero : k≠0) (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ j, First ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    (unit : dot (r 0).direction (r 0).direction=1) (visits : ℕ → ℕ) (N : ℕ)
    (ordered : ∀ j<N, visits j<visits (j+1))
    (inclined : ∀ j≤N, side (ms (i (visits j))) k 0)
    (inward : ∀ j≤N, 0<k*sideValue k (r (visits j)).direction)
    (flat : ∀ j<N, ∀ b, visits j<b → b<visits (j+1) → ∃ h, base (ms (i b)) h) :
    (N:ℝ)≤1+(1+|k|)^2 := by
  have sameEnergy (j : ℕ) : dot (r j).direction (r j).direction=1 := by
    induction j with
    | zero => exact unit
    | succ j ih =>
      rw [(steps j).2]
      exact (ObtuseReturnPressure.conserve_motion (ms (i j)) (r j).direction).trans ih
  apply same_support_run_bound nonzero (fun j => r (visits j)) N (sameEnergy _) inward
  intro j before
  obtain ⟨w,path,allFlat⟩ := horizontal_piece r i t steps (visits j+1) (visits (j+1))
    (ordered j before) (fun b h₁ h₂ => flat j before b h₁ h₂)
  rw [(steps (visits j)).2] at path
  exact ⟨i (visits j),t (visits j),w,(steps (visits j)).1,inclined j before.le,path,allFlat⟩

end OMA.S_mo_286155.ObtuseTiltSwitches

/- ObtuseSwitchPosition -/

namespace OMA.S_mo_286155.ObtuseSwitchPosition

open TrapezoidBase ObtuseWedgePhase MirrorWordUnfold

/-- The tilted contacts in a hypothetical trap lie in disjoint horizontal
ranges. The lower right endpoint supplies a uniform positive gap. -/
theorem tilted_contact_gap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    ∀ k, let z := advance (r k).origin (r k).direction (t k)
      (side (ms (i k)) p 0 → (1+p*p)*z.1≤p*p*(q*L)) ∧ (side (ms (i k)) q 0 → q*L<z.1) := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  have slopes := pneg.trans qpos
  have ⟨Lpos,_,_⟩ := ObtuseLowerGapMap.necessary_source_margin ms P Q C D p q H K x y
    pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  obtain ⟨cover,_,nearShape,_,rightIndex⟩ := ObtuseLeftExit.forced_layout_full
    ms P Q C D p q H K x y pneg qpos wide height below levels left right complete
    pLine qLine nearLine farLine apex disjoint trapped
  have region := ObtuseTrapRegion.trap_region ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  have inward := ObtuseTiltSwitches.inward_incidence ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  have lower := ObtuseTrapRegion.unreflected_right_crossing_uses_lower_gap ms P Q C D p q H K x y
    pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
    r i t origin steps
  let z (k : ℕ) := advance (r k).origin (r k).direction (t k)
  have cap_inside (j : ℕ) {c : ℝ} (line : base (ms (i j)) c) (level : c=H ∨ c=K) :
      sideValue q (z j)<0 := by
    have hit := (steps j).1.1
    have yEq : (z j).2=c := base_hit line hit
    change (z j).1-q*(z j).2<0
    rw [yEq]
    rcases level with h | h
    · rw [h] at line ⊢
      exact sub_neg.mpr (nearShape _ line _ hit.2.1).2
    · rw [h]
      exact sub_neg.mpr ((region j (t j) hit.1.le le_rfl).2.2.2.2.trans_le
        (mul_le_mul_of_nonneg_left (min_le_left _ _) qpos.le))
  have start_inside (k : ℕ) (onP : side (ms (i k)) p 0)
      (out : 0<sideValue q (z k)) : sideValue q (r k).origin<0 := by
    cases k with
    | zero => rw [origin]; exact sub_neg.mpr right
    | succ j =>
      have before := (steps j).1.1
      have after := (steps j).2
      have arrive := (steps (j+1)).1.1
      have point : (r (j+1)).origin=z j := congrArg Ray.origin after
      rcases cover (i j) with onH | onK | previousP | previousQ
      · rw [point]; exact cap_inside j onH (.inl rfl)
      · rw [point]; exact cap_inside j onK (.inr rfl)
      · have zero : sideValue p (r (j+1)).origin=0 := by rw [point]; exact at_point previousP before
        have contact := at_point onP arrive
        rw [sideValue_advance,zero,zero_add] at contact
        exact (mul_ne_zero arrive.1.ne' (ObtuseUpperInterior.rate_ne_of_hit onP arrive) contact).elim
      · have zero : sideValue q (r (j+1)).origin=0 := by rw [point]; exact at_point previousQ before
        have rate : sideValue q (r (j+1)).direction<0 := by
          rw [after]
          change sideValue q (reflected (ms (i j)) (r j).direction)<0
          rw [own_turn previousQ]
          exact neg_lt_zero.mpr (pos_of_mul_pos_right ((inward j).2 previousQ) qpos.le)
        change 0<sideValue q (advance (r (j+1)).origin (r (j+1)).direction (t (j+1))) at out
        rw [sideValue_advance,zero,zero_add] at out
        exact (lt_asymm out (mul_neg_of_pos_of_neg arrive.1 rate)).elim
  have nonnegative_Q (k : ℕ) (s : ℝ) (s0 : 0≤s) (within : s≤t k)
      (onQ : sideValue q (advance (r k).origin (r k).direction s)=0) :
      0≤(advance (r k).origin (r k).direction s).2 := by
    let a := advance (r k).origin (r k).direction s
    have bank : p*a.2≤a.1 := (region k s s0 within).2.2.1
    have on : a.1=q*a.2 := sub_eq_zero.mp onQ
    by_contra! negative
    change a.2<0 at negative
    linarith only [on,bank,mul_neg_of_pos_of_neg (sub_pos.mpr slopes) negative]
  change ∀ k : ℕ, (side (ms (i k)) p 0 → (1+p*p)*(z k).1≤p*p*(q*L)) ∧
    (side (ms (i k)) q 0 → q*L<(z k).1)
  intro k
  have hit := (steps k).1.1
  constructor
  · intro onP
    have xEq : (z k).1=p*(z k).2 := sub_eq_zero.mp (at_point onP hit)
    by_cases above : 0≤(z k).2
    · have noRight : (z k).1≤0 := by
        rw [xEq]
        exact mul_nonpos_of_nonpos_of_nonneg pneg.le above
      exact (mul_nonpos_of_nonneg_of_nonpos (AcuteCapRates.denom_pos p).le noRight).trans
        (mul_nonneg (mul_self_nonneg p) (mul_pos qpos Lpos).le)
    · have outside : 0<sideValue q (z k) := by
        change 0<(z k).1-q*(z k).2
        rw [xEq,←sub_mul]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr slopes) (lt_of_not_ge above)
      have inside := start_inside k onP outside
      obtain ⟨s,time,early,atRight,across⟩ := ObtuseExteriorClosure.crosses
        (sign := 1) one_ne_zero hit.1
        (by simpa only [one_mul] using inside) (by simpa only [one_mul] using outside)
      have outRate : 0<sideValue q (r k).direction := by
        rw [sideValue_advance] at atRight
        by_contra! bad
        linarith only [atRight,inside,mul_nonpos_of_nonneg_of_nonpos time.le bad]
      let o := advance (r k).origin (r k).direction s
      have outBound : o.1≤q*L := by
        rw [show o.1=q*o.2 from sub_eq_zero.mp atRight]
        exact mul_le_mul_of_nonneg_left (lower k s time early atRight across) qpos.le
      obtain ⟨_,_,_,_,u,uPos,inEarly,inLine,inHeight⟩ := ObtuseExteriorClosure.single_bounce_excursion
        ms P Q C D p q H K x y pneg qpos wide height below levels left right complete
        pLine qLine nearLine farLine apex disjoint trapped r i t origin steps k s time early atRight outRate
      let a := r (k+1)
      let reentry := advance a.origin a.direction u
      have inBound : reentry.1≤q*L := by
        rw [show reentry.1=q*reentry.2 from sub_eq_zero.mp inLine]
        exact mul_le_mul_of_nonneg_left inHeight qpos.le
      have oPos : 0≤o.2 := nonnegative_Q k s time.le early.le atRight
      have iPos : 0≤reentry.2 := nonnegative_Q (k+1) u uPos.le inEarly.le inLine
      have step := (steps k).2
      have orient : p*a.direction.1+a.direction.2=p*(r k).direction.1+(r k).direction.2 := by
        change p*(r (k+1)).direction.1+(r (k+1)).direction.2=_
        rw [step]
        have turn := AcuteCapRates.reflection onP (r k).direction.1 (r k).direction.2
        rw [Prod.eta] at turn
        change p*(reflected (ms (i k)) (r k).direction).1+(reflected (ms (i k)) (r k).direction).2=_
        rw [turn]
        dsimp only [AcuteCapRates.turn]
        ring
      have room : -(z k).2≤p*((z k).1-q*L) := by
        by_cases same : 0≤p*(r k).direction.1+(r k).direction.2
        · have path : p*((z k).1-o.1)+((z k).2-o.2) =
              (t k-s)*(p*(r k).direction.1+(r k).direction.2) := by
            dsimp only [z,o,advance]
            ring
          have qualify := mul_nonneg (sub_nonneg.mpr early.le) same
          have stop := mul_le_mul_of_nonpos_left outBound pneg.le
          linarith only [path,qualify,stop,oPos]
        · have start : a.origin=z k := congrArg Ray.origin step
          have path : p*(reentry.1-(z k).1)+(reentry.2-(z k).2) =
              u*(p*a.direction.1+a.direction.2) := by
            dsimp only [reentry,advance]
            rw [start]
            ring
          have qualifies : p*a.direction.1+a.direction.2≤0 := orient.trans_le (le_of_not_ge same)
          have decrease := mul_nonpos_of_nonneg_of_nonpos uPos.le qualifies
          have stop := mul_le_mul_of_nonpos_left inBound pneg.le
          linarith only [path,decrease,stop,iPos]
      have scale := mul_le_mul_of_nonneg_left room (neg_nonneg.mpr pneg.le)
      nlinarith only [scale,xEq]
  · intro onQ
    have index := rightIndex _ onQ
    have mem : z k ∈ (ms Q).reflectingSegment := by simpa only [←index] using hit.2.1
    change q*L<(z k).1
    rw [show (z k).1=q*(z k).2 from sub_eq_zero.mp (at_point onQ hit)]
    exact mul_lt_mul_of_pos_left (ObtuseUpperInterior.above_lower_height qLine mem) qpos

/-- The source and right contacts are strictly to the right of the
separator. Left contacts are strictly to its left. -/
theorem separator_sides {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    let cut := q*min (ms Q).startPoint.2 (ms Q).endPoint.2
    cut<(r 0).origin.1 ∧
      ∀ k, let z := advance (r k).origin (r k).direction (t k)
        (i k=P → z.1<cut) ∧ (i k=Q → cut<z.1) := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let cut := q*L
  obtain ⟨Lpos,low,margin⟩ := ObtuseLowerGapMap.necessary_source_margin ms P Q C D p q H K x y
    pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  have cutPos : 0<cut := mul_pos qpos Lpos
  have contacts := tilted_contact_gap ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
    r i t origin steps
  constructor
  · change cut<(r 0).origin.1
    rw [origin]
    change cut<x
    change L<y at low
    change y-L≤(-p)*(x-cut) at margin
    exact sub_pos.mp (pos_of_mul_pos_right ((sub_pos.mpr low).trans_le margin) (neg_pos.mpr pneg).le)
  · intro k
    let z := advance (r k).origin (r k).direction (t k)
    constructor
    · intro onP
      have known : (1+p*p)*z.1≤p*p*cut := (contacts k).1 (onP.symm ▸ pLine)
      change z.1<cut
      by_contra! outside
      have lower := mul_le_mul_of_nonneg_left outside (AcuteCapRates.denom_pos p).le
      nlinarith only [known,lower,cutPos]
    · intro onQ
      exact (contacts k).2 (onQ.symm ▸ qLine)

/-- If every hit on a vertical line is horizontal, a ray started off
the line can reach it only with nonzero horizontal velocity. -/
theorem vertical_line_transverse {n : ℕ} {ms : Fin n → Mirror} (cut : ℝ)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (start : (r 0).origin.1≠cut)
    (horizontal : ∀ k, (advance (r k).origin (r k).direction (t k)).1=cut →
      ∃ h, base (ms (i k)) h) :
    (∀ k s, (advance (r k).origin (r k).direction s).1=cut → (r k).direction.1≠0) ∧
      (∀ k, (advance (r k).origin (r k).direction (t k)).1=cut →
        (r (k+1)).direction.1=(r k).direction.1) := by
  have preserved (k : ℕ) (reaches : (advance (r k).origin (r k).direction (t k)).1=cut) :
      (r (k+1)).direction.1=(r k).direction.1 := by
    obtain ⟨h,line⟩ := horizontal k reaches
    rw [(steps k).2]
    have reflected := reflected_base line (r k).direction.1 (r k).direction.2
    rw [Prod.eta] at reflected
    have same := congrArg Prod.fst reflected
    exact same
  have atOrigin (k : ℕ) : (r k).origin.1=cut → (r k).direction.1≠0 := by
    induction k with
    | zero => intro h; exact (start h).elim
    | succ k ih =>
      intro here zero
      have contact : (advance (r k).origin (r k).direction (t k)).1=cut :=
        (congrArg (fun a : Ray => a.origin.1) (steps k).2).symm.trans here
      have priorZero : (r k).direction.1=0 := (preserved k contact).symm.trans zero
      change (r k).origin.1+t k*(r k).direction.1=cut at contact
      rw [priorZero,mul_zero,add_zero] at contact
      exact ih contact priorZero
  refine ⟨?_,preserved⟩
  intro k s contact zero
  change (r k).origin.1+s*(r k).direction.1=cut at contact
  rw [zero,mul_zero,add_zero] at contact
  exact atOrigin k contact zero

/-- Every encounter with the separator in a hypothetical trap is
transverse, and a reflection there preserves the crossing direction. -/
theorem separator_transverse {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    let cut := q*min (ms Q).startPoint.2 (ms Q).endPoint.2
    (∀ k s, (advance (r k).origin (r k).direction s).1=cut → (r k).direction.1≠0) ∧
      (∀ k, (advance (r k).origin (r k).direction (t k)).1=cut →
        (r (k+1)).direction.1=(r k).direction.1) := by
  let cut := q*min (ms Q).startPoint.2 (ms Q).endPoint.2
  obtain ⟨start,contacts⟩ := separator_sides ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  apply vertical_line_transverse cut r i t steps start.ne'
  intro k onLine
  rcases complete (i k) with onP | onQ | onC | onD
  · exact (((contacts k).1 onP).ne onLine).elim
  · exact (((contacts k).2 onQ).ne onLine.symm).elim
  · exact ⟨H,onC.symm ▸ nearLine⟩
  · exact ⟨K,onD.symm ▸ farLine⟩

/-- A horizontal-only interval connects the two tilted contact
coordinates by a constant horizontal velocity. -/
theorem switch_displacement {n : ℕ} {ms : Fin n → Mirror} {i : Fin n} {r b : Ray} {t u : ℝ}
    {w : List (Fin n)} (uPos : 0<u)
    (path : Follows ms w (afterHit r (ms i) t) b)
    (flat : ∀ j ∈ w, ∃ h, base (ms j) h) :
    let a := afterHit r (ms i) t
    ∃ T>0, (advance b.origin b.direction u).1-a.origin.1=T*b.direction.1 := by
  let a := afterHit r (ms i) t
  obtain ⟨T,nonneg,location⟩ := ObtuseTiltSwitches.horizontal_drift path flat
  have constant := (ObtuseTiltSwitches.horizontal_transport path flat).1
  change b.origin.1=a.origin.1+T*a.direction.1 at location
  change b.direction.1=a.direction.1 at constant
  refine ⟨T+u,add_pos_of_nonneg_of_pos nonneg uPos,?_⟩
  change b.origin.1+u*b.direction.1-a.origin.1=(T+u)*b.direction.1
  rw [location,constant]
  ring


/-- Between opposite tilted hits with only horizontal reflections in
between, the horizontal velocity keeps the sign of the switch. -/
theorem switch_direction {n : ℕ} {ms : Fin n → Mirror} (P Q : Fin n) (cut : ℝ)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (separated : ∀ k, let z := advance (r k).origin (r k).direction (t k)
      (i k=P → z.1<cut) ∧ (i k=Q → cut<z.1))
    {j k : ℕ} (before : j<k)
    (flat : ∀ l, j<l → l<k → ∃ h, base (ms (i l)) h) :
    ((i j=P ∧ i k=Q) → ∀ l, j<l → l≤k → 0<(r l).direction.1) ∧
      ((i j=Q ∧ i k=P) → ∀ l, j<l → l≤k → (r l).direction.1<0) := by
  let z (l : ℕ) := advance (r l).origin (r l).direction (t l)
  obtain ⟨w,path,allFlat⟩ := ObtuseTiltSwitches.horizontal_piece r i t steps (j+1) k before
    (fun l after earlier => flat l after earlier)
  rw [(steps j).2] at path
  obtain ⟨T,time,disp⟩ := switch_displacement (steps k).1.1.1 path allFlat
  change (z k).1-(z j).1=T*(r k).direction.1 at disp
  have constant (l : ℕ) (after : j<l) (earlier : l≤k) :
      (r k).direction.1=(r l).direction.1 := by
    obtain ⟨w,path,allFlat⟩ := ObtuseTiltSwitches.horizontal_piece r i t steps l k earlier
      (fun b lb bk => flat b (after.trans_le lb) bk)
    exact (ObtuseTiltSwitches.horizontal_transport path allFlat).1
  constructor
  · rintro ⟨left,right⟩ l after earlier
    have positive : 0<(z k).1-(z j).1 := sub_pos.mpr
      (((separated j).1 left).trans ((separated k).2 right))
    rw [disp,constant l after earlier] at positive
    exact pos_of_mul_pos_right positive time.le
  · rintro ⟨right,left⟩ l after earlier
    have negative : (z k).1-(z j).1<0 := sub_neg.mpr
      (((separated k).1 left).trans ((separated j).2 right))
    rw [disp,constant l after earlier] at negative
    exact neg_of_mul_neg_right negative time.le

private theorem cross_vertical_between {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ j, First ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    (sign cut : ℝ) (nonzero : sign≠0) {a b : ℕ} (order : a≤b)
    (left : sign*(r a).origin.1<sign*cut) (right : sign*cut≤sign*(r b).origin.1) :
    ∃ k, a≤k ∧ k<b ∧ ∃ s, 0<s ∧ s≤t k ∧
      (advance (r k).origin (r k).direction s).1=cut ∧ 0<sign*(r k).direction.1 := by
  induction b generalizing a with
  | zero =>
    have same : a=0 := Nat.eq_zero_of_le_zero order
    subst a
    exact (left.not_ge right).elim
  | succ b ih =>
    have earlier : a≤b := by
      by_contra! outside
      have eq : a=b+1 := by omega
      rw [eq] at left
      exact left.not_ge right
    by_cases passed : sign*cut≤sign*(r b).origin.1
    · obtain ⟨k,ak,kb,s,pos,time,atCut,direction⟩ := ih earlier left passed
      exact ⟨k,ak,kb.trans (Nat.lt_succ_self b),s,pos,time,atCut,direction⟩
    · let v := sign*(r b).direction.1
      let gap := sign*cut-sign*(r b).origin.1
      have gapPos : 0<gap := sub_pos.mpr (lt_of_not_ge passed)
      have step := (steps b).2
      rw [step] at right
      change sign*cut≤sign*((r b).origin.1+t b*(r b).direction.1) at right
      have close : gap≤t b*v := by dsimp only [gap,v]; nlinarith only [right]
      have vPos : 0<v := pos_of_mul_pos_right (gapPos.trans_le close) (steps b).1.1.1.le
      let s := gap/v
      have s0 : 0<s := div_pos gapPos vPos
      have time : s≤t b := (div_le_iff₀ vPos).mpr close
      have reached : s*v=gap := div_mul_cancel₀ _ vPos.ne'
      have point : (advance (r b).origin (r b).direction s).1=cut := by
        apply mul_left_cancel₀ nonzero
        change sign*((r b).origin.1+s*(r b).direction.1)=sign*cut
        dsimp only [v,gap] at reached
        nlinarith only [reached]
      exact ⟨b,earlier,Nat.lt_succ_self _,s,s0,time,point,vPos⟩

/-- Successive encounters with a transverse vertical separator alternate
direction. A contact is counted on the flight that reaches it, including
the endpoint of a flight and excluding its starting point. -/
theorem consecutive_crossings_reverse {n : ℕ} {ms : Fin n → Mirror} (cut sign : ℝ)
    (nonzero : sign≠0) (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (regular : ∀ k s, (advance (r k).origin (r k).direction s).1=cut → (r k).direction.1≠0)
    (preserve : ∀ k, (advance (r k).origin (r k).direction (t k)).1=cut →
      (r (k+1)).direction.1=(r k).direction.1)
    {j k : ℕ} {s u : ℝ} (after : j<k) (within : s≤t j) (uPos : 0<u)
    (first : (advance (r j).origin (r j).direction s).1=cut)
    (second : (advance (r k).origin (r k).direction u).1=cut)
    (toward : 0<sign*(r j).direction.1)
    (between : ∀ l, j<l → l<k → ∀ v, 0<v → v≤t l →
      (advance (r l).origin (r l).direction v).1≠cut) :
    sign*(r k).direction.1<0 := by
  have position (l : ℕ) (v : ℝ) :
      sign*(advance (r l).origin (r l).direction v).1 =
        sign*(r l).origin.1+v*(sign*(r l).direction.1) := by
    dsimp only [advance]
    ring
  have step (l : ℕ) :
      sign*(r (l+1)).origin.1=sign*(r l).origin.1+t l*(sign*(r l).direction.1) := by
    rw [(steps l).2]
    exact position l (t l)
  have beyond : sign*(r (j+1)).origin.1=sign*cut+(t j-s)*(sign*(r j).direction.1) := by
    have arrive := position j s
    rw [first] at arrive
    nlinarith only [step j,arrive]
  have initial : sign*cut<sign*(r (j+1)).origin.1 ∨
      (sign*cut=sign*(r (j+1)).origin.1 ∧ 0<sign*(r (j+1)).direction.1) := by
    rcases within.lt_or_eq with early | exactTime
    · left
      linarith only [beyond,mul_pos (sub_pos.mpr early) toward]
    · right
      rw [←exactTime] at beyond
      rw [sub_self,zero_mul,add_zero] at beyond
      rw [exactTime] at first
      exact ⟨beyond.symm,by rwa [preserve j first]⟩
  have sideAt (d : ℕ) (before : j+1+d≤k) :
      sign*cut<sign*(r (j+1+d)).origin.1 ∨
        (sign*cut=sign*(r (j+1+d)).origin.1 ∧ 0<sign*(r (j+1+d)).direction.1) := by
    induction d with
    | zero => simpa only [Nat.add_zero] using initial
    | succ d ih =>
      let l := j+1+d
      have inRange : l<k := by dsimp [l]; omega
      change sign*cut<sign*(r (l+1)).origin.1 ∨
        (sign*cut=sign*(r (l+1)).origin.1 ∧ 0<sign*(r (l+1)).direction.1)
      left
      rcases ih inRange.le with previous | ⟨onLine,stillMoving⟩
      · by_contra! crossed
        have fromRight : (-sign)*(r l).origin.1<(-sign)*cut := by
          change sign*cut<sign*(r l).origin.1 at previous
          linarith only [previous]
        have toLeft : (-sign)*cut≤(-sign)*(r (l+1)).origin.1 := by
          linarith only [crossed]
        obtain ⟨b,lower,upper,v,positive,earlier,point,_⟩ := cross_vertical_between
          r i t steps (-sign) cut (neg_ne_zero.mpr nonzero) (Nat.le_succ l) fromRight toLeft
        have eq : b=l := by omega
        subst b
        exact between l (by dsimp [l]; omega) inRange v positive earlier point
      · have forward := mul_pos (steps l).1.1.1 stillMoving
        change sign*cut=sign*(r l).origin.1 at onLine
        change 0<t l*(sign*(r l).direction.1) at forward
        linarith only [step l,onLine,forward]
  have reaches := sideAt (k-(j+1)) (by omega)
  rw [Nat.add_sub_of_le after] at reaches
  have atLeast : sign*cut≤sign*(r k).origin.1 := reaches.elim le_of_lt (fun h => h.1.le)
  have finish := position k u
  rw [second] at finish
  by_contra! wrong
  have nonzeroRate := mul_ne_zero nonzero (regular k u second)
  have forward := mul_pos uPos (lt_of_le_of_ne wrong nonzeroRate.symm)
  linarith only [atLeast,finish,forward]

/-- Recurrent visits to mirrors on opposite sides of a vertical line
force crossings in both directions arbitrarily late. -/
theorem crossings_of_tilt_recurrence {n : ℕ} {ms : Fin n → Mirror} (P Q : Fin n) (cut : ℝ)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (separated : ∀ k, let z := advance (r k).origin (r k).direction (t k)
      (i k=P → z.1<cut) ∧ (i k=Q → cut<z.1))
    (revisits : ∀ N, (∃ j≥N, i j=P) ∧ (∃ j≥N, i j=Q)) :
    ∀ N, (∃ k≥N, ∃ s, 0<s ∧ s≤t k ∧
      (advance (r k).origin (r k).direction s).1=cut ∧ 0<(r k).direction.1) ∧
      (∃ k≥N, ∃ s, 0<s ∧ s≤t k ∧
        (advance (r k).origin (r k).direction s).1=cut ∧ (r k).direction.1<0) := by
  have toLeft (j : ℕ) (which : i j=P) : (r (j+1)).origin.1<cut := by
    rw [(steps j).2]
    exact (separated j).1 which
  have toRight (j : ℕ) (right : i j=Q) : cut<(r (j+1)).origin.1 := by
    rw [(steps j).2]
    exact (separated j).2 right
  intro N
  constructor
  · obtain ⟨j,late,left⟩ := (revisits N).1
    obtain ⟨k,later,right⟩ := (revisits (j+1)).2
    have first : (1:ℝ)*(r (j+1)).origin.1<1*cut := by simpa only [one_mul] using toLeft j left
    have last : (1:ℝ)*cut≤1*(r (k+1)).origin.1 := by simpa only [one_mul] using (toRight k right).le
    obtain ⟨b,bound,_,s,pos,flight,atCut,dir⟩ := cross_vertical_between r i t steps 1 cut
      one_ne_zero (later.trans (Nat.le_succ _)) first last
    exact ⟨b,(late.trans (Nat.le_succ _)).trans bound,s,pos,flight,atCut,by simpa only [one_mul] using dir⟩
  · obtain ⟨j,late,right⟩ := (revisits N).2
    obtain ⟨k,later,left⟩ := (revisits (j+1)).1
    have first : (-1:ℝ)*(r (j+1)).origin.1<(-1)*cut := by
      simpa only [neg_one_mul,neg_lt_neg_iff] using toRight j right
    have last : (-1:ℝ)*cut≤(-1)*(r (k+1)).origin.1 := by
      simpa only [neg_one_mul,neg_le_neg_iff] using (toLeft k left).le
    obtain ⟨b,bound,_,s,pos,flight,atCut,dir⟩ := cross_vertical_between r i t steps (-1) cut
      (by norm_num) (later.trans (Nat.le_succ _)) first last
    exact ⟨b,(late.trans (Nat.le_succ _)).trans bound,s,pos,flight,atCut,by simpa only [neg_one_mul,neg_pos] using dir⟩

/-- Every launch arc in a hypothetical trap has a nonrepeating ray
that crosses the fixed separator in both directions arbitrarily late. -/
theorem every_arc_crosses_both_ways {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y horizontal lo hi : ℝ) (axis : horizontal≠0) (interval : lo<hi)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0) (height : 0<y) (below : y<H) (levels : H<K)
    (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    let cut := q*min (ms Q).startPoint.2 (ms Q).endPoint.2
    ∃ u : ℝ, lo<u ∧ u<hi ∧ ¬MirrorWordAvoidance.EventuallyRepeats ms ⟨(x,y),(horizontal,u)⟩ ∧
      ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨(x,y),(horizontal,u)⟩ ∧
        (∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) ∧
        ∀ N, (∃ k≥N, ∃ s, 0<s ∧ s≤t k ∧
          (advance (r k).origin (r k).direction s).1=cut ∧ 0<(r k).direction.1) ∧
        (∃ k≥N, ∃ s, 0<s ∧ s≤t k ∧
          (advance (r k).origin (r k).direction s).1=cut ∧ (r k).direction.1<0) := by
  let cut := q*min (ms Q).startPoint.2 (ms Q).endPoint.2
  obtain ⟨u,low,high,nonrepeat,r,i,t,initial,steps,_,revisits⟩ :=
    ObtuseTiltSwitches.every_arc_visits_both ms P Q C D p q H K x y horizontal lo hi axis interval
      pneg qpos wide height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
  have separated := (separator_sides ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
    r i t (congrArg Ray.origin initial) steps).2
  exact ⟨u,low,high,nonrepeat,r,i,t,initial,steps,
    crossings_of_tilt_recurrence P Q cut r i t steps separated revisits⟩

end OMA.S_mo_286155.ObtuseSwitchPosition

/- ParallelCorridor -/

namespace OMA.S_mo_286155.ParallelCorridor

/-- Both endpoints belong to the specified linear level set. -/
def onLevel (N : Point) (c : ℝ) (m : Mirror) : Prop :=
  dot N m.startPoint=c ∧ dot N m.endPoint=c

/-- The whole mirror lies behind this cutoff once its endpoints do. -/
def below (W : Point) (c : ℝ) (m : Mirror) : Prop :=
  dot W m.startPoint≤c ∧ dot W m.endPoint≤c

theorem dot_advance (N p v : Point) (t : ℝ) :
    dot N (advance p v t) = dot N p+t*dot N v := by
  dsimp [dot,advance]; grind

private theorem along_mirror (N : Point) (m : Mirror) (u : ℝ) :
    dot N (advance m.startPoint m.tangent u) =
      dot N m.startPoint+u*(dot N m.endPoint-dot N m.startPoint) := by
  dsimp [dot,advance,Mirror.tangent]; grind

private theorem level_at_hit {N : Point} {c t : ℝ} {r : Ray} {m : Mirror}
    (line : onLevel N c m) (hit : Hit r m t) :
    dot N (advance r.origin r.direction t)=c := by
  obtain ⟨u, _, _, same⟩ := hit.2.1
  rw [same, along_mirror,line.1,line.2]; simp

private theorem below_at_hit {W : Point} {c t : ℝ} {r : Ray} {m : Mirror}
    (limit : below W c m) (hit : Hit r m t) :
    dot W (advance r.origin r.direction t)≤c := by
  obtain ⟨u,hu,hu',same⟩ := hit.2.1
  rw [same,along_mirror]
  have l := limit.1
  have r := limit.2
  have hl := mul_le_mul_of_nonneg_left l (show 0≤1-u by grind)
  have hr := mul_le_mul_of_nonneg_left r hu.le
  grind

private theorem finite_bound {n : ℕ} (x : Fin n → ℝ) : ∃ B, ∀ i, x i≤B := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih (fun i => x i.succ)
    exact ⟨max b (x 0), Fin.cases (le_max_right _ _) (fun i => (h i).trans (le_max_left _ _))⟩

/-- A trajectory crosses a two-line corridor in alternating directions.
Both directions make strictly positive progress in the linear coordinate W;
the other mirrors are behind its starting cutoff. Finiteness then forces
escape, even if the prospective wall crossings bounce many times. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (N W : Point)
    (L : Bool → ℝ) (D : Bool → Point) (T C : ℝ)
    (hT : 0<T) (diff : L false ≠ L true)
    (cross : ∀ b : Bool, L b+T*dot N (D b)=L (!b))
    (gain : ∀ b : Bool, 0<dot W (D b))
    (cover : ∀ i, ((∃ b : Bool, onLevel N (L b) (ms i)) ∧
      ∀ b : Bool, reflected (ms i) (D b)=D (!b)) ∨ below W C (ms i))
    (b : Bool) (p : Point) (start : dot N p=L b) (safe : C≤dot W p) :
    Escapes ms ⟨p,D b⟩ := by
  obtain ⟨B,bounds⟩ := finite_bound fun i => max (dot W (ms i).startPoint) (dot W (ms i).endPoint)
  have allBound (i : Fin n) : below W B (ms i) :=
    ⟨(le_max_left _ _).trans (bounds i),(le_max_right _ _).trans (bounds i)⟩
  let step := T*min (dot W (D false)) (dot W (D true))
  have stepPos : 0<step := mul_pos hT (lt_min (gain false) (gain true))
  have progress (j : Bool) : step≤T*dot W (D j) := by
    apply mul_le_mul_of_nonneg_left _ hT.le
    cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  have moving (j : Bool) : D j ≠ (0,0) := by
    intro h
    have g := gain j
    rw [h] at g
    simp [dot] at g
  obtain ⟨k,hk⟩ := exists_nat_gt ((B-dot W p)/step)
  have bound0 := (div_lt_iff₀ stepPos).mp hk
  have bound : B < dot W p + (k:ℝ)*step := by grind
  clear hk bound0
  induction k generalizing p b with
  | zero =>
    simp at bound
    refine Escapes.free _ (moving b) ?_
    intro i t hit
    have hb := below_at_hit (allBound i) hit
    change dot W (advance p (D b) t)≤B at hb
    rw [dot_advance] at hb
    have := mul_pos hit.1 (gain b)
    grind
  | succ k ih =>
    let r : Ray := ⟨p,D b⟩
    have only {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t) :
        t=T ∧ reflected (ms i) (D b)=D (!b) := by
      rcases cover i with ⟨⟨j,line⟩,reflection⟩ | behind
      · refine ⟨?_,reflection b⟩
        have h := level_at_hit line hit
        change dot N (advance p (D b) t)=L j at h
        rw [dot_advance,start] at h
        have distinct : L b ≠ L (!b) := by cases b <;> first | exact diff | exact Ne.symm diff
        have route := cross b
        have nrate : dot N (D b) ≠ 0 := by
          intro hz
          rw [hz, mul_zero, add_zero] at route
          exact distinct route
        have choices : j=b ∨ j=(!b) := by cases b <;> cases j <;> decide
        rcases choices with rfl | rfl
        · have nz := mul_ne_zero hit.1.ne' nrate
          grind
        · have product : (t-T)*dot N (D b)=0 := by grind
          exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right nrate)
      · have hb := below_at_hit behind hit
        change dot W (advance p (D b) t)≤C at hb
        rw [dot_advance] at hb
        have := mul_pos hit.1 (gain b)
        grind
    by_cases contact : ∃ i, Hit r (ms i) T
    · obtain ⟨i,hit⟩ := contact
      refine Escapes.bounce r i T hit (fun j t early h => (ne_of_lt early) (only h).1) ?_
      change Escapes ms ⟨advance p (D b) T, reflected (ms i) (D b)⟩
      rw [(only hit).2]
      apply ih
      · rw [dot_advance,start,cross]
      · rw [dot_advance]
        have := mul_pos hT (gain b)
        grind
      · rw [dot_advance]
        rw [Nat.cast_succ] at bound
        have := progress b
        grind
    · exact Escapes.free r (moving b) fun i t hit => contact ⟨i,(only hit).1 ▸ hit⟩

end OMA.S_mo_286155.ParallelCorridor

/- ObtuseSectionTransport -/

namespace OMA.S_mo_286155.ObtuseSectionTransport

open MirrorWordUnfold ObtuseLowerGapMap

private theorem moment_apply (A : Orthogonal) (z v : Point) :
    moment (A.apply z) (A.apply v)=A.sign*moment z v := by
  dsimp only [moment,Orthogonal.apply]
  calc
    _ = (A.a*A.a+A.b*A.b)*(A.sign*(z.2*v.1-z.1*v.2)) := by ring
    _ = _ := by rw [A.unit,one_mul]

private theorem absolute_sign (A : Orthogonal) : |A.sign|=1 := by
  have roots : (A.sign-1)*(A.sign+1)=0 := by nlinarith only [A.handed]
  rcases mul_eq_zero.mp roots with h | h
  · rw [sub_eq_zero.mp h,abs_one]
  · rw [show A.sign= -1 by linarith only [h],abs_neg,abs_one]

private theorem unfolded_flight {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} (trace : Follows ms word r a) (s : ℝ) :
    (wordLinear (word.map ms)).apply a.direction=r.direction ∧
      ∃ T≥s, wordPoint (word.map ms) (advance a.origin a.direction s)=
        advance r.origin r.direction T := by
  obtain ⟨vel,t,nonnegative,_,position⟩ := unfolded trace
  refine ⟨vel,t+s,le_add_of_nonneg_left nonnegative,?_⟩
  rw [word_advance,position,vel]
  apply Prod.ext <;> dsimp only [advance] <;> ring

private theorem unfolded_section (W : List Mirror) {z : Point} {c : ℝ} (onLine : z.1=c) :
    wordPoint W z=advance (wordPoint W (c,0)) ((wordLinear W).apply (0,z.2)) 1 := by
  rw [←word_advance W]
  congr 1
  exact Prod.ext (by simpa [advance] using onLine) (by simp [advance])

/-- The height of a crossing is determined by the unfolded zero-height
point on its vertical line and the original ray's angular moment. -/
theorem crossing_height {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {s c : ℝ} (trace : Follows ms word r a)
    (onLine : (advance a.origin a.direction s).1=c) (transverse : a.direction.1≠0) :
    let W := word.map ms
    let A := wordLinear W
    (advance a.origin a.direction s).2 =
      (moment r.origin r.direction-moment (wordPoint W (c,0)) r.direction) /
        (A.sign*a.direction.1) := by
  let W := word.map ms
  let A := wordLinear W
  let z := advance a.origin a.direction s
  obtain ⟨velocity,T,_,position⟩ := unfolded_flight trace s
  change A.apply a.direction=r.direction at velocity
  change wordPoint W z=advance r.origin r.direction T at position
  have translated : wordPoint W z=advance (wordPoint W (c,0)) (A.apply (0,z.2)) 1 :=
    unfolded_section W onLine
  have amount : moment (wordPoint W z) r.direction=moment r.origin r.direction := by
    rw [position,moment_on_flight]
  have sum : moment (wordPoint W z) r.direction =
      moment (wordPoint W (c,0)) r.direction+moment (A.apply (0,z.2)) r.direction := by
    rw [translated]
    dsimp only [moment,advance,A,z]
    ring
  have difference : moment (A.apply (0,z.2)) r.direction=A.sign*(z.2*a.direction.1) := by
    rw [←velocity,moment_apply]
    simp [moment]
  have orientation : A.sign≠0 := by
    intro zero
    exact (zero_ne_one : (0:ℝ)≠1) (by simpa [zero] using A.handed)
  change z.2 = (moment r.origin r.direction-moment (wordPoint W (c,0)) r.direction) /
    (A.sign*a.direction.1)
  apply (eq_div_iff (mul_ne_zero orientation transverse)).mpr
  linarith only [amount,sum,difference]

/-- Signed distance from the starting point to the unfolded crossing
line in the direction of its unfolded rightward unit normal. -/
noncomputable def normalGap (W : List Mirror) (o : Point) (c : ℝ) : ℝ :=
  let A := wordLinear W
  let b := wordPoint W (c,0)
  A.a*(b.1-o.1)+A.b*(b.2-o.2)

/-- A finite reflection word fixes the section's signed normal
distance and the unfolded horizontal displacement. -/
theorem crossing_displacement {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {s c : ℝ} (trace : Follows ms word r a)
    (onLine : (advance a.origin a.direction s).1=c) :
    let W := word.map ms
    let A := wordLinear W
    let b := wordPoint W (c,0)
    ∃ T≥s, T*a.direction.1=normalGap W r.origin c ∧
      T*r.direction.1=b.1-r.origin.1-A.sign*A.b*(advance a.origin a.direction s).2 := by
  let W := word.map ms
  let A := wordLinear W
  let z := advance a.origin a.direction s
  let b := wordPoint W (c,0)
  obtain ⟨velocity,T,after,position⟩ := unfolded_flight trace s
  change A.apply a.direction=r.direction at velocity
  change wordPoint W z=advance r.origin r.direction T at position
  have translated : wordPoint W z=advance (wordPoint W (c,0)) (A.apply (0,z.2)) 1 :=
    unfolded_section W onLine
  let normal : Point := (A.a,A.b)
  have tangent : dot normal (A.apply (0,z.2))=0 := by
    dsimp only [normal,dot,Orthogonal.apply]
    ring
  have direction : dot normal r.direction=a.direction.1 := by
    rw [←velocity]
    dsimp only [normal,dot,Orthogonal.apply]
    nlinarith only [congrArg (fun x : ℝ => x*a.direction.1) A.unit]
  have distance := congrArg (fun q : Point => dot normal q) position
  have delta := congrArg Prod.fst position
  rw [translated,ParallelCorridor.dot_advance,ParallelCorridor.dot_advance,tangent,direction] at distance
  rw [translated] at delta
  change b.1+1*(A.a*0-A.sign*A.b*z.2)=r.origin.1+T*r.direction.1 at delta
  dsimp only [normal,dot] at distance
  refine ⟨T,after,?_,?_⟩
  · unfold normalGap
    linarith only [distance]
  · linarith only [delta]

/-- All positive-time crossings reached from the same source after a
fixed word move toward the same side, as determined by the unfolding. -/
theorem crossing_direction {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {s c : ℝ} (trace : Follows ms word r a) (positive : 0<s)
    (onLine : (advance a.origin a.direction s).1=c) :
    (0<a.direction.1 ↔ 0<normalGap (word.map ms) r.origin c) ∧
      (a.direction.1<0 ↔ normalGap (word.map ms) r.origin c<0) := by
  obtain ⟨T,after,gap,_⟩ := crossing_displacement trace onLine
  have time := positive.trans_le after
  rw [←gap]
  exact ⟨⟨mul_pos time,fun h => pos_of_mul_pos_right h time.le⟩,
    ⟨mul_neg_of_pos_of_neg time,fun h => neg_of_mul_neg_right h time.le⟩⟩

/-- At bounded height on a fixed branch in a nonvertical launch chart,
any nonzero normal distance supplies a positive horizontal speed bound. -/
theorem crossing_speed_bound {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {s c M : ℝ} (trace : Follows ms word r a) (time : 0≤s)
    (onLine : (advance a.origin a.direction s).1=c)
    (height : |(advance a.origin a.direction s).2|≤M) :
    let W := word.map ms
    let A := wordLinear W
    let b := wordPoint W (c,0)
    |r.direction.1| * |normalGap W r.origin c| /
      (1+|b.1-r.origin.1|+|A.sign*A.b| * M) ≤ |a.direction.1| := by
  let W := word.map ms
  let A := wordLinear W
  let b := wordPoint W (c,0)
  let y := (advance a.origin a.direction s).2
  obtain ⟨T,after,gap,delta⟩ := crossing_displacement trace onLine
  have Tnonneg := time.trans after
  have Mnonneg := (abs_nonneg _).trans height
  have den : 0<1+|b.1-r.origin.1|+|A.sign*A.b| * M := by
    linarith only [abs_nonneg (b.1-r.origin.1),mul_nonneg (abs_nonneg (A.sign*A.b)) Mnonneg]
  have upper : T * |r.direction.1|≤|b.1-r.origin.1|+|A.sign*A.b| * M := by
    change T*r.direction.1=b.1-r.origin.1-A.sign*A.b*y at delta
    rw [←abs_of_nonneg Tnonneg,←abs_mul,delta]
    calc
      _ ≤ |b.1-r.origin.1|+|A.sign*A.b*y| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; gcongr
  apply (div_le_iff₀ den).mpr
  rw [←gap,abs_mul,abs_of_nonneg Tnonneg]
  have bounded := mul_le_mul_of_nonneg_right upper (abs_nonneg a.direction.1)
  nlinarith only [bounded,abs_nonneg a.direction.1]

private theorem positive_list_bound {α : Type} (f : α → ℝ) (positive : ∀ a, 0<f a)
    (items : List α) : ∃ ε>0, ∀ a ∈ items, ε≤f a := by
  induction items with
  | nil => exact ⟨1,zero_lt_one,fun a h => (List.not_mem_nil h).elim⟩
  | cons x rest ih =>
    obtain ⟨ε,pos,bound⟩ := ih
    refine ⟨min (f x) ε,lt_min (positive x) pos,?_⟩
    intro a member
    rcases List.mem_cons.mp member with rfl | later
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (bound a later)

/-- At any prescribed reflection depth the transverse velocities
are uniformly bounded away from zero for bounded crossings in a fixed
nonvertical launch chart. -/
theorem bounded_depth_crossing_speed {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (depth : ℕ) (c h M : ℝ) (axis : h≠0) (nonnegative : 0≤M) :
    ∃ ε>0, ∀ (u : ℝ) (word : List (Fin n)) (a : Ray) (s : ℝ),
      word.length≤depth → Follows ms word ⟨o,(h,u)⟩ a → 0<s →
      (advance a.origin a.direction s).1=c → |(advance a.origin a.direction s).2|≤M →
      a.direction.1≠0 → ε≤|a.direction.1| := by
  let bound (word : List (Fin n)) : ℝ :=
    let W := word.map ms
    let A := wordLinear W
    let g := normalGap W o c
    if g=0 then 1 else |h| * |g| / (1+|(wordPoint W (c,0)).1-o.1|+|A.sign*A.b| * M)
  have positive (word : List (Fin n)) : 0<bound word := by
    dsimp only [bound]
    split
    next => exact zero_lt_one
    next nonzero =>
      apply div_pos (mul_pos (abs_pos.mpr axis) (abs_pos.mpr nonzero))
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) nonnegative)
  obtain ⟨ε,pos,lower⟩ := positive_list_bound bound positive (words n depth)
  refine ⟨ε,pos,?_⟩
  intro u word a s size trace time onLine height transverse
  obtain ⟨T,after,gap,_⟩ := crossing_displacement trace onLine
  have normal : normalGap (word.map ms) o c≠0 := by
    rw [←gap]
    exact mul_ne_zero (time.trans_le after).ne' transverse
  have above := crossing_speed_bound trace time.le onLine height
  exact (lower word (mem_words depth word size)).trans (by simpa only [bound,if_neg normal] using above)

/-- For two rays which follow the same reflection word before reaching
the same vertical line, the exact height difference is given by the
initial separation and the determinant of the launch directions. -/
theorem section_difference {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r r' a a' : Ray} {s s' : ℝ}
    (trace : Follows ms word r a) (trace' : Follows ms word r' a')
    (initial : r.origin.1=r'.origin.1)
    (onLine : (advance a.origin a.direction s).1=(advance a'.origin a'.direction s').1) :
    let z := advance a.origin a.direction s
    let z' := advance a'.origin a'.direction s'
    ∃ T≥s, (wordLinear (word.map ms)).sign*(a'.direction.1*(z'.2-z.2)) =
      r'.direction.1*(r'.origin.2-r.origin.2) +
        T*(r.direction.1*r'.direction.2-r.direction.2*r'.direction.1) := by
  let W := word.map ms
  let A := wordLinear W
  let z := advance a.origin a.direction s
  let z' := advance a'.origin a'.direction s'
  obtain ⟨_,T,after,first⟩ := unfolded_flight trace s
  obtain ⟨velocity,T',_,second⟩ := unfolded_flight trace' s'
  have separation :
      ((wordPoint W z').1-(wordPoint W z).1,(wordPoint W z').2-(wordPoint W z).2)=
        A.apply (0,z'.2-z.2) := by
    rw [word_affine W z',word_affine W z]
    change z.1=z'.1 at onLine
    apply Prod.ext <;> dsimp only [A,advance,Orthogonal.apply] <;> rw [onLine] <;> ring
  refine ⟨T,after,?_⟩
  calc
    _ = moment (A.apply (0,z'.2-z.2)) (A.apply a'.direction) := by
      rw [moment_apply]
      dsimp only [moment]
      ring
    _ = moment ((wordPoint W z').1-(wordPoint W z).1,(wordPoint W z').2-(wordPoint W z).2)
        r'.direction := by
      rw [separation,show A.apply a'.direction=r'.direction from velocity]
    _ = _ := by
      change wordPoint W z=advance r.origin r.direction T at first
      change wordPoint W z'=advance r'.origin r'.direction T' at second
      rw [first,second]
      dsimp only [moment,advance]
      rw [initial]
      ring

/-- At fixed launch direction, the height separation weighted by the
absolute horizontal speed is preserved along a section branch. -/
theorem parallel_crossings {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r r' a a' : Ray} {s s' : ℝ}
    (trace : Follows ms word r a) (trace' : Follows ms word r' a')
    (initial : r.origin.1=r'.origin.1) (parallel : r.direction=r'.direction)
    (onLine : (advance a.origin a.direction s).1=(advance a'.origin a'.direction s').1) :
    let z := advance a.origin a.direction s
    let z' := advance a'.origin a'.direction s'
    |a'.direction.1*(z'.2-z.2)| = |r'.direction.1*(r'.origin.2-r.origin.2)| := by
  obtain ⟨_,_,transport⟩ := section_difference trace trace' initial onLine
  rw [parallel,mul_comm r'.direction.2 r'.direction.1,sub_self,mul_zero,add_zero] at transport
  have weighted := congrArg abs transport
  rw [abs_mul,absolute_sign,one_mul] at weighted
  exact weighted

/-- Within a word, crossings from one source are strictly ordered by
the launch parameter, with the order reversed by odd reflection parity
when both the launch and the final crossing are rightward. -/
theorem rightward_height_order {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {a a' : Ray} {h u v s s' : ℝ} (hpos : 0<h) (time : 0<s)
    (trace : Follows ms word ⟨o,(h,u)⟩ a) (trace' : Follows ms word ⟨o,(h,v)⟩ a')
    (rightward : 0<a'.direction.1)
    (onLine : (advance a.origin a.direction s).1=(advance a'.origin a'.direction s').1) :
    (0 < (wordLinear (word.map ms)).sign *
      ((advance a'.origin a'.direction s').2-(advance a.origin a.direction s).2)) ↔ u<v := by
  obtain ⟨T,after,transport⟩ := section_difference trace trace' rfl onLine
  let A := wordLinear (word.map ms)
  let delta := (advance a'.origin a'.direction s').2-(advance a.origin a.direction s).2
  have rate : a'.direction.1*(A.sign*delta)=(T*h)*(v-u) := by
    change A.sign*(a'.direction.1*delta)=h*(o.2-o.2)+T*(h*v-u*h) at transport
    nlinarith only [transport]
  have progress : 0<T*h := mul_pos (time.trans_le after) hpos
  constructor
  · intro sorted
    have positive := mul_pos rightward sorted
    change 0<a'.direction.1*(A.sign*delta) at positive
    rw [rate] at positive
    exact sub_pos.mp (pos_of_mul_pos_right positive progress.le)
  · intro sorted
    have positive := mul_pos progress (sub_pos.mpr sorted)
    rw [←rate] at positive
    exact pos_of_mul_pos_right positive rightward.le

end OMA.S_mo_286155.ObtuseSectionTransport

/- ObtuseNoHorizontalTail -/

namespace OMA.S_mo_286155.ObtuseNoHorizontalTail

open TrapezoidBase ObtuseWedgePhase

/-- The vertical periodic trajectories between the parallel mirrors
cannot be reached from the source of a hypothetical trap. Every
infinite trajectory from that source hits tilted mirrors arbitrarily late. -/
theorem tilts_recur {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ N, ∃ k≥N, i k=P ∨ i k=Q := by
  classical
  obtain ⟨cover,distinct,nearShape,_,_⟩ := ObtuseLeftExit.forced_layout_full ms P Q C D
    p q H K x y pneg qpos wide height below levels left right complete pLine qLine nearLine farLine
    apex disjoint trapped
  intro N
  by_contra! noTilt
  have existsTail : ∃ J : ℕ, ∀ k≥J, i k=C ∨ i k=D := by
    refine ⟨N,fun k hk => ?_⟩
    rcases complete (i k) with h | h | h | h
    · exact ((noTilt k hk).1 h).elim
    · exact ((noTilt k hk).2 h).elim
    · exact .inl h
    · exact .inr h
  let J := Nat.find existsTail
  have tail : ∀ k≥J, i k=C ∨ i k=D := Nat.find_spec existsTail
  have horizontal (j : ℕ) (hj : J≤j) : base (ms (i j)) H ∨ base (ms (i j)) K := by
    rcases tail j hj with h | h
    · exact .inl (h.symm ▸ nearLine)
    · exact .inr (h.symm ▸ farLine)
  have stepX (j : ℕ) (hj : J≤j) : (r (j+1)).direction.1=(r j).direction.1 := by
    have ofBase {d : ℝ} (line : base (ms (i j)) d) :
        (r (j+1)).direction.1=(r j).direction.1 := by
      rw [(steps j).2]
      have turn := reflected_base line (r j).direction.1 (r j).direction.2
      rw [Prod.eta] at turn
      have same := congrArg Prod.fst turn
      exact same
    exact (horizontal j hj).elim ofBase ofBase
  have constant (d : ℕ) : (r (J+d)).direction.1=(r J).direction.1 := by
    induction d with
    | zero => rw [Nat.add_zero]
    | succ d ih => exact (stepX (J+d) (Nat.le_add_right _ _)).trans ih
  have rate (j : ℕ) (hj : J≤j) : (r j).direction.1=(r J).direction.1 := by
    have h := constant (j-J)
    rwa [Nat.add_sub_of_le hj] at h
  obtain ⟨⟨a,ha,negs⟩,⟨b,hb,poss⟩⟩ := MirrorHorizontalTurns.late_signs ms p q H K pneg.ne qpos.ne'
    cover distinct disjoint r i t steps J
  rw [rate a ha] at negs
  rw [rate b hb] at poss
  have still (j : ℕ) (hj : J≤j) : (r j).direction.1=0 :=
    (rate j hj).trans (le_antisymm negs poss)
  have fixed (d : ℕ) : (r (J+d)).origin.1=(r J).origin.1 := by
    induction d with
    | zero => rw [Nat.add_zero]
    | succ d ih =>
      rw [Nat.add_succ,(steps (J+d)).2]
      change (r (J+d)).origin.1+t (J+d)*(r (J+d)).direction.1=(r J).origin.1
      rw [still (J+d) (Nat.le_add_right _ _),mul_zero,add_zero]
      exact ih
  have sameX (j : ℕ) (hj : J≤j) : (r j).origin.1=(r J).origin.1 := by
    have h := fixed (j-J)
    rwa [Nat.add_sub_of_le hj] at h
  have nearby : ∃ j≥J, i j=C := by
    rcases tail J le_rfl with first | first
    · exact ⟨J,le_rfl,first⟩
    · rcases tail (J+1) (Nat.le_succ _) with second | second
      · exact ⟨J+1,Nat.le_succ _,second⟩
      · have last := (steps J).1.1.2.1
        have there : (r (J+1)).origin ∈ (ms D).reflectingSegment := by
          rw [(steps J).2,←first]
          exact last
        have repeated := (steps (J+1)).1.1
        rw [second] at repeated
        exact (MirrorSeparation.no_immediate_repeat there repeated).elim
  obtain ⟨j,later,nearIndex⟩ := nearby
  let z := advance (r j).origin (r j).direction (t j)
  have hitNear : Hit (r j) (ms C) (t j) := nearIndex ▸ (steps j).1.1
  have atNear : z ∈ (ms C).reflectingSegment := hitNear.2.1
  have zy : z.2=H := base_hit nearLine hitNear
  have zx : z.1=(r J).origin.1 := by
    change (r j).origin.1+t j*(r j).direction.1=(r J).origin.1
    rw [still j later,mul_zero,add_zero,sameX j later]
  have inside := nearShape C nearLine z atNear
  rw [zx] at inside
  have beginsLow : (r J).origin.2<H := by
    cases start : J with
    | zero => rw [origin]; exact below
    | succ k =>
      have noEarlier : ¬ ∀ j≥k, i j=C ∨ i j=D :=
        Nat.find_min existsTail (by change k<J; omega)
      have notFlat : ¬ (i k=C ∨ i k=D) := by
        intro atK
        apply noEarlier
        intro l kl
        by_cases eq : k=l
        · rwa [←eq]
        · exact tail l (by omega)
      have location : (r (k+1)).origin=advance (r k).origin (r k).direction (t k) :=
        congrArg Ray.origin (steps k).2
      have after := (steps k).1.1
      rw [start] at inside
      rcases complete (i k) with onP | onQ | onC | onD
      · have coord := sub_eq_zero.mp (at_point (onP.symm ▸ pLine) after)
        rw [←location] at coord
        rw [coord] at inside
        by_contra! notBelow
        exact inside.1.not_ge (mul_le_mul_of_nonpos_left notBelow pneg.le)
      · have coord := sub_eq_zero.mp (at_point (onQ.symm ▸ qLine) after)
        rw [←location] at coord
        rw [coord] at inside
        exact lt_of_mul_lt_mul_left inside.2 qpos.le
      · exact (notFlat (.inl onC)).elim
      · exact (notFlat (.inr onD)).elim
  obtain ⟨d,line,dHigh⟩ : ∃ d, base (ms (i J)) d ∧ H≤d := by
    rcases horizontal J le_rfl with h | h
    · exact ⟨H,h,le_rfl⟩
    · exact ⟨K,h,levels.le⟩
  let T := t J
  let V := (r J).direction.2
  have time := (steps J).1.1.1
  have reaches : (r J).origin.2+T*V=d := base_hit line (steps J).1.1
  have goesUp : 0<V := by
    have gain : 0<T*V := by linarith only [beginsLow,reaches,dHigh]
    exact pos_of_mul_pos_right gain time.le
  let u := (H-(r J).origin.2)/V
  have uPos : 0<u := div_pos (sub_pos.mpr beginsLow) goesUp
  have uTime : u*V=H-(r J).origin.2 := div_mul_cancel₀ _ goesUp.ne'
  have point : advance (r J).origin (r J).direction u=z := by
    apply Prod.ext
    · change (r J).origin.1+u*(r J).direction.1=z.1
      rw [still J le_rfl,mul_zero,add_zero,zx]
    · change (r J).origin.2+u*V=z.2
      rw [uTime,zy]
      ring
  have tangent : (ms C).tangent.1≠0 := by
    intro zero
    apply (ms C).nondegenerate
    exact Prod.ext (sub_eq_zero.mp zero).symm (nearLine.1.trans nearLine.2.symm)
  have canHit : Hit (r J) (ms C) u := by
    refine ⟨uPos,point.symm ▸ atNear,?_⟩
    rw [still J le_rfl,zero_mul]
    exact (mul_ne_zero goesUp.ne' tangent).symm
  have firstTime : T≤u := le_of_not_gt fun earlier => (steps J).1.2 C u earlier canHit
  have firstHeight : d=H := by
    have order := mul_le_mul_of_nonneg_right firstTime goesUp.le
    linarith only [dHigh,reaches,uTime,order]
  have nextY : (r (J+1)).origin.2=H := by
    rw [(steps J).2]
    exact reaches.trans firstHeight
  have down : (r (J+1)).direction.2= -V := by
    rw [(steps J).2]
    have turn := reflected_base line (r J).direction.1 (r J).direction.2
    rw [Prod.eta] at turn
    have part := congrArg Prod.snd turn
    exact part
  have nextBelow : (advance (r (J+1)).origin (r (J+1)).direction (t (J+1))).2<H := by
    change (r (J+1)).origin.2+t (J+1)*(r (J+1)).direction.2<H
    rw [nextY,down]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (steps (J+1)).1.1.1 (neg_neg_of_pos goesUp))
  rcases horizontal (J+1) (Nat.le_succ _) with h | h
  · exact nextBelow.not_ge (base_hit h (steps (J+1)).1.1).ge
  · exact nextBelow.not_ge (levels.le.trans (base_hit h (steps (J+1)).1.1).ge)

private theorem cannot_be_monotone_with_late_gains (v : ℕ → ℝ) (N : ℕ)
    (increases : ∀ j≥N, v j≤v (j+1))
    (gains : ∀ j≥N, ∃ l≥j, v l<v (l+1))
    (nonnegative : ∃ j≥N, 0≤v j)
    (nonpositive : ∀ j≥N, ∃ l≥j, v l≤0) : False := by
  have order : Monotone (fun j => v (N+j)) :=
    monotone_nat_of_le_succ (fun j => increases (N+j) (Nat.le_add_right _ _))
  have compare {a b : ℕ} (aLate : N≤a) (ab : a≤b) : v a≤v b := by
    have h := order (show a-N≤b-N by omega)
    change v (N+(a-N))≤v (N+(b-N)) at h
    rwa [Nat.add_sub_of_le aLate,Nat.add_sub_of_le (aLate.trans ab)] at h
  obtain ⟨j,jLate,start⟩ := nonnegative
  obtain ⟨k,kLate,gain⟩ := gains j jLate
  obtain ⟨l,lLate,stop⟩ := nonpositive (k+1) (jLate.trans (kLate.trans (Nat.le_succ _)))
  exact (lt_of_le_of_lt (start.trans (compare jLate kLate))
    (gain.trans_le (compare (jLate.trans (kLate.trans (Nat.le_succ _))) lLate))).not_ge stop

/-- Both tilted mirrors recur on every exact trajectory from the
source of a hypothetical trap, including trajectories with vertical legs. -/
theorem both_tilts_recur {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    ∀ N, (∃ j≥N, i j=P) ∧ (∃ j≥N, i j=Q) := by
  obtain ⟨cover,distinct,_,_,_⟩ := ObtuseLeftExit.forced_layout_full ms P Q C D
    p q H K x y pneg qpos wide height below levels left right complete pLine qLine nearLine farLine
    apex disjoint trapped
  have tilts := tilts_recur ms P Q C D p q H K x y pneg qpos wide height below levels left right
    complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  have active := ObtuseTiltSwitches.inward_incidence ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  have late := MirrorHorizontalTurns.late_signs ms p q H K pneg.ne qpos.ne'
    cover distinct disjoint r i t steps
  let v (j : ℕ) := (r j).direction.1
  have flat {j : ℕ} {h : ℝ} (line : base (ms (i j)) h) : v (j+1)=v j := by
    dsimp only [v]
    rw [(steps j).2]
    have turn := reflected_base line (r j).direction.1 (r j).direction.2
    rw [Prod.eta] at turn
    have part := congrArg Prod.fst turn
    exact part
  have leftGain (j : ℕ) (atLeft : i j=P) : v j<v (j+1) := by
    have line : side (ms (i j)) p 0 := atLeft.symm ▸ pLine
    have gain := (ObtuseTiltSwitches.upward_tilt (t := t j) line ((active j).1 line)).1
    rw [←(steps j).2] at gain
    have signed : 0<(-p)*(v (j+1)-v j) := by
      rw [neg_mul]
      exact neg_pos.mpr gain
    exact sub_pos.mp (pos_of_mul_pos_right signed (neg_pos.mpr pneg).le)
  have rightLoss (j : ℕ) (atRight : i j=Q) : v (j+1)<v j := by
    have line : side (ms (i j)) q 0 := atRight.symm ▸ qLine
    have loss := (ObtuseTiltSwitches.upward_tilt (t := t j) line ((active j).2 line)).1
    rw [←(steps j).2] at loss
    exact sub_neg.mp (neg_of_mul_neg_right loss qpos.le)
  intro N
  constructor
  · by_contra! missing
    have increases (j : ℕ) (hj : N≤j) : -v j≤ -v (j+1) := by
      rcases complete (i j) with onP | onQ | onC | onD
      · exact (missing j hj onP).elim
      · exact neg_le_neg (rightLoss j onQ).le
      · rw [flat (onC.symm ▸ nearLine)]
      · rw [flat (onD.symm ▸ farLine)]
    have gains (j : ℕ) (hj : N≤j) : ∃ l≥j, -v l< -v (l+1) := by
      obtain ⟨l,after,which⟩ := tilts j
      exact ⟨l,after,neg_lt_neg (rightLoss l (which.resolve_left (missing l (hj.trans after))))⟩
    obtain ⟨j,jLate,negative⟩ := (late N).1
    apply cannot_be_monotone_with_late_gains (fun j => -v j) N increases gains
      ⟨j,jLate,neg_nonneg.mpr negative⟩
    intro j _
    obtain ⟨l,lLate,positive⟩ := (late j).2
    exact ⟨l,lLate,neg_nonpos.mpr positive⟩
  · by_contra! missing
    have increases (j : ℕ) (hj : N≤j) : v j≤v (j+1) := by
      rcases complete (i j) with onP | onQ | onC | onD
      · exact (leftGain j onP).le
      · exact (missing j hj onQ).elim
      · rw [flat (onC.symm ▸ nearLine)]
      · rw [flat (onD.symm ▸ farLine)]
    have gains (j : ℕ) (hj : N≤j) : ∃ l≥j, v l<v (l+1) := by
      obtain ⟨l,after,which⟩ := tilts j
      exact ⟨l,after,leftGain l (which.resolve_right (missing l (hj.trans after)))⟩
    exact cannot_be_monotone_with_late_gains v N increases gains (late N).2 (fun j _ => (late j).1)

/-- Every infinite first-hit trajectory of a hypothetical trap crosses
the separator in both directions arbitrarily late. -/
theorem every_trace_crosses_both_ways {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (origin : (r 0).origin=(x,y))
    (steps : ∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) :
    let cut := q*min (ms Q).startPoint.2 (ms Q).endPoint.2
    ∀ N, (∃ k≥N, ∃ s, 0<s ∧ s≤t k ∧
      (advance (r k).origin (r k).direction s).1=cut ∧ 0<(r k).direction.1) ∧
      (∃ k≥N, ∃ s, 0<s ∧ s≤t k ∧
        (advance (r k).origin (r k).direction s).1=cut ∧ (r k).direction.1<0) := by
  let cut := q*min (ms Q).startPoint.2 (ms Q).endPoint.2
  have separated := (ObtuseSwitchPosition.separator_sides ms P Q C D p q H K x y pneg qpos wide
    height below levels left right complete pLine qLine nearLine farLine apex disjoint trapped
    r i t origin steps).2
  have revisits := both_tilts_recur ms P Q C D p q H K x y pneg qpos wide height below levels left right
    complete pLine qLine nearLine farLine apex disjoint trapped r i t origin steps
  exact ObtuseSwitchPosition.crossings_of_tilt_recurrence P Q cut r i t steps separated revisits

end OMA.S_mo_286155.ObtuseNoHorizontalTail

/- ObtuseFarClip -/

namespace OMA.S_mo_286155.ObtuseFarClip

open TrapezoidBase ObtuseWedgePhase MirrorWordAvoidance

private theorem horizontal_open {m : Mirror} {h : ℝ} (line : base m h) (x : ℝ) :
    (x,h) ∈ m.reflectingSegment ↔
      min m.startPoint.1 m.endPoint.1<x ∧ x<max m.startPoint.1 m.endPoint.1 := by
  let a := m.startPoint.1
  let b := m.endPoint.1
  have different : a≠b := fun eq => m.nondegenerate (Prod.ext eq (line.1.trans line.2.symm))
  constructor
  · rintro ⟨t,positive,before,point⟩
    have eq : x=a+t*(b-a) := congrArg Prod.fst point
    rcases lt_or_gt_of_ne different with ab | ba
    · rw [min_eq_left ab.le,max_eq_right ab.le]
      have near := mul_pos positive (sub_pos.mpr ab)
      have far := mul_lt_mul_of_pos_right before (sub_pos.mpr ab)
      exact ⟨by linarith only [eq,near],by linarith only [eq,far]⟩
    · rw [min_eq_right ba.le,max_eq_left ba.le]
      have near := mul_neg_of_pos_of_neg positive (sub_neg.mpr ba)
      have far := mul_lt_mul_of_neg_right before (sub_neg.mpr ba)
      exact ⟨by linarith only [eq,far],by linarith only [eq,near]⟩
  · rintro ⟨lo,hi⟩
    let t := (x-a)/(b-a)
    have same : t*(b-a)=x-a := div_mul_cancel₀ _ (sub_ne_zero.mpr different.symm)
    have bounds : 0<t ∧ t<1 := by
      rcases lt_or_gt_of_ne different with ab | ba
      · have den := sub_pos.mpr ab
        rw [min_eq_left ab.le] at lo
        rw [max_eq_right ab.le] at hi
        exact ⟨div_pos (sub_pos.mpr lo) den,(div_lt_iff₀ den).mpr (by linarith only [hi])⟩
      · have den := sub_neg.mpr ba
        rw [min_eq_right ba.le] at lo
        rw [max_eq_left ba.le] at hi
        exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hi) den,
          (div_lt_iff_of_neg den).mpr (by linarith only [lo])⟩
    refine ⟨t,bounds.1,bounds.2,Prod.ext ?_ ?_⟩
    · change x=a+t*(b-a)
      linarith only [same]
    · simp [advance,Mirror.tangent,line.1,line.2]

private theorem horizontal_rate {m : Mirror} {h : ℝ} (line : base m h) (v : Point) :
    (v.1*m.tangent.2≠v.2*m.tangent.1) ↔ v.2≠0 := by
  have flat : m.tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
  have wide : m.tangent.1≠0 := fun e => m.nondegenerate (Prod.ext
    (sub_eq_zero.mp e).symm (line.1.trans line.2.symm))
  rw [flat,mul_zero,ne_comm]
  exact ⟨fun ne zero => ne (by rw [zero,zero_mul]), fun ne => mul_ne_zero ne wide⟩

private theorem no_escape_from_path {n : ℕ} {ms : Fin n → Mirror} {ray : Ray}
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : HasInfinitePath ms ray) : ¬Escapes ms ray := by
  intro escape
  revert path
  induction escape with
  | free a _ clear =>
    rintro ⟨r,i,t,initial,steps⟩
    have hit := (steps 0).1.1
    rw [initial] at hit
    exact clear (i 0) (t 0) hit
  | bounce a j s hit before _ ih =>
    rintro ⟨r,i,t,initial,steps⟩
    have other := (steps 0).1
    rw [initial] at other
    have sameTime : t 0=s := le_antisymm (le_of_not_gt (fun early => other.2 j s early hit))
      (le_of_not_gt (fun early => before (i 0) (t 0) early other.1))
    have sameMirror : i 0=j := by
      by_contra different
      apply Set.disjoint_left.mp (disjoint _ _ different)
      · exact MirrorSeparation.reflecting_closed other.1.2.1
      · rw [sameTime]
        exact MirrorSeparation.reflecting_closed hit.2.1
    apply ih
    refine ⟨fun k => r (k+1),fun k => i (k+1),fun k => t (k+1),?_,fun k => ?_⟩
    · change r (0+1)=afterHit a (ms j) s
      simpa only [initial, sameMirror, sameTime] using (steps 0).2
    · simpa only [Nat.add_assoc] using steps (k+1)

private theorem far_witness {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    ∃ X, (X,K) ∈ (ms D).reflectingSegment ∧ p*K<X ∧ X<q*K := by
  have necessary := (ObtuseCornerReduction.left_contacts ms P Q C D p q H K x y
    pneg qpos height below levels left right wide complete pLine qLine nearLine farLine trapped).2.2
  let v := AcuteCapRates.turn p (p*H-x) (H-y)
  let t := (K-H)/v.2
  let z := advance (p*H,H) v t
  obtain ⟨up,pRate,qRate⟩ := ObtuseCornerEscape.near_rates p q H x y pneg qpos wide below left
  change 0<v.2 at up
  change p*v.2<v.1 at pRate
  change v.1<q*v.2 at qRate
  have time : 0<t := div_pos (sub_pos.mpr levels) up
  have reaches : t*v.2=K-H := div_mul_cancel₀ _ up.ne'
  have zy : z.2=K := by
    change H+t*v.2=K
    linarith only [reaches]
  refine ⟨z.1, (Prod.ext rfl zy : z=(z.1,K)) ▸ necessary, ?_, ?_⟩
  · rw [←zy]
    change p*(H+t*v.2)<p*H+t*v.1
    nlinarith only [mul_lt_mul_of_pos_left pRate time]
  · rw [←zy]
    change p*H+t*v.1<q*(H+t*v.2)
    nlinarith only [mul_lt_mul_of_pos_left qRate time,
      mul_lt_mul_of_pos_right (pneg.trans qpos) (height.trans below)]

/-- The farther horizontal mirror in any hypothetical trap can be
trimmed to the interval between the two far corners. The four mirrors
remain disjoint, and the first-hit itinerary of each ray is preserved. -/
theorem far_clip_preserves_trap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0) ∈ (ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬ ∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩) :
    ∃ clipped : Fin n → Mirror,
      (∀ i, i≠D → clipped i=ms i) ∧ base (clipped D) K ∧
      (∀ i, (clipped i).closedSegment ⊆ (ms i).closedSegment) ∧
      (∀ z ∈ (clipped D).closedSegment, p*K≤z.1 ∧ z.1≤q*K) ∧
      (∀ i j, i≠j → Disjoint (clipped i).closedSegment (clipped j).closedSegment) ∧
      (∀ v : Point, v≠(0,0) → ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨(x,y),v⟩ ∧
        (∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) ∧
        (∀ k, First clipped (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (clipped (i k)) (t k))) ∧
      ¬ ∃ v : Point, v≠(0,0) ∧ Escapes clipped ⟨(x,y),v⟩ := by
  let a := max (min (ms D).startPoint.1 (ms D).endPoint.1) (p*K)
  let b := min (max (ms D).startPoint.1 (ms D).endPoint.1) (q*K)
  obtain ⟨X,mem,lo,hi⟩ := far_witness ms P Q C D p q H K x y pneg qpos wide height below levels
    left right complete pLine qLine nearLine farLine trapped
  have old := (horizontal_open farLine X).mp mem
  have ab : a<b := (max_lt old.1 lo).trans (lt_min old.2 hi)
  let small : Mirror := ⟨(a,K),(b,K),fun eq => ab.ne (congrArg Prod.fst eq)⟩
  let clipped (i : Fin n) := if i=D then small else ms i
  have keeps (i : Fin n) (other : i≠D) : clipped i=ms i := if_neg other
  have atFar : clipped D=small := if_pos rfl
  have sameLevel : base small K := ⟨rfl,rfl⟩
  have flat : base (clipped D) K := atFar.symm ▸ sameLevel
  have smaller (i : Fin n) : (clipped i).closedSegment ⊆ (ms i).closedSegment := by
    by_cases same : i=D
    · subst i
      rw [atFar]
      rintro z ⟨s,s0,s1,eq⟩
      have zy : z.2=K := by rw [eq]; simp [small,advance,Mirror.tangent]
      have id : (z.1,K)=z := Prod.ext rfl zy.symm
      have inside := (ObtuseCornerReduction.horizontal_closed sameLevel z.1).mp
        (id.symm ▸ (show z ∈ small.closedSegment from ⟨s,s0,s1,eq⟩))
      rw [min_eq_left ab.le,max_eq_right ab.le] at inside
      exact id ▸ (ObtuseCornerReduction.horizontal_closed farLine z.1).mpr
        ⟨(le_max_left _ _).trans inside.1, inside.2.trans (min_le_left _ _)⟩
    · rw [keeps i same]
  have newEnds (z : Point) (mem : z ∈ (clipped D).closedSegment) : p*K≤z.1 ∧ z.1≤q*K := by
    rw [atFar] at mem
    obtain ⟨s,s0,s1,eq⟩ := mem
    have zy : z.2=K := by rw [eq]; simp [small,advance,Mirror.tangent]
    have id : (z.1,K)=z := Prod.ext rfl zy.symm
    have inside := (ObtuseCornerReduction.horizontal_closed sameLevel z.1).mp
      (id.symm ▸ (show z ∈ small.closedSegment from ⟨s,s0,s1,eq⟩))
    rw [min_eq_left ab.le,max_eq_right ab.le] at inside
    exact ⟨(le_max_right _ _).trans inside.1,inside.2.trans (min_le_right _ _)⟩
  have separate (i j : Fin n) (different : i≠j) :
      Disjoint (clipped i).closedSegment (clipped j).closedSegment :=
    (disjoint i j different).mono (smaller i) (smaller j)
  have hitSubset {r : Ray} {i : Fin n} {t : ℝ} (hit : Hit r (clipped i) t) : Hit r (ms i) t := by
    by_cases same : i=D
    · subst i
      have zy := base_hit flat hit
      let z := advance r.origin r.direction t
      have id : (z.1,K)=z := Prod.ext rfl zy.symm
      have openSmall := (horizontal_open flat z.1).mp (id.symm ▸ hit.2.1)
      rw [atFar,min_eq_left ab.le,max_eq_right ab.le] at openSmall
      have oldHit := (horizontal_open farLine z.1).mpr
        ⟨(le_max_left _ _).trans_lt openSmall.1, openSmall.2.trans_le (min_le_left _ _)⟩
      have contact : z ∈ (ms D).reflectingSegment := id ▸ oldHit
      exact ⟨hit.1,contact,(horizontal_rate farLine _).mpr ((horizontal_rate flat _).mp hit.2.2)⟩
    · simpa only [keeps i same] using hit
  have paths (v : Point) (moving : v≠(0,0)) :
      ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨(x,y),v⟩ ∧
        (∀ k, First ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) ∧
        (∀ k, First clipped (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (clipped (i k)) (t k)) := by
    obtain ⟨r,i,t,origin,steps⟩ := infinite_path ms ⟨(x,y),v⟩ moving
      (fun escape => trapped ⟨v,moving,escape⟩)
    have region := ObtuseTrapRegion.trap_region ms P Q C D p q H K x y pneg qpos wide height below levels
      left right complete pLine qLine nearLine farLine apex disjoint trapped r i t (congrArg Ray.origin origin) steps
    refine ⟨r,i,t,origin,steps,?_⟩
    intro k
    have original := steps k
    by_cases changed : i k=D
    · have oldLine : base (ms (i k)) K := changed.symm ▸ farLine
      have newLine : base (clipped (i k)) K := changed.symm ▸ flat
      have hit := original.1.1
      let z := advance (r k).origin (r k).direction (t k)
      have zy : z.2=K := base_hit oldLine hit
      have id : (z.1,K)=z := Prod.ext rfl zy.symm
      have oldMem := (horizontal_open oldLine z.1).mp (id.symm ▸ hit.2.1)
      rw [changed] at oldMem
      have wall := region k (t k) hit.1.le le_rfl
      have beforeRight : z.1<q*K := wall.2.2.2.2.trans_le
        (mul_le_mul_of_nonneg_left (min_le_left _ _) qpos.le)
      have smallMem : (z.1,K) ∈ small.reflectingSegment := (horizontal_open sameLevel z.1).mpr
        (by rw [min_eq_left ab.le,max_eq_right ab.le]; exact
          ⟨max_lt oldMem.1 wall.2.2.2.1,lt_min oldMem.2 beforeRight⟩)
      have newMem : z ∈ (clipped (i k)).reflectingSegment := by rw [changed,atFar]; exact id ▸ smallMem
      refine ⟨⟨⟨hit.1,newMem,(horizontal_rate newLine _).mpr ((horizontal_rate oldLine _).mp hit.2.2)⟩,
        fun j s early newHit => original.1.2 j s early (hitSubset newHit)⟩, ?_⟩
      have oldTurn := reflected_base oldLine (r k).direction.1 (r k).direction.2
      have newTurn := reflected_base newLine (r k).direction.1 (r k).direction.2
      rw [Prod.eta] at oldTurn newTurn
      rw [original.2]
      exact congrArg (fun v => (⟨z,v⟩ : Ray)) (oldTurn.trans newTurn.symm)
    · refine ⟨⟨(keeps (i k) changed).symm ▸ original.1.1,
        fun j s early newHit => original.1.2 j s early (hitSubset newHit)⟩, ?_⟩
      rw [keeps (i k) changed]
      exact original.2
  refine ⟨clipped,keeps,flat,smaller,newEnds,separate,paths,?_⟩
  rintro ⟨v,moving,escape⟩
  obtain ⟨r,i,t,origin,_,trace⟩ := paths v moving
  exact no_escape_from_path separate ⟨r,i,t,origin,trace⟩ escape

end OMA.S_mo_286155.ObtuseFarClip

#print axioms OMA.S_mo_286155.ObtuseNoHorizontalTail.tilts_recur
#print axioms OMA.S_mo_286155.ObtuseNoHorizontalTail.both_tilts_recur
#print axioms OMA.S_mo_286155.ObtuseNoHorizontalTail.every_trace_crosses_both_ways
#print axioms OMA.S_mo_286155.ObtuseSwitchPosition.crossings_of_tilt_recurrence
#print axioms OMA.S_mo_286155.ObtuseSectionTransport.crossing_height
#print axioms OMA.S_mo_286155.ObtuseSectionTransport.crossing_displacement
#print axioms OMA.S_mo_286155.ObtuseSectionTransport.crossing_direction
#print axioms OMA.S_mo_286155.ObtuseSectionTransport.crossing_speed_bound
#print axioms OMA.S_mo_286155.ObtuseSectionTransport.bounded_depth_crossing_speed
#print axioms OMA.S_mo_286155.ObtuseSectionTransport.section_difference
#print axioms OMA.S_mo_286155.ObtuseSectionTransport.parallel_crossings
#print axioms OMA.S_mo_286155.ObtuseSectionTransport.rightward_height_order
#print axioms OMA.S_mo_286155.ObtuseSwitchPosition.tilted_contact_gap
#print axioms OMA.S_mo_286155.ObtuseSwitchPosition.separator_sides
#print axioms OMA.S_mo_286155.ObtuseSwitchPosition.vertical_line_transverse
#print axioms OMA.S_mo_286155.ObtuseSwitchPosition.separator_transverse
#print axioms OMA.S_mo_286155.ObtuseSwitchPosition.consecutive_crossings_reverse
#print axioms OMA.S_mo_286155.ObtuseSwitchPosition.switch_displacement
#print axioms OMA.S_mo_286155.ObtuseSwitchPosition.switch_direction
#print axioms OMA.S_mo_286155.ObtuseSwitchPosition.every_arc_crosses_both_ways
#print axioms OMA.S_mo_286155.ObtuseTiltSwitches.horizontal_transport
#print axioms OMA.S_mo_286155.ObtuseTiltSwitches.consecutive_same_support
#print axioms OMA.S_mo_286155.ObtuseTiltSwitches.same_support_run_bound
#print axioms OMA.S_mo_286155.ObtuseTiltSwitches.inward_incidence
#print axioms OMA.S_mo_286155.ObtuseTiltSwitches.upward_tilt
#print axioms OMA.S_mo_286155.ObtuseTiltSwitches.every_arc_visits_both
#print axioms OMA.S_mo_286155.ObtuseTiltSwitches.same_support_height_change
#print axioms OMA.S_mo_286155.ObtuseTiltSwitches.same_support_no_valley
#print axioms OMA.S_mo_286155.ObtuseTiltSwitches.indexed_same_support_run_bound
#print axioms OMA.S_mo_286155.ObtuseSingleTiltBound.same_tilt_velocity_bound
#print axioms OMA.S_mo_286155.ObtuseSingleTiltBound.same_tilt_physical_bound
#print axioms OMA.S_mo_286155.ObtuseCapReturnMap.tilted_word_transport
#print axioms OMA.S_mo_286155.ObtuseCapReturnMap.horizontal_return
#print axioms OMA.S_mo_286155.ObtuseCapReturnMap.every_cap_return
#print axioms OMA.S_mo_286155.ObtuseCapDescent.right_boundary
#print axioms OMA.S_mo_286155.ObtuseCapDescent.left_boundary
#print axioms OMA.S_mo_286155.ObtuseCapDescent.before_boundary
#print axioms OMA.S_mo_286155.ObtuseCapDescent.trapped_descent
#print axioms OMA.S_mo_286155.ObtuseCapDescent.near_intercepts
#print axioms OMA.S_mo_286155.ObtuseCapDescent.actual_descent_x
#print axioms OMA.S_mo_286155.ObtuseCapDescent.descent_x_increases
#print axioms OMA.S_mo_286155.ObtuseCapDescent.normalize_boundary_height
#print axioms OMA.S_mo_286155.ObtuseCapDescent.right_crossing_increases
#print axioms OMA.S_mo_286155.ObtuseCapDescent.left_crossing_decreases
#print axioms OMA.S_mo_286155.ObtuseCapDescent.after_lower_fan_cap
#print axioms OMA.S_mo_286155.ObtuseCapDescent.next_horizontal_within_two
#print axioms OMA.S_mo_286155.ObtuseLowerGapMap.first_after_lower_shot
#print axioms OMA.S_mo_286155.ObtuseLowerGapFan.actual_landing
#print axioms OMA.S_mo_286155.ObtuseLowerGapFan.landing_increases
#print axioms OMA.S_mo_286155.ObtuseLowerGapFan.virtual_source_below
#print axioms OMA.S_mo_286155.ObtuseLowerGapFan.trapped_fan
#print axioms OMA.S_mo_286155.ObtuseLowerGapMap.gap_transfer
#print axioms OMA.S_mo_286155.ObtuseLowerGapMap.endpoint_direction
#print axioms OMA.S_mo_286155.ObtuseLowerGapMap.necessary_source_margin
#print axioms OMA.S_mo_286155.ObtuseExteriorClosure.right_hits_are_inside
#print axioms OMA.S_mo_286155.ObtuseExteriorClosure.single_bounce_excursion
#print axioms OMA.S_mo_286155.ObtuseFarClip.far_clip_preserves_trap
#print axioms OMA.S_mo_286155.ObtuseTrapRegion.trap_region
#print axioms OMA.S_mo_286155.ObtuseTrapRegion.unreflected_right_crossing_uses_lower_gap
#print axioms OMA.S_mo_286155.ObtuseRadialCeiling.high_radial_escapes
#print axioms OMA.S_mo_286155.ObtuseRadialCeiling.trap_confined
#print axioms OMA.S_mo_286155.ObtuseRadialCeiling.every_arc_recurs_confined
#print axioms OMA.S_mo_286155.ObtuseShallowCeiling.two_legs_stay_lower
#print axioms OMA.S_mo_286155.ObtuseShallowCeiling.two_legs_high_requires_slope
#print axioms OMA.S_mo_286155.ObtuseShallowCeiling.high_right_angle_escapes
#print axioms OMA.S_mo_286155.ObtuseShallowCeiling.high_right_support_escapes
#print axioms OMA.S_mo_286155.ObtuseShallowCeiling.confined_contacts
#print axioms OMA.S_mo_286155.ObtuseShallowCeiling.angle_trap_confined
#print axioms OMA.S_mo_286155.ObtuseShallowCeiling.shallow_trap_confined
