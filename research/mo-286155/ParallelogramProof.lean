import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Escape from mirrors on the four extended sides of a parallelogram

Theorem `OMA.S_mo_286155.Parallelogram.escape` permits arbitrary angles and side lengths.
Theorem `OMA.S_mo_286155.FourMirrorOrientations.escape` treats four mirrors of at most two orientations.

Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
To check this file in a project with these dependencies, run `lake env lean ParallelogramProof.lean`.
The mirror, reflection, and escape definitions come from the proposed MO-286155 statement.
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

/- ParallelogramChart -/

namespace OMA.S_mo_286155.ParallelogramChart

/-- Affine coordinate measured from V by the linear functional L. -/
noncomputable def coord (L V p : Point) : ℝ := dot L (p.1-V.1,p.2-V.2)

/-- Both endpoints of the mirror lie on one affine coordinate level. -/
def OnLevel (L V : Point) (m : Mirror) (h : ℝ) : Prop :=
  coord L V m.startPoint = h ∧ coord L V m.endPoint = h

/-- Each mirror lies on a supporting line of the parallelogram. The actual
segment may cover any portion of that line, including beyond the side. -/
def Supports {n : ℕ} (mirrors : Fin n → Mirror) (V A B : Point) : Prop :=
  ∀ i, OnLevel A V (mirrors i) 0 ∨ OnLevel A V (mirrors i) 1 ∨
    OnLevel B V (mirrors i) 0 ∨ OnLevel B V (mirrors i) 1

/-- The coordinate functionals are dual to the two edge vectors. -/
def Dual (A B u v : Point) : Prop :=
  dot A u=1 ∧ dot A v=0 ∧ dot B u=0 ∧ dot B v=1

theorem dual_exists (u v : Point) (hd : u.1*v.2-u.2*v.1 ≠ 0) :
    ∃ A B : Point, Dual A B u v := by
  let D := u.1*v.2-u.2*v.1
  let A : Point := (v.2/D,-v.1/D)
  let B : Point := (-u.2/D,u.1/D)
  have a₁ : A.1*D=v.2 := div_mul_cancel₀ _ hd
  have a₂ : A.2*D= -v.1 := div_mul_cancel₀ _ hd
  have b₁ : B.1*D= -u.2 := div_mul_cancel₀ _ hd
  have b₂ : B.2*D=u.1 := div_mul_cancel₀ _ hd
  have eval (w L : Point) : dot L w*D = (L.1*D)*w.1 + (L.2*D)*w.2 := by
    dsimp [dot]; grind
  refine ⟨A,B,?_,?_,?_,?_⟩ <;> apply mul_right_cancel₀ hd <;>
    rw [eval] <;> first | (rw [a₁,a₂]; grind) | (rw [b₁,b₂]; grind)

theorem dual_determinant (A B u v : Point) (dual : Dual A B u v) :
    (A.1*B.2-A.2*B.1)*(u.1*v.2-u.2*v.1)=1 := by
  obtain ⟨au,av,bu,bv⟩ := dual
  calc
    _ = dot A u*dot B v - dot A v*dot B u := by dsimp [dot]; grind
    _ = 1 := by rw [au,av,bu,bv]; grind

/-- If both coordinates of a displacement vanish, it is the zero vector. -/
theorem zero_of_dual_zero (A B u v w : Point) (dual : Dual A B u v)
    (hwA : dot A w=0) (hwB : dot B w=0) : w = (0,0) := by
  have d := dual_determinant A B u v dual
  let D := A.1*B.2-A.2*B.1
  have nz : D ≠ 0 := by
    intro h
    change D*(u.1*v.2-u.2*v.1)=1 at d
    rw [h,zero_mul] at d
    exact zero_ne_one d
  have x : D*w.1 = 0 := by
    calc
      _ = B.2*dot A w - A.2*dot B w := by dsimp [D,dot]; grind
      _ = 0 := by rw [hwA,hwB]; grind
  have y : D*w.2 = 0 := by
    calc
      _ = A.1*dot B w - B.1*dot A w := by dsimp [D,dot]; grind
      _ = 0 := by rw [hwA,hwB]; grind
  exact Prod.ext ((mul_eq_zero.mp x).resolve_left nz) ((mul_eq_zero.mp y).resolve_left nz)

/-- Reconstruct a point from its two affine coordinates. -/
theorem decompose (V A B u v p : Point) (dual : Dual A B u v) :
    p.1 = V.1 + coord A V p*u.1 + coord B V p*v.1 ∧
    p.2 = V.2 + coord A V p*u.2 + coord B V p*v.2 := by
  let x := coord A V p
  let y := coord B V p
  let w : Point := (p.1-V.1-x*u.1-y*v.1,p.2-V.2-x*u.2-y*v.2)
  have eval (L : Point) : dot L w = coord L V p - x*dot L u - y*dot L v := by
    dsimp only [dot,w,coord]; grind
  have hw : w=(0,0) := by
    apply zero_of_dual_zero A B u v w dual
    · rw [eval,dual.1,dual.2.1]
      change x-x*1-y*0=0
      grind
    · rw [eval,dual.2.2.1,dual.2.2.2]
      change y-x*0-y*1=0
      grind
  have hx : p.1-V.1-x*u.1-y*v.1=0 := congrArg Prod.fst hw
  have hy : p.2-V.2-x*u.2-y*v.2=0 := congrArg Prod.snd hw
  change p.1=V.1+x*u.1+y*v.1 ∧ p.2=V.2+x*u.2+y*v.2
  grind

theorem coord_advance (L V p d : Point) (t : ℝ) :
    coord L V (advance p d t) = coord L V p + t*dot L d := by
  dsimp [coord,advance,dot]
  grind

theorem onLevel_tangent (L V : Point) (m : Mirror) (h : ℝ) (on : OnLevel L V m h) :
    dot L m.tangent = 0 := by
  calc
    _ = coord L V m.endPoint - coord L V m.startPoint := by
      dsimp [coord,dot,Mirror.tangent]
      grind
    _ = 0 := by rw [on.1,on.2,sub_self]

private theorem nonzero_scale (m : Mirror) (w : Point) (k : ℝ)
    (e : m.tangent=(k*w.1,k*w.2)) : k ≠ 0 := by
  intro hz
  rw [hz,zero_mul,zero_mul] at e
  have x : m.endPoint.1-m.startPoint.1=0 := congrArg Prod.fst e
  have y : m.endPoint.2-m.startPoint.2=0 := congrArg Prod.snd e
  exact m.nondegenerate (Prod.ext (sub_eq_zero.mp x).symm (sub_eq_zero.mp y).symm)

private theorem tangent_decompose (A B u v : Point) (dual : Dual A B u v) (m : Mirror) :
    m.tangent.1=dot A m.tangent*u.1+dot B m.tangent*v.1 ∧
    m.tangent.2=dot A m.tangent*u.2+dot B m.tangent*v.2 := by
  simpa [coord] using decompose (0,0) A B u v m.tangent dual

theorem tangent_on_B (V A B u v : Point) (dual : Dual A B u v) (m : Mirror)
    (h : ℝ) (on : OnLevel B V m h) :
    ∃ k : ℝ, k ≠ 0 ∧ m.tangent=(k*u.1,k*u.2) := by
  have eq := tangent_decompose A B u v dual m
  have flat := onLevel_tangent B V m h on
  simp only [flat,zero_mul,add_zero] at eq
  have pair : m.tangent=(dot A m.tangent*u.1,dot A m.tangent*u.2) := Prod.ext eq.1 eq.2
  exact ⟨dot A m.tangent,nonzero_scale m u _ pair,pair⟩

theorem tangent_on_A (V A B u v : Point) (dual : Dual A B u v) (m : Mirror)
    (h : ℝ) (on : OnLevel A V m h) :
    ∃ k : ℝ, k ≠ 0 ∧ m.tangent=(k*v.1,k*v.2) := by
  have eq := tangent_decompose A B u v dual m
  have flat := onLevel_tangent A V m h on
  simp only [flat,zero_mul,zero_add] at eq
  have pair : m.tangent=(dot B m.tangent*v.1,dot B m.tangent*v.2) := Prod.ext eq.1 eq.2
  exact ⟨dot B m.tangent,nonzero_scale m v _ pair,pair⟩

theorem coord_of_closed (L V : Point) (m : Mirror) (h : ℝ) (on : OnLevel L V m h)
    {p : Point} (hp : p ∈ m.closedSegment) : coord L V p = h := by
  obtain ⟨s,_,_,rfl⟩ := hp
  rw [coord_advance,on.1,onLevel_tangent L V m h on,mul_zero,add_zero]

theorem coord_of_hit (L V : Point) (r : Ray) (m : Mirror) (h t : ℝ)
    (on : OnLevel L V m h) (hit : Hit r m t) : coord L V (advance r.origin r.direction t)=h := by
  obtain ⟨s,lo,hi,eq⟩ := hit.2.1
  exact coord_of_closed L V m h on ⟨s,lo.le,hi.le,eq⟩

theorem no_hit_tangent (L V : Point) (r : Ray) (m : Mirror) (h t : ℝ)
    (on : OnLevel L V m h) (normal_ne : L ≠ (0,0)) (flat : dot L r.direction=0) :
    ¬ Hit r m t := by
  intro hit
  have hn := onLevel_tangent L V m h on
  let D := r.direction.1*m.tangent.2-r.direction.2*m.tangent.1
  have nz : D ≠ 0 := sub_ne_zero.mpr hit.2.2
  have x : D*L.1=0 := by
    calc
      _ = dot L r.direction*m.tangent.2 - dot L m.tangent*r.direction.2 := by dsimp [dot,D]; grind
      _ = 0 := by rw [flat,hn]; grind
  have y : D*L.2=0 := by
    calc
      _ = dot L m.tangent*r.direction.1 - dot L r.direction*m.tangent.1 := by dsimp [dot,D]; grind
      _ = 0 := by rw [flat,hn]; grind
  exact normal_ne (Prod.ext ((mul_eq_zero.mp x).resolve_left nz) ((mul_eq_zero.mp y).resolve_left nz))

end OMA.S_mo_286155.ParallelogramChart

/- ParallelogramExterior -/

namespace OMA.S_mo_286155.ParallelogramExterior

open ParallelogramChart

/-- Travel outward along an affine coordinate axis. Its transverse coordinate
is constant, so mirrors of that family have no transverse intersection. -/
private theorem along_axis {n : ℕ} (mirrors : Fin n → Mirror) (source V L Q axis cross : Point)
    (unit : dot L axis = 1) (flat : dot Q axis = 0) (dual : dot Q cross = 1)
    (outside : coord L V source ≤ 0 ∨ 1 ≤ coord L V source)
    (lines : ∀ i, OnLevel L V (mirrors i) 0 ∨ OnLevel L V (mirrors i) 1 ∨
      ∃ h : ℝ, OnLevel Q V (mirrors i) h) :
    ∃ d : Point, d ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨source,d⟩ (mirrors i) t := by
  have normal_ne : Q ≠ (0,0) := by
    intro z
    rw [z] at dual
    simp [dot] at dual
  obtain ⟨d, hz, nz, misses⟩ :
      ∃ d : Point, dot Q d = 0 ∧ dot L d ≠ 0 ∧
        ∀ t : ℝ, 0 < t → coord L V source + t*dot L d ≠ 0 ∧
          coord L V source + t*dot L d ≠ 1 := by
    rcases outside with low | high
    · let back : Point := (-axis.1,-axis.2)
      have rev (C : Point) : dot C back = -dot C axis := by dsimp [back,dot]; grind
      refine ⟨back, by rw [rev,flat,neg_zero], by rw [rev,unit]; grind, ?_⟩
      intro t ht
      rw [rev,unit]
      grind
    · refine ⟨axis, flat, by rw [unit]; exact one_ne_zero, ?_⟩
      intro t ht
      rw [unit]
      grind
  refine ⟨d, ?_, ?_⟩
  · intro z
    apply nz
    rw [z]
    simp [dot]
  · intro i t hit
    have excluded := misses t hit.1
    rcases lines i with low | high | ⟨h,level⟩
    · have e := coord_of_hit L V ⟨source,d⟩ (mirrors i) 0 t low hit
      exact excluded.1 ((coord_advance L V source d t).symm.trans e)
    · have e := coord_of_hit L V ⟨source,d⟩ (mirrors i) 1 t high hit
      exact excluded.2 ((coord_advance L V source d t).symm.trans e)
    · exact no_hit_tangent Q V ⟨source,d⟩ (mirrors i) h t level normal_ne hz hit

/-- Every source outside the open parallelogram, including its edges and
vertices, has a direct escaping direction. The mirror segments can occupy
any part of the four supporting lines. -/
theorem direct {n : ℕ} (mirrors : Fin n → Mirror) (source V A B u v : Point)
    (dual : Dual A B u v) (supports : Supports mirrors V A B)
    (outside : ¬ (0 < coord A V source ∧ coord A V source < 1 ∧
      0 < coord B V source ∧ coord B V source < 1)) :
    ∃ d : Point, d ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨source,d⟩ (mirrors i) t := by
  obtain ⟨au,av,bu,bv⟩ := dual
  by_cases x : 0 < coord A V source ∧ coord A V source < 1
  · apply along_axis mirrors source V B A v u bv av au (by grind)
    intro i
    rcases supports i with low | high | low | high
    · exact Or.inr (Or.inr ⟨0,low⟩)
    · exact Or.inr (Or.inr ⟨1,high⟩)
    · exact Or.inl low
    · exact Or.inr (Or.inl high)
  · apply along_axis mirrors source V A B u v au bu bv (by grind)
    intro i
    rcases supports i with low | high | low | high
    · exact Or.inl low
    · exact Or.inr (Or.inl high)
    · exact Or.inr (Or.inr ⟨0,low⟩)
    · exact Or.inr (Or.inr ⟨1,high⟩)

theorem escape {n : ℕ} (mirrors : Fin n → Mirror) (source V A B u v : Point)
    (dual : Dual A B u v) (supports : Supports mirrors V A B)
    (outside : ¬ (0 < coord A V source ∧ coord A V source < 1 ∧
      0 < coord B V source ∧ coord B V source < 1)) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes mirrors ⟨source,d⟩ := by
  obtain ⟨d,moving,clear⟩ := direct mirrors source V A B u v dual supports outside
  exact ⟨d,moving,Escapes.free _ moving clear⟩

end OMA.S_mo_286155.ParallelogramExterior

/- ParallelogramCorner -/

namespace OMA.S_mo_286155.ParallelogramCorner

open ParallelogramChart

/-- A coordinate decreasing from a value between zero and one to zero at
time one never reaches the opposite side and crosses level zero only once. -/
private theorem coordinate_crossing (L P V w : Point) (aim : advance P w 1=V)
    (rate : -1<dot L w ∧ dot L w<0) (t h : ℝ) (positive : 0<t)
    (atSide : coord L V (advance P w t)=h) (level : h=0 ∨ h=1) :
    h=0 ∧ t=1 := by
  have vertex : coord L V V = 0 := by simp [coord, dot]
  have aimed := coord_advance L V P w 1
  rw [aim, vertex, one_mul] at aimed
  rw [coord_advance] at atSide
  rcases level with rfl|rfl
  · refine ⟨rfl, ?_⟩
    have prod : (t-1)*dot L w=0 := by grind
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right rate.2.ne)
  · have := mul_neg_of_pos_of_neg positive rate.2
    grind

/-- Aim at the chosen vertex from the interior. A transparent corner gives
a direct escape. At a reflecting corner the continuation starts on one of the
two incident supports, and all earlier positive times are free of hits. -/
theorem corner_glue {n : ℕ} (ms : Fin n → Mirror) (P V w A B : Point)
    (aim : advance P w 1=V) (ra : -1<dot A w ∧ dot A w<0)
    (rb : -1<dot B w ∧ dot B w<0) (sides : Supports ms V A B)
    (post : ∀ i, (OnLevel A V (ms i) 0 ∨ OnLevel B V (ms i) 0) →
      Escapes ms ⟨V,reflected (ms i) w⟩) :
    w≠(0,0) ∧ Escapes ms ⟨P,w⟩ := by
  have moving : w≠(0,0) := by
    intro zero
    have negative := ra.2
    simp [zero,dot] at negative
  have only {i : Fin n} {t : ℝ} (hit : Hit ⟨P,w⟩ (ms i) t) :
      t=1 ∧ (OnLevel A V (ms i) 0 ∨ OnLevel B V (ms i) 0) := by
    rcases sides i with a | a | b | b
    · have meet := coord_of_hit A V ⟨P,w⟩ (ms i) 0 t a hit
      exact ⟨(coordinate_crossing A P V w aim ra t 0 hit.1 meet (.inl rfl)).2, .inl a⟩
    · have meet := coord_of_hit A V ⟨P,w⟩ (ms i) 1 t a hit
      have bad := (coordinate_crossing A P V w aim ra t 1 hit.1 meet (.inr rfl)).1
      exact (one_ne_zero bad).elim
    · have meet := coord_of_hit B V ⟨P,w⟩ (ms i) 0 t b hit
      exact ⟨(coordinate_crossing B P V w aim rb t 0 hit.1 meet (.inl rfl)).2, .inr b⟩
    · have meet := coord_of_hit B V ⟨P,w⟩ (ms i) 1 t b hit
      have bad := (coordinate_crossing B P V w aim rb t 1 hit.1 meet (.inr rfl)).1
      exact (one_ne_zero bad).elim
  refine ⟨moving, ?_⟩
  by_cases meets : ∃ i, Hit ⟨P,w⟩ (ms i) 1
  · obtain ⟨i, hit⟩ := meets
    refine Escapes.bounce ⟨P,w⟩ i 1 hit (fun _ _ early h => early.ne (only h).1) ?_
    change Escapes ms ⟨advance P w 1, reflected (ms i) w⟩
    rw [aim]
    exact post i (only hit).2
  · refine Escapes.free ⟨P,w⟩ moving ?_
    intro i t hit
    obtain ⟨rfl,_⟩ := only hit
    exact meets ⟨i,hit⟩

end OMA.S_mo_286155.ParallelogramCorner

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

/- ParallelogramStripEscape -/

namespace OMA.S_mo_286155.ParallelogramStripEscape

open ParallelogramChart ParallelogramReflection

private theorem shifted (N V p : Point) :
    dot N p = dot N V + coord N V p := by
  dsimp [dot, coord]; grind

/-- At an acute corner the reflected ray crosses the strip in alternating
velocities. Both velocities move strictly outwards in the other coordinate. -/
theorem from_corner {n : ℕ} (ms : Fin n → Mirror) (V A B u v : Point) (b c : ℝ)
    (dual : Dual A B u v) (supports : Supports ms V A B) (acute : 0 ≤ dot u v)
    (hb : 0 < b) (hc : 0 < c) (m : Mirror) (onM : OnLevel B V m 0) :
    Escapes ms ⟨V, reflected m (lin u v (-b) (-c))⟩ := by
  obtain ⟨hAu, hAv, hBu, hBv⟩ := dual
  have hu : 0 < dot u u := by
    by_cases hz : u.1 = 0
    · have h₂ : u.2 ≠ 0 := by
        intro he
        simp [dot, hz, he] at hAu
      simpa [dot, hz] using mul_self_pos.mpr h₂
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hz) (mul_self_nonneg _)
  let W : Point := (-A.1, -A.2)
  have negA (p : Point) : dot W p = -dot A p := by dsimp [W, dot]; grind
  let L (j : Bool) := if j then dot B V + 1 else dot B V
  let D (j : Bool) := if j then lin u v (-b) (-c) else lin u v (-b-correction u v c) c
  have turn (e : Mirror) (h : ℝ) (onE : OnLevel B V e h) :
      ∀ j : Bool, reflected e (D j) = D (!j) := by
    obtain ⟨k, hk, tangent⟩ := tangent_on_B V A B u v ⟨hAu, hAv, hBu, hBv⟩ e h onE
    obtain ⟨toOut, toIn⟩ := alternate_pair e u v b c k hk tangent hu
    intro j
    cases j
    · exact toIn
    · exact toOut
  have corridor (e : Mirror) (h : ℝ) (j : Bool) (hj : L j = dot B V + h)
      (onE : OnLevel B V e h) :
      (∃ k : Bool, ParallelCorridor.onLevel B (L k) e) ∧
      ∀ k : Bool, reflected e (D k) = D (!k) := by
    refine ⟨⟨j, ?_, ?_⟩, turn e h onE⟩
    · rw [hj, shifted B V e.startPoint, onE.1]
    · rw [hj, shifted B V e.endPoint, onE.2]
  have behind (e : Mirror) (h : ℝ) (hh : 0 ≤ h) (onE : OnLevel A V e h) :
      ParallelCorridor.below W (dot W V) e := by
    constructor
    · rw [negA, negA, shifted A V e.startPoint, onE.1]; grind
    · rw [negA, negA, shifted A V e.endPoint, onE.2]; grind
  have initial := turn m 0 onM true
  change reflected m (lin u v (-b) (-c)) = D false at initial
  rw [initial]
  apply ParallelCorridor.escape ms B W L D (1/c) (dot W V) (div_pos zero_lt_one hc)
  · dsimp [L]; grind
  · intro j
    have step := div_mul_cancel₀ (1 : ℝ) (ne_of_gt hc)
    cases j <;> simp [L, D, dot_lin, hBu, hBv] <;> grind
  · intro j
    have rates := negative_rates u v b c hu acute hb hc
    rw [negA]
    cases j <;> simp [D, dot_lin, hAu, hAv] <;> grind
  · intro i
    rcases supports i with ha | ha | hb' | hb'
    · exact Or.inr (behind (ms i) 0 (le_refl _) ha)
    · exact Or.inr (behind (ms i) 1 zero_le_one ha)
    · exact Or.inl (corridor (ms i) 0 false (by simp [L]) hb')
    · exact Or.inl (corridor (ms i) 1 true (by simp [L]) hb')
  · rfl
  · exact le_refl _

end OMA.S_mo_286155.ParallelogramStripEscape

/- ParallelogramRebase -/

namespace OMA.S_mo_286155.Parallelogram
open ParallelogramChart

/-- Both endpoints lie on the infinite line through O in direction d. -/
def OnLine (O d : Point) (m : Mirror) : Prop :=
  (∃ t : ℝ, m.startPoint = advance O d t) ∧
  (∃ t : ℝ, m.endPoint = advance O d t)

/-- The vertices are O, O+u, O+v and O+u+v. Segments may extend beyond
the vertices and any number of mirrors may share a supporting line. -/
def OnFourLines (O u v : Point) (m : Mirror) : Prop :=
  OnLine O u m ∨ OnLine (advance O v 1) u m ∨
  OnLine O v m ∨ OnLine (advance O u 1) v m

private theorem level_of_line (L V O d : Point) (m : Mirror) (h : ℝ)
    (base : coord L V O = h) (along : dot L d = 0) (line : OnLine O d m) :
    OnLevel L V m h := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := line
  constructor
  · rw [hs, coord_advance, base, along]; simp
  · rw [ht, coord_advance, base, along]; simp

theorem supports_of_lines {n : ℕ} (ms : Fin n → Mirror) (V u v A B : Point)
    (d : Dual A B u v) (lines : ∀ i, OnFourLines V u v (ms i)) :
    Supports ms V A B := by
  obtain ⟨au,av,bu,bv⟩ := d
  have origin (L : Point) : coord L V V = 0 := by simp [coord,dot]
  intro i
  rcases lines i with bottom | top | left | right
  · exact .inr (.inr (.inl (level_of_line B V V u _ 0 (origin _) bu bottom)))
  · apply Or.inr; apply Or.inr; apply Or.inr
    apply level_of_line B V (advance V v 1) u _ 1 _ bu top
    rw [coord_advance, origin, bv]; grind
  · exact .inl (level_of_line A V V v _ 0 (origin _) av left)
  · apply Or.inr; apply Or.inl
    apply level_of_line A V (advance V u 1) v _ 1 _ av right
    rw [coord_advance, origin, au]; grind

theorem dual_swap {A B u v : Point} (d : Dual A B u v) : Dual B A v u :=
  ⟨d.2.2.2,d.2.2.1,d.2.1,d.1⟩

theorem supports_swap {n : ℕ} {ms : Fin n → Mirror} {V A B : Point}
    (cover : Supports ms V A B) : Supports ms V B A := by
  intro i
  rcases cover i with a | a | b | b
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr a))
  · exact .inl b
  · exact .inr (.inl b)

def opposite (q : Point) : Point := (-q.1,-q.2)

theorem opposite_angle (u v : Point) : dot (opposite u) v = -(dot u v) := by
  dsimp [opposite,dot]; grind

/-- Moving the origin to the end of edge u and reversing that edge
relabels the same parallelogram. Its first coordinate changes to 1-x. -/
theorem dual_flip {A B u v : Point} (d : Dual A B u v) :
    Dual (opposite A) B (opposite u) v := by
  obtain ⟨au,av,bu,bv⟩ := d
  unfold Dual
  dsimp [opposite,dot] at au av bu bv ⊢
  grind

theorem supports_flip {n : ℕ} {ms : Fin n → Mirror} {V A B u v : Point}
    (d : Dual A B u v) (cover : Supports ms V A B) :
    Supports ms (advance V u 1) (opposite A) B := by
  have au := d.1
  have bu := d.2.2.1
  have rebaseA (p : Point) : coord (opposite A) (advance V u 1) p = 1-coord A V p := by
    dsimp [coord,advance,opposite,dot] at au ⊢
    grind
  have rebaseB (p : Point) : coord B (advance V u 1) p = coord B V p := by
    dsimp [coord,advance,dot] at bu ⊢
    grind
  have flipA (m : Mirror) (h : ℝ) (level : OnLevel A V m h) :
      OnLevel (opposite A) (advance V u 1) m (1-h) :=
    ⟨by rw [rebaseA,level.1], by rw [rebaseA,level.2]⟩
  have keepB (m : Mirror) (h : ℝ) (level : OnLevel B V m h) :
      OnLevel B (advance V u 1) m h :=
    ⟨by rw [rebaseB,level.1],by rw [rebaseB,level.2]⟩
  intro i
  rcases cover i with a | a | b | b
  · exact .inr (.inl (by simpa using flipA _ _ a))
  · exact .inl (by simpa using flipA _ _ a)
  · exact .inr (.inr (.inl (keepB _ _ b)))
  · exact .inr (.inr (.inr (keepB _ _ b)))

end OMA.S_mo_286155.Parallelogram

/- ParallelogramEscape -/

namespace OMA.S_mo_286155.Parallelogram
open ParallelogramChart ParallelogramReflection

private theorem acute_chart {n : ℕ} (ms : Fin n → Mirror) (P V A B u v : Point)
    (dual : Dual A B u v) (cover : Supports ms V A B) (acute : 0 ≤ dot u v) :
    ∃ w : Point, w ≠ (0,0) ∧ Escapes ms ⟨P,w⟩ := by
  by_cases inside : 0 < coord A V P ∧ coord A V P < 1 ∧ 0 < coord B V P ∧ coord B V P < 1
  · let b := coord A V P
    let c := coord B V P
    let w := lin u v (-b) (-c)
    obtain ⟨hb,hb',hc,hc'⟩ := inside
    change 0 < b at hb
    change b < 1 at hb'
    change 0 < c at hc
    change c < 1 at hc'
    obtain ⟨x,y⟩ := decompose V A B u v P dual
    change P.1 = V.1+b*u.1+c*v.1 at x
    change P.2 = V.2+b*u.2+c*v.2 at y
    have aim : advance P w 1 = V := by
      apply Prod.ext <;> dsimp [advance,w,lin] <;> grind
    have rate (N : Point) : dot N w = -b*dot N u - c*dot N v := by
      dsimp [w,lin,dot]; grind
    have aRate : -1 < dot A w ∧ dot A w < 0 := by rw [rate, dual.1,dual.2.1]; grind
    have bRate : -1 < dot B w ∧ dot B w < 0 := by rw [rate, dual.2.2.1,dual.2.2.2]; grind
    refine ⟨w, ParallelogramCorner.corner_glue ms P V w A B aim aRate bRate cover ?_⟩
    intro i incident
    rcases incident with onA | onB
    · have swapped : w = lin v u (-c) (-b) := by apply Prod.ext <;> dsimp [w,lin] <;> grind
      have angle : dot v u = dot u v := by dsimp [dot]; grind
      rw [swapped]
      exact ParallelogramStripEscape.from_corner ms V B A v u c b (dual_swap dual)
        (supports_swap cover) (by rwa [angle]) hc hb (ms i) onA
    · exact ParallelogramStripEscape.from_corner ms V A B u v b c dual cover acute hb hc (ms i) onB
  · exact ParallelogramExterior.escape ms P V A B u v dual cover inside

/-- The escape statement in affine coordinates, including charts
whose vertex is obtuse. Reversing the first edge selects an acute corner. -/
theorem escape_of_dual {n : ℕ} (ms : Fin n → Mirror) (source V A B u v : Point)
    (dual : Dual A B u v) (cover : Supports ms V A B) :
    ∃ w : Point, w ≠ (0,0) ∧ Escapes ms ⟨source,w⟩ := by
  rcases le_total 0 (dot u v) with acute | obtuse
  · exact acute_chart ms source V A B u v dual cover acute
  · exact acute_chart ms source (advance V u 1) (opposite A) B (opposite u) v
      (dual_flip dual) (supports_flip dual cover) (by rw [opposite_angle]; grind)

/-- In any nondegenerate parallelogram, bounded mirrors on the four
extended side lines admit an escaping direction from every source.
There is no arithmetic or angle restriction and no bound on mirror count. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (source V u v : Point)
    (noncollinear : u.1*v.2-u.2*v.1 ≠ 0)
    (sides : ∀ i, OnFourLines V u v (ms i)) :
    ∃ w : Point, w ≠ (0,0) ∧ Escapes ms ⟨source,w⟩ := by
  obtain ⟨A,B,dual⟩ := dual_exists u v noncollinear
  have cover := supports_of_lines ms V u v A B dual sides
  exact escape_of_dual ms source V A B u v dual cover


end OMA.S_mo_286155.Parallelogram

/- ParallelogramLevels -/

namespace OMA.S_mo_286155.ParallelogramLevels
open ParallelogramChart

private def scale (s : ℝ) (q : Point) : Point := (s*q.1,s*q.2)

private theorem ds_left (s : ℝ) (p q : Point) :
    dot (scale s p) q = s*dot p q := by dsimp [dot,scale]; grind

private theorem ds_right (s : ℝ) (p q : Point) :
    dot p (scale s q) = s*dot p q := by dsimp [dot,scale]; grind

/-- If all mirrors are supported on arbitrary B-levels except those on
one A-level, a ray parallel to the B-levels can point away from the exceptional line. -/
theorem one_level_clear {n : ℕ} (ms : Fin n → Mirror)
    (source O A B u v : Point) (a : ℝ) (dual : Dual A B u v)
    (cover : ∀ i, OnLevel A O (ms i) a ∨ ∃ h, OnLevel B O (ms i) h) :
    ∃ d : Point, d≠(0,0) ∧ ∀ i t, ¬ Hit ⟨source,d⟩ (ms i) t := by
  obtain ⟨s, nonzero, clear⟩ : ∃ s : ℝ, s≠0 ∧ ∀ t : ℝ, 0<t → coord A O source+t*s≠a := by
    by_cases h : a ≤ coord A O source
    · exact ⟨1,one_ne_zero,fun t ht => by grind⟩
    · exact ⟨-1,by grind,fun t ht => by grind⟩
  let d := scale s u
  have rateA : dot A d=s := by change dot A (scale s u)=s; rw [ds_right,dual.1,mul_one]
  have rateB : dot B d=0 := by change dot B (scale s u)=0; rw [ds_right,dual.2.2.1,mul_zero]
  have moving : d≠(0,0) := by intro hz; rw [hz] at rateA; simp [dot] at rateA; exact nonzero rateA.symm
  have Bne : B≠(0,0) := by intro hz; have hh := dual.2.2.2; rw [hz] at hh; simp [dot] at hh
  refine ⟨d,moving,?_⟩
  intro i t hit
  rcases cover i with single | ⟨h,many⟩
  · have on := coord_of_hit A O ⟨source,d⟩ _ a t single hit
    change coord A O (advance source d t)=a at on
    rw [coord_advance,rateA] at on
    exact clear t hit.1 on
  · exact no_hit_tangent B O ⟨source,d⟩ _ h t many Bne rateB hit

theorem one_level_escape {n : ℕ} (ms : Fin n → Mirror)
    (source O A B u v : Point) (a : ℝ) (dual : Dual A B u v)
    (cover : ∀ i, OnLevel A O (ms i) a ∨ ∃ h, OnLevel B O (ms i) h) :
    ∃ d : Point, d≠(0,0) ∧ Escapes ms ⟨source,d⟩ := by
  obtain ⟨d,moving,clear⟩ := one_level_clear ms source O A B u v a dual cover
  exact ⟨d,moving,.free _ moving clear⟩

private theorem coord_shift (N O V p : Point) (s : ℝ) :
    coord (scale s N) V p = s*(coord N O p - coord N O V) := by
  dsimp [coord,scale,dot]; grind

/-- Four levels in two independent coordinate directions. The two levels
within a family can coincide, and neither pair must be supplied in order. -/
theorem escape {n : ℕ} (ms : Fin n → Mirror) (source O A B u v : Point)
    (a₀ a₁ b₀ b₁ : ℝ) (dual : Dual A B u v)
    (cover : ∀ i, OnLevel A O (ms i) a₀ ∨ OnLevel A O (ms i) a₁ ∨
      OnLevel B O (ms i) b₀ ∨ OnLevel B O (ms i) b₁) :
    ∃ d : Point, d≠(0,0) ∧ Escapes ms ⟨source,d⟩ := by
  by_cases ea : a₀=a₁
  · subst a₁
    apply one_level_escape ms source O A B u v a₀ dual
    intro i; rcases cover i with h|h|h|h
    · exact .inl h
    · exact .inl h
    · exact .inr ⟨b₀,h⟩
    · exact .inr ⟨b₁,h⟩
  by_cases eb : b₀=b₁
  · subst b₁
    apply one_level_escape ms source O B A v u b₀ (Parallelogram.dual_swap dual)
    intro i; rcases cover i with h|h|h|h
    · exact .inr ⟨a₀,h⟩
    · exact .inr ⟨a₁,h⟩
    · exact .inl h
    · exact .inl h
  let s := a₁-a₀
  let t := b₁-b₀
  have ns : s≠0 := sub_ne_zero.mpr (Ne.symm ea)
  have nt : t≠0 := sub_ne_zero.mpr (Ne.symm eb)
  let V := advance (advance O u a₀) v b₀
  have origin (N : Point) : coord N O O=0 := by simp [coord,dot]
  have ava : coord A O V = a₀ := by
    dsimp only [V]; rw [coord_advance,coord_advance,origin,dual.1,dual.2.1]; grind
  have bvb : coord B O V = b₀ := by
    dsimp only [V]; rw [coord_advance,coord_advance,origin,dual.2.2.1,dual.2.2.2]; grind
  apply Parallelogram.escape_of_dual ms source V (scale s⁻¹ A) (scale t⁻¹ B) (scale s u) (scale t v)
  · refine ⟨?_,?_,?_,?_⟩
    · rw [ds_left,ds_right,dual.1,mul_one,inv_mul_cancel₀ ns]
    · rw [ds_left,ds_right,dual.2.1,mul_zero,mul_zero]
    · rw [ds_left,ds_right,dual.2.2.1,mul_zero,mul_zero]
    · rw [ds_left,ds_right,dual.2.2.2,mul_one,inv_mul_cancel₀ nt]
  · intro i
    rcases cover i with h|h|h|h
    · apply Or.inl
      exact ⟨by rw [coord_shift _ O,ava,h.1,sub_self,mul_zero],
             by rw [coord_shift _ O,ava,h.2,sub_self,mul_zero]⟩
    · apply Or.inr; apply Or.inl
      exact ⟨by rw [coord_shift _ O,ava,h.1]; exact inv_mul_cancel₀ ns,
             by rw [coord_shift _ O,ava,h.2]; exact inv_mul_cancel₀ ns⟩
    · apply Or.inr; apply Or.inr; apply Or.inl
      exact ⟨by rw [coord_shift _ O,bvb,h.1,sub_self,mul_zero],
             by rw [coord_shift _ O,bvb,h.2,sub_self,mul_zero]⟩
    · apply Or.inr; apply Or.inr; apply Or.inr
      exact ⟨by rw [coord_shift _ O,bvb,h.1]; exact inv_mul_cancel₀ nt,
             by rw [coord_shift _ O,bvb,h.2]; exact inv_mul_cancel₀ nt⟩

end OMA.S_mo_286155.ParallelogramLevels

/- FourOrientationSplit -/

namespace OMA.S_mo_286155.FourOrientationSplit
open ParallelogramChart

/-- If the second family can omit at most one index, a single level of the
first family covers that exception. This also handles no exceptions. -/
private theorem one_level (P Q : Fin 4 → ℝ → Prop)
    (cover : ∀ i, (∃ a, P i a) ∨ ∃ b, Q i b)
    (few : ¬ ∃ i j, i ≠ j ∧ (¬ ∃ b, Q i b) ∧ (¬ ∃ b, Q j b)) :
    ∃ a, ∀ i, P i a ∨ ∃ b, Q i b := by
  classical
  by_cases missing : ∃ i, ¬ ∃ b, Q i b
  · obtain ⟨i, hi⟩ := missing
    obtain ⟨a, ha⟩ := (cover i).resolve_right hi
    refine ⟨a, ?_⟩
    intro j
    by_cases found : ∃ b, Q j b
    · exact .inr found
    · have eq : i = j := by
        by_contra ne
        exact few ⟨i,j,ne,hi,found⟩
      exact .inl (eq ▸ ha)
  · exact ⟨0,fun i => .inr (Classical.byContradiction fun h => missing ⟨i,h⟩)⟩

/-- Four distinct indices exhaust a four-element family. -/
private theorem exhaust : ∀ a b c d : Fin 4,
    a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d := by decide

/-- Four objects, each belonging to one of two families of levels. One
family may occupy a single level, or two levels suffice in each family. -/
theorem four_orientation_split (P Q : Fin 4 → ℝ → Prop)
    (cover : ∀ i, (∃ a, P i a) ∨ ∃ b, Q i b) :
    (∃ a, ∀ i, P i a ∨ ∃ b, Q i b) ∨
    (∃ b, ∀ i, Q i b ∨ ∃ a, P i a) ∨
    (∃ a₀ a₁ b₀ b₁, ∀ i, P i a₀ ∨ P i a₁ ∨ Q i b₀ ∨ Q i b₁) := by
  classical
  by_cases first : ∃ i j, i ≠ j ∧ (¬ ∃ b, Q i b) ∧ (¬ ∃ b, Q j b)
  · by_cases second : ∃ k l, k ≠ l ∧ (¬ ∃ a, P k a) ∧ (¬ ∃ a, P l a)
    · obtain ⟨i,j,ij,ni,nj⟩ := first
      obtain ⟨k,l,kl,nk,nl⟩ := second
      obtain ⟨a₀,hi⟩ := (cover i).resolve_right ni
      obtain ⟨a₁,hj⟩ := (cover j).resolve_right nj
      obtain ⟨b₀,hk⟩ := (cover k).resolve_left nk
      obtain ⟨b₁,hl⟩ := (cover l).resolve_left nl
      have ik : i ≠ k := fun eq => nk ⟨a₀,eq ▸ hi⟩
      have il : i ≠ l := fun eq => nl ⟨a₀,eq ▸ hi⟩
      have jk : j ≠ k := fun eq => nk ⟨a₁,eq ▸ hj⟩
      have jl : j ≠ l := fun eq => nl ⟨a₁,eq ▸ hj⟩
      refine .inr (.inr ⟨a₀,a₁,b₀,b₁,?_⟩)
      intro m
      rcases exhaust i j k l ij kl ik il jk jl m with rfl | rfl | rfl | rfl
      · exact .inl hi
      · exact .inr (.inl hj)
      · exact .inr (.inr (.inl hk))
      · exact .inr (.inr (.inr hl))
    · exact .inr (.inl (one_level Q P (fun i => (cover i).symm) second))
  · exact .inl (one_level P Q cover first)

/-- Four segments in at most two families of parallel lines admit an
escaping ray. Duplicate supporting lines are included. -/
theorem escape (M : Fin 4 → Mirror) (s O A B u v : Point) (dual : Dual A B u v)
    (cover : ∀ i, (∃ a, OnLevel A O (M i) a) ∨ ∃ b, OnLevel B O (M i) b) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes M ⟨s,d⟩ := by
  rcases four_orientation_split (fun i a => OnLevel A O (M i) a)
      (fun i b => OnLevel B O (M i) b) cover with oneA | oneB | two
  · obtain ⟨a, h⟩ := oneA
    exact ParallelogramLevels.one_level_escape M s O A B u v a dual h
  · obtain ⟨b, h⟩ := oneB
    exact ParallelogramLevels.one_level_escape M s O B A v u b ⟨dual.2.2.2,dual.2.2.1,dual.2.1,dual.1⟩ h
  · obtain ⟨a₀,a₁,b₀,b₁,h⟩ := two
    exact ParallelogramLevels.escape M s O A B u v a₀ a₁ b₀ b₁ dual h

end OMA.S_mo_286155.FourOrientationSplit

/- FourMirrorOrientations -/

namespace OMA.S_mo_286155.FourMirrorOrientations
open ParallelogramChart

/-- Parallelism of two directions includes reversing either orientation. -/
def Parallel (u t : Point) : Prop := u.1*t.2 - u.2*t.1 = 0

/-- Parallelism with a basis vector makes the other affine coordinate
constant along a mirror. -/
private theorem level_cover (O A B u v : Point) (dual : Dual A B u v)
    (ind : u.1*v.2-u.2*v.1 ≠ 0) (m : Mirror)
    (orientation : Parallel u m.tangent ∨ Parallel v m.tangent) :
    (∃ a, OnLevel A O m a) ∨ ∃ b, OnLevel B O m b := by
  let x := coord A m.startPoint m.endPoint
  let y := coord B m.startPoint m.endPoint
  obtain ⟨hx,hy⟩ := decompose m.startPoint A B u v m.endPoint dual
  change m.endPoint.1 = m.startPoint.1+x*u.1+y*v.1 at hx
  change m.endPoint.2 = m.startPoint.2+x*u.2+y*v.2 at hy
  have tx : m.tangent.1 = x*u.1+y*v.1 := by dsimp [Mirror.tangent]; grind
  have ty : m.tangent.2 = x*u.2+y*v.2 := by dsimp [Mirror.tangent]; grind
  have property (L : Point) (same : coord L m.startPoint m.endPoint = 0) :
      OnLevel L O m (coord L O m.startPoint) := by
    refine ⟨rfl,?_⟩
    dsimp [coord,dot] at same ⊢
    grind
  rcases orientation with hu | hv
  · have z : y*(u.1*v.2-u.2*v.1)=0 := by
      change u.1*m.tangent.2-u.2*m.tangent.1=0 at hu
      rw [tx,ty] at hu
      grind
    exact .inr ⟨_,property B ((mul_eq_zero.mp z).resolve_right ind)⟩
  · have z : x*(u.1*v.2-u.2*v.1)=0 := by
      change v.1*m.tangent.2-v.2*m.tangent.1=0 at hv
      rw [tx,ty] at hv
      grind
    exact .inl ⟨_,property A ((mul_eq_zero.mp z).resolve_right ind)⟩

/-- Four mirrors of at most two orientations cannot trap all rays.
Lengths, spacing, starting point and angle between the directions are arbitrary. -/
theorem escape (ms : Fin 4 → Mirror) (source u v : Point)
    (ind : u.1*v.2-u.2*v.1 ≠ 0)
    (orientation : ∀ i, Parallel u (ms i).tangent ∨ Parallel v (ms i).tangent) :
    ∃ d : Point, d ≠ (0,0) ∧ Escapes ms ⟨source,d⟩ := by
  obtain ⟨A,B,dual⟩ := dual_exists u v ind
  exact FourOrientationSplit.escape ms source (0,0) A B u v dual
    (fun i => level_cover (0,0) A B u v dual ind (ms i) (orientation i))

end OMA.S_mo_286155.FourMirrorOrientations

#print axioms OMA.S_mo_286155.Parallelogram.escape
#print axioms OMA.S_mo_286155.FourMirrorOrientations.escape
