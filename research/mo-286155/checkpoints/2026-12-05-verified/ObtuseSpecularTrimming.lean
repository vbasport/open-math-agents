import ObtuseRepeatedTrimming

namespace OMA.S_mo_286155.ObtuseSpecularTrimming

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open ObtuseProjectionTrimming ObtuseRepeatedTrimming

/-- The signed transverse coordinate, oriented toward the side
from which a ray arrives and on which it departs. -/
noncomputable def normalCoordinate (m : Mirror) (orientation : ℝ) (p : Point) : ℝ :=
  orientation*m.signedSide p

/-- A bounce between a preceding and following point. Reflecting
the following point across the support makes the path straight.
The bounce coordinate is the weighted average determined by the
two perpendicular distances to the support. -/
def SpecularLink (m : Mirror) (before bounce after : Point) : Prop :=
  ∃ orientation : ℝ, (orientation=1 ∨ orientation= -1) ∧
    0<normalCoordinate m orientation before ∧
    0<normalCoordinate m orientation after ∧
    (normalCoordinate m orientation before+normalCoordinate m orientation after)*dot bounce m.tangent=
      normalCoordinate m orientation after*dot before m.tangent+
      normalCoordinate m orientation before*dot after m.tangent

private theorem reflected_side_rate (m : Mirror) (v : Point) :
    m.sideRate (reflected m v)= -m.sideRate v := by
  dsimp [Mirror.sideRate,reflected]
  ring

/-- An actual transverse reflection followed by a positive-length
flight gives an exact specular link, including at a mirror tip. -/
theorem contact_gives_specular_link {m : Mirror} {r : Ray} {t s : ℝ}
    (hit : ClosedContact r m t) (next : 0<s) :
    SpecularLink m r.origin (afterHit r m t).origin
      (advance (afterHit r m t).origin (afterHit r m t).direction s) := by
  let a := r.origin
  let p := (afterHit r m t).origin
  let w := (afterHit r m t).direction
  let b := advance p w s
  let rate := m.sideRate r.direction
  have zero : m.signedSide p=0 := MirrorSeparation.on_support hit.2.1
  have incoming : m.signedSide a= -t*rate := by
    have cross := zero
    change m.signedSide (advance a r.direction t)=0 at cross
    rw [Mirror.signedSide_advance] at cross
    change m.signedSide a+t*rate=0 at cross
    linarith only [cross]
  have outgoing : m.signedSide b= -s*rate := by
    change m.signedSide (advance p w s)=_
    rw [Mirror.signedSide_advance,zero]
    change 0+s*m.sideRate (reflected m r.direction)=_
    rw [reflected_side_rate]
    dsimp only [rate]
    ring
  have atBounce : dot p m.tangent=dot a m.tangent+t*dot r.direction m.tangent := by
    change dot (advance a r.direction t) m.tangent=_
    simpa only [tangentProjection,one_mul] using tangent_projection_advance m 1 a r.direction t
  have atNext : dot b m.tangent=dot p m.tangent+s*dot r.direction m.tangent := by
    have equation := tangent_projection_advance m 1 p w s
    simp only [tangentProjection,one_mul] at equation
    rw [equation]
    change dot p m.tangent+s*dot (reflected m r.direction) m.tangent=_
    rw [tangent_projection_reflected]
  have construct (σ : ℝ) (sign : σ=1 ∨ σ= -1) (toward : 0<σ*(-rate)) :
      SpecularLink m a p b := by
    have A : normalCoordinate m σ a=t*(σ*(-rate)) := by
      rw [normalCoordinate,incoming]
      ring
    have B : normalCoordinate m σ b=s*(σ*(-rate)) := by
      rw [normalCoordinate,outgoing]
      ring
    refine ⟨σ,sign,by rw [A]; exact mul_pos hit.1 toward,by rw [B]; exact mul_pos next toward,?_⟩
    rw [A,B,atNext,atBounce]
    ring
  rcases lt_or_gt_of_ne hit.2.2 with negative | positive
  · exact construct 1 (.inl rfl) (by simpa only [one_mul] using neg_pos.mpr negative)
  · exact construct (-1) (.inr rfl) (by simpa only [neg_one_mul,neg_neg] using positive)

private theorem specular_projection_bound {m : Mirror} {a p b : Point} {direction upper : ℝ}
    (link : SpecularLink m a p b)
    (first : tangentProjection m direction a≤upper)
    (last : tangentProjection m direction b≤upper) :
    tangentProjection m direction p≤upper := by
  obtain ⟨σ,_,aPos,bPos,formula⟩ := link
  have scaled : (normalCoordinate m σ a+normalCoordinate m σ b)*tangentProjection m direction p=
      normalCoordinate m σ b*tangentProjection m direction a+
      normalCoordinate m σ a*tangentProjection m direction b := by
    dsimp only [tangentProjection]
    nlinarith only [congrArg (fun value : ℝ => direction*value) formula]
  by_contra! outside
  have tooLarge := mul_lt_mul_of_pos_left outside (add_pos aPos bPos)
  have firstBound := mul_le_mul_of_nonneg_left first bPos.le
  have lastBound := mul_le_mul_of_nonneg_left last aPos.le
  nlinarith only [tooLarge,scaled,firstBound,lastBound]

/-- Retain positions that can be a specular bounce between
points in the preceding and following candidate regions. -/
def trimSpecularHits {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (prior : Fin n → Set Point) (i : Fin n) : Set Point :=
  {p | p∈prior i ∧ ∃ a b, (a=o ∨ ∃ j, j≠i ∧ a∈prior j) ∧
    (∃ k, k≠i ∧ b∈prior k) ∧ SpecularLink (ms i) a p b}

/-- Repeated clipping with the full local reflection law. -/
def specularCandidates {n : ℕ} (ms : Fin n → Mirror) (o : Point) : ℕ → Fin n → Set Point
  | 0 => fun i => (ms i).closedSegment
  | d+1 => trimSpecularHits ms o (specularCandidates ms o d)

/-- A point survives every finite round of specular clipping. -/
def specularSurvivors {n : ℕ} (ms : Fin n → Mirror) (o : Point) (i : Fin n) : Set Point :=
  {p | ∀ d, p∈specularCandidates ms o d i}

/-- Specular clipping retains a subset of the candidates from
tangential clipping at each round. -/
theorem specular_candidates_subset_tangent {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (depth : ℕ) (i : Fin n) :
    specularCandidates ms o depth i⊆candidateHits ms o depth i := by
  induction depth generalizing i with
  | zero => exact fun _ member => member
  | succ depth ih =>
    rintro p ⟨member,a,b,before,⟨k,kNe,after⟩,link⟩
    refine ⟨ih i member,fun direction upper sourceBound others => ?_⟩
    have first : tangentProjection (ms i) direction a≤upper := by
      rcases before with rfl | ⟨j,jNe,previous⟩
      · exact sourceBound
      · exact others j jNe a (ih j previous)
    exact specular_projection_bound link first (others k kNe b (ih k after))

/-- Every reflection of an infinite physical trajectory survives
every round of clipping by the reflection law. -/
theorem infinite_trace_survives_specular_clipping {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ) (source : (r 0).origin=o)
    (steps : ∀ k, ClosedFirst ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) : (r (k+1)).origin∈specularSurvivors ms o (i k) := by
  have survives (depth j : ℕ) : (r (j+1)).origin∈specularCandidates ms o depth (i j) := by
    induction depth generalizing j with
    | zero =>
      rw [(steps j).2]
      exact (steps j).1.1.2.1
    | succ depth ih =>
      refine ⟨ih j,(r j).origin,(r (j+2)).origin,?_,?_,?_⟩
      · cases j with
        | zero => exact Or.inl source
        | succ j => exact Or.inr ⟨i j,trace_consecutive_distinct r i t steps j,ih j⟩
      · exact ⟨i (j+1),(trace_consecutive_distinct r i t steps j).symm,ih (j+1)⟩
      · have nextPosition : (r (j+2)).origin=
            advance (r (j+1)).origin (r (j+1)).direction (t (j+1)) :=
          congrArg Ray.origin (steps (j+1)).2
        rw [nextPosition,(steps j).2]
        exact contact_gives_specular_link (steps j).1.1 (steps (j+1)).1.1.1
  exact fun depth => survives depth k

/-- If clipping by the reflection law leaves at most two mirrors
with multiple candidate hit positions, every open launch interval
contains a ray that escapes under both tip conventions. -/
theorem escape_if_specular_clipping_leaves_two {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (P Q : Fin n)
    (small : ∀ j, j≠P → j≠Q → (specularSurvivors ms o j).Subsingleton) :
    ∃ u, lo<u ∧ u<hi ∧ (∀ k, u∉endpointSlopes ms o k) ∧
      EscapesWithReflectingTips ms ⟨o,(1,u)⟩ ∧ Escapes ms ⟨o,(1,u)⟩ :=
  escape_if_trace_leaves_two_mirrors ms o width different disjoint
    (specularSurvivors ms o) infinite_trace_survives_specular_clipping P Q small

/-- Linear interpolation between two points with parameter in `[0,1]`. -/
noncomputable def interpolate (a b : Point) (u : ℝ) : Point :=
  ((1-u)*a.1+u*b.1,(1-u)*a.2+u*b.2)

/-- The numerator of the distance-weighted tangential displacement
of a specular bounce from a proposed projection bound. -/
noncomputable def specularMoment (m : Mirror) (normal direction upper : ℝ) (a b : Point) : ℝ :=
  normalCoordinate m normal b*(tangentProjection m direction a-upper)+
  normalCoordinate m normal a*(tangentProjection m direction b-upper)

private theorem moment_interpolate_left (m : Mirror) (normal direction upper : ℝ)
    (a₀ a₁ b : Point) (u : ℝ) :
    specularMoment m normal direction upper (interpolate a₀ a₁ u) b=
      (1-u)*specularMoment m normal direction upper a₀ b+
      u*specularMoment m normal direction upper a₁ b := by
  dsimp [specularMoment,normalCoordinate,tangentProjection,Mirror.signedSide,interpolate,dot]
  ring

private theorem moment_interpolate_right (m : Mirror) (normal direction upper : ℝ)
    (a b₀ b₁ : Point) (u : ℝ) :
    specularMoment m normal direction upper a (interpolate b₀ b₁ u)=
      (1-u)*specularMoment m normal direction upper a b₀+
      u*specularMoment m normal direction upper a b₁ := by
  dsimp [specularMoment,normalCoordinate,tangentProjection,Mirror.signedSide,interpolate,dot]
  ring

private theorem interpolation_nonpos {a b u : ℝ} (lo : 0≤u) (hi : u≤1)
    (left : a≤0) (right : b≤0) : (1-u)*a+u*b≤0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) left)
    (mul_nonpos_of_nonneg_of_nonpos lo right)

/-- A projection bound for every specular bounce between two
intervals can be certified by their four endpoint pairs.
A singleton interval can represent the light source. -/
theorem specular_link_bound_of_corners {m : Mirror} {a₀ a₁ p b₀ b₁ : Point}
    {direction upper u v : ℝ} (uLo : 0≤u) (uHi : u≤1) (vLo : 0≤v) (vHi : v≤1)
    (link : SpecularLink m (interpolate a₀ a₁ u) p (interpolate b₀ b₁ v))
    (corners : ∀ normal, (normal=1 ∨ normal= -1) →
      0<normalCoordinate m normal (interpolate a₀ a₁ u) →
      0<normalCoordinate m normal (interpolate b₀ b₁ v) →
      specularMoment m normal direction upper a₀ b₀≤0 ∧
      specularMoment m normal direction upper a₀ b₁≤0 ∧
      specularMoment m normal direction upper a₁ b₀≤0 ∧
      specularMoment m normal direction upper a₁ b₁≤0) :
    tangentProjection m direction p≤upper := by
  obtain ⟨normal,sign,aPos,bPos,bounce⟩ := link
  obtain ⟨first,second,third,fourth⟩ := corners normal sign aPos bPos
  have moment : specularMoment m normal direction upper
      (interpolate a₀ a₁ u) (interpolate b₀ b₁ v)≤0 := by
    rw [moment_interpolate_left,moment_interpolate_right,moment_interpolate_right]
    exact interpolation_nonpos uLo uHi
      (interpolation_nonpos vLo vHi first second)
      (interpolation_nonpos vLo vHi third fourth)
  let a := interpolate a₀ a₁ u
  let b := interpolate b₀ b₁ v
  have product : (normalCoordinate m normal a+normalCoordinate m normal b)*
      (tangentProjection m direction p-upper)=specularMoment m normal direction upper a b := by
    dsimp only [tangentProjection,specularMoment]
    change (normalCoordinate m normal a+normalCoordinate m normal b)*dot p m.tangent=
      normalCoordinate m normal b*dot a m.tangent+normalCoordinate m normal a*dot b m.tangent at bounce
    calc
      _ = direction*((normalCoordinate m normal a+normalCoordinate m normal b)*dot p m.tangent)-
          (normalCoordinate m normal a+normalCoordinate m normal b)*upper := by ring
      _ = _ := by rw [bounce]; ring
  by_contra! outside
  have positive := mul_pos (add_pos aPos bPos) (sub_pos.mpr outside)
  change 0<(normalCoordinate m normal a+normalCoordinate m normal b)*
    (tangentProjection m direction p-upper) at positive
  rw [product] at positive
  exact (not_lt_of_ge moment) positive

#print axioms specular_link_bound_of_corners
#print axioms infinite_trace_survives_specular_clipping
#print axioms escape_if_specular_clipping_leaves_two
#print axioms contact_gives_specular_link
#print axioms specular_candidates_subset_tangent

end OMA.S_mo_286155.ObtuseSpecularTrimming
