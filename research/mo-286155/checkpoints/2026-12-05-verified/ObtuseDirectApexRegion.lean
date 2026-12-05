import ReflectingApexDrift

namespace OMA.S_mo_286155.ObtuseDirectApexRegion

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg ObtuseDirectTipAim

/-- Aiming at an available apex from the strict interior of the triangle
makes the apex the first transverse contact. -/
theorem first_apex {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (hPos : 0<H) (below : y<H)
    (left : p*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment) :
    let r : Ray := ⟨(x,y),(-x,-y)⟩
    advance r.origin r.direction 1=(0,0) ∧ ClosedFirst ms r 0 1 := by
  let r : Ray := ⟨(x,y),(-x,-y)⟩
  have land : advance r.origin r.direction 1=(0,0) := by
    apply Prod.ext <;> dsimp [r,advance] <;> ring
  have startP : 0<sideValue p r.origin := sub_pos.mpr left
  have startQ : sideValue q r.origin<0 := sub_neg.mpr right
  have rate : sideValue p r.direction≠0 := by
    dsimp [r,sideValue]
    linarith only [left]
  have stop : InTriangle p q H (0,0) := by simp [InTriangle,sideValue,hPos.le]
  have contact : ClosedContact r (ms 0) 1 :=
    ⟨one_pos,land.symm ▸ apex,transverse_to_tilt geo.left rate⟩
  exact ⟨land,first_of_leg geo contact ⟨startP.le,startQ.le,below.le⟩
    (land.symm ▸ stop) (Or.inl startP) (Or.inl startQ) (Or.inl below)⟩

/-- After the apex hit, a downward ray clears the segments. An upward
ray also escapes if it outruns or matches the right support. -/
theorem escape_of_direction {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (hPos : 0<H)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (outward : (reflected (ms 0) (-x,-y)).2≤0 ∨ 0≤sideValue q (reflected (ms 0) (-x,-y))) :
    EscapesWithReflectingTips ms ⟨(x,y),(-x,-y)⟩ := by
  let r : Ray := ⟨(x,y),(-x,-y)⟩
  let w := reflected (ms 0) r.direction
  obtain ⟨land,hit⟩ := first_apex geo hPos below left right apex
  change advance r.origin r.direction 1=(0,0) at land
  change ClosedFirst ms r 0 1 at hit
  have after : afterHit r (ms 0) 1=(⟨(0,0),w⟩ : Ray) := by
    change (⟨advance r.origin r.direction 1,w⟩ : Ray)=_
    rw [land]
  have moving : w≠(0,0) := by
    intro stopped
    have twice : reflected (ms 0) w=r.direction := MirrorWordUnfold.mirror_involution _ _
    have zero : reflected (ms 0) ((0,0):Point)=(0,0) := by simp [reflected,dot]
    rw [stopped,zero] at twice
    have vert := congrArg Prod.snd twice
    change 0= -y at vert
    linarith only [vert,yPos]
  have tail : EscapesWithReflectingTips ms ⟨(0,0),w⟩ := by
    by_cases down : w.2≤0
    · exact ReflectingApexDrift.escape_downward_from_apex geo hPos moving down
    · have up := lt_of_not_ge down
      have beyond : 0≤sideValue q w := outward.resolve_left down
      have outruns : q*|w.2|≤w.1 := by rw [abs_of_pos up]; exact sub_nonneg.mp beyond
      have forward : 0<w.1 := (mul_pos qPos up).trans_le (sub_nonneg.mp beyond)
      exact ReflectingApexDrift.escape_weak geo pNeg qPos hPos (Or.inl rfl) forward outruns
  exact ObtuseDirectTipEscape.reflect_and_escape hit (after.symm ▸ tail)

/-- The outgoing signed rate of the right support, apart from the
common positive denominator. -/
theorem right_rate_formula {m : Mirror} {k q x y : ℝ} (line : side m (-k) 0) :
    sideValue q (reflected m (-x,-y))*(1+k*k)=
      (2*k-q*(k*k-1))*y-(k*k-1+2*k*q)*x := by
  obtain ⟨horizontal,vertical⟩ := ObtuseDirectTipEscape.reflection_coordinates line (-x,-y)
  let w := reflected m (-x,-y)
  change w.1*(1+(-k)*(-k))=((-k)*(-k)-1)*(-x)+2*(-k)*(-y) at horizontal
  change w.2*(1+(-k)*(-k))=2*(-k)*(-x)+(1-(-k)*(-k))*(-y) at vertical
  change (w.1-q*w.2)*(1+k*k)=_
  nlinarith only [horizontal,congrArg (fun z : ℝ => q*z) vertical]

noncomputable def sourceCutoff (k q : ℝ) : ℝ :=
  (2*k-q*(k*k-1))/(k*k-1+2*k*q)

private theorem cutoff_denominator_pos {k q : ℝ} (wide : 1≤k*q) :
    0<k*k-1+2*k*q := by nlinarith only [wide,sq_nonneg k]

/-- The cutoff lies strictly above the left support and at or below
the right support in an obtuse wedge. -/
theorem cutoff_bounds {k q : ℝ} (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q) :
    -k<sourceCutoff k q ∧ sourceCutoff k q≤q := by
  have positive := cutoff_denominator_pos wide
  unfold sourceCutoff
  constructor
  · apply (lt_div_iff₀ positive).mpr
    nlinarith only [mul_pos (add_pos kPos qPos) (AcuteCapRates.denom_pos k)]
  · apply (div_le_iff₀ positive).mpr
    nlinarith only [mul_nonneg (by linarith only [kPos,qPos] : 0≤2*(k+q)) (sub_nonneg.mpr wide)]

theorem outward_iff_cutoff {m : Mirror} {k q x y : ℝ}
    (line : side m (-k) 0) (wide : 1≤k*q) :
    0≤sideValue q (reflected m (-x,-y)) ↔ x≤sourceCutoff k q*y := by
  have positive := cutoff_denominator_pos wide
  have denom := AcuteCapRates.denom_pos k
  have signed := right_rate_formula (q:=q) (x:=x) (y:=y) line
  have cut : sourceCutoff k q*y=((2*k-q*(k*k-1))*y)/(k*k-1+2*k*q) := by
    unfold sourceCutoff
    rw [div_mul_eq_mul_div]
  rw [cut,le_div_iff₀ positive]
  constructor
  · intro outward
    have term := mul_nonneg outward denom.le
    nlinarith only [term,signed]
  · intro source
    apply nonneg_of_mul_nonneg_left _ denom
    rw [signed]
    nlinarith only [source]

/-- For any obtuse wedge, the direct apex ray escapes whenever its
source lies on or to the left of the explicit cutoff. -/
theorem escape_of_cutoff {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q)
    (hPos : 0<H) (wide : 1≤k*q) (yPos : 0<y) (below : y<H)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (source : x≤sourceCutoff k q*y) :
    EscapesWithReflectingTips ms ⟨(x,y),(-x,-y)⟩ :=
  escape_of_direction geo (neg_neg_of_pos kPos) qPos hPos yPos below left right apex
    (Or.inr ((outward_iff_cutoff geo.left wide).mpr source))

theorem negative_right_slope_below_cutoff {k q : ℝ}
    (kPos : 0<k) (wide : 1≤k*q) : -q<sourceCutoff k q := by
  unfold sourceCutoff
  apply (lt_div_iff₀ (cutoff_denominator_pos wide)).mpr
  nlinarith only [mul_pos (show 0<2*k by linarith only [kPos]) (AcuteCapRates.denom_pos q)]

#print axioms first_apex
#print axioms escape_of_direction
#print axioms outward_iff_cutoff
#print axioms escape_of_cutoff
#print axioms cutoff_bounds

end OMA.S_mo_286155.ObtuseDirectApexRegion
