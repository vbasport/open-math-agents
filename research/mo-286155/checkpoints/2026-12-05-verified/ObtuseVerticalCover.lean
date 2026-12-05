import ObtuseVerticalEventGuards
import ObtusePrunedTipItineraries
import ObtuseNearApexOutwardFan

namespace OMA.S_mo_286155.ObtuseVerticalCover

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions MirrorWordUnfold
open ObtuseReflectingEndpointNeighborhood ObtuseReflectingSwitchDepth
open ObtuseHorizontalFrequency ObtuseNearApexEscape ObtuseVerticalPressure
open ObtuseRightTipAngleIntervals (AffineDirection)
open MirrorAffineContactOrder MirrorAffineVisibility MirrorAffineItinerary
open ObtuseVerticalEventGuards ObtusePrunedTipItineraries
open MirrorSlopeCells

/-- A whole first-hit prefix followed by a specified guarded contact. -/
noncomputable def guardedContact {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (prior : List (Fin n)) (i : Fin n) (guards : List AngleConstraint) :
    VisibilityChecks :=
  (itineraryChecks ms e v false [] prior).combined
    ((nextChecks ms e v prior i).combined ⟨guards,[]⟩)

theorem guarded_contact_iff {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (prior : List (Fin n)) (i : Fin n) (guards : List AngleConstraint) (u : ℝ) :
    (guardedContact ms e v prior i guards).holds u ↔
      ∃ a t, ClosedFollows ms prior ⟨e,v.eval u⟩ a ∧ ClosedFirst ms a i t ∧ Satisfies guards u := by
  rw [guardedContact,combined_visibility_iff,combined_visibility_iff,launch_itinerary_iff]
  have extra : (VisibilityChecks.mk guards []).holds u ↔ Satisfies guards u := by
    simp [VisibilityChecks.holds]
  rw [extra]
  simp only [Bool.false_eq_true,false_implies,and_true]
  have next (a : Ray) (path : ClosedFollows ms prior ⟨e,v.eval u⟩ a) :
      (nextChecks ms e v prior i).holds u ↔ ∃ t, ClosedFirst ms a i t := by
    have chartPath : ClosedFollows ms prior ⟨e,((v.eval u).1,(v.eval u).2)⟩ a := by
      simpa only [Prod.eta] using path
    obtain ⟨T,state⟩ := exists_closed_checkpoint chartPath
    exact next_checks_iff state
  constructor
  · rintro ⟨⟨a,path⟩,ready,good⟩
    obtain ⟨t,hit⟩ := (next a path).mp ready
    exact ⟨a,t,path,hit,good⟩
  · rintro ⟨a,t,path,hit,good⟩
    exact ⟨⟨a,path⟩,(next a path).mpr ⟨t,hit⟩,good⟩

noncomputable def upperArrivalChecks {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (prior : List (Fin n)) (D : Fin n) : VisibilityChecks :=
  guardedContact ms e v prior D [upwardVelocityGuard ms v prior 0]

/-- Use sign one for an inward low hit and minus one for an outward high hit. -/
noncomputable def tiltedArrivalChecks {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (prior : List (Fin n)) (i : Fin n) (k H margin sign : ℝ) : VisibilityChecks :=
  guardedContact ms e v prior i [signedHeightGuard ms e v prior i sign (H-sign*margin),
    velocityProjectionGuard ms v prior (sign*k,-(sign*k*k)) 0]

theorem upper_arrival_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {prior : List (Fin n)} {D : Fin n} {u : ℝ} :
    (upperArrivalChecks ms e v prior D).holds u ↔
      ∃ a t, ClosedFollows ms prior ⟨e,v.eval u⟩ a ∧ ClosedFirst ms a D t ∧ 0<a.direction.2 := by
  rw [upperArrivalChecks,guarded_contact_iff]
  have guard {a : Ray} (path : ClosedFollows ms prior ⟨e,v.eval u⟩ a) :
      Satisfies [upwardVelocityGuard ms v prior 0] u ↔ 0<a.direction.2 := by
    have chartPath : ClosedFollows ms prior ⟨e,((v.eval u).1,(v.eval u).2)⟩ a := by
      simpa only [Prod.eta] using path
    obtain ⟨T,state⟩ := exists_closed_checkpoint chartPath
    simpa [Satisfies] using upward_velocity_guard_iff (threshold := 0) state
  exact ⟨fun ⟨a,t,path,first,good⟩ => ⟨a,t,path,first,(guard path).mp good⟩,
    fun ⟨a,t,path,first,good⟩ => ⟨a,t,path,first,(guard path).mpr good⟩⟩

theorem tilted_arrival_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {prior : List (Fin n)} {i : Fin n} {k H margin sign u : ℝ} :
    (tiltedArrivalChecks ms e v prior i k H margin sign).holds u ↔
      ∃ a t, ClosedFollows ms prior ⟨e,v.eval u⟩ a ∧ ClosedFirst ms a i t ∧
        sign*(advance a.origin a.direction t).2 < sign*(H-sign*margin) ∧
          0<sign*(k*sideValue k a.direction) := by
  rw [tiltedArrivalChecks,guarded_contact_iff]
  have guards {a : Ray} {t : ℝ} (path : ClosedFollows ms prior ⟨e,v.eval u⟩ a)
      (first : ClosedFirst ms a i t) :
      Satisfies [signedHeightGuard ms e v prior i sign (H-sign*margin),
        velocityProjectionGuard ms v prior (sign*k,-(sign*k*k)) 0] u ↔
        sign*(advance a.origin a.direction t).2 < sign*(H-sign*margin) ∧
          0<sign*(k*sideValue k a.direction) := by
    have chartPath : ClosedFollows ms prior ⟨e,((v.eval u).1,(v.eval u).2)⟩ a := by
      simpa only [Prod.eta] using path
    obtain ⟨T,state⟩ := exists_closed_checkpoint chartPath
    have height := signed_height_guard_iff (sign := sign) (h := H-sign*margin) state first.1
    have rate := velocity_projection_guard_iff (axis := (sign*k,-(sign*k*k))) (threshold := 0) state
    have product : dot a.direction (sign*k,-(sign*k*k))=sign*(k*sideValue k a.direction) := by
      dsimp [dot,sideValue]
      ring
    rw [product] at rate
    simp [Satisfies,height,rate]
  exact ⟨fun ⟨a,t,path,first,good⟩ => ⟨a,t,path,first,(guards path first).mp good⟩,
    fun ⟨a,t,path,first,good⟩ => ⟨a,t,path,first,(guards path first).mpr good⟩⟩

noncomputable def pressureChecks {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (P Q D : Fin n) (p q H margin : ℝ) (start budget : ℕ) :
    List VisibilityChecks :=
  ((words n (start+budget)).filter fun prior => decide (start<prior.length)).flatMap fun prior =>
    [upperArrivalChecks ms e v prior D,
      tiltedArrivalChecks ms e v prior P p H margin 1,
      tiltedArrivalChecks ms e v prior P p H margin (-1),
      tiltedArrivalChecks ms e v prior Q q H margin 1,
      tiltedArrivalChecks ms e v prior Q q H margin (-1)]

private theorem tilted_checks_cover {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {prior : List (Fin n)} {i : Fin n} {k H margin u : ℝ}
    {a : Ray} {t : ℝ} (path : ClosedFollows ms prior ⟨e,v.eval u⟩ a)
    (hit : ClosedFirst ms a i t)
    (contact : TiltPressureContact k H margin (advance a.origin a.direction t).2 a.direction) :
    (tiltedArrivalChecks ms e v prior i k H margin 1).holds u ∨
      (tiltedArrivalChecks ms e v prior i k H margin (-1)).holds u := by
  rcases contact with ⟨below,inward⟩ | ⟨above,outward⟩
  · exact .inl (tilted_arrival_iff.mpr ⟨a,t,path,hit,by simpa using below,by simpa using inward⟩)
  · exact .inr (tilted_arrival_iff.mpr ⟨a,t,path,hit,by
      simp only [neg_one_mul,sub_neg_eq_add,neg_lt_neg_iff]
      exact above,by simpa using outward⟩)

/-- Any nonescaping launch belongs to this finite union of exact
first-hit conditions. The bound is independent of the launch
direction and its speed. -/
theorem trapped_angle_covered {n : ℕ} (ms : Fin n → Mirror)
    {P Q C D : Fin n} {p q H K : ℝ} (ordered : p<q) (leftNonzero : p≠0) (rightNonzero : q≠0)
    (levels : H<K) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ margin>0, ∃ budget : ℕ, ∀ e v u start,
      v.eval u ≠ (0,0) → ¬EscapesWithReflectingTips ms ⟨e,v.eval u⟩ →
      ∃ checks ∈ pressureChecks ms e v P Q D p q H margin start budget, checks.holds u := by
  obtain ⟨margin,positive,budget,contacts⟩ := uniform_pressure_contacts ms ordered
    leftNonzero rightNonzero levels left right near far complete disjoint
  refine ⟨margin,positive,budget,?_⟩
  intro e v u start moving trapped
  let launch : Ray := ⟨e,v.eval u⟩
  let speed := |launch.direction.1|+|launch.direction.2|
  have speedPos : 0<speed := by
    have nonnegative : 0≤speed := add_nonneg (abs_nonneg _) (abs_nonneg _)
    apply lt_of_le_of_ne nonnegative
    intro zero
    have first : |launch.direction.1|=0 := by
      dsimp [speed] at zero
      linarith only [zero,abs_nonneg launch.direction.1,abs_nonneg launch.direction.2]
    have second : |launch.direction.2|=0 := by
      dsimp [speed] at zero
      linarith only [zero,abs_nonneg launch.direction.1,abs_nonneg launch.direction.2]
    exact moving (Prod.ext (abs_eq_zero.mp first) (abs_eq_zero.mp second))
  let r0 := rescale speed⁻¹ launch
  have recovered : rescale speed r0=launch := by
    change (⟨launch.origin,(speed*(speed⁻¹*launch.direction.1),
      speed*(speed⁻¹*launch.direction.2))⟩ : Ray)=launch
    rw [←mul_assoc,←mul_assoc,mul_inv_cancel₀ speedPos.ne',one_mul,one_mul,Prod.eta]
  have sum : |r0.direction.1|+|r0.direction.2|=1 := by
    change |speed⁻¹*launch.direction.1|+|speed⁻¹*launch.direction.2|=1
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr speedPos),←mul_add]
    exact inv_mul_cancel₀ speedPos.ne'
  have unit : NormalizedEnergy r0.direction := by
    let w := r0.direction
    have sq := congrArg (fun x : ℝ => x^2) sum
    have nonnegative := mul_nonneg (abs_nonneg w.1) (abs_nonneg w.2)
    have balanced := sq_nonneg (|w.1|-|w.2|)
    change (|w.1|+|w.2|)^2=1^2 at sq
    change (1/2:ℝ)≤w.1*w.1+w.2*w.2 ∧ w.1*w.1+w.2*w.2≤1
    constructor <;> nlinarith only [sq,nonnegative,balanced,sq_abs w.1,sq_abs w.2]
  have r0moves : r0.direction≠(0,0) := by
    intro nil
    norm_num [nil] at sum
  have r0trapped : ¬EscapesWithReflectingTips ms r0 := by
    intro escape
    change ¬EscapesWithReflectingTips ms launch at trapped
    exact trapped (recovered ▸ rescale_tip_escape speedPos escape)
  obtain ⟨r,i,t,initial,steps⟩ := closed_infinite_path r0moves r0trapped
  obtain ⟨j,inRange,belowBound,occurs⟩ := contacts r i t (by simpa only [initial] using unit) steps start
  let prior := (List.range' 0 j).map i
  have remains : prior∈(words n (start+budget)).filter fun w => decide (start<w.length) := by
    have len : prior.length=j := by simp [prior]
    exact List.mem_filter.mpr ⟨mem_words _ _ (by rw [len]; exact belowBound),by simp [len,inRange]⟩
  have path : ClosedFollows ms prior ⟨e,v.eval u⟩ (rescale speed (r j)) := by
    have word := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps 0 j
    rw [Nat.zero_add,initial] at word
    simpa only [recovered,prior] using rescale_tip_follows speedPos word
  have first := (rescale_tip_first speedPos).mpr (steps j).1
  have landing : (advance (rescale speed (r j)).origin (rescale speed (r j)).direction (t j/speed)).2 =
      (r (j+1)).origin.2 := by
    rw [rescale_position speed (r j) (t j) speedPos.ne', (steps j).2]
    rfl
  have covers (checks : VisibilityChecks)
      (member : checks∈[upperArrivalChecks ms e v prior D,
        tiltedArrivalChecks ms e v prior P p H margin 1,
        tiltedArrivalChecks ms e v prior P p H margin (-1),
        tiltedArrivalChecks ms e v prior Q q H margin 1,
        tiltedArrivalChecks ms e v prior Q q H margin (-1)])
      (valid : checks.holds u) :
      ∃ tests ∈ pressureChecks ms e v P Q D p q H margin start budget, tests.holds u :=
    ⟨checks,List.mem_flatMap.mpr ⟨prior,remains,member⟩,valid⟩
  have scaleTilt (k : ℝ) (event : TiltPressureContact k H margin (r (j+1)).origin.2 (r j).direction) :
      TiltPressureContact k H margin
        (advance (rescale speed (r j)).origin (rescale speed (r j)).direction (t j/speed)).2
        (rescale speed (r j)).direction := by
    have incidence : k*sideValue k (rescale speed (r j)).direction=
        speed*(k*sideValue k (r j).direction) := by
      dsimp [rescale,sideValue]
      ring
    unfold TiltPressureContact at event ⊢
    rw [landing,incidence]
    exact event.imp (fun ⟨y,rate⟩ => ⟨y,mul_pos speedPos rate⟩)
      (fun ⟨y,rate⟩ => ⟨y,mul_neg_of_pos_of_neg speedPos rate⟩)
  rcases occurs with ⟨atD,up⟩ | ⟨atP,low⟩ | ⟨atQ,low⟩
  · apply covers (upperArrivalChecks ms e v prior D) (by simp)
    exact upper_arrival_iff.mpr ⟨_,_,path,atD ▸ first,mul_pos speedPos up⟩
  · rcases tilted_checks_cover path (atP ▸ first) (scaleTilt p low) with good | good
    · exact covers _ (by simp) good
    · exact covers _ (by simp) good
  · rcases tilted_checks_cover path (atQ ▸ first) (scaleTilt q low) with good | good
    · exact covers _ (by simp) good
    · exact covers _ (by simp) good

private noncomputable def intervalChecks (lo hi : ℝ) : VisibilityChecks :=
  ⟨[⟨⟨-lo,1⟩,true⟩,⟨⟨hi,-1⟩,true⟩],[]⟩

private theorem interval_checks_iff (lo hi u : ℝ) :
    (intervalChecks lo hi).holds u ↔ lo<u ∧ u<hi := by
  simp [intervalChecks,VisibilityChecks.holds,Satisfies,AngleConstraint.holds,Affine.eval]

/-- Compare each pressure condition against a whole open interval.
Each comparison uses a finite set of slopes with both open sides
and exact cuts represented. -/
noncomputable def intervalMisses (cover : List VisibilityChecks) (lo hi : ℝ) : Bool :=
  cover.all fun checks => !(hasSample ((intervalChecks lo hi).combined checks))

theorem interval_misses_iff (cover : List VisibilityChecks) (lo hi : ℝ) :
    intervalMisses cover lo hi=true ↔
      ∀ u, lo<u → u<hi → ∀ checks∈cover, ¬checks.holds u := by
  have exactTest (checks : VisibilityChecks) :
      (!hasSample ((intervalChecks lo hi).combined checks))=true ↔
        ¬(∃ u, lo<u ∧ u<hi ∧ checks.holds u) := by
    have sample : hasSample ((intervalChecks lo hi).combined checks)=true ↔
        ∃ u, lo<u ∧ u<hi ∧ checks.holds u := by
      rw [has_sample_iff]
      simp only [combined_visibility_iff,interval_checks_iff,and_assoc]
    rw [←sample]
    cases hasSample ((intervalChecks lo hi).combined checks) <;> decide
  simp only [intervalMisses,List.all_eq_true,exactTest]
  constructor
  · intro absent u above below checks listed valid
    exact absent checks listed ⟨u,above,below,valid⟩
  · rintro absent checks listed ⟨u,above,below,valid⟩
    exact absent u above below checks listed valid

/-- A missed interval certifies escape for every moving launch
in that interval, with reflecting endpoints included. -/
theorem escape_interval_when_pressure_excluded {n : ℕ} (ms : Fin n → Mirror)
    {P Q C D : Fin n} {p q H K : ℝ} (ordered : p<q) (leftNonzero : p≠0) (rightNonzero : q≠0)
    (levels : H<K) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ margin>0, ∃ budget : ℕ, ∀ e v start lo hi,
      intervalMisses (pressureChecks ms e v P Q D p q H margin start budget) lo hi=true →
      ∀ u, lo<u → u<hi → v.eval u≠(0,0) → EscapesWithReflectingTips ms ⟨e,v.eval u⟩ := by
  obtain ⟨margin,positive,budget,covered⟩ := trapped_angle_covered ms ordered leftNonzero rightNonzero
    levels left right near far complete disjoint
  refine ⟨margin,positive,budget,?_⟩
  intro e v start lo hi misses u low high moving
  by_contra trapped
  obtain ⟨checks,listed,valid⟩ := covered e v u start moving trapped
  exact (interval_misses_iff _ _ _).mp misses u low high checks listed valid

#print axioms guarded_contact_iff
#print axioms upper_arrival_iff
#print axioms tilted_arrival_iff
#print axioms trapped_angle_covered
#print axioms interval_misses_iff
#print axioms escape_interval_when_pressure_excluded

end OMA.S_mo_286155.ObtuseVerticalCover
