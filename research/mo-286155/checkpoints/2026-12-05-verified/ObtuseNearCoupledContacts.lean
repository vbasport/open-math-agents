import MirrorAffineContactOrder

namespace OMA.S_mo_286155.ObtuseNearCoupledContacts

open TrapezoidBase MirrorInteriorLeg MirrorDoubleTip MirrorEndpointEvents MirrorTipConventions
open ObtuseFarTargetSource ObtuseWedgePhase ObtuseTrappedTipDensity ObtuseRightTipCandidates
open ObtusePairedTipContinuations ObtusePairedTipSlopeCells ObtuseRightTipAngleIntervals
open MirrorAffineContactOrder

def backDirection (up : Bool) : AffineDirection :=
  ⟨(0,-verticalSign up),(-1,0)⟩

def reflectDirection (up : Bool) : AffineDirection :=
  ⟨(0,-verticalSign up),(1,0)⟩

def passDirection (up : Bool) : AffineDirection :=
  ⟨(0,verticalSign up),(1,0)⟩

/-- One backward interior contact, two initial outgoing interior
contacts, and a later closed contact on each outgoing path. -/
noncomputable def coupledNearConstraints {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (up : Bool) (before after pass afterNext passNext : Fin n) : List AngleConstraint :=
  contactConstraints e (backDirection up) (ms before) true ++
    reflectedContactConstraints e (reflectDirection up) (ms after) (ms afterNext) ++
    reflectedContactConstraints e (passDirection up) (ms pass) (ms passNext)

theorem coupled_near_sample_count {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (up : Bool) (before after pass afterNext passNext : Fin n) :
    (constraintSamples (coupledNearConstraints ms e up before after pass afterNext passNext)).length≤35 := by
  have count := constraint_samples_length
    (coupledNearConstraints ms e up before after pass afterNext passNext)
  simpa [coupledNearConstraints,reflectedContactConstraints,contactConstraints] using count

theorem coupled_near_constraints_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {before after pass afterNext passNext : Fin n} (up : Bool) (u : ℝ) :
    Satisfies (coupledNearConstraints ms e up before after pass afterNext passNext) u ↔
      (∃ t, Hit ⟨e,(-u,-verticalSign up)⟩ (ms before) t) ∧
      OrderedReflectedContacts ⟨e,(u,-verticalSign up)⟩ (ms after) (ms afterNext) ∧
      OrderedReflectedContacts ⟨e,(u,verticalSign up)⟩ (ms pass) (ms passNext) := by
  simp only [coupledNearConstraints,satisfies_append,interior_contact_constraints_iff,
    reflected_contact_constraints_iff,backDirection,reflectDirection,passDirection,AffineDirection.eval,
    zero_add,neg_one_mul,one_mul,zero_mul,add_zero]
  tauto

private theorem second_contact_from_prefix {n : ℕ} {ms : Fin n → Mirror} {i : Fin n} {r : Ray}
    (interior : InteriorFirst ms r i) (path : HasClosedPrefixAfter ms 1 i r) :
    ∃ j, OrderedReflectedContacts r (ms i) (ms j) := by
  obtain ⟨t,atT,inside⟩ := interior
  obtain ⟨word,z,length,walk⟩ := path
  cases walk with
  | hit atOther tail =>
    have time := closed_contact_time_unique atOther.1 atT.1
    rw [time] at tail
    cases word with
    | nil => simp at length
    | cons j rest =>
      cases tail with
      | hit later _ => exact ⟨j,t,_,inside,later.1⟩

theorem paired_near_tails_need_coupled_angle {n : ℕ} {ms : Fin n → Mirror}
    {e : Point} {H : ℝ} {before middle after pass : Fin n}
    (flat : base (ms middle) H) (tails : PairedTipTails ms 1 before middle after pass e) :
    ∃ (up : Bool) (afterNext passNext : Fin n) (u : ℝ),
      Satisfies (coupledNearConstraints ms e up before after pass afterNext passNext) u := by
  have convert (up : Bool) (u : ℝ)
      (flights : ThreeTipFlightsThrough ms 1 before after pass e (verticalSign up) u) :
      ∃ (afterNext passNext : Fin n),
        Satisfies (coupledNearConstraints ms e up before after pass afterNext passNext) u := by
    obtain ⟨j,left⟩ := second_contact_from_prefix flights.1.2.1 flights.2.1
    obtain ⟨k,right⟩ := second_contact_from_prefix flights.1.2.2 flights.2.2
    obtain ⟨t,_,incoming⟩ := flights.1.1
    exact ⟨j,k,(coupled_near_constraints_iff up u).mpr ⟨⟨t,incoming⟩,left,right⟩⟩
  obtain ⟨d,u,rfl | rfl,flights⟩ := paired_horizontal_tip_has_deeper_flights flat tails
  · obtain ⟨j,k,test⟩ := convert true u flights
    exact ⟨true,j,k,u,test⟩
  · obtain ⟨j,k,test⟩ := convert false u flights
    exact ⟨false,j,k,u,test⟩

/-- The short coupled-ray tests can replace the broader clearance
tests at the lower tips. All five contacts use one arrival angle. -/
theorem escape_of_coupled_near_and_right_exclusions {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (excludedNear : ∀ (before after : Fin 4) (tip : Bool),
      (before,2,tip,after)∈prunedCandidateTransitions ms p q →
      ∀ (pass : Fin 4), pass≠before → pass≠2 →
      ∀ (up : Bool) (afterNext passNext : Fin 4),
        let checks := coupledNearConstraints ms
          (if tip then (ms 2).endPoint else (ms 2).startPoint) up before after pass afterNext passNext
        ∀ u∈constraintSamples checks, ¬Satisfies checks u)
    (excludedRight : ∀ (viaLeft prior pass bounce : Bool),
      (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).2≤
        (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).1) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  obtain ⟨before,i,tip,after,listed,_,_,visits,_⟩ :=
    obtuse_trap_requires_pruned_candidate geo (show (0:ℝ)<1 by norm_num)
      pNeg qPos obtuse yPos under west east apex outside apart generic trapped
  obtain ⟨u,_,_,visit⟩ := visits 0
  rcases pruned_candidate_middle listed with ⟨rfl,_,_⟩ | rfl
  · obtain ⟨pass,tails⟩ := first_tip_has_paired_tails apart outside generic trapped visit 1
    obtain ⟨beforeDifferent,middleDifferent⟩ := passed_tip_hits_different_mirror tails.paired
    obtain ⟨up,j,k,slope,sameAngle⟩ := paired_near_tails_need_coupled_angle geo.near tails
    obtain ⟨sample,listedSample,valid⟩ := (constraints_feasible_iff_sample _).mp ⟨slope,sameAngle⟩
    exact excludedNear before after tip listed pass beforeDifferent middleDifferent up j k sample listedSample valid
  · obtain ⟨viaLeft,prior,pass,bounce,ρ,angle⟩ := right_tip_visit_needs_a_route_interval
      geo pNeg qPos obtuse yPos under west east apex outside apart generic trapped visit
    exact (excludedRight viaLeft prior pass bounce).not_gt (angle.1.trans angle.2)

/-- Opposite vertical components at a lower tip on the vertical
axis couple the two landing heights on the same tilted support.
The upward branch first reflects at the far horizontal mirror. -/
theorem same_tilt_rebound_height_scale {tilted far : Mirror} {q H K u t v s : ℝ}
    (line : side tilted q 0) (flat : base far K) (qPos : 0<q) (height : 0<H)
    (down : ClosedContact ⟨(0,H),(u,-1)⟩ tilted t)
    (up : ClosedContact ⟨(0,H),(u,1)⟩ far v)
    (again : ClosedContact (afterHit ⟨(0,H),(u,1)⟩ far v) tilted s) :
    (2*K-H)*(advance (0,H) (u,-1) t).2 =
      H*(advance (afterHit ⟨(0,H),(u,1)⟩ far v).origin
        (afterHit ⟨(0,H),(u,1)⟩ far v).direction s).2 := by
  have atFar := ObtuseDirectTipAim.level_at_closed_point flat up.2.1
  have time : v=K-H := by
    change H+v*1=K at atFar
    linarith only [atFar]
  have reflectedRay : afterHit ⟨(0,H),(u,1)⟩ far v=⟨((K-H)*u,K),(u,-1)⟩ := by
    unfold afterHit
    rw [reflected_base flat,time]
    congr 1
    apply Prod.ext <;> dsimp [advance] <;> ring
  rw [reflectedRay] at again ⊢
  have first := ObtuseDirectTipAim.side_at_closed_point line down.2.1
  have second := ObtuseDirectTipAim.side_at_closed_point line again.2.1
  change 0+t*u-q*(H+t*(-1))=0 at first
  change (K-H)*u+s*u-q*(K+s*(-1))=0 at second
  have firstRate : (q+u)*(H-t)=H*u := by nlinarith only [first]
  have secondRate : (q+u)*(K-s)=(2*K-H)*u := by nlinarith only [second]
  have nonzero : q+u≠0 := by
    intro zero
    rw [zero,zero_mul] at firstRate
    have stopped := (mul_eq_zero.mp firstRate.symm).resolve_left height.ne'
    exact qPos.ne' (by simpa only [stopped,add_zero] using zero)
  change (2*K-H)*(H+t*(-1))=H*(K+s*(-1))
  rw [mul_neg_one,mul_neg_one]
  apply mul_left_cancel₀ nonzero
  calc
    (q+u)*((2*K-H)*(H-t))=(2*K-H)*((q+u)*(H-t)) := by ring
    _ = (2*K-H)*(H*u) := by rw [firstRate]
    _ = H*((2*K-H)*u) := by ring
    _ = H*((q+u)*(K-s)) := by rw [secondRate]
    _ = (q+u)*(H*(K-s)) := by ring

/-- If the same tilted segment is too short in height, it cannot
receive the initial downward flight and the upward flight's rebound. -/
theorem narrow_tilt_excludes_same_receiver {tilted far : Mirror} {q H K u t v s : ℝ}
    (line : side tilted q 0) (flat : base far K) (qPos : 0<q) (height : 0<H) (levels : H<K)
    (narrow : H*max tilted.startPoint.2 tilted.endPoint.2 <
      (2*K-H)*min tilted.startPoint.2 tilted.endPoint.2)
    (down : ClosedContact ⟨(0,H),(u,-1)⟩ tilted t)
    (up : ClosedContact ⟨(0,H),(u,1)⟩ far v) :
    ¬ClosedContact (afterHit ⟨(0,H),(u,1)⟩ far v) tilted s := by
  intro again
  have relation := same_tilt_rebound_height_scale line flat qPos height down up again
  have low := (closed_point_height_bounds down.2.1).1
  have high := (closed_point_height_bounds again.2.1).2
  have left := mul_le_mul_of_nonneg_left low (by linarith only [height,levels] : 0≤2*K-H)
  have right := mul_le_mul_of_nonneg_left high height.le
  exact (right.trans_lt (narrow.trans_le left)).ne relation.symm

#print axioms coupled_near_sample_count
#print axioms coupled_near_constraints_iff
#print axioms paired_near_tails_need_coupled_angle
#print axioms escape_of_coupled_near_and_right_exclusions
#print axioms same_tilt_rebound_height_scale
#print axioms narrow_tilt_excludes_same_receiver

end OMA.S_mo_286155.ObtuseNearCoupledContacts
