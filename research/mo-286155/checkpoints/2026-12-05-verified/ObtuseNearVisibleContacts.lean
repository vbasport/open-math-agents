import MirrorAffineVisibility
import ObtuseNearCoupledContacts

namespace OMA.S_mo_286155.ObtuseNearVisibleContacts

open TrapezoidBase MirrorInteriorLeg MirrorDoubleTip MirrorEndpointEvents MirrorTipConventions
open ObtuseFarTargetSource ObtuseWedgePhase ObtuseTrappedTipDensity ObtuseRightTipCandidates
open ObtusePairedTipContinuations ObtusePairedTipSlopeCells ObtuseRightTipAngleIntervals
open MirrorAffineContactOrder MirrorAffineVisibility ObtuseNearCoupledContacts

noncomputable def coupledVisibleChecks {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (up : Bool) (before after pass afterNext passNext : Fin n) : VisibilityChecks :=
  ((firstVisibilityChecks ms e (backDirection up) before).combined
    (twoVisibilityChecks ms e (reflectDirection up) after afterNext)).combined
    (twoVisibilityChecks ms e (passDirection up) pass passNext)

theorem coupled_visible_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {before after pass afterNext passNext : Fin n} (up : Bool) (u : ℝ) :
    (coupledVisibleChecks ms e up before after pass afterNext passNext).holds u ↔
      InteriorFirst ms ⟨e,(-u,-verticalSign up)⟩ before ∧
      TwoVisibleContacts ms ⟨e,(u,-verticalSign up)⟩ after afterNext ∧
      TwoVisibleContacts ms ⟨e,(u,verticalSign up)⟩ pass passNext := by
  simp only [coupledVisibleChecks,combined_visibility_iff,first_visibility_iff,two_visibility_iff,
    backDirection,reflectDirection,passDirection,AffineDirection.eval,
    zero_add,neg_one_mul,one_mul,zero_mul,add_zero]
  tauto

theorem coupled_visible_sample_count (ms : Fin 4 → Mirror) (e : Point)
    (up : Bool) (before after pass afterNext passNext : Fin 4) :
    (visibilitySamples (coupledVisibleChecks ms e up before after pass afterNext passNext)).length ≤ 211 := by
  have count := constraint_samples_length
    (coupledVisibleChecks ms e up before after pass afterNext passNext).allConstraints
  simpa [visibilitySamples, coupledVisibleChecks, combined_constraint_count,
    first_visibility_forms_count, two_visibility_forms_count] using count

private theorem visible_second_from_prefix {n : ℕ} {ms : Fin n → Mirror} {i : Fin n} {r : Ray}
    (interior : InteriorFirst ms r i) (path : HasClosedPrefixAfter ms 1 i r) :
    ∃ j, TwoVisibleContacts ms r i j := by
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
      | hit later _ => exact ⟨j,t,_,atT,inside,later⟩

theorem paired_near_tails_need_visible_angle {n : ℕ} {ms : Fin n → Mirror}
    {e : Point} {H : ℝ} {before middle after pass : Fin n}
    (flat : base (ms middle) H) (tails : PairedTipTails ms 1 before middle after pass e) :
    ∃ (up : Bool) (afterNext passNext : Fin n) (u : ℝ),
      (coupledVisibleChecks ms e up before after pass afterNext passNext).holds u := by
  have convert (up : Bool) (u : ℝ)
      (flights : ThreeTipFlightsThrough ms 1 before after pass e (verticalSign up) u) :
      ∃ (afterNext passNext : Fin n),
        (coupledVisibleChecks ms e up before after pass afterNext passNext).holds u := by
    obtain ⟨j,left⟩ := visible_second_from_prefix flights.1.2.1 flights.2.1
    obtain ⟨k,right⟩ := visible_second_from_prefix flights.1.2.2 flights.2.2
    exact ⟨j,k,(coupled_visible_iff up u).mpr ⟨flights.1.1,left,right⟩⟩
  obtain ⟨d,u,rfl | rfl,flights⟩ := paired_horizontal_tip_has_deeper_flights flat tails
  · obtain ⟨j,k,test⟩ := convert true u flights
    exact ⟨true,j,k,u,test⟩
  · obtain ⟨j,k,test⟩ := convert false u flights
    exact ⟨false,j,k,u,test⟩

/-- Exact local visibility tests at the lower tips and route interval
exclusions at the right tips are sufficient for escape. -/
theorem escape_of_near_visibility_and_right_exclusions {ms : Fin 4 → Mirror}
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
        let checks := coupledVisibleChecks ms
          (if tip then (ms 2).endPoint else (ms 2).startPoint) up before after pass afterNext passNext
        ∀ u∈visibilitySamples checks, ¬checks.holds u)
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
    obtain ⟨up,j,k,slope,sameAngle⟩ := paired_near_tails_need_visible_angle geo.near tails
    obtain ⟨sample,listedSample,valid⟩ := (visibility_feasible_iff_sample _).mp ⟨slope,sameAngle⟩
    exact excludedNear before after tip listed pass beforeDifferent middleDifferent up j k sample listedSample valid
  · obtain ⟨viaLeft,prior,pass,bounce,ρ,angle⟩ := right_tip_visit_needs_a_route_interval
      geo pNeg qPos obtuse yPos under west east apex outside apart generic trapped visit
    exact (excludedRight viaLeft prior pass bounce).not_gt (angle.1.trans angle.2)

#print axioms coupled_visible_iff
#print axioms coupled_visible_sample_count
#print axioms paired_near_tails_need_visible_angle
#print axioms escape_of_near_visibility_and_right_exclusions

end OMA.S_mo_286155.ObtuseNearVisibleContacts
