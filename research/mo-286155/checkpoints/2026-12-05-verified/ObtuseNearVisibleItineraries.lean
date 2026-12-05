import MirrorAffineItinerary
import ObtuseNearCoupledContacts

namespace OMA.S_mo_286155.ObtuseNearVisibleItineraries

open TrapezoidBase MirrorInteriorLeg MirrorDoubleTip MirrorEndpointEvents MirrorTipConventions
open ObtuseFarTargetSource ObtuseWedgePhase ObtuseTrappedTipDensity ObtuseRightTipCandidates
open ObtusePairedTipContinuations ObtusePairedTipSlopeCells ObtuseRightTipAngleIntervals
open MirrorAffineContactOrder MirrorAffineVisibility MirrorAffineItinerary ObtuseNearCoupledContacts

/-- The initial contact is in the relative interior. All later hits
follow the reflecting-tip convention. -/
noncomputable def interiorItineraryChecks {n : ℕ} (ms : Fin n → Mirror)
    (e : Point) (v : AffineDirection) (first : Fin n) (tail : List (Fin n)) : VisibilityChecks :=
  (firstVisibilityChecks ms e v first).combined (itineraryChecks ms e v false [first] tail)

theorem interior_itinerary_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {u : ℝ} (first : Fin n) (tail : List (Fin n)) :
    (interiorItineraryChecks ms e v first tail).holds u ↔
      InteriorFirst ms ⟨e,v.eval u⟩ first ∧
        ∃ a, ClosedFollows ms (first::tail) ⟨e,v.eval u⟩ a := by
  rw [interiorItineraryChecks,combined_visibility_iff,first_visibility_iff]
  constructor
  · rintro ⟨⟨t,atFirst,interior⟩,checks⟩
    have path : ClosedFollows ms [first] ⟨e,v.eval u⟩ (afterHit ⟨e,v.eval u⟩ (ms first) t) :=
      .hit atFirst (.nil _)
    obtain ⟨a,followed,_⟩ := (itinerary_checks_iff (v := v) path false tail).mp checks
    exact ⟨⟨t,atFirst,interior⟩,a,.hit atFirst followed⟩
  · rintro ⟨⟨t,atFirst,interior⟩,a,followed⟩
    cases followed with
    | hit contact rest =>
      have same := closed_contact_time_unique contact.1 atFirst.1
      rw [same] at rest
      have path : ClosedFollows ms [first] ⟨e,v.eval u⟩ (afterHit ⟨e,v.eval u⟩ (ms first) t) :=
        .hit atFirst (.nil _)
      exact ⟨⟨t,atFirst,interior⟩,(itinerary_checks_iff (v := v) path false tail).mpr
        ⟨a,rest,by simp⟩⟩

/-- One angle drives the backward arrival and both outgoing words. -/
noncomputable def pairedItineraryChecks {n : ℕ} (ms : Fin n → Mirror)
    (e : Point) (up : Bool) (before after pass : Fin n)
    (reflectedTail passedTail : List (Fin n)) : VisibilityChecks :=
  ((firstVisibilityChecks ms e (backDirection up) before).combined
    (interiorItineraryChecks ms e (reflectDirection up) after reflectedTail)).combined
    (interiorItineraryChecks ms e (passDirection up) pass passedTail)

theorem paired_itinerary_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {before after pass : Fin n} (up : Bool) (u : ℝ) (reflectedTail passedTail : List (Fin n)) :
    (pairedItineraryChecks ms e up before after pass reflectedTail passedTail).holds u ↔
      ThreeTipFlights ms before after pass e (verticalSign up) u ∧
        (∃ a, ClosedFollows ms (after::reflectedTail) ⟨e,(u,-verticalSign up)⟩ a) ∧
        (∃ a, ClosedFollows ms (pass::passedTail) ⟨e,(u,verticalSign up)⟩ a) := by
  simp only [pairedItineraryChecks,combined_visibility_iff,first_visibility_iff,interior_itinerary_iff,
    ThreeTipFlights,backDirection,reflectDirection,passDirection,AffineDirection.eval,
    zero_add,neg_one_mul,one_mul,zero_mul,add_zero]
  tauto

theorem paired_itinerary_sample_bound (ms : Fin 4 → Mirror) (e : Point) (up : Bool)
    (before after pass : Fin 4) (reflectedTail passedTail : List (Fin 4)) :
    (visibilitySamples (pairedItineraryChecks ms e up before after pass reflectedTail passedTail)).length ≤
      115 + 48 * (reflectedTail.length + passedTail.length) := by
  have reflected := itinerary_checks_length ms e (reflectDirection up) false [after] reflectedTail
  have passed := itinerary_checks_length ms e (passDirection up) false [pass] passedTail
  have samples := constraint_samples_length
    (pairedItineraryChecks ms e up before after pass reflectedTail passedTail).allConstraints
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at reflected passed
  unfold visibilitySamples
  simp only [pairedItineraryChecks,interiorItineraryChecks,combined_constraint_count,
    first_visibility_forms_count] at samples ⊢
  omega

theorem paired_tails_need_sampled_words {n depth : ℕ} {ms : Fin n → Mirror}
    {e : Point} {H : ℝ} {before middle after pass : Fin n}
    (flat : base (ms middle) H) (tails : PairedTipTails ms depth before middle after pass e) :
    ∃ (up : Bool) (reflectedTail passedTail : List (Fin n)),
      reflectedTail.length=depth ∧ passedTail.length=depth ∧
      let checks := pairedItineraryChecks ms e up before after pass reflectedTail passedTail
      ∃ u∈visibilitySamples checks, checks.holds u := by
  have test (up : Bool) (u : ℝ)
      (flights : ThreeTipFlightsThrough ms depth before after pass e (verticalSign up) u) :
      ∃ (reflectedTail passedTail : List (Fin n)),
        reflectedTail.length=depth ∧ passedTail.length=depth ∧
        let checks := pairedItineraryChecks ms e up before after pass reflectedTail passedTail
        ∃ v∈visibilitySamples checks, checks.holds v := by
    obtain ⟨reflectedTail,a,reflectedLength,reflectedPath⟩ := flights.2.1
    obtain ⟨passedTail,b,passedLength,passedPath⟩ := flights.2.2
    have valid := (paired_itinerary_iff up u reflectedTail passedTail).mpr
      ⟨flights.1,⟨a,reflectedPath⟩,⟨b,passedPath⟩⟩
    exact ⟨reflectedTail,passedTail,reflectedLength,passedLength,
      (visibility_feasible_iff_sample _).mp ⟨u,valid⟩⟩
  obtain ⟨d,u,rfl | rfl,flights⟩ := paired_horizontal_tip_has_deeper_flights flat tails
  · exact ⟨true,test true u flights⟩
  · exact ⟨false,test false u flights⟩

/-- Finite word exclusions at any prescribed depth at the lower
tips, together with right-tip exclusions, force some ray to escape. -/
theorem escape_of_near_itinerary_and_right_exclusions {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (depth : ℕ)
    (excludedNear : ∀ (before after : Fin 4) (tip : Bool),
      (before,2,tip,after)∈prunedCandidateTransitions ms p q →
      ∀ (pass : Fin 4), pass≠before → pass≠2 →
      ∀ (up : Bool) (reflectedTail passedTail : List (Fin 4)),
        reflectedTail.length=depth → passedTail.length=depth →
        let checks := pairedItineraryChecks ms
          (if tip then (ms 2).endPoint else (ms 2).startPoint) up before after pass reflectedTail passedTail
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
  · obtain ⟨pass,tails⟩ := first_tip_has_paired_tails apart outside generic trapped visit depth
    obtain ⟨beforeDifferent,middleDifferent⟩ := passed_tip_hits_different_mirror tails.paired
    obtain ⟨up,reflectedTail,passedTail,leftLength,rightLength,slope,listedSample,valid⟩ :=
      paired_tails_need_sampled_words geo.near tails
    exact excludedNear before after tip listed pass beforeDifferent middleDifferent up
      reflectedTail passedTail leftLength rightLength slope listedSample valid
  · obtain ⟨viaLeft,prior,pass,bounce,ρ,angle⟩ := right_tip_visit_needs_a_route_interval
      geo pNeg qPos obtuse yPos under west east apex outside apart generic trapped visit
    exact (excludedRight viaLeft prior pass bounce).not_gt (angle.1.trans angle.2)

#print axioms interior_itinerary_iff
#print axioms paired_itinerary_iff
#print axioms paired_itinerary_sample_bound
#print axioms paired_tails_need_sampled_words
#print axioms escape_of_near_itinerary_and_right_exclusions

end OMA.S_mo_286155.ObtuseNearVisibleItineraries
