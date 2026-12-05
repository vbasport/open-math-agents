import MirrorCommonEscape
import ObtuseVerticalCover
import ObtuseNearVisibleItineraries

namespace OMA.S_mo_286155.ObtusePairedPressureCover

open TrapezoidBase MirrorInteriorLeg MirrorDoubleTip MirrorEndpointEvents MirrorTipConventions
open ObtuseFarTargetSource ObtuseWedgePhase ObtuseTrappedTipDensity ObtuseRightTipCandidates
open MirrorCommonEscape ObtuseNearApexEscape
open ObtusePairedTipContinuations ObtusePairedTipSlopeCells ObtuseRightTipAngleIntervals
open ObtuseVerticalCover ObtusePrunedTipItineraries ObtuseNearVisibleItineraries
open MirrorAffineVisibility ObtuseNearCoupledContacts

private theorem nonescaping_of_unbounded_prefixes {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (prefixes : ∀ k, HasClosedPrefix ms k r) :
    ¬EscapesWithReflectingTips ms r := by
  rintro ⟨word,z,walk,_,clear⟩
  obtain ⟨prefixWord,a,depth,path⟩ := prefixes (word.length+1)
  have bound := prefix_length_le_escape_length apart path walk clear
  omega

/-- The two branches are fixed at the same tip arrival. Each has
arbitrarily long first-hit words and therefore neither can escape. -/
theorem normalized_tip_branches_nonescaping {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {before middle after : Fin n} {tip : Bool} {depth : ℕ} {u H : ℝ}
    (flat : base (ms middle) H)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨o,v⟩)
    (visit : FirstTipTransitionAfter ms o before middle tip after depth u) :
    let e := if tip then (ms middle).endPoint else (ms middle).startPoint
    ∃ (pass : Fin n) (up : Bool) (slope : ℝ),
      pass≠before ∧ pass≠middle ∧
      ThreeTipFlights ms before after pass e (verticalSign up) slope ∧
      ¬EscapesWithReflectingTips ms ⟨e,(reflectDirection up).eval slope⟩ ∧
      ¬EscapesWithReflectingTips ms ⟨e,(passDirection up).eval slope⟩ := by
  let e := if tip then (ms middle).endPoint else (ms middle).startPoint
  obtain ⟨pass,a,t,τ,s,flights,tails⟩ :=
    first_tip_has_paired_unbounded_tails apart outside generic trapped visit
  obtain ⟨firstDifferent,secondDifferent⟩ :=
    passed_tip_hits_different_mirror (show PairedTipContinuations ms before middle after pass e from
      ⟨a,t,τ,s,flights⟩)
  have closedReflected :
      ¬EscapesWithReflectingTips ms (afterHit a (ms middle) t) := by
    intro escape
    apply nonescaping_of_unbounded_prefixes apart (fun k => (tails k).1)
    exact escape_tail_of_first apart flights.2.2.2.1 escape
  have closedPassed : ¬EscapesWithReflectingTips ms ⟨e,a.direction⟩ := by
    intro escape
    apply nonescaping_of_unbounded_prefixes apart (fun k => (tails k).2)
    exact escape_tail_of_first apart flights.2.2.2.2.2.1 escape
  obtain ⟨d,slope,c,positive,unit,three,reflectScale,passScale⟩ :=
    normalize_tip_flights flat flights
  have reflected :
      ¬EscapesWithReflectingTips ms ⟨e,(slope,-d)⟩ := by
    intro escape
    exact closedReflected (reflectScale.symm ▸ rescale_tip_escape positive escape)
  have passed : ¬EscapesWithReflectingTips ms ⟨e,(slope,d)⟩ := by
    intro escape
    exact closedPassed (passScale.symm ▸ rescale_tip_escape positive escape)
  have reflectEval (up : Bool) : (reflectDirection up).eval slope=(slope,-verticalSign up) := by
    simp [reflectDirection,AffineDirection.eval]
  have passEval (up : Bool) : (passDirection up).eval slope=(slope,verticalSign up) := by
    simp [passDirection,AffineDirection.eval]
  rcases unit with rfl | rfl
  · exact ⟨pass,true,slope,firstDifferent,secondDifferent,three,
      by simpa only [reflectEval,verticalSign,if_true] using reflected,
      by simpa only [passEval,verticalSign,if_true] using passed⟩
  · exact ⟨pass,false,slope,firstDifferent,secondDifferent,three,
      by simpa only [reflectEval,verticalSign,Bool.false_eq_true,if_false] using reflected,
      by simpa only [passEval,verticalSign,Bool.false_eq_true,if_false] using passed⟩

theorem initial_tip_checks_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {before after pass : Fin n} (up : Bool) (u : ℝ) :
    (pairedItineraryChecks ms e up before after pass [] []).holds u ↔
      ThreeTipFlights ms before after pass e (verticalSign up) u := by
  rw [paired_itinerary_iff]
  refine ⟨And.left,fun three => ⟨three,?_,?_⟩⟩
  · obtain ⟨_,hit,_⟩ := three.2.1
    exact ⟨_,.hit hit (.nil _)⟩
  · obtain ⟨_,hit,_⟩ := three.2.2
    exact ⟨_,.hit hit (.nil _)⟩

/-- Every candidate uses a single angle for the initial three
flights and both pressure events. The events can occur in different
reflection blocks on the two branches. -/
noncomputable def pairedPressureChecks {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool)
    (before after pass P Q D : Fin n) (p q H margin : ℝ)
    (reflectedStart passedStart budget : ℕ) : List VisibilityChecks :=
  let initial := pairedItineraryChecks ms e up before after pass [] []
  (pressureChecks ms e (reflectDirection up) P Q D p q H margin reflectedStart budget).flatMap fun a =>
    (pressureChecks ms e (passDirection up) P Q D p q H margin passedStart budget).map fun b =>
      initial.combined (a.combined b)

theorem paired_pressure_checks_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {before after pass P Q D : Fin n} {p q H margin : ℝ}
    {reflectedStart passedStart budget : ℕ} (up : Bool) (u : ℝ) :
    (∃ checks∈pairedPressureChecks ms e up before after pass P Q D p q H margin
      reflectedStart passedStart budget, checks.holds u) ↔
      ThreeTipFlights ms before after pass e (verticalSign up) u ∧
      (∃ checks∈pressureChecks ms e (reflectDirection up) P Q D p q H margin reflectedStart budget,
        checks.holds u) ∧
      (∃ checks∈pressureChecks ms e (passDirection up) P Q D p q H margin passedStart budget,
        checks.holds u) := by
  constructor
  · rintro ⟨checks,listed,valid⟩
    obtain ⟨a,reflected,member⟩ := List.mem_flatMap.mp listed
    obtain ⟨b,passed,rfl⟩ := List.mem_map.mp member
    simp only [combined_visibility_iff,initial_tip_checks_iff] at valid
    exact ⟨valid.1,⟨a,reflected,valid.2.1⟩,⟨b,passed,valid.2.2⟩⟩
  · rintro ⟨initial,⟨a,reflected,validReflected⟩,⟨b,passed,validPassed⟩⟩
    refine ⟨(pairedItineraryChecks ms e up before after pass [] []).combined (a.combined b),?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨a,reflected,List.mem_map.mpr ⟨b,passed,rfl⟩⟩
    · simp only [combined_visibility_iff,initial_tip_checks_iff]
      exact ⟨initial,validReflected,validPassed⟩

noncomputable def hasPairedPressureAngle {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool)
    (before after pass P Q D : Fin n) (p q H margin : ℝ)
    (reflectedStart passedStart budget : ℕ) : Bool :=
  (pairedPressureChecks ms e up before after pass P Q D p q H margin
    reflectedStart passedStart budget).any hasSample

theorem has_paired_pressure_angle_iff {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool)
    (before after pass P Q D : Fin n) (p q H margin : ℝ) (reflectedStart passedStart budget : ℕ) :
    hasPairedPressureAngle ms e up before after pass P Q D p q H margin
      reflectedStart passedStart budget=true ↔
      ∃ u,
        ThreeTipFlights ms before after pass e (verticalSign up) u ∧
        (∃ checks∈pressureChecks ms e (reflectDirection up) P Q D p q H margin reflectedStart budget,
          checks.holds u) ∧
        (∃ checks∈pressureChecks ms e (passDirection up) P Q D p q H margin passedStart budget,
          checks.holds u) := by
  simp only [hasPairedPressureAngle,List.any_eq_true,has_sample_iff,
    ←paired_pressure_checks_iff (up := up)]
  exact ⟨fun ⟨c,listed,u,valid⟩ => ⟨u,c,listed,valid⟩,
    fun ⟨u,c,listed,valid⟩ => ⟨c,listed,u,valid⟩⟩

/-- The normalized four-mirror trap must admit a common angle at
a lower-tip candidate unless a right-tip route interval remains. -/
theorem escape_of_separated_tip_pressure_covers {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (levels : H<K)
    (excludedRight : ∀ (viaLeft prior pass bounce : Bool),
      (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).2≤
        (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).1) :
    ∃ margin>0, ∃ budget : ℕ,
      (∀ (before after : Fin 4) (tip : Bool),
        (before,2,tip,after)∈prunedCandidateTransitions ms p q →
        ∀ (pass : Fin 4), pass≠before → pass≠2 →
        ∀ up : Bool, ∃ reflectedStart passedStart,
          hasPairedPressureAngle ms (if tip then (ms 2).endPoint else (ms 2).startPoint)
            up before after pass 0 1 3 p q H margin reflectedStart passedStart budget=false) →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have bounded := i.isLt
    rcases i with ⟨j,_⟩
    have values : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases values with zero | one | two | three
    · exact .inl (Fin.ext zero)
    · exact .inr (.inl (Fin.ext one))
    · exact .inr (.inr (.inl (Fin.ext two)))
    · exact .inr (.inr (.inr (Fin.ext three)))
  obtain ⟨margin,positive,budget,covered⟩ := trapped_angle_covered ms (pNeg.trans qPos)
    pNeg.ne qPos.ne' levels geo.left geo.right geo.near geo.far complete apart
  refine ⟨margin,positive,budget,?_⟩
  intro excludedNear
  by_contra trapped
  obtain ⟨before,i,tip,after,listed,_,_,visits,_⟩ :=
    obtuse_trap_requires_pruned_candidate geo (show (0:ℝ)<1 by norm_num)
      pNeg qPos obtuse yPos under west east apex outside apart generic trapped
  obtain ⟨u,_,_,visit⟩ := visits 0
  rcases pruned_candidate_middle listed with ⟨rfl,_,_⟩ | rfl
  · obtain ⟨pass,up,slope,beforeDifferent,middleDifferent,three,reflected,passed⟩ :=
      normalized_tip_branches_nonescaping geo.near apart outside generic trapped visit
    obtain ⟨reflectedStart,passedStart,excluded⟩ :=
      excludedNear before after tip listed pass beforeDifferent middleDifferent up
    let e := if tip then (ms 2).endPoint else (ms 2).startPoint
    have reflectMoves : (reflectDirection up).eval slope≠(0,0) := by
      cases up <;> simp [reflectDirection,AffineDirection.eval,verticalSign]
    have passMoves : (passDirection up).eval slope≠(0,0) := by
      cases up <;> simp [passDirection,AffineDirection.eval,verticalSign]
    have valid := (has_paired_pressure_angle_iff ms e up before after pass 0 1 3 p q H margin
      reflectedStart passedStart budget).mpr ⟨slope,three,
        covered e (reflectDirection up) slope reflectedStart reflectMoves reflected,
        covered e (passDirection up) slope passedStart passMoves passed⟩
    rw [excluded] at valid
    contradiction
  · obtain ⟨viaLeft,prior,pass,bounce,ρ,angle⟩ := right_tip_visit_needs_a_route_interval
      geo pNeg qPos obtuse yPos under west east apex outside apart generic trapped visit
    exact (excludedRight viaLeft prior pass bounce).not_gt (angle.1.trans angle.2)

#print axioms normalized_tip_branches_nonescaping
#print axioms paired_pressure_checks_iff
#print axioms has_paired_pressure_angle_iff
#print axioms escape_of_separated_tip_pressure_covers

end OMA.S_mo_286155.ObtusePairedPressureCover
