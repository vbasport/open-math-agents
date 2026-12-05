import MirrorAngleCompression
import ObtuseNearVisibleItineraries

namespace OMA.S_mo_286155.ObtusePrunedTipItineraries

open MirrorAffineContactOrder MirrorAffineVisibility MirrorAngleCompression MirrorAffineItinerary
open ObtuseNearCoupledContacts ObtuseNearVisibleItineraries
open ObtuseRightTipAngleIntervals
open TrapezoidBase MirrorInteriorLeg MirrorDoubleTip MirrorEndpointEvents MirrorTipConventions
open ObtuseFarTargetSource ObtuseWedgePhase ObtuseRightTipCandidates

theorem itinerary_append_iff {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (finishClear : Bool) (prior word rest : List (Fin n)) (u : ℝ) :
    (itineraryChecks ms e v finishClear prior (word++rest)).holds u ↔
      (itineraryChecks ms e v false prior word).holds u ∧
      (itineraryChecks ms e v finishClear (prior++word) rest).holds u := by
  induction word generalizing prior with
  | nil => simp [itineraryChecks,VisibilityChecks.holds,Satisfies]
  | cons i tail ih =>
    simp only [List.cons_append,itineraryChecks,combined_visibility_iff,ih,List.append_assoc]
    tauto

theorem interior_itinerary_prefix {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (first : Fin n) (word rest : List (Fin n)) (u : ℝ)
    (valid : (interiorItineraryChecks ms e v first (word++rest)).holds u) :
    (interiorItineraryChecks ms e v first word).holds u := by
  simp only [interiorItineraryChecks,combined_visibility_iff,itinerary_append_iff] at valid ⊢
  exact ⟨valid.1,valid.2.1⟩

/-- Losing all common angles rules out every longer pair of words
with these prefixes. -/
theorem paired_itinerary_prefix {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool)
    (before after pass : Fin n) (left right leftRest rightRest : List (Fin n)) (u : ℝ)
    (valid : (pairedItineraryChecks ms e up before after pass
      (left++leftRest) (right++rightRest)).holds u) :
    (pairedItineraryChecks ms e up before after pass left right).holds u := by
  simp only [pairedItineraryChecks,combined_visibility_iff] at valid ⊢
  exact ⟨⟨valid.1.1,interior_itinerary_prefix ms e (reflectDirection up) after left leftRest u valid.1.2⟩,
    interior_itinerary_prefix ms e (passDirection up) pass right rightRest u valid.2⟩

private theorem itinerary_blocker_groups {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (finishClear : Bool) (prior word : List (Fin n)) :
    (itineraryChecks ms e v finishClear prior word).forbidden.length =
      n*word.length + (if finishClear then n else 0) := by
  induction word generalizing prior with
  | nil => cases finishClear <;> simp [itineraryChecks,clearChecks]
  | cons i tail ih =>
    simp only [itineraryChecks,VisibilityChecks.combined,List.length_append,ih,nextChecks,
      List.length_map,List.length_finRange,List.length_cons,Nat.mul_succ]
    omega

theorem compressed_escape_word_sample_bound (ms : Fin 4 → Mirror) (e : Point) (v : AffineDirection)
    (word : List (Fin 4)) :
    (visibilitySamples (compress (itineraryChecks ms e v true [] word))).length ≤
      21 + 16 * word.length := by
  have count := compressed_samples_length (itineraryChecks ms e v true [] word)
  rw [itinerary_blocker_groups] at count
  simp only [if_true] at count
  omega

theorem compressed_paired_sample_bound (ms : Fin 4 → Mirror) (e : Point) (up : Bool)
    (before after pass : Fin 4) (left right : List (Fin 4)) :
    (visibilitySamples (compress (pairedItineraryChecks ms e up before after pass left right))).length ≤
      53 + 16 * (left.length + right.length) := by
  have groups : (pairedItineraryChecks ms e up before after pass left right).forbidden.length =
      12 + 4 * (left.length + right.length) := by
    simp [pairedItineraryChecks,interiorItineraryChecks,VisibilityChecks.combined,
      itinerary_blocker_groups,firstVisibilityChecks]
    omega
  have count := compressed_samples_length (pairedItineraryChecks ms e up before after pass left right)
  rw [groups] at count
  omega

noncomputable def checkAt (checks : VisibilityChecks) (u : ℝ) : Bool := by
  classical
  let test (c : AngleConstraint) := decide (c.holds u)
  exact checks.required.all test && checks.forbidden.all (fun group => !(group.all test))

theorem check_at_iff (checks : VisibilityChecks) (u : ℝ) :
    checkAt checks u = true ↔ checks.holds u := by
  classical
  simp [checkAt,VisibilityChecks.holds,List.all_eq_true,Satisfies]

/-- Test the finite set of slopes from the two bounds of each group. -/
noncomputable def hasSample (checks : VisibilityChecks) : Bool :=
  let compact := compress checks
  (visibilitySamples compact).any (checkAt compact)

theorem has_sample_iff (checks : VisibilityChecks) :
    hasSample checks = true ↔ ∃ u, checks.holds u := by
  rw [compressed_feasible_iff_sample]
  simp [hasSample,List.any_eq_true,check_at_iff,compress_iff]

private def children {n : ℕ} (pair : List (Fin n) × List (Fin n)) :
    List (List (Fin n) × List (Fin n)) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => (pair.1++[i],pair.2++[j])

private theorem mem_children {n : ℕ} {a b left right : List (Fin n)} :
    (left,right)∈children (a,b) ↔
      ∃ i j : Fin n, left=a++[i] ∧ right=b++[j] := by
  simp [children,List.mem_flatMap,List.mem_map,Prod.mk.injEq,eq_comm]

/-- Expand only pairs of prefixes with a shared angle. No descendant
of a rejected pair is checked at the next depth. -/
noncomputable def pairedFrontier {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool)
    (before after pass : Fin n) : ℕ → List (List (Fin n) × List (Fin n))
  | 0 => [([],[])].filter fun pair =>
      hasSample (pairedItineraryChecks ms e up before after pass pair.1 pair.2)
  | k+1 => ((pairedFrontier ms e up before after pass k).flatMap children).filter fun pair =>
      hasSample (pairedItineraryChecks ms e up before after pass pair.1 pair.2)

theorem mem_paired_frontier {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool)
    (before after pass : Fin n) (depth : ℕ) (left right : List (Fin n)) :
    (left,right)∈pairedFrontier ms e up before after pass depth ↔
      left.length=depth ∧ right.length=depth ∧
        ∃ u, (pairedItineraryChecks ms e up before after pass left right).holds u := by
  induction depth generalizing left right with
  | zero => simp [pairedFrontier,has_sample_iff,and_assoc]
  | succ k ih =>
    rw [pairedFrontier,List.mem_filter,has_sample_iff,List.mem_flatMap]
    constructor
    · rintro ⟨⟨⟨a,b⟩,kept,extension⟩,valid⟩
      obtain ⟨i,j,rfl,rfl⟩ := mem_children.mp extension
      obtain ⟨lenA,lenB,_⟩ := (ih a b).mp kept
      exact ⟨by simp [lenA],by simp [lenB],valid⟩
    · rintro ⟨lenLeft,lenRight,u,valid⟩
      obtain ⟨a,i,shapeLeft⟩ := left.eq_nil_or_concat.resolve_left (by
        intro eq
        simp [eq] at lenLeft)
      obtain ⟨b,j,shapeRight⟩ := right.eq_nil_or_concat.resolve_left (by
        intro eq
        simp [eq] at lenRight)
      rw [List.concat_eq_append] at shapeLeft shapeRight
      subst left
      subst right
      refine ⟨⟨(a,b),(ih a b).mpr ⟨?_,?_,u,?_⟩,mem_children.mpr ⟨i,j,rfl,rfl⟩⟩,u,valid⟩
      · simpa using lenLeft
      · simpa using lenRight
      · exact paired_itinerary_prefix ms e up before after pass a b [i] [j] u valid

theorem empty_frontier_stays_empty {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool)
    (before after pass : Fin n) {depth : ℕ}
    (empty : pairedFrontier ms e up before after pass depth=[]) (more : ℕ) :
    pairedFrontier ms e up before after pass (depth+more)=[] := by
  induction more with
  | zero => exact empty
  | succ k ih => simp [pairedFrontier,ih]

/-- An exhausted lower-tip search and empty right-tip route intervals
certify escape. The search has already discarded every extension of a
pair that has no shared angle. -/
theorem escape_of_empty_tip_frontiers {ms : Fin 4 → Mirror}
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
      ∀ (up : Bool), pairedFrontier ms
        (if tip then (ms 2).endPoint else (ms 2).startPoint) up before after pass depth = [])
    (excludedRight : ∀ (viaLeft prior pass bounce : Bool),
      (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).2≤
        (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).1) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_near_itinerary_and_right_exclusions geo pNeg qPos obtuse yPos under west east
    apex outside apart generic depth _ excludedRight
  intro before after tip listed pass beforeDifferent middleDifferent up reflected passed
    reflectedLength passedLength _ u _ valid
  have member := (mem_paired_frontier ms
    (if tip then (ms 2).endPoint else (ms 2).startPoint) up before after pass depth reflected passed).mpr
      ⟨reflectedLength,passedLength,u,valid⟩
  rw [excludedNear before after tip listed pass beforeDifferent middleDifferent up] at member
  exact List.not_mem_nil member

#print axioms itinerary_append_iff
#print axioms paired_itinerary_prefix
#print axioms compressed_escape_word_sample_bound
#print axioms compressed_paired_sample_bound
#print axioms has_sample_iff
#print axioms mem_paired_frontier
#print axioms empty_frontier_stays_empty
#print axioms escape_of_empty_tip_frontiers

end OMA.S_mo_286155.ObtusePrunedTipItineraries
