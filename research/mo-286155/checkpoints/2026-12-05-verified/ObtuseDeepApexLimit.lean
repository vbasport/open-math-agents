import ObtuseDeepTraceExample

namespace OMA.S_mo_286155.ObtuseDeepApexLimit

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorTipConventions
open MirrorClearPath MirrorEndpointPerturbation ObtuseReflectingEndpointNeighborhood
open ObtuseDeepTraceExample ObtuseUpperLeftDeparture
open ReflectingBranchCertificate (Face Bounds ContactRange QRay point)
open ReflectingItineraryCertificate

/-- The apex aim admits arbitrary extents of the right mirror and both
horizontal mirrors, subject to the required lower mirror coverage. -/
def apexRanges (i : Fin 4) : ContactRange :=
  if i=1 then ⟨.tilt 8,⟨none,none⟩,none⟩
  else if i=2 then ⟨.flat 1,⟨none,none⟩,some (-7,-27/10)⟩
  else ranges i

/-- Exact downward slope obtained by unfolding the apex through the first
twenty-four reflections of the alternating route. -/
def apexSlope : ℚ := -129252512003067673423132/18604189190642109069845

private def apexAim : QRay := ⟨(686/125,49/50),(apexSlope,-1)⟩

private def atApex : QRay := itineraryEnd apexRanges word apexAim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem apex_checks : checkInteriorItinerary apexRanges word apexAim = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heights_checked : checkHeightCeiling apexRanges 1 word apexAim = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem apex_departure : atApex.real.origin=(0,0) ∧
    0<atApex.real.direction.2 ∧ 8*atApex.real.direction.2<atApex.real.direction.1 := by
  have arrival : atApex.origin=(0,0) := by decide +kernel
  have speeds : 0<atApex.direction.2 ∧ 8*atApex.direction.2<atApex.direction.1 := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · change point atApex.origin=(0,0)
    rw [arrival]
    simp [point]
  · change 0<(atApex.direction.2:ℝ)
    exact_mod_cast speeds.1
  · change 8*(atApex.direction.2:ℝ)<(atApex.direction.1:ℝ)
    exact_mod_cast speeds.2

private theorem face_agrees (i : Fin 4) : (apexRanges i).face=(ranges i).face := by
  by_cases right : i=1
  · subst i; rfl
  · by_cases lower : i=2
    · subst i; rfl
    · simp [apexRanges,right,lower]

/-- With the two tilted supports fixed, the 25-reflection escape family
allows any upper height and span, any extension of the left mirror below
the checked route, and arbitrary right mirror endpoints. The
remaining extent requirements are coverage of the required spans of the
left and lower mirrors. -/
theorem escape_interval_at_apex_limit {ms : Fin 4 → Mirror} {K : ℝ} (higher : 1<K)
    (fits : ∀ i, i≠3 → (apexRanges i).Fits (ms i)) (far : base (ms 3) K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ lo hi : ℝ, lo<hi ∧ ∀ v∈Set.Ioo lo hi, ∃ a,
      ClearPrefix ms ⟨source,((apexSlope:ℝ),v)⟩ word a ∧
      EscapesWithReflectingTips ms ⟨source,((apexSlope:ℝ),v)⟩ ∧
      Escapes ms ⟨source,((apexSlope:ℝ),v)⟩ := by
  have lines (i : Fin 4) (active : i≠3) : (ranges i).face.fits (ms i) := by
    rw [←face_agrees]
    exact (fits i active).line
  have geo : Layout ms (-9) 8 1 K := by
    refine ⟨?_,?_,?_,far,higher⟩
    · simpa [ranges,Face.fits] using lines 0 (by decide)
    · simpa [ranges,Face.fits] using lines 1 (by decide)
    · simpa [ranges,Face.fits] using lines 2 (by decide)
  have contained (i : Fin 4) (active : i≠3) {lo hi : ℚ} (tag : (apexRanges i).required=some (lo,hi)) := by
    apply covered_endpoints (fits i active) tag
    rcases index_values i with rfl | rfl | rfl | rfl <;>
      first | exact (active rfl).elim | norm_num [apexRanges,ranges] at tag
    all_goals obtain ⟨rfl,rfl⟩ := tag <;> norm_num
  have path := extend_of_checkInteriorItinerary_below far (by exact_mod_cast higher)
    fits contained word apexAim (by decide) apex_checks heights_checked CountedTipPrefix.nil
  have launchReal : apexAim.real=⟨source,((apexSlope:ℝ),-1)⟩ := by norm_num [apexAim,QRay.real,point,source]
  rw [launchReal] at path
  have exactPrefix : CountedTipPrefix ms ⟨source,((apexSlope:ℝ),-1)⟩
      ((List.replicate 12 [0,2]).flatten++[0]) atApex.real 0 := by
    simpa only [atApex,List.nil_append,word] using path
  have axis : (apexSlope:ℝ)≠0 := by norm_num [apexSlope]
  obtain ⟨σ,nonzero,δ,positive,near⟩ := apex_departures_below_left axis
    (by norm_num) (by norm_num) geo.left (source_clear_of_faces higher lines far) disjoint
    exactPrefix apex_departure.1 apex_departure.2.1 apex_departure.2.2
  have escapesNear (v : ℝ) (close : |v-(-1)|<δ) (allowed : 0<σ*(v-(-1))) :
      ∃ a, ClearPrefix ms ⟨source,((apexSlope:ℝ),v)⟩ word a ∧
        EscapesWithReflectingTips ms ⟨source,((apexSlope:ℝ),v)⟩ ∧
        Escapes ms ⟨source,((apexSlope:ℝ),v)⟩ := by
    obtain ⟨a,prefixPath,onLeft,below,up,east⟩ := near v close allowed
    have right : 0<sideValue 8 a.origin := by
      dsimp only [sideValue] at onLeft ⊢
      linarith only [onLeft,below]
    have escapes := both_escape_of_eastward_departure geo (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) onLeft.ge right up east
    exact ⟨a,prefixPath,ObtuseCapTipHandoff.prepend_closed_prefix
      (clear_prefix_follows_with_tips prefixPath) escapes.1,escape_from_word prefixPath.follows escapes.2⟩
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · refine ⟨-1-δ,-1,by linarith only [positive],fun v inside => escapesNear v ?_ ?_⟩
    · exact abs_lt.mpr ⟨by linarith only [inside.1],by linarith only [inside.2,positive]⟩
    · exact mul_pos_of_neg_of_neg neg (sub_neg.mpr inside.2)
  · refine ⟨-1,-1+δ,by linarith only [positive],fun v inside => escapesNear v ?_ ?_⟩
    · exact abs_lt.mpr ⟨by linarith only [inside.1,positive],by linarith only [inside.2]⟩
    · exact mul_pos pos (sub_pos.mpr inside.1)

#print axioms escape_interval_at_apex_limit

end OMA.S_mo_286155.ObtuseDeepApexLimit
