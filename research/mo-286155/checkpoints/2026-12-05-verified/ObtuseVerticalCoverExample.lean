import ObtuseVerticalCover
import ObtuseNearItineraryExample
import MirrorCommonEscape

namespace OMA.S_mo_286155.ObtuseVerticalCoverExample

open MirrorEndpointEvents MirrorTipConventions MirrorCommonEscape
open ObtuseReflectingEndpointNeighborhood ObtuseNearVisibilityExample ObtuseNearItineraryExample
open ObtuseVerticalCover ObtuseNearCoupledContacts MirrorAffineItinerary MirrorAffineVisibility

private theorem only_second_contact_after_a_hit {u : ℝ} (lo : 13/20<u) (hi : u<7/10)
    {prior : List (Fin 4)} {i : Fin 4} {s : Ray} {t : ℝ}
    (nonempty : 0<prior.length)
    (path : ClosedFollows scene prior ⟨(0,2),(passDirection true).eval u⟩ s)
    (first : ClosedFirst scene s i t) : i=2 := by
  obtain ⟨z,escape,clear⟩ := (launch_itinerary_iff scene (0,2) (passDirection true) u true [3,2]).mp
    (example_checked_escaping_word lo hi)
  have le := prefix_length_le_escape_length visibility_example_disjoint
    (append_first path first) escape (clear rfl)
  have size : prior.length=1 := by
    simp only [List.length_append,List.length_cons,List.length_nil] at le
    omega
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp size
  cases path with
  | hit initial rest =>
    cases rest
    cases escape with
    | hit far tail =>
      obtain ⟨rfl,rfl⟩ := closed_first_unique visibility_example_disjoint initial far
      cases tail with
      | hit near _ =>
        exact (closed_first_unique visibility_example_disjoint first near).1

/-- The first upward visit is allowed. After that visit, the whole
tested interval misses the cover, regardless of how far it is searched. -/
theorem example_interval_misses_pressure (margin : ℝ) (budget : ℕ) :
    intervalMisses (pressureChecks scene (0,2) (passDirection true) 0 1 3 (-2) 2 2 margin 0 budget)
      (13/20) (7/10)=true := by
  apply (interval_misses_iff _ _ _).mpr
  intro u lo hi checks listed valid
  obtain ⟨prior,member,kind⟩ := List.mem_flatMap.mp listed
  have nonempty : 0<prior.length := by
    simpa using (List.mem_filter.mp member).2
  have notUpper : ¬(upperArrivalChecks scene (0,2) (passDirection true) prior 3).holds u := by
    intro good
    obtain ⟨s,t,path,first,_⟩ := upper_arrival_iff.mp good
    have impossible := only_second_contact_after_a_hit lo hi nonempty path first
    exact (by decide : (3:Fin 4)≠2) impossible
  have notTilt {side : Fin 4} (different : side≠2) (k sign : ℝ) :
      ¬(tiltedArrivalChecks scene (0,2) (passDirection true) prior side k 2 margin sign).holds u := by
    intro good
    obtain ⟨s,t,path,first,_⟩ := tilted_arrival_iff.mp good
    exact different (only_second_contact_after_a_hit lo hi nonempty path first)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl | rfl | rfl | rfl | rfl
  · exact notUpper valid
  · exact notTilt (by decide) (-2) 1 valid
  · exact notTilt (by decide) (-2) (-1) valid
  · exact notTilt (by decide) 2 1 valid
  · exact notTilt (by decide) 2 (-1) valid

#print axioms example_interval_misses_pressure

end OMA.S_mo_286155.ObtuseVerticalCoverExample
