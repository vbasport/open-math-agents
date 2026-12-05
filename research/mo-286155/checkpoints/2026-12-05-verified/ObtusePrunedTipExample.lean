import ObtusePrunedTipItineraries
import ObtuseNearCoupledExample

namespace OMA.S_mo_286155.ObtusePrunedTipExample

open MirrorEndpointEvents MirrorTipConventions
open ObtusePairedTipSlopeCells ObtuseRightTipAngleIntervals
open MirrorAffineContactOrder ObtuseNearCoupledContacts ObtuseNearVisibleItineraries
open ObtuseNearCoupledExample ObtusePrunedTipItineraries

theorem example_initial_pair_retained :
    ([],[])∈pairedFrontier scene (0,2) true 0 1 3 0 := by
  apply (mem_paired_frontier scene (0,2) true 0 1 3 0 [] []).mpr
  refine ⟨rfl,rfl,3/4,(paired_itinerary_iff true (3/4) [] []).mpr ?_⟩
  have flights : ThreeTipFlights scene 0 1 3 (0,2) (verticalSign true) (3/4) :=
    example_joint_initial_contacts
  obtain ⟨t,first,_⟩ := flights.2.1
  obtain ⟨s,second,_⟩ := flights.2.2
  exact ⟨flights,⟨_,.hit first (.nil _)⟩,⟨_,.hit second (.nil _)⟩⟩

private theorem geometric_pair_of_physical {n : ℕ} {ms : Fin n → Mirror} {r a : Ray}
    {i j : Fin n} (interior : InteriorFirst ms r i) (path : ClosedFollows ms [i,j] r a) :
    OrderedReflectedContacts r (ms i) (ms j) := by
  obtain ⟨t,atFirst,hit⟩ := interior
  cases path with
  | hit atSame rest =>
    rw [closed_contact_time_unique atSame.1 atFirst.1] at rest
    cases rest with
    | hit later _ => exact ⟨t,_,hit,later.1⟩

/-- The initial three legs can occur together, but this entire pair
of outgoing families dies before another reflection on both sides. -/
theorem example_pair_frontier_empty (up : Bool) :
    pairedFrontier scene (0,2) up 0 1 3 1=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨left,right⟩ member
  obtain ⟨lenLeft,lenRight,u,valid⟩ := (mem_paired_frontier scene (0,2) up 0 1 3 1 left right).mp member
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp lenLeft
  obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp lenRight
  obtain ⟨flights,⟨_,down⟩,⟨_,above⟩⟩ := (paired_itinerary_iff up u [j] [k]).mp valid
  obtain ⟨t,_,incoming⟩ := flights.1
  exact example_coupled_constraints_excluded up j k u
    ((coupled_near_constraints_iff up u).mpr ⟨⟨t,incoming⟩,
      geometric_pair_of_physical flights.2.1 down,geometric_pair_of_physical flights.2.2 above⟩)

theorem example_all_longer_pairs_pruned (up : Bool) (extra : ℕ) :
    pairedFrontier scene (0,2) up 0 1 3 (1+extra)=[] :=
  empty_frontier_stays_empty scene (0,2) up 0 1 3 (example_pair_frontier_empty up) extra

#print axioms example_initial_pair_retained
#print axioms example_pair_frontier_empty
#print axioms example_all_longer_pairs_pruned

end OMA.S_mo_286155.ObtusePrunedTipExample
