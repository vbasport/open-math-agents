import MirrorAffineItinerary
import ObtuseNearVisibilityExample

namespace OMA.S_mo_286155.ObtuseNearItineraryExample

open MirrorEndpointEvents MirrorTipConventions MirrorInteriorLeg
open TrapezoidBase ObtusePairedTipSlopeCells ObtuseNearVisibilityExample
open ObtuseRightTipAngleIntervals ObtuseNearCoupledContacts
open MirrorAffineVisibility MirrorAffineItinerary

private theorem first_far {u : ℝ} (lo : 13/20<u) (hi : u<7/10) :
    ClosedFirst scene ⟨(0,2),(u,1)⟩ 3 1 := by
  have hit : Hit ⟨(0,2),(u,1)⟩ (scene 3) 1 := by
    refine ⟨by norm_num,⟨20*(u-13/20),by linarith only [lo],by linarith only [hi],?_⟩,?_⟩
    · apply Prod.ext
      · norm_num [advance,Mirror.tangent,farStart,farEnd]
        ring
      · norm_num [advance,Mirror.tangent,farStart,farEnd]
    · norm_num [Mirror.tangent,farStart,farEnd]
  refine ⟨closed_contact_of_hit hit,?_⟩
  intro j t early contact
  have positive := contact.1
  have xPositive := mul_pos positive (by linarith only [lo] : 0<u)
  obtain ⟨a,low,high,onMirror⟩ := contact.2.1
  have x := congrArg Prod.fst onMirror
  have y := congrArg Prod.snd onMirror
  rcases index_values j with rfl | rfl | rfl | rfl <;>
    norm_num [advance,Mirror.tangent,leftStart,leftEnd,rightStart,rightEnd,
      nearStart,nearEnd,farStart,farEnd] at x y <;>
    linarith only [positive,xPositive,early,low,high,x,y]

private theorem next_near {u : ℝ} (lo : 13/20<u) (hi : u<7/10) :
    ClosedFirst scene ⟨(u,3),(u,-1)⟩ 2 1 := by
  have hit : Hit ⟨(u,3),(u,-1)⟩ (scene 2) 1 := by
    refine ⟨by norm_num,⟨4*u/3,by linarith only [lo],by linarith only [hi],?_⟩,?_⟩
    · apply Prod.ext
      · norm_num [advance,Mirror.tangent,nearStart,nearEnd]
        ring
      · norm_num [advance,Mirror.tangent,nearStart,nearEnd]
    · norm_num [Mirror.tangent,nearStart,nearEnd]
  refine ⟨closed_contact_of_hit hit,?_⟩
  intro j t early contact
  have positive := contact.1
  have xPositive := mul_pos positive (by linarith only [lo] : 0<u)
  obtain ⟨a,low,high,onMirror⟩ := contact.2.1
  have x := congrArg Prod.fst onMirror
  have y := congrArg Prod.snd onMirror
  rcases index_values j with rfl | rfl | rfl | rfl <;>
    norm_num [advance,Mirror.tangent,leftStart,leftEnd,rightStart,rightEnd,
      nearStart,nearEnd,farStart,farEnd] at x y <;>
    linarith only [lo,positive,xPositive,early,low,high,x,y]

private theorem no_further_hit {u : ℝ} (lo : 13/20<u) :
    ∀ j t, ¬ClosedContact ⟨(2*u,2),(u,1)⟩ (scene j) t := by
  intro j t contact
  have positive := contact.1
  have xPositive := mul_pos positive (by linarith only [lo] : 0<u)
  obtain ⟨a,low,high,onMirror⟩ := contact.2.1
  have x := congrArg Prod.fst onMirror
  have y := congrArg Prod.snd onMirror
  rcases index_values j with rfl | rfl | rfl | rfl <;>
    norm_num [advance,Mirror.tangent,leftStart,leftEnd,rightStart,rightEnd,
      nearStart,nearEnd,farStart,farEnd] at x y
  all_goals linarith only [lo,positive,xPositive,low,high,x,y]

/-- Every upward ray that hits the upper mirror in its interior
returns to the lower segment, then flies clear of all four mirrors. -/
theorem example_checked_escaping_word {u : ℝ} (lo : 13/20<u) (hi : u<7/10) :
    (itineraryChecks scene (0,2) (passDirection true) true [] [3,2]).holds u := by
  rw [launch_itinerary_iff]
  simp only [passDirection, AffineDirection.eval, verticalSign, if_true, one_mul, zero_mul, zero_add, add_zero]
  have rebound : afterHit ⟨(0,2),(u,1)⟩ (scene 3) 1=⟨(u,3),(u,-1)⟩ := by
    unfold afterHit
    rw [reflected_base visibility_example_layout.far]
    norm_num [advance]
  have bounce : afterHit ⟨(u,3),(u,-1)⟩ (scene 2) 1=⟨(2*u,2),(u,1)⟩ := by
    unfold afterHit
    rw [reflected_base visibility_example_layout.near]
    norm_num [advance,two_mul]
  refine ⟨⟨(2*u,2),(u,1)⟩,?_ ,fun _ => no_further_hit lo⟩
  apply ClosedFollows.hit (first_far lo hi)
  rw [rebound]
  apply ClosedFollows.hit (next_near lo hi)
  rw [bounce]
  exact .nil _

theorem example_escapes_on_interval {u : ℝ} (lo : 13/20<u) (hi : u<7/10) :
    EscapesWithReflectingTips scene ⟨(0,2),(u,1)⟩ := by
  have escape := escape_of_itinerary_check (by simp [passDirection, AffineDirection.eval, verticalSign])
    (example_checked_escaping_word lo hi)
  simpa [passDirection, AffineDirection.eval, verticalSign] using escape

#print axioms example_checked_escaping_word
#print axioms example_escapes_on_interval

end OMA.S_mo_286155.ObtuseNearItineraryExample
