import OrientedAxisRectangle
import OrientedPositiveAxisRange
import OrientedInnerLeftRange
import OrientedNegativeAxisRange

namespace OMA.S_mo_286155.FixedApex

open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation

/-- The rectangle crossing the vertical axis is covered at every left
    slope when the right slope is at most one. -/
theorem escape_in_axis_crossing_rectangle_of_shallow_right
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (xBounds : x∈Set.Icc (-3*H/10) (H/5)) (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) :=
  escape_in_scaled_axis_rectangle_of_covers positiveaxisRange innerleftRange negativeaxisRange
    geo heightPos kPos qUpper wide xBounds yBounds right apex disjoint

#print axioms escape_in_axis_crossing_rectangle_of_shallow_right

end OMA.S_mo_286155.FixedApex
