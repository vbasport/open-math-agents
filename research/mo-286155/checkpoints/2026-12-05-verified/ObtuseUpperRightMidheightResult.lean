import ObtuseUpperRightCovers
import ProjectedUpperRightWestRange
import ProjectedUpperRightEastRange

namespace OMA.S_mo_286155.FixedApex

open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex

/-- Moderately tilted left mirrors now cover the whole midheight band,
    in addition to the parts covered for every slope. -/
theorem escape_in_extended_midheight_band
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (location : y≤11*H/20 ∨ x≤9*H/20 ∨ k≤59/40 ∨ 7/4≤k)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) :=
  escape_in_midheight_of_upper_right_covers upperrightwestRange upperrighteastRange
    geo heightPos kPos qUpper wide yBounds location left right apex disjoint

#print axioms escape_in_extended_midheight_band

end OMA.S_mo_286155.FixedApex
