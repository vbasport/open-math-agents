import MirrorInteriorLeg

namespace OMA.S_mo_286155.ObtuseAlternatingApexOrder

open TrapezoidBase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions ObtuseWedgePhase
open ObtuseDirectTipAim (side_at_closed_point level_at_closed_point)

private theorem west_before_contact {q t s : ℝ} {r : Ray}
    (start : sideValue q r.origin≤0) (finish : sideValue q (advance r.origin r.direction t)≤0)
    (strict : sideValue q r.origin<0 ∨ sideValue q (advance r.origin r.direction t)<0)
    (positive : 0<s) (early : s<t) :
    sideValue q (advance r.origin r.direction s)<0 := by
  have weighting :
      t*sideValue q (advance r.origin r.direction s)=
        (t-s)*sideValue q r.origin+s*sideValue q (advance r.origin r.direction t) := by
    rw [sideValue_advance,sideValue_advance]
    ring
  have elapsed := sub_pos.mpr early
  have negative : t*sideValue q (advance r.origin r.direction s)<0 := by
    rw [weighting]
    rcases strict with first | last
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg elapsed first)
        (mul_nonpos_of_nonneg_of_nonpos positive.le finish)
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos elapsed.le start)
        (mul_neg_of_pos_of_neg positive last)
  by_contra! nonneg
  exact negative.not_ge (mul_nonneg (positive.trans early).le nonneg)

private theorem left_point_is_west {m : Mirror} {p q : ℝ} {z : Point}
    (line : side m p 0) (slopes : p≤q) (hit : z∈m.closedSegment) (height : 0≤z.2) :
    sideValue q z≤0 := by
  have coordinate : z.1=p*z.2 := sub_eq_zero.mp (side_at_closed_point line hit)
  unfold sideValue
  rw [coordinate,←sub_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr slopes) height

/-- A descending flight into the left segment is a first contact when
its endpoints stay west of the right support and below the caps. -/
theorem first_descending_left {ms : Fin 4 → Mirror} {p q K t : ℝ} {r : Ray}
    (geo : Layout ms p q 1 K) (slopes : p≤q)
    (hit : ClosedContact r (ms 0) t) (below : r.origin.2≤1)
    (west : sideValue q r.origin<0)
    (endHigh : 0≤(advance r.origin r.direction t).2)
    (drops : (advance r.origin r.direction t).2<r.origin.2) :
    ClosedFirst ms r 0 t := by
  have down : r.direction.2<0 := by
    change r.origin.2+t*r.direction.2<r.origin.2 at drops
    by_contra! nonneg
    linarith only [drops,mul_nonneg hit.1.le nonneg]
  have endWest := left_point_is_west geo.left slopes hit.2.1 endHigh
  refine ⟨hit,?_⟩
  intro i s early other
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact early.ne (closed_contact_time_unique other hit)
  · exact (west_before_contact west.le endWest (.inl west) other.1 early).ne
      (side_at_closed_point geo.right other.2.1)
  · have level := level_at_closed_point geo.near other.2.1
    change r.origin.2+s*r.direction.2=1 at level
    linarith only [below,level,mul_neg_of_pos_of_neg other.1 down]
  · have level := level_at_closed_point geo.far other.2.1
    change r.origin.2+s*r.direction.2=K at level
    linarith only [below,level,geo.heights,mul_neg_of_pos_of_neg other.1 down]

/-- An ascent from the left segment to the lower mirror keeps the
right and upper supports beyond the chosen contact. -/
theorem first_ascending_lower {ms : Fin 4 → Mirror} {p q K t : ℝ} {r : Ray}
    (geo : Layout ms p q 1 K) (slopes : p≤q)
    (hit : ClosedContact r (ms 2) t) (start : r.origin∈(ms 0).closedSegment)
    (startHigh : 0≤r.origin.2) (startLow : r.origin.2<1)
    (endLeft : (advance r.origin r.direction t).1<q) :
    ClosedFirst ms r 2 t := by
  have atLower := level_at_closed_point geo.near hit.2.1
  have up : 0<r.direction.2 := by
    change r.origin.2+t*r.direction.2=1 at atLower
    by_contra! nonpos
    linarith only [startLow,atLower,mul_nonpos_of_nonneg_of_nonpos hit.1.le nonpos]
  have endWest : sideValue q (advance r.origin r.direction t)<0 := by
    unfold sideValue
    rw [atLower,mul_one]
    exact sub_neg.mpr endLeft
  have startWest := left_point_is_west geo.left slopes start startHigh
  refine ⟨hit,?_⟩
  intro i s early other
  rcases index_values i with rfl | rfl | rfl | rfl
  · have onStart := MirrorSeparation.on_support start
    have onHit := MirrorSeparation.on_support other.2.1
    rw [Mirror.signedSide_advance,onStart,zero_add] at onHit
    exact other.2.2 ((mul_eq_zero.mp onHit).resolve_left other.1.ne')
  · exact (west_before_contact startWest endWest.le (.inr endWest) other.1 early).ne
      (side_at_closed_point geo.right other.2.1)
  · exact early.ne (closed_contact_time_unique other hit)
  · have level := level_at_closed_point geo.far other.2.1
    change r.origin.2+s*r.direction.2=K at level
    change r.origin.2+t*r.direction.2=1 at atLower
    linarith only [level,atLower,geo.heights,mul_lt_mul_of_pos_right early up]

#print axioms first_descending_left
#print axioms first_ascending_lower

end OMA.S_mo_286155.ObtuseAlternatingApexOrder
