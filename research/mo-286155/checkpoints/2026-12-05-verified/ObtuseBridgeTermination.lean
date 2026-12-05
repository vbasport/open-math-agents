import ObtuseBridgeLatticeReturns

namespace OMA.S_mo_286155.ObtuseBridgeTermination

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions
open ObtuseSignedCapRecurrence ObtuseLowerGapMap ObtuseBridgeLatticeReturns
open ObtuseClosedTiltBridge ObtuseConsecutiveTiltReturns ObtuseAlternatingTiltReturns

/-- While all cap departures are downward, the sum of the horizontal
components before and after a strictly obtuse left-to-right return is positive. -/
private theorem forward_horizontal_sum {p q : ℝ} (ordered : p<q) (wide : 1+p*q<0)
    {v w : Point} (vd : 0<v.2) (wd : 0<w.2) (step : w=bridgeVelocity p q v) :
    0<v.1+w.1 := by
  have sum := bridge_velocity_sum p q v
  rw [←step] at sum
  have negative := mul_neg_of_neg_of_pos wide (add_pos vd wd)
  exact pos_of_mul_pos_right (show 0<(q-p)*(v.1+w.1) by linarith only [negative,sum])
    (sub_nonneg.mpr ordered.le)

/-- The opposite return has a strictly negative horizontal sum. -/
private theorem backward_horizontal_sum {p q : ℝ} (ordered : p<q) (wide : 1+p*q<0)
    {v w : Point} (vd : 0<v.2) (wd : 0<w.2) (step : w=bridgeVelocity q p v) :
    v.1+w.1<0 := by
  have sum := bridge_velocity_sum q p v
  rw [←step,mul_comm q p] at sum
  have negative := mul_neg_of_neg_of_pos wide (add_pos vd wd)
  have product : 0<(p-q)*(v.1+w.1) := by linarith only [negative,sum]
  by_contra! nonnegative
  exact product.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ordered.le) nonnegative)

private def pointsAcross (leftToRight : Bool) (x : ℝ) : Prop :=
  if leftToRight then 0<x else x<0

/-- If a horizontal departure points across in its last bridge order,
the next bridge must switch order and its own horizontal departure
again points across in the new order. -/
private theorem switches_from_across {a b : Bool} {x y : ℝ}
    (across : pointsAcross a x)
    (leftSeam : a=true → b=true → x<0)
    (rightSeam : a=false → b=false → 0<x)
    (leftSum : b=true → 0<x+y) (rightSum : b=false → x+y<0) :
    b≠a ∧ pointsAcross b y := by
  cases a <;> cases b
  · exact False.elim ((rightSeam rfl rfl).not_gt (show x<0 from across))
  · exact ⟨by decide,by
      change 0<y
      linarith only [leftSum rfl,show x<0 from across]⟩
  · exact ⟨by decide,by
      change y<0
      linarith only [rightSum rfl,show 0<x from across]⟩
  · exact False.elim ((leftSeam rfl rfl).not_gt (show 0<x from across))

private theorem no_infinite_positive_tilt_returns_from_down {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p q : ℝ} (ordered : p<q) (wide : 1+p*q<0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (C : ℕ → Fin n) (H : ℕ → ℝ) (caps : ∀ j, base (ms (C j)) (H j))
    (r : ℕ → Ray) (initialDown : 0< -(r 0).direction.2)
    (paths : ∀ j, PositiveTiltReturn ms P Q (C j) (r j) (r (j+1)) ∨
      PositiveTiltReturn ms Q P (C j) (r j) (r (j+1))) : False := by
  classical
  have down (j : ℕ) : 0<(signedVelocity (r j)).2 := by
    cases j with
    | zero => exact initialDown
    | succ j => exact physical_bridge_departs_down ordered wide.le left right (caps j) (paths j)
  let forward := fun j => PositiveTiltReturn ms P Q (C j) (r j) (r (j+1))
  let backward := fun j => PositiveTiltReturn ms Q P (C j) (r j) (r (j+1))
  let order := fun j => decide (forward j)
  let x := fun j => (r j).direction.1
  have onLeft (j) (arrow : order j=true) : forward j := of_decide_eq_true arrow
  have onRight (j) (arrow : order j=false) : backward j :=
    (paths j).resolve_left (of_decide_eq_false arrow)
  have leftSeam (j) (a : order j=true) (b : order (j+1)=true) : x (j+1)<0 :=
    (repeated_left_to_right_heads_left ordered wide.le left right (caps j)
      (onLeft j a) (onLeft (j+1) b)).2
  have rightSeam (j) (a : order j=false) (b : order (j+1)=false) : 0<x (j+1) :=
    (repeated_right_to_left_heads_right ordered wide.le left right (caps j)
      (onRight j a) (onRight (j+1) b)).2
  have leftStep (j) (arrow : order j=true) :
      signedVelocity (r (j+1))=bridgeVelocity p q (signedVelocity (r j)) :=
    return_velocity left right (caps j) (onLeft j arrow)
  have rightStep (j) (arrow : order j=false) :
      signedVelocity (r (j+1))=bridgeVelocity q p (signedVelocity (r j)) :=
    return_velocity right left (caps j) (onRight j arrow)
  have leftSum (j) (arrow : order j=true) : 0<x j+x (j+1) :=
    forward_horizontal_sum ordered wide (v:=signedVelocity (r j)) (w:=signedVelocity (r (j+1)))
      (down j) (down (j+1)) (leftStep j arrow)
  have rightSum (j) (arrow : order j=false) : x j+x (j+1)<0 :=
    backward_horizontal_sum ordered wide (v:=signedVelocity (r j)) (w:=signedVelocity (r (j+1)))
      (down j) (down (j+1)) (rightStep j arrow)
  have repeated (j) (same : order (j+1)=order j) :
      pointsAcross (order (j+1)) (x (j+1+1)) := by
    cases arrow : order j
    · have next := same.trans arrow
      have velocity := (rightStep (j+1) next).trans (congrArg (bridgeVelocity q p) (rightStep j arrow))
      rw [bridge_velocity_involutive q p (signedVelocity (r j))] at velocity
      have horizontal : x (j+1+1)=x j := by
        have h := congrArg Prod.fst velocity
        exact h
      rw [next,horizontal]
      change x j<0
      linarith only [rightSum j arrow,rightSeam j arrow next]
    · have next := same.trans arrow
      have velocity := (leftStep (j+1) next).trans (congrArg (bridgeVelocity p q) (leftStep j arrow))
      rw [bridge_velocity_involutive p q (signedVelocity (r j))] at velocity
      have horizontal : x (j+1+1)=x j := by
        have h := congrArg Prod.fst velocity
        exact h
      rw [next,horizontal]
      change 0<x j
      linarith only [leftSum j arrow,leftSeam j arrow next]
  have onward (j) (across : pointsAcross (order j) (x (j+1))) :
      order (j+1)≠order j ∧ pointsAcross (order (j+1)) (x (j+1+1)) :=
    switches_from_across across (leftSeam j) (rightSeam j) (leftSum (j+1)) (rightSum (j+1))
  have notAlternatingFromLeft (m : ℕ) (first : order m=true)
      (turns : ∀ j, order (m+j+1)≠order (m+j)) : False := by
    have changes (j : ℕ) : order (m+j+1)= !order (m+j) := by
      have ne := turns j
      cases a : order (m+j) <;> cases b : order (m+j+1) <;> simp_all only
        [Bool.not_false,Bool.not_true]
    have even (j : ℕ) : order (m+2*j)=true := by
      induction j with
      | zero => exact first
      | succ j ih =>
        have odd := changes (2*j)
        rw [ih] at odd
        have next := changes (2*j+1)
        rw [show m+(2*j+1)=m+2*j+1 by omega,odd] at next
        simpa only [show m+2*(j+1)=m+2*j+1+1 by omega,Bool.not_true,Bool.not_false] using next
    have odd (j : ℕ) : order (m+2*j+1)=false := by
      simpa only [even j,Bool.not_true] using changes (2*j)
    apply no_infinite_alternating_physical_bridges ordered wide left right
      (fun j => C (m+j)) (fun j => H (m+j)) (fun j => caps (m+j))
      (fun j => r (m+j)) (down m)
    · intro j
      simpa only [show m+(2*j+1)=m+2*j+1 by omega] using onLeft (m+2*j) (even j)
    · intro j
      simpa only [show m+(2*j+1)=m+2*j+1 by omega,
        show m+(2*j+1+1)=m+2*j+1+1 by omega] using onRight (m+2*j+1) (odd j)
  have notAlternating (m : ℕ) (turns : ∀ j, order (m+j+1)≠order (m+j)) : False := by
    cases start : order m
    · have fst : order (m+1)=true := by
        have first := turns 0
        simpa only [Nat.add_zero,start,Bool.ne_false_iff] using first
      exact notAlternatingFromLeft (m+1) fst (fun j => by
        simpa only [show m+1+j=m+(j+1) by omega] using turns (j+1))
    · exact notAlternatingFromLeft m start turns
  by_cases someRepeat : ∃ j, order (j+1)=order j
  · obtain ⟨j,same⟩ := someRepeat
    have persistent (k : ℕ) : pointsAcross (order (j+1+k)) (x (j+1+k+1)) := by
      induction k with
      | zero => exact repeated j same
      | succ k ih =>
        exact (onward (j+1+k) ih).2
    exact notAlternating (j+1) (fun k => (onward _ (persistent k)).1)
  · exact notAlternating 0 (fun j same => someRepeat ⟨j,by simpa only [Nat.zero_add] using same⟩)

/-- No ray in a strictly obtuse wedge can keep making above-apex
two-tilt returns indefinitely, even with changing tilt order and
different horizontal mirrors at successive returns. -/
theorem no_infinite_positive_tilt_returns {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p q : ℝ} (ordered : p<q) (wide : 1+p*q<0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (C : ℕ → Fin n) (H : ℕ → ℝ) (caps : ∀ j, base (ms (C j)) (H j))
    (r : ℕ → Ray)
    (paths : ∀ j, PositiveTiltReturn ms P Q (C j) (r j) (r (j+1)) ∨
      PositiveTiltReturn ms Q P (C j) (r j) (r (j+1))) : False :=
  no_infinite_positive_tilt_returns_from_down ordered wide left right
    (fun j => C (j+1)) (fun j => H (j+1)) (fun j => caps (j+1)) (fun j => r (j+1))
    (physical_bridge_departs_down ordered wide.le left right (caps 0) (paths 0)) (fun j => paths (j+1))

private theorem cap_state_recovers_ray {r : Ray} {H : ℝ}
    (height : r.origin.2=H) (down : 0< -r.direction.2) :
    (⟨moment r.origin r.direction,signedVelocity r⟩ : CapState).ray H=r := by
  have x : (r.origin.2*r.direction.1-r.origin.1*r.direction.2-H*r.direction.1)/
      (-r.direction.2)=r.origin.1 := by
    apply (div_eq_iff down.ne').mpr
    rw [height]
    ring
  calc
    _ = ⟨r.origin,r.direction⟩ := by
      apply congrArg₂ Ray.mk
      · exact Prod.ext x height.symm
      · exact Prod.ext rfl (neg_neg _)
    _ = r := by cases r; rfl

private theorem positive_return_lands_on_cap {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {r a : Ray} (path : PositiveTiltReturn ms P Q C r a) :
    a.origin∈(ms C).closedSegment := by
  obtain ⟨_,_,_,_,_,_,_,last,rfl⟩ := path
  exact last.1.2.1

/-- An infinite itinerary made entirely of above-apex two-tilt
returns in an obtuse or right wedge is periodic. It can occur only
at a right angle, with zero horizontal speed after the first return. -/
theorem infinite_positive_tilt_returns_are_perpendicular_and_periodic {n : ℕ}
    {ms : Fin n → Mirror} {P Q : Fin n} {p q : ℝ}
    (ordered : p<q) (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (cap : Bool → Fin n) (height : Bool → ℝ) (heightPos : ∀ b, 0<height b)
    (horizontal : ∀ b, base (ms (cap b)) (height b))
    (chooseArrival : ℕ → Bool) (r : ℕ → Ray)
    (paths : ∀ j, PositiveTiltReturn ms P Q (cap (chooseArrival j)) (r j) (r (j+1)) ∨
      PositiveTiltReturn ms Q P (cap (chooseArrival j)) (r j) (r (j+1))) :
    1+p*q=0 ∧ (r 1).direction.1=0 ∧ RepeatsWithReflectingTips ms (r 0) := by
  rcases lt_or_eq_of_le wide with strict | perp
  · exact (no_infinite_positive_tilt_returns ordered strict left right
      (fun j => cap (chooseArrival j)) (fun j => height (chooseArrival j))
      (fun j => horizontal (chooseArrival j)) r paths).elim
  let s := fun j => (⟨moment (r (j+1)).origin (r (j+1)).direction,
    signedVelocity (r (j+1))⟩ : CapState)
  have contacts (j : ℕ) : (r (j+1)).origin∈(ms (cap (chooseArrival j))).closedSegment :=
    (paths j).elim positive_return_lands_on_cap positive_return_lands_on_cap
  have down (j : ℕ) : 0< -(r (j+1)).direction.2 :=
    physical_bridge_departs_down ordered wide left right (horizontal _) (paths j)
  have ray (j : ℕ) : (s j).ray (height (chooseArrival j))=r (j+1) :=
    cap_state_recovers_ray (ObtuseDirectTipAim.level_at_closed_point (horizontal _) (contacts j)) (down j)
  have tail (j : ℕ) :
      PositiveTiltReturn ms P Q (cap (chooseArrival (j+1)))
        ((s j).ray (height (chooseArrival j))) ((s (j+1)).ray (height (chooseArrival (j+1)))) ∨
      PositiveTiltReturn ms Q P (cap (chooseArrival (j+1)))
        ((s j).ray (height (chooseArrival j))) ((s (j+1)).ray (height (chooseArrival (j+1)))) := by
    rw [ray j,ray (j+1)]
    exact paths (j+1)
  obtain ⟨vertical,periodic⟩ := perpendicular_bridge_returns_repeat ordered.ne perp left right
    cap height heightPos horizontal chooseArrival s (fun j => down j)
    (fun j => (ray j).symm ▸ contacts j) tail
  rw [ray 0] at periodic
  obtain ⟨before,block,orbit,nonempty,prior,repeats⟩ := periodic
  refine ⟨perp,vertical,?_⟩
  rcases paths 0 with forward | backward
  · exact ⟨[P,Q,cap (chooseArrival 0)]++before,block,orbit,nonempty,
      append_itinerary forward.follows prior,repeats⟩
  · exact ⟨[Q,P,cap (chooseArrival 0)]++before,block,orbit,nonempty,
      append_itinerary backward.follows prior,repeats⟩

/-- Along any nonrepeating sequence of physical return blocks there
are arbitrarily late blocks other than above-apex two-tilt returns. -/
theorem aperiodic_paths_have_other_returns {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p q : ℝ} (ordered : p<q) (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (cap : Bool → Fin n) (height : Bool → ℝ) (heightPos : ∀ b, 0<height b)
    (horizontal : ∀ b, base (ms (cap b)) (height b))
    (chooseArrival : ℕ → Bool) (r : ℕ → Ray)
    (physical : ∀ j, ∃ word, ClosedFollows ms word (r j) (r (j+1)))
    (aperiodic : ¬RepeatsWithReflectingTips ms (r 0)) (m : ℕ) :
    ∃ j≥m,
      ¬(PositiveTiltReturn ms P Q (cap (chooseArrival j)) (r j) (r (j+1)) ∨
        PositiveTiltReturn ms Q P (cap (chooseArrival j)) (r j) (r (j+1))) := by
  by_contra! remains
  have fromM := infinite_positive_tilt_returns_are_perpendicular_and_periodic ordered wide
    left right cap height heightPos horizontal (fun j => chooseArrival (m+j)) (fun j => r (m+j))
    (fun j => by
      simpa only [Nat.add_assoc] using remains (m+j) (Nat.le_add_right m j))
  have arrived (k : ℕ) : ∃ word, ClosedFollows ms word (r 0) (r k) := by
    induction k with
    | zero => exact ⟨[],.nil _⟩
    | succ k ih =>
      obtain ⟨head,earlier⟩ := ih
      obtain ⟨last,path⟩ := physical k
      exact ⟨head++last,append_itinerary earlier path⟩
  obtain ⟨head,earlier⟩ := arrived m
  obtain ⟨before,block,orbit,nonempty,prior,repeats⟩ := fromM.2.2
  rw [Nat.add_zero] at prior
  exact aperiodic ⟨head++before,block,orbit,nonempty,append_itinerary earlier prior,repeats⟩

#print axioms no_infinite_positive_tilt_returns
#print axioms infinite_positive_tilt_returns_are_perpendicular_and_periodic
#print axioms aperiodic_paths_have_other_returns

end OMA.S_mo_286155.ObtuseBridgeTermination
