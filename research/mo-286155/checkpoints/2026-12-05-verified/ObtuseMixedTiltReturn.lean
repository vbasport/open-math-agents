import ObtuseTiltOnlyTermination

namespace OMA.S_mo_286155.ObtuseMixedTiltReturn

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseClosedTiltBridge ObtuseTiltOnlyTermination
open ObtuseLeftNearLeftEscape

/-- The contribution of the preceding above-apex height to the
normal rate of a possible crossing back into the wedge. -/
noncomputable def reentryFactor (p q : ℝ) : ℝ := -2*(1+p*q)/(1+q*q)

/-- After crossing from an above-apex tilt to a below-apex tilt,
the signed reentry margin determines whether the outgoing flight
can cross the original support. If it can, the crossing height and
time are exact. The statement works in either order of the supports.
Any horizontal contact of the rebound must be on the wedge side
of the original support. -/
theorem above_to_below_reentry {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K t : ℝ} {r : Ray}
    (distinct : p≠q) (first : side (ms P) p 0) (second : side (ms Q) q 0)
    (levels : H<K) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCapContacts : ∀ i, (i=C ∨ i=D) → ∀ v,
      ClosedContact (afterHit r (ms Q) t) (ms i) v →
        0≤(q-p)*sideValue p (advance (afterHit r (ms Q) t).origin (afterHit r (ms Q) t).direction v))
    (onFirst : sideValue p r.origin=0) (above : 0<r.origin.2)
    (hit : ClosedContact r (ms Q) t) (below : (advance r.origin r.direction t).2<0) :
    let a := afterHit r (ms Q) t
    let margin := a.origin.2+reentryFactor p q*r.origin.2
    let u := -a.origin.2*t/margin
    let Y := -a.origin.2*r.origin.2/margin
    (margin≤0 ∧ EscapesWithReflectingTips ms a) ∨
      (0<margin ∧ 0<u ∧ 0<Y ∧ 0<a.direction.2 ∧
        advance a.origin a.direction u=(p*Y,Y) ∧
        (∀ i v, v<u → ¬ClosedContact a (ms i) v) ∧
        (ClosedFirst ms a P u ∨
          ((p*Y,Y)∉(ms P).closedSegment ∧
            ((∃ v, ClosedFirst ms a C v) ∨
              (HorizontalMiss (ms C) H a ∧
                ((∃ v, ClosedFirst ms a D v) ∨ EscapesWithReflectingTips ms a)))))) := by
  let a := afterHit r (ms Q) t
  let g := q-p
  let margin := a.origin.2+reentryFactor p q*r.origin.2
  let u := -a.origin.2*t/margin
  let Y := -a.origin.2*r.origin.2/margin
  have nonzero : g≠0 := sub_ne_zero.mpr distinct.symm
  have square : 0<g*g := mul_self_pos.mpr nonzero
  have downOrigin : a.origin.2<0 := below
  have onQ : sideValue q a.origin=0 := side_at_closed_point second hit.2.1
  have pOrigin : sideValue p a.origin=g*a.origin.2 := by
    have x : a.origin.1=q*a.origin.2 := sub_eq_zero.mp onQ
    dsimp [sideValue,g]
    rw [x]
    ring
  obtain ⟨flightP,flightQ⟩ := cross_rates_before_hit second onFirst hit
  change t*sideValue p r.direction=g*a.origin.2 at flightP
  change t*sideValue q r.direction=g*r.origin.2 at flightQ
  have pRate : t*sideValue p a.direction=g*margin := by
    change t*sideValue p (reflected (ms Q) r.direction)=g*margin
    rw [cross_rate_on_reflection second]
    have kick : t*AcuteCapRates.kick q r.direction.1 r.direction.2=
        -2*(t*sideValue q r.direction)/(1+q*q) := by
      dsimp [AcuteCapRates.kick,sideValue]
      ring
    calc
      _ = t*sideValue p r.direction +
          (t*AcuteCapRates.kick q r.direction.1 r.direction.2)*(1+p*q) := by ring
      _ = _ := by
        rw [flightP,kick,flightQ]
        dsimp [margin,reentryFactor]
        ring
  have qRate : t*sideValue q a.direction= -(g*r.origin.2) := by
    change t*sideValue q (reflected (ms Q) r.direction)= _
    rw [own_turn second,mul_neg,flightQ]
  have pMeasure : t*(g*sideValue p a.direction)=(g*g)*margin := by
    rw [show t*(g*sideValue p a.direction)=g*(t*sideValue p a.direction) by ring,pRate]
    ring
  have qMeasure : t*(g*sideValue q a.direction)= -(g*g)*r.origin.2 := by
    rw [show t*(g*sideValue q a.direction)=g*(t*sideValue q a.direction) by ring,qRate]
    ring
  have away : g*sideValue q a.direction<0 :=
    neg_of_mul_neg_right (qMeasure ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr square) above) hit.1.le
  have missesQ (v : ℝ) : ¬ClosedContact a (ms Q) v := by
    intro contact
    have on := side_at_closed_point second contact.2.1
    rw [sideValue_advance,onQ,zero_add] at on
    have awayFlight : v*(g*sideValue q a.direction)<0 := mul_neg_of_pos_of_neg contact.1 away
    have stop : v*(g*sideValue q a.direction)=0 := by
      calc
        _ = g*(v*sideValue q a.direction) := by ring
        _ = 0 := by rw [on,mul_zero]
    exact awayFlight.ne stop
  have outsideOrigin : g*sideValue p a.origin<0 := by
    rw [pOrigin,←mul_assoc]
    exact mul_neg_of_pos_of_neg square downOrigin
  have oriented_advance (v : ℝ) : g*sideValue p (advance a.origin a.direction v)=
      g*sideValue p a.origin+v*(g*sideValue p a.direction) := by
    rw [sideValue_advance]
    ring
  change (margin≤0 ∧ EscapesWithReflectingTips ms a) ∨ _
  by_cases positive : 0<margin
  swap
  · have noReturn : g*sideValue p a.direction≤0 := by
      by_contra! enters
      exact (mul_pos hit.1 enters).not_ge
        (pMeasure ▸ mul_nonpos_of_nonneg_of_nonpos square.le (le_of_not_gt positive))
    have staysOutside {v : ℝ} (time : 0<v) :
        g*sideValue p (advance a.origin a.direction v)<0 := by
      rw [oriented_advance]
      exact add_neg_of_neg_of_nonpos outsideOrigin (mul_nonpos_of_nonneg_of_nonpos time.le noReturn)
    refine .inl ⟨le_of_not_gt positive,[],a,.nil _,?_,?_⟩
    · intro zero
      rw [zero] at away
      simp [sideValue] at away
    · intro i v contact
      have external := staysOutside contact.1
      rcases complete i with rfl | rfl | onC | onD
      · rw [side_at_closed_point first contact.2.1,mul_zero] at external
        exact (lt_irrefl _ external)
      · exact missesQ v contact
      · exact external.not_ge (insideCapContacts i (.inl onC) v contact)
      · exact external.not_ge (insideCapContacts i (.inr onD) v contact)
  have enters : 0<g*sideValue p a.direction :=
    pos_of_mul_pos_right (pMeasure ▸ mul_pos square positive) hit.1.le
  have up : 0<a.direction.2 := by
    have law : (g*g)*a.direction.2=g*sideValue p a.direction-g*sideValue q a.direction := by
      dsimp [g,sideValue]
      ring
    exact pos_of_mul_pos_right (law ▸ sub_pos.mpr (away.trans enters)) square.le
  have uPositive : 0<u := div_pos (mul_pos (neg_pos.mpr downOrigin) hit.1) positive
  have YPositive : 0<Y := div_pos (mul_pos (neg_pos.mpr downOrigin) above) positive
  let z := advance a.origin a.direction u
  have timeProduct : u*margin= -a.origin.2*t := div_mul_cancel₀ _ positive.ne'
  have onP : sideValue p z=0 := by
    apply mul_left_cancel₀ hit.1.ne'
    change t*sideValue p (advance a.origin a.direction u)=t*0
    rw [sideValue_advance,pOrigin,mul_add,show t*(u*sideValue p a.direction)=
      (t*sideValue p a.direction)*u by ring,pRate]
    rw [show (g*margin)*u=g*(u*margin) by ring,timeProduct]
    ring
  have point : z=(p*Y,Y) := by
    have onX : z.1=p*z.2 := sub_eq_zero.mp onP
    have otherSide : sideValue q z= -(g*z.2) := by
      change z.1-q*z.2= _
      rw [onX]
      dsimp [g]
      ring
    have flight : t*sideValue q z= -(g*(u*r.origin.2)) := by
      change t*sideValue q (advance a.origin a.direction u)= _
      rw [sideValue_advance,onQ,zero_add,show t*(u*sideValue q a.direction)=
        u*(t*sideValue q a.direction) by ring,qRate]
      ring
    have balance : u*r.origin.2=t*Y := by
      dsimp only [u,Y]
      ring
    rw [otherSide,balance] at flight
    have height : z.2=Y := by
      apply mul_left_cancel₀ (mul_ne_zero nonzero hit.1.ne')
      nlinarith only [flight]
    exact Prod.ext (onX.trans (by rw [height])) height
  have normalMoving : sideValue p a.direction≠0 := by
    intro zero
    rw [zero,mul_zero] at enters
    exact lt_irrefl _ enters
  have uniqueTime (v : ℝ) (contact : ClosedContact a (ms P) v) : v=u := by
    have on := side_at_closed_point first contact.2.1
    have crosses := onP
    change sideValue p (advance a.origin a.direction u)=0 at crosses
    rw [sideValue_advance] at on crosses
    apply mul_right_cancel₀ normalMoving
    linarith only [on,crosses]
  have noEarlier (i : Fin n) (v : ℝ) (early : v<u) :
      ¬ClosedContact a (ms i) v := by
    intro before
    have atCrossing := oriented_advance u
    have measured : g*sideValue p z=0 := by rw [onP,mul_zero]
    rw [←show z=advance a.origin a.direction u from rfl,measured] at atCrossing
    have outside : g*sideValue p (advance a.origin a.direction v)<0 := by
      rw [oriented_advance]
      linarith only [atCrossing,mul_lt_mul_of_pos_right early enters]
    rcases complete i with rfl | rfl | onC | onD
    · exact early.ne (uniqueTime v before)
    · exact missesQ v before
    · exact outside.not_ge (insideCapContacts i (.inl onC) v before)
    · exact outside.not_ge (insideCapContacts i (.inr onD) v before)
  refine .inr ⟨positive,uPositive,YPositive,up,point,noEarlier,?_⟩
  by_cases contained : (p*Y,Y)∈(ms P).closedSegment
  · have member : advance a.origin a.direction u∈(ms P).closedSegment := by
      change z∈(ms P).closedSegment
      rwa [point]
    exact .inl ⟨⟨uPositive,member,transverse_to_tilt first normalMoving⟩,noEarlier⟩
  · have missesP (v : ℝ) : ¬ClosedContact a (ms P) v := by
      intro contact
      have time := uniqueTime v contact
      have member := contact.2.1
      rw [time] at member
      change z∈(ms P).closedSegment at member
      rw [point] at member
      exact contained member
    exact .inr ⟨contained,ascending_ray_next_cap_or_escape levels complete near far up missesP missesQ⟩

/-- A strict upper bound on the reentry margin certifies escape.
For positive margins this places the support crossing above both
horizontal levels and above the whole original tilted segment. -/
theorem above_to_below_escapes_past_all_mirrors {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K t B : ℝ} {r : Ray}
    (distinct : p≠q) (first : side (ms P) p 0) (second : side (ms Q) q 0)
    (levels : H<K) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, 0≤(q-p)*sideValue p z)
    (boundP : max (ms P).startPoint.2 (ms P).endPoint.2≤B) (boundK : K≤B)
    (onFirst : sideValue p r.origin=0) (above : 0<r.origin.2)
    (hit : ClosedContact r (ms Q) t) (below : (advance r.origin r.direction t).2<0)
    (cutoff : let a := afterHit r (ms Q) t
      B*(a.origin.2+reentryFactor p q*r.origin.2)< -a.origin.2*r.origin.2) :
    EscapesWithReflectingTips ms (afterHit r (ms Q) t) := by
  let a := afterHit r (ms Q) t
  let margin := a.origin.2+reentryFactor p q*r.origin.2
  let u := -a.origin.2*t/margin
  let Y := -a.origin.2*r.origin.2/margin
  rcases above_to_below_reentry distinct first second levels near far complete
    (fun i named _ contact => insideCaps i named _ contact.2.1)
    onFirst above hit below with ⟨_,escape⟩ | ⟨pos,_,_,up,point,noEarlier,decision⟩
  · exact escape
  have clearsUpper : B<Y := (lt_div_iff₀ pos).mpr cutoff
  have missesCap {i : Fin n} {level : ℝ} (line : base (ms i) level)
      (height : level≤B) (v : ℝ) : ¬ClosedContact a (ms i) v := by
    intro contact
    have on := level_at_closed_point line contact.2.1
    have y := congrArg Prod.snd point
    change a.origin.2+v*a.direction.2=level at on
    change a.origin.2+u*a.direction.2=Y at y
    have early : v<u := by
      by_contra! late
      have monotone := mul_le_mul_of_nonneg_right late up.le
      linarith only [on,y,clearsUpper,height,monotone]
    exact noEarlier i v early contact
  rcases decision with contact | ⟨_, ⟨v,contact⟩ | ⟨_,⟨v,contact⟩ | escape⟩⟩
  · have member := contact.1.2.1
    rw [point] at member
    have h := (ObtuseBelowTipMargin.closed_height_bounds member).2.trans boundP
    exact (clearsUpper.not_ge h).elim
  · exact (missesCap near (levels.le.trans boundK) v contact.1).elim
  · exact (missesCap far boundK v contact.1).elim
  · exact escape

/-- A rebound that stays level or falls below the apex escapes,
regardless of how far the two positive horizontal mirrors extend. -/
theorem nonrising_above_to_below_escapes {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K t : ℝ} {r : Ray}
    (distinct : p≠q) (first : side (ms P) p 0) (second : side (ms Q) q 0)
    (levels : H<K) (near : base (ms C) H) (far : base (ms D) K)
    (positive : 0<H) (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (onFirst : sideValue p r.origin=0) (above : 0<r.origin.2)
    (hit : ClosedContact r (ms Q) t) (below : (advance r.origin r.direction t).2<0)
    (falls : (afterHit r (ms Q) t).direction.2≤0) :
    EscapesWithReflectingTips ms (afterHit r (ms Q) t) := by
  let a := afterHit r (ms Q) t
  have misses {m : Mirror} {level : ℝ} (line : base m level) (high : 0<level) (v : ℝ) :
      ¬ClosedContact a m v := by
    intro contact
    have y := level_at_closed_point line contact.2.1
    change a.origin.2+v*a.direction.2=level at y
    exact high.not_ge (y ▸ (show a.origin.2+v*a.direction.2≤0 from
      add_nonpos below.le (mul_nonpos_of_nonneg_of_nonpos contact.1.le falls)))
  have inside (i) (named : i=C ∨ i=D) (v) (contact : ClosedContact a (ms i) v) :
      0≤(q-p)*sideValue p (advance a.origin a.direction v) := by
    rcases named with rfl | rfl
    · exact (misses near positive v contact).elim
    · exact (misses far (positive.trans levels) v contact).elim
  rcases above_to_below_reentry distinct first second levels near far complete inside
    onFirst above hit below with ⟨_,escape⟩ | ⟨_,_,_,rises,_,_,_⟩
  · exact escape
  · exact (falls.not_gt rises).elim

/-- At a right angle the reentry margin for an above-to-below
crossing is negative. If both horizontal mirrors are on the wedge
side of the original tilt, the ray escapes after the second hit. -/
theorem perpendicular_above_to_below_escapes {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K t : ℝ} {r : Ray}
    (distinct : p≠q) (perpendicular : 1+p*q=0)
    (first : side (ms P) p 0) (second : side (ms Q) q 0)
    (levels : H<K) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, 0≤(q-p)*sideValue p z)
    (onFirst : sideValue p r.origin=0) (above : 0<r.origin.2)
    (hit : ClosedContact r (ms Q) t) (below : (advance r.origin r.direction t).2<0) :
    EscapesWithReflectingTips ms (afterHit r (ms Q) t) := by
  have zero : reentryFactor p q=0 := by simp [reentryFactor,perpendicular]
  rcases above_to_below_reentry distinct first second levels near far complete
    (fun i named _ contact => insideCaps i named _ contact.2.1)
    onFirst above hit below with ⟨_,escape⟩ | ⟨positive,_,_,_,_,_,_⟩
  · exact escape
  · rw [zero,zero_mul,add_zero] at positive
    exact (below.not_gt positive).elim

#print axioms above_to_below_reentry
#print axioms above_to_below_escapes_past_all_mirrors
#print axioms nonrising_above_to_below_escapes
#print axioms perpendicular_above_to_below_escapes

end OMA.S_mo_286155.ObtuseMixedTiltReturn
