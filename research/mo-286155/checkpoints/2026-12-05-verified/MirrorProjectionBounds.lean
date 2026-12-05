import ObtuseRightExtentCertificate

namespace OMA.S_mo_286155.MirrorProjectionBounds

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseCornerReduction ObtuseRightExtentCertificate

private theorem advance_twice (o v : Point) (T t : ℝ) :
    advance (advance o v T) v t=advance o v (T+t) := by
  apply Prod.ext <;> dsimp [advance] <;> ring

/-- A projection describes the one possible transverse contact with a
support, using elapsed time in a virtual-source frame. -/
structure Projection (r : Ray) (m : Mirror) (elapsed : ℝ) where
  time : ℝ
  coordinate : ℝ
  lower : ℝ
  upper : ℝ
  contact : ∀ t, ClosedContact r m t ↔ 0<t ∧ elapsed+t=time ∧ coordinate∈Set.Icc lower upper

noncomputable def tiltedTime (q : ℝ) (o v : Point) : ℝ := -sideValue q o / sideValue q v

noncomputable def tiltedProjection {m : Mirror} {q : ℝ} (line : side m q 0)
    (o v : Point) (T : ℝ) (rate : sideValue q v≠0) :
    Projection ⟨advance o v T,v⟩ m T := by
  let r : Ray := ⟨advance o v T,v⟩
  let τ := tiltedTime q o v
  refine ⟨τ,(advance o v τ).2,min m.startPoint.2 m.endPoint.2,max m.startPoint.2 m.endPoint.2,?_⟩
  intro t
  change ClosedContact r m t ↔ _
  have along : advance r.origin r.direction t=advance o v (T+t) := advance_twice o v T t
  have scaled : τ*sideValue q v= -sideValue q o := div_mul_cancel₀ _ rate
  have candidate : sideValue q (advance o v (T+t))=0 ↔ T+t=τ := by
    rw [sideValue_advance]
    constructor
    · intro zero
      apply mul_right_cancel₀ rate
      linarith only [zero,scaled]
    · intro eq
      rw [eq,scaled,add_neg_cancel]
  rw [contact_iff line rfl rfl]
  simp only [RightCandidate,along,candidate]
  constructor
  · rintro ⟨⟨positive,atTime,_⟩,lo,hi⟩
    exact ⟨positive,atTime,atTime ▸ lo,atTime ▸ hi⟩
  · rintro ⟨positive,atTime,lo,hi⟩
    exact ⟨⟨positive,atTime,rate⟩,atTime.symm ▸ lo,atTime.symm ▸ hi⟩

private theorem flat_contact_iff {m : Mirror} {Y : ℝ} (line : base m Y) (r : Ray) (t : ℝ) :
    ClosedContact r m t ↔ 0<t ∧ r.direction.2≠0 ∧ (advance r.origin r.direction t).2=Y ∧
      (advance r.origin r.direction t).1∈Set.Icc (min m.startPoint.1 m.endPoint.1)
        (max m.startPoint.1 m.endPoint.1) := by
  let z := advance r.origin r.direction t
  have rate : m.sideRate r.direction= -r.direction.2*m.tangent.1 := by
    dsimp [Mirror.sideRate,Mirror.tangent]
    rw [line.1,line.2]
    ring
  have tangent : m.tangent.1≠0 := by
    intro zero
    exact m.nondegenerate (Prod.ext (sub_eq_zero.mp zero).symm (line.1.trans line.2.symm))
  have member (atLevel : z.2=Y) :
      z∈m.closedSegment ↔ z.1∈Set.Icc (min m.startPoint.1 m.endPoint.1)
        (max m.startPoint.1 m.endPoint.1) := by
    have coords : z=(z.1,Y) := Prod.ext rfl atLevel
    convert (horizontal_closed line z.1) using 1
    · exact Iff.of_eq (congrArg (fun x => x∈m.closedSegment) coords)
    · exact Set.mem_Icc
  constructor
  · intro hit
    have y := level_at_closed_point line hit.2.1
    have nonzero : r.direction.2≠0 := by
      intro zero
      exact hit.2.2 (by rw [rate,zero,neg_zero,zero_mul])
    exact ⟨hit.1,nonzero,y,(member y).mp hit.2.1⟩
  · rintro ⟨positive,nonzero,y,bounds⟩
    exact ⟨positive,(member y).mpr bounds,by rw [rate]; exact mul_ne_zero (neg_ne_zero.mpr nonzero) tangent⟩

noncomputable def flatTime (Y : ℝ) (o v : Point) : ℝ := (Y-o.2)/v.2

noncomputable def flatProjection {m : Mirror} {Y : ℝ} (line : base m Y)
    (o v : Point) (T : ℝ) (rate : v.2≠0) : Projection ⟨advance o v T,v⟩ m T := by
  let r : Ray := ⟨advance o v T,v⟩
  let τ := flatTime Y o v
  refine ⟨τ,(advance o v τ).1,min m.startPoint.1 m.endPoint.1,max m.startPoint.1 m.endPoint.1,?_⟩
  intro t
  change ClosedContact r m t ↔ _
  have along : advance r.origin r.direction t=advance o v (T+t) := advance_twice o v T t
  have scaled : τ*v.2=Y-o.2 := div_mul_cancel₀ _ rate
  have candidate : (advance o v (T+t)).2=Y ↔ T+t=τ := by
    change o.2+(T+t)*v.2=Y ↔ _
    constructor
    · intro y
      apply mul_right_cancel₀ rate
      linarith only [y,scaled]
    · intro eq
      rw [eq,scaled]
      ring
  rw [flat_contact_iff line,along,candidate]
  constructor
  · rintro ⟨positive,_,atTime,span⟩
    exact ⟨positive,atTime,atTime ▸ span⟩
  · rintro ⟨positive,atTime,span⟩
    exact ⟨positive,rate,atTime,atTime.symm ▸ span⟩

structure Window where
  lower : ℝ
  upper : ℝ

def Window.contains (bound : Window) (value : ℝ) : Prop := value∈Set.Icc bound.lower bound.upper

/-- Estimates on the projection in one actual layout. Interval proofs
can establish the estimates uniformly over any family of layouts. -/
structure Estimate {r : Ray} {m : Mirror} {T : ℝ} (p : Projection r m T) where
  time : Window
  coordinate : Window
  timeFits : time.contains p.time
  coordinateFits : coordinate.contains p.coordinate

/-- A past contact or an out-of-segment projection cannot reflect. The
exact equality test also handles leaving the current mirror. -/
def Estimate.noContact {r : Ray} {m : Mirror} {T : ℝ} {p : Projection r m T}
    (e : Estimate p) (clock : Window) : Prop :=
  p.time=T ∨ e.time.upper≤clock.lower ∨ e.coordinate.upper<p.lower ∨ p.upper<e.coordinate.lower

theorem Estimate.clear {r : Ray} {m : Mirror} {T : ℝ} {p : Projection r m T}
    (e : Estimate p) {clock : Window} (current : clock.contains T) (guard : e.noContact clock) :
    ∀ t, ¬ClosedContact r m t := by
  intro t hit
  obtain ⟨positive,atTime,span⟩ := (p.contact t).mp hit
  rcases guard with same | past | lower | upper
  · linarith only [positive,atTime,same]
  · have order := e.timeFits.2.trans (past.trans current.1)
    linarith only [positive,atTime,order]
  · exact (e.coordinateFits.2.trans_lt lower).not_ge span.1
  · exact (upper.trans_le e.coordinateFits.1).not_ge span.2

/-- Separated time windows and the usual segment bounds certify an
actual first reflection. The contact may be a reflecting endpoint. -/
theorem first_of_estimates {n : ℕ} {ms : Fin n → Mirror} {r : Ray} {T : ℝ}
    (p : ∀ i, Projection r (ms i) T) (estimates : ∀ i, Estimate (p i))
    {clock : Window} (current : clock.contains T) (i : Fin n)
    (ahead : clock.upper<(estimates i).time.lower)
    (onSegment : (p i).lower≤(estimates i).coordinate.lower ∧
      (estimates i).coordinate.upper≤(p i).upper)
    (competitors : ∀ j, i≠j → (estimates j).noContact clock ∨
      (estimates i).time.upper<(estimates j).time.lower) :
    ClosedFirst ms r i ((p i).time-T) := by
  have after : T<(p i).time := current.2.trans_lt (ahead.trans_le (estimates i).timeFits.1)
  have atTime : T+((p i).time-T)=(p i).time := by ring
  have contact := ((p i).contact _).mpr ⟨sub_pos.mpr after,atTime,
    onSegment.1.trans (estimates i).coordinateFits.1,
    (estimates i).coordinateFits.2.trans onSegment.2⟩
  refine ⟨contact,?_⟩
  intro j t before other
  by_cases same : i=j
  · subst j
    exact before.ne (closed_contact_time_unique other contact)
  · rcases competitors j same with absent | later
    · exact (estimates j).clear current absent t other
    · have next := ((estimates i).timeFits.2.trans_lt later).trans_le (estimates j).timeFits.1
      have point := ((p j).contact t).mp other
      linarith only [next,before,point.2.1]

private theorem abs_add_three (a b c : ℝ) : |a+b+c|≤ |a| + |b| + |c| := by
  linarith only [abs_add_le (a+b) c,abs_add_le a b]

/-- Error in a Cartesian contact coordinate after varying its starting
coordinate, velocity component, and absolute arrival time. -/
theorem coordinate_error {o a v w t u eo ev et : ℝ}
    (origin : |a-o|≤eo) (velocity : |w-v|≤ev) (time : |u-t|≤et) :
    |(a+u*w)-(o+t*v)| ≤ eo+ |t| * ev+(|v| + ev)*et := by
  have wBound : |w|≤ |v| + ev := by
    calc
      _ = |(w-v)+v| := by congr 1; ring
      _ ≤ |w-v| + |v| := abs_add_le _ _
      _ ≤ _ := by linarith only [velocity]
  have errNonnegative : 0≤ev := (abs_nonneg _).trans velocity
  calc
    _ = |(a-o)+t*(w-v)+w*(u-t)| := by congr 1; ring
    _ ≤ |a-o| + |t*(w-v)| + |w*(u-t)| := abs_add_three _ _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (add_le_add origin (mul_le_mul_of_nonneg_left velocity (abs_nonneg _)))
        (mul_le_mul wBound time (abs_nonneg _) (add_nonneg (abs_nonneg _) errNonnegative))

/-- Error in the signed value of a tilted support when its slope and
both point coordinates vary. -/
theorem tilted_side_error {p q e s : ℝ} {o a : Point}
    (slope : |q-p|≤s) (x : |a.1-o.1|≤e) (y : |a.2-o.2|≤e) :
    |sideValue q a-sideValue p o|≤(1+ |p| + s)*e+ |o.2| * s := by
  have sNonnegative : 0≤s := (abs_nonneg _).trans slope
  have qBound : |q|≤ |p| + s := by
    calc
      _ = |p+(q-p)| := by congr 1; ring
      _ ≤ |p| + |q-p| := abs_add_le _ _
      _ ≤ _ := by linarith only [slope]
  have first := mul_le_mul qBound y (abs_nonneg _) (add_nonneg (abs_nonneg _) sNonnegative)
  have second := mul_le_mul_of_nonneg_right slope (abs_nonneg o.2)
  calc
    _ = |(a.1-o.1)+ -(q*(a.2-o.2))+ -((q-p)*o.2)| := by
      congr 1
      dsimp [sideValue]
      ring
    _ ≤ |a.1-o.1| + |-(q*(a.2-o.2))| + |-((q-p)*o.2)| := abs_add_three _ _ _
    _ ≤ _ := by
      rw [abs_neg,abs_neg,abs_mul,abs_mul]
      nlinarith only [x,first,second]

private theorem ratio_error_of_difference {n d n' d' en ed : ℝ}
    (floor : 0 < |d| - ed) (num : |n'-n|≤en) (den : |d'-d|≤ed) :
    d'≠0 ∧ |n'/d'-n/d|≤(en+ |n/d| * ed)/(|d| - ed) := by
  have nonzero : d'≠0 := by
    intro zero
    rw [zero,zero_sub,abs_neg] at den
    exact (not_lt_of_ge den) (sub_pos.mp floor)
  have error := contact_ratio_error (n := n) floor num den
  rw [show n+(n'-n)=n' by ring,show d+(d'-d)=d' by ring] at error
  exact ⟨nonzero,error⟩

/-- The interval formula for a tilted contact, with the actual virtual
origin, direction, and support slope allowed to vary independently. -/
theorem tilted_projection_error {p q eo ev s : ℝ} {o a v w : Point}
    (slope : |q-p|≤s)
    (ox : |a.1-o.1|≤eo) (oy : |a.2-o.2|≤eo)
    (vx : |w.1-v.1|≤ev) (vy : |w.2-v.2|≤ev)
    (floor : 0 < |sideValue p v| - ((1+ |p| + s)*ev+ |v.2| * s)) :
    let τ := tiltedTime p o v
    let timeError := ((1+ |p| + s)*eo+ |o.2| * s+
      |τ| * ((1+ |p| + s)*ev+ |v.2| * s))/(|sideValue p v| - ((1+ |p| + s)*ev+ |v.2| * s))
    sideValue q w≠0 ∧ |tiltedTime q a w-τ|≤timeError ∧
      |(a.2+tiltedTime q a w*w.2)-(o.2+τ*v.2)|≤eo+ |τ| * ev+(|v.2| + ev)*timeError := by
  intro τ timeError
  have num : |-sideValue q a-(-sideValue p o)|≤(1+ |p| + s)*eo+ |o.2| * s := by
    rw [show -sideValue q a-(-sideValue p o)= -(sideValue q a-sideValue p o) by ring,abs_neg]
    exact tilted_side_error slope ox oy
  have den := tilted_side_error slope vx vy
  obtain ⟨nonzero,err⟩ := ratio_error_of_difference floor num den
  exact ⟨nonzero,err,coordinate_error oy vy err⟩

/-- The corresponding interval formula for a horizontal contact. -/
theorem flat_projection_error {H K eo ev s : ℝ} {o a v w : Point}
    (level : |K-H|≤s) (ox : |a.1-o.1|≤eo) (oy : |a.2-o.2|≤eo)
    (vx : |w.1-v.1|≤ev) (vy : |w.2-v.2|≤ev) (floor : 0 < |v.2| - ev) :
    let τ := flatTime H o v
    let timeError := (s+eo+ |τ| * ev)/(|v.2| - ev)
    w.2≠0 ∧ |flatTime K a w-τ|≤timeError ∧
      |(a.1+flatTime K a w*w.1)-(o.1+τ*v.1)|≤eo+ |τ| * ev+(|v.1| + ev)*timeError := by
  intro τ timeError
  have num : |(K-a.2)-(H-o.2)|≤s+eo := by
    calc
      _ = |(K-H)+ -(a.2-o.2)| := by congr 1; ring
      _ ≤ |K-H| + |-(a.2-o.2)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; exact add_le_add level oy
  obtain ⟨nonzero,err⟩ := ratio_error_of_difference floor num vy
  exact ⟨nonzero,err,coordinate_error ox vx err⟩

/-- Place the symmetric coordinate errors in the windows used by
the first-hit and final-clearance criteria. -/
def Estimate.ofErrors {r : Ray} {m : Mirror} {T : ℝ} {p : Projection r m T}
    (t et x ex : ℝ) (time : |p.time-t|≤et) (coordinate : |p.coordinate-x|≤ex) : Estimate p := by
  refine ⟨⟨t-et,t+et⟩,⟨x-ex,x+ex⟩,?_,?_⟩
  · obtain ⟨lo,hi⟩ := abs_le.mp time
    exact ⟨by linarith only [lo],by linarith only [hi]⟩
  · obtain ⟨lo,hi⟩ := abs_le.mp coordinate
    exact ⟨by linarith only [lo],by linarith only [hi]⟩

/-- Reflect the virtual source as well as the direction. Its new elapsed
coordinate is the old elapsed time plus the contact time on the current leg. -/
theorem virtual_origin_after_contact {r : Ray} {m : Mirror} {t T : ℝ} {o : Point}
    (virtual : r.origin=advance o r.direction T) (contact : ClosedContact r m t) :
    let next := afterHit r m t
    next.origin=advance (ObtuseTwoGlue.image m o) next.direction (T+t) := by
  intro next
  have point : next.origin=advance o r.direction (T+t) := by
    change advance r.origin r.direction t=_
    rw [virtual,advance_twice]
  calc
    _ = ObtuseTwoGlue.image m next.origin := (ObtuseTwoGlue.image_fixes_closed m _ contact.2.1).symm
    _ = ObtuseTwoGlue.image m (advance o r.direction (T+t)) := congrArg (ObtuseTwoGlue.image m) point
    _ = _ := ObtuseTwoGlue.image_advance m o r.direction (T+t)

/-- The projected contact with the just-departed tilt is at the current
clock time, so it cannot be a second positive-time reflection. -/
theorem tilted_departure_clock {m : Mirror} {q T : ℝ} (line : side m q 0)
    (o v : Point) (rate : sideValue q v≠0) (on : advance o v T∈m.closedSegment) :
    tiltedTime q o v=T := by
  have h := side_at_closed_point line on
  rw [sideValue_advance] at h
  apply mul_right_cancel₀ rate
  have exactTime : (tiltedTime q o v)*sideValue q v= -sideValue q o := div_mul_cancel₀ _ rate
  linarith only [h,exactTime]

/-- The same clock identity holds for departure from a horizontal mirror. -/
theorem flat_departure_clock {m : Mirror} {Y T : ℝ} (line : base m Y)
    (o v : Point) (rate : v.2≠0) (on : advance o v T∈m.closedSegment) : flatTime Y o v=T := by
  have h := level_at_closed_point line on
  change o.2+T*v.2=Y at h
  apply mul_right_cancel₀ rate
  have exactTime : (flatTime Y o v)*v.2=Y-o.2 := div_mul_cancel₀ _ rate
  linarith only [h,exactTime]

/-- A checked prefix followed by a clear departure proves escape. The
same error-window exclusions apply to every mirror on the final flight. -/
theorem escape_of_estimated_tail {n : ℕ} {ms : Fin n → Mirror} {r a : Ray} {T : ℝ}
    {w : List (Fin n)} (path : ClosedFollows ms w r a) (moving : a.direction≠(0,0))
    (p : ∀ i, Projection a (ms i) T) (estimates : ∀ i, Estimate (p i))
    {clock : Window} (current : clock.contains T)
    (clear : ∀ i, (estimates i).noContact clock) : EscapesWithReflectingTips ms r :=
  ⟨w,a,path,moving,fun i => (estimates i).clear current (clear i)⟩

#print axioms tiltedProjection
#print axioms flatProjection
#print axioms escape_of_estimated_tail

#print axioms tilted_projection_error
#print axioms flat_projection_error
#print axioms virtual_origin_after_contact

#print axioms first_of_estimates

end OMA.S_mo_286155.MirrorProjectionBounds
