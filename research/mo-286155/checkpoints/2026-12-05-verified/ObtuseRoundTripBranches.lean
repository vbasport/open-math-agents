import ObtuseRoundTripWindow

namespace OMA.S_mo_286155.ObtuseRoundTripBranches

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseSignedCapRecurrence ObtuseMixedCapClearance ObtuseMixedProjection
open ObtuseRoundTripWindow ObtuseAffineEscapeWindow ObtuseThreeBounceWindow
open ObtuseNearTipEscapeInterval ObtuseHorizontalFrequency ObtuseNearApexEscape
open ObtuseClosedCapTransport ObtuseDirectTipAim ObtuseLowerGapMap
open ObtuseLeftNearLeftEscape ObtuseUnderTipEscapeFan ObtuseUnderTipSecondCapSplit ObtuseUnderTipRightReturn

/-- The difference between the two projected right-tip bounds at
a cap departure is proportional to its left normal-incidence margin. -/
theorem right_tip_return_band_width (p q L u d : ℝ) :
    let v := AcuteCapRates.turn p u (-d)
    (1+p*p)*(L*(q*d+u)-L*(q*v.2-v.1))=2*L*(q-p)*(d-p*u) := by
  let v := AcuteCapRates.turn p u (-d)
  have kick := AcuteCapRates.kick_eq p u (-d)
  have scaled := congrArg (fun x : ℝ => (L*(1+p*q))*x) kick
  dsimp [v,AcuteCapRates.turn]
  nlinarith only [scaled]

/-- The moment band that passes below the right tip on descent and
hits that tip or higher after the left turn is nonempty precisely
on one side of left normal incidence. -/
theorem right_tip_return_band_nonempty {p q L u d : ℝ}
    (ordered : p<q) (tip : 0<L) :
    let v := AcuteCapRates.turn p u (-d)
    (∃ G : ℝ, L*(q*v.2-v.1)≤G ∧ G<L*(q*d+u)) ↔ 0<d-p*u := by
  let v := AcuteCapRates.turn p u (-d)
  have den := AcuteCapRates.denom_pos p
  have scale : 0<2*L*(q-p) := mul_pos (mul_pos (by norm_num) tip) (sub_pos.mpr ordered)
  have relation := right_tip_return_band_width p q L u d
  change (1+p*p)*(L*(q*d+u)-L*(q*v.2-v.1))=2*L*(q-p)*(d-p*u) at relation
  constructor
  · rintro ⟨G,loc,pre⟩
    have width := mul_pos den (sub_pos.mpr (loc.trans_lt pre))
    have product : 0<(2*L*(q-p))*(d-p*u) := relation ▸ width
    exact pos_of_mul_pos_right product scale.le
  · intro normal
    have product : 0<(1+p*p)*(L*(q*d+u)-L*(q*v.2-v.1)) :=
      relation.symm ▸ mul_pos scale normal
    exact ⟨L*(q*v.2-v.1),le_rfl,sub_pos.mp (pos_of_mul_pos_right product den.le)⟩

/-- In the opposite incidence regime, missing below the right tip on
descent forces a second miss after a physical left hit. -/
theorem steep_left_rebound_clears_right {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {p q H t : ℝ} {s : CapState} (ordered : p<q)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (tip : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2) (down : 0<s.velocity.2)
    (steep : s.velocity.2≤p*s.velocity.1)
    (approaches : 0<q*s.velocity.2+s.velocity.1)
    (miss : s.gap<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*s.velocity.2+s.velocity.1))
    (first : ClosedFirst ms (s.ray H) P t) :
    ∀ τ, ¬ClosedContact (afterHit (s.ray H) (ms P) t) (ms Q) τ := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let v := capLeftVelocity p s
  let R := q*v.2-v.1
  let a := afterHit (s.ray H) (ms P) t
  have atLeft := side_at_closed_point left first.1.2.1
  have outDirection : a.direction=v := AcuteCapRates.reflection left s.velocity.1 (-s.velocity.2)
  have outMoment : moment a.origin a.direction= -s.gap := by
    change moment (advance (s.ray H).origin (s.ray H).direction t) (reflected (ms P) (s.ray H).direction)=_
    rw [moment_after_turn left atLeft,moment_on_flight,cap_state_moment s H down.ne']
  have widening : q*s.velocity.2+s.velocity.1≤R := by
    by_contra! opposite
    have positive := mul_pos (AcuteCapRates.denom_pos p)
      (mul_pos tip (sub_pos.mpr opposite))
    have nonpositive := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) tip.le) (sub_nonneg.mpr ordered.le))
      (sub_nonpos.mpr steep)
    have width := right_tip_return_band_width p q L s.velocity.1 s.velocity.2
    change (1+p*p)*(L*(q*s.velocity.2+s.velocity.1)-L*R)=_ at width
    nlinarith only [width,positive,nonpositive]
  have under : s.gap<L*R := miss.trans_le (mul_le_mul_of_nonneg_left widening tip.le)
  have rate : 0<R := approaches.trans_le widening
  intro τ contact
  let z := advance a.origin a.direction τ
  have balance : moment z a.direction= -s.gap := by rw [moment_on_flight,outMoment]
  have onRight : sideValue q z=0 := side_at_closed_point right contact.2.1
  rw [moment_on_support onRight,outDirection] at balance
  have equal : z.2*R=s.gap := by
    change z.2*(v.1-q*v.2)= -s.gap at balance
    dsimp [R]
    linarith only [balance]
  have extent := (ObtuseBelowTipMargin.closed_height_bounds contact.2.1).1
  change L≤z.2 at extent
  exact under.not_ge (equal ▸ mul_le_mul_of_nonneg_right extent rate.le)

/-- In the steep regime the upward left return must next use the
lower mirror if it lands on that span. With the lower span missed,
the far mirror is the remaining contact, and a miss there escapes. -/
theorem after_steep_left_next_horizontal_or_escape {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K t : ℝ} {s : CapState} (ordered : p<q) (levels : H<K)
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (tip : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2) (down : 0<s.velocity.2)
    (steep : s.velocity.2≤p*s.velocity.1) (approaches : 0<q*s.velocity.2+s.velocity.1)
    (miss : s.gap<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*s.velocity.2+s.velocity.1))
    (first : ClosedFirst ms (s.ray H) P t)
    (rises : 0<(afterHit (s.ray H) (ms P) t).direction.2) :
    let r := afterHit (s.ray H) (ms P) t
    (∃ u, ClosedFirst ms r C u) ∨
      (HorizontalMiss (ms C) H r ∧
       ((∃ u, ClosedFirst ms r D u) ∨ EscapesWithReflectingTips ms r)) := by
  let r := afterHit (s.ray H) (ms P) t
  have clearLeft (u : ℝ) : ¬ClosedContact r (ms P) u :=
    ObtuseProjectionTrimming.no_contact_from_own_segment first.1.2.1
  have clearRight := steep_left_rebound_clears_right ordered left right tip down
    steep approaches miss first
  by_cases lowerHit : ∃ u, ClosedContact r (ms C) u
  · obtain ⟨u,contact⟩ := lowerHit
    refine .inl ⟨u,contact,fun j τ earlier candidate => ?_⟩
    rcases complete j with rfl | rfl | rfl | rfl
    · exact clearLeft τ candidate
    · exact clearRight τ candidate
    · exact earlier.ne (closed_contact_time_unique candidate contact)
    · have low := level_at_closed_point near contact.2.1
      have high := level_at_closed_point far candidate.2.1
      change r.origin.2+u*r.direction.2=H at low
      change r.origin.2+τ*r.direction.2=K at high
      linarith only [low,high,levels,mul_lt_mul_of_pos_right earlier rises]
  · have clearNear (u : ℝ) : ¬ClosedContact r (ms C) u := fun hit => lowerHit ⟨u,hit⟩
    refine .inr ⟨(horizontal_miss_iff near).mpr clearNear,?_⟩
    by_cases farHit : ∃ u, ClosedContact r (ms D) u
    · obtain ⟨u,contact⟩ := farHit
      refine .inl ⟨u,contact,fun j τ earlier candidate => ?_⟩
      rcases complete j with rfl | rfl | rfl | rfl
      · exact clearLeft τ candidate
      · exact clearRight τ candidate
      · exact clearNear τ candidate
      · exact earlier.ne (closed_contact_time_unique candidate contact)
    · refine .inr ⟨[],r,.nil _,fun zero => rises.ne' (congrArg Prod.snd zero),?_⟩
      intro j τ contact
      rcases complete j with rfl | rfl | rfl | rfl
      · exact clearLeft τ contact
      · exact clearRight τ contact
      · exact clearNear τ contact
      · exact farHit ⟨τ,contact⟩

/-- After the five-reflection prefix, the direct two-tilt escape
tests clip the launch interval using their exact affine bounds. -/
noncomputable def roundTripTwoTiltEscapeWindow {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (source : Point) (p q H : ℝ) (rising : Bool) : OpenSlopeWindow :=
  (initialRoundTripWindow ms P Q C source p q H).forTests
    (twoTiltEndingTests ms P Q p q H (secondTripState source p q H) rising)

theorem round_trip_two_tilt_escape_window_sound {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K α : ℝ} (rising : Bool)
    (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (ends : rising=true → max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
      max (ms D).startPoint.1 (ms D).endPoint.1≤q*K)
    (inside : (roundTripTwoTiltEscapeWindow ms P Q C source p q H rising).Contains α) :
    EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H) := by
  let s := secondTripState source p q H
  have sAffine := second_trip_state_affine source p q H
  obtain ⟨walk,finish⟩ := (OpenSlopeWindow.forTests_contains _
    (twoTiltEndingTests ms P Q p q H s rising)
    (fun _ member => two_tilt_ending_test_affine sAffine rising member) α).mp inside
  have physical := initial_round_trip_window_sound ms P Q C D positive ordered levels
    complete left right near far below sourceLeft sourceRight walk
  obtain ⟨ε,room,escape⟩ := two_tilt_ending_holds_near ms P Q C D positive ordered levels
    complete left right near far s sAffine rising ends finish
  exact ObtuseCapTipHandoff.prepend_closed_prefix physical
    (rescale_tip_escape (sub_pos.mpr below) (escape α (by simpa using room)))

/-- The scaled change of the normal-incidence margin along the
launch chart after the initial round trip. -/
theorem second_trip_normal_margin_change (p q a b : ℝ) :
    let w := rightReturnVelocity p q
    (1+p*p)*(1+q*q)*(((w b).2-p*(w b).1)-((w a).2-p*(w a).1))=
      (p*(p*p-3)*(q*q-1)+2*q*(1-3*p*p))*(b-a) := by
  dsimp [rightReturnVelocity,returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
  field_simp [(AcuteCapRates.denom_pos p).ne', (AcuteCapRates.denom_pos q).ne']; ring

/-- In this tilt range, the direct right-tip band can only close,
never reopen, as the launch is aimed farther to the left. -/
theorem second_trip_normal_margin_strictAnti {p q : ℝ}
    (left : p≤ -5/4) (right : 1≤q) (rightLimit : q≤3) :
    StrictAnti (fun α => (rightReturnVelocity p q α).2-p*(rightReturnVelocity p q α).1) := by
  intro a b ordered
  have cube := mul_nonneg (sq_nonneg (p+1)) (show 0≤2-p by linarith only [left])
  have leftFactor : p*(p*p-3)≤2 := by nlinarith only [cube]
  have qPositive : 0<q := by linarith only [right]
  have rightFactor : 0≤q*q-1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr right) (show 0≤q+1 by linarith only [right])]
  have first := mul_le_mul_of_nonneg_right leftFactor rightFactor
  have maxSquare := mul_le_mul_of_nonneg_right rightLimit qPositive.le
  have leftSquare : (5/4:ℝ)^2≤(-p)^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith only [left])).mpr (by linarith only [left])
  have second := mul_le_mul_of_nonneg_left
    (show 1-3*p*p≤(-59/16:ℝ) by nlinarith only [leftSquare])
    (show 0≤2*q by linarith only [right])
  have coefficient : p*(p*p-3)*(q*q-1)+2*q*(1-3*p*p)<0 := by
    nlinarith only [first,maxSquare,second,qPositive]
  have negative := mul_neg_of_neg_of_pos coefficient (sub_pos.mpr ordered)
  have product := second_trip_normal_margin_change p q a b
  have scale : 0<(1+p*p)*(1+q*q) :=
    mul_pos (AcuteCapRates.denom_pos p) (AcuteCapRates.denom_pos q)
  exact sub_neg.mp (neg_of_mul_neg_right (product.symm ▸ negative) scale.le)

/-- A layout using the direct two-tilt continuation after the
initial five-reflection itinerary. -/
noncomputable def twoTiltContinuationScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨((8639/2500),(-53/25)),((-6357/1250),(78/25)),by intro h; norm_num at h⟩
  | 1 => ⟨((6021/10000),(27/100)),((30551/2500),(137/25)),by intro h; norm_num at h⟩
  | 2 => ⟨((-7/5),1),((189/100),1),by intro h; norm_num at h⟩
  | _ => ⟨((-5264/625),(112/25)),((23701/2500),(112/25)),by intro h; norm_num at h⟩

private theorem val_zero : (0 : Fin 4).val=0 := rfl
private theorem val_one : (1 : Fin 4).val=1 := rfl
private theorem val_two : (2 : Fin 4).val=2 := rfl
private theorem val_three : (3 : Fin 4).val=3 := rfl

private theorem four_complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have bound := i.isLt
  have choices : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases choices with eq | eq | eq | eq
  · exact .inl (Fin.ext eq)
  · exact .inr (.inl (Fin.ext eq))
  · exact .inr (.inr (.inl (Fin.ext eq)))
  · exact .inr (.inr (.inr (Fin.ext eq)))

noncomputable def twoTiltContinuationSource : Point := (57/50,43/50)

set_option maxHeartbeats 1200000 in
theorem two_tilt_continuation_exact_window :
    roundTripTwoTiltEscapeWindow twoTiltContinuationScene 0 1 2 twoTiltContinuationSource
      (-163/100) (223/100) 1 true =
      ⟨60747844499579/84583599256700,788228239/1080298800⟩ := by
  norm_num [roundTripTwoTiltEscapeWindow,initialRoundTripWindow,OpenSlopeWindow.forTests,
    OpenSlopeWindow.clip,capAimWindow,roundTripTests,twoTiltEndingTests,capExitTests,capExitVelocity,
    secondTripState,secondCapGap,capCoordinate,gapAtApex,rightReturnVelocity,rightApproach,
    returnVelocity,sideValue,AcuteCapRates.turn,AcuteCapRates.kick,
    twoTiltContinuationSource,twoTiltContinuationScene,val_zero,val_one,val_two,min_def,max_def]

theorem two_tilt_continuation_escape_interval {α : ℝ} (lo : (18/25:ℝ)≤α) (hi : α≤29/40) :
    EscapesWithReflectingTips twoTiltContinuationScene
      (capAim twoTiltContinuationSource (capCoordinate twoTiltContinuationSource 1 α) 1) := by
  apply round_trip_two_tilt_escape_window_sound twoTiltContinuationScene 0 1 2 3 true
    (p:= -163/100) (q:=223/100) (K:=112/25)
    (by norm_num) (by norm_num) (by norm_num) four_complete
  case inside =>
    have contains : (⟨60747844499579/84583599256700,788228239/1080298800⟩ : OpenSlopeWindow).Contains α :=
      ⟨(show (60747844499579/84583599256700:ℝ)<18/25 by norm_num).trans_le lo,
        hi.trans_lt (show (29/40:ℝ)<788228239/1080298800 by norm_num)⟩
    exact (congrArg (fun w => w.Contains α) two_tilt_continuation_exact_window).mpr contains
  all_goals norm_num [twoTiltContinuationSource,twoTiltContinuationScene,val_zero,val_one,val_two,val_three,
    base,side,sideValue,max_def]

#print axioms right_tip_return_band_width
#print axioms right_tip_return_band_nonempty
#print axioms steep_left_rebound_clears_right
#print axioms after_steep_left_next_horizontal_or_escape
#print axioms round_trip_two_tilt_escape_window_sound
#print axioms second_trip_normal_margin_change
#print axioms second_trip_normal_margin_strictAnti
#print axioms two_tilt_continuation_exact_window
#print axioms two_tilt_continuation_escape_interval

end OMA.S_mo_286155.ObtuseRoundTripBranches
