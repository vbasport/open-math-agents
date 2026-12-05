import ObtuseInitialTwoTiltWindow

namespace OMA.S_mo_286155.ObtuseRoundTripWindow

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions
open ObtuseMixedProjection ObtuseFullCapInterval ObtuseNearTipEscapeInterval
open ObtuseNearApexEscape ObtuseHorizontalFrequency MirrorEndpointPerturbation
open ObtuseThreeBounceWindow ObtuseUnderTipRightReturn
open ObtuseSignedCapRecurrence ObtuseAffineEscapeWindow
open ObtuseMixedCapRecurrence ObtuseMixedCapClearance ObtuseUnderTipSecondCapSplit

/-- The five-reflection itinerary starts on the lower mirror.
Its remaining four legs have an affine interval of admissible slopes. -/
noncomputable def initialRoundTripWindow {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (source : Point) (p q H : ℝ) : OpenSlopeWindow :=
  (capAimWindow (ms C) source p q H).forTests (roundTripTests ms P Q C source p q H)

theorem round_trip_window_contains {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {source : Point} {p q H α : ℝ} (below : source.2<H) :
    (initialRoundTripWindow ms P Q C source p q H).Contains α ↔
      (max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H α ∧
       capCoordinate source H α<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1)) ∧
      ∀ f∈roundTripTests ms P Q C source p q H, 0<f α := by
  rw [initialRoundTripWindow,OpenSlopeWindow.forTests_contains _
    _ (fun _ member => each_round_trip_test_affine member),cap_aim_window_contains below]

/-- The interval is sound in the physical source scale, including the
first lower hit. The signed state gives the exact final departure. -/
theorem initial_round_trip_window_sound {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K α : ℝ}
    (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (inside : (initialRoundTripWindow ms P Q C source p q H).Contains α) :
    ClosedFollows ms [C,P,C,Q,C] (capAim source (capCoordinate source H α) H)
      (rescale (H-source.2) ((secondTripState source p q H α).ray H)) := by
  obtain ⟨⟨lo,hi⟩,strict⟩ := (round_trip_window_contains below).mp inside
  let X := capCoordinate source H α
  have onCap : (X,H)∈(ms C).closedSegment :=
    (ObtuseCornerReduction.horizontal_closed near X).mpr
      ⟨(le_max_right _ _).trans lo.le,hi.le.trans (min_le_right _ _)⟩
  have first := cap_aim_first ms P Q C D complete left right near far below levels sourceLeft sourceRight
    ((le_max_left _ _).trans_lt lo) (hi.trans_le (min_le_left _ _)) onCap
  obtain ⟨ε,room,tail⟩ := round_trip_with_signed_state ms P Q C D positive ordered levels
    complete left right near far strict
  have physical := rescale_tip_follows (sub_pos.mpr below) (tail α (by simpa using room))
  have same : rescale (H-source.2) ⟨(X,H),(-α,-1)⟩=departure source X H := by
    dsimp [rescale,departure,X,capCoordinate]
    congr 1
    apply Prod.ext <;> dsimp <;> ring
  change ClosedFollows ms [P,C,Q,C] (rescale (H-source.2) ⟨(X,H),(-α,-1)⟩) _ at physical
  rw [same] at physical
  exact append_itinerary (departure_after_cap near first) physical

/-- A finite collection of affine inequalities opens to the right
if every zero margin is increasing. -/
theorem affine_tests_open_right (tests : List (ℝ → ℝ)) {a : ℝ}
    (affine : ∀ f∈tests, ∀ α, f α=f 0+(f 1-f 0)*α)
    (atEdge : ∀ f∈tests, 0<f a ∨ (f a=0 ∧ 0<f 1-f 0)) :
    ∃ ε>0, ∀ α, a<α → α<a+ε → ∀ f∈tests, 0<f α := by
  induction tests with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons f rest ih =>
    have fAffine := affine f (by simp)
    have head : ∃ ε>0, ∀ α, a<α → α<a+ε → 0<f α := by
      rcases atEdge f (by simp) with strict | ⟨zero,increases⟩
      · obtain ⟨ε,positive,hold⟩ := affine_positive (fAffine a ▸ strict)
        refine ⟨ε,positive,fun α above before => (fAffine α).symm ▸ hold α ?_⟩
        rw [abs_of_pos (sub_pos.mpr above)]
        linarith only [before]
      · refine ⟨1,zero_lt_one,fun α above _ => ?_⟩
        have growth := mul_pos increases (sub_pos.mpr above)
        nlinarith only [fAffine a,fAffine α,zero,growth]
    obtain ⟨ε,headPos,headNear⟩ := head
    obtain ⟨η,tailPos,tailNear⟩ :=
      ih (fun g mem => affine g (List.mem_cons_of_mem _ mem))
        (fun g mem => atEdge g (List.mem_cons_of_mem _ mem))
    refine ⟨min ε η,lt_min headPos tailPos,fun α above before g member => ?_⟩
    rcases List.mem_cons.mp member with rfl | inTail
    · exact headNear α above (before.trans_le (add_le_add_right (min_le_left _ _) _))
    · exact tailNear α above (before.trans_le (add_le_add_right (min_le_right _ _) _)) g inTail

/-- At the dividing aim the first right-tip clearance is an equality.
If the other return margins are already favorable, an open interval
of steeper launches follows the full five-reflection path. -/
theorem initial_round_trip_to_right_of_dividing_aim {n : ℕ}
    {ms : Fin n → Mirror} {P Q C : Fin n} {source : Point} {p q H a : ℝ}
    (below : source.2<H)
    (low : max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a)
    (high : capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (early : min (ms Q).startPoint.2 (ms Q).endPoint.2<2*H-source.2)
    (tie : gapAtApex (capCoordinate source H a) H a=
      min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-a))
    (other : ∀ f∈roundTripTests ms P Q C source p q H,
      f=(fun α => min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-α)-
        gapAtApex (capCoordinate source H α) H α) ∨ 0<f a) :
    ∃ ε>0, ∀ α, a<α → α<a+ε →
      (initialRoundTripWindow ms P Q C source p q H).Contains α := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let gate := fun α => L*(q-α)-gapAtApex (capCoordinate source H α) H α
  let tests := roundTripTests ms P Q C source p q H
  have gateRate : gate 1-gate 0=2*H-source.2-L := by
    dsimp [gate,capCoordinate,gapAtApex]
    ring
  have atEdge (f : ℝ → ℝ) (member : f∈tests) : 0<f a ∨ (f a=0 ∧ 0<f 1-f 0) := by
    rcases other f member with same | strict
    · change f=gate at same
      rw [same,gateRate]
      exact .inr ⟨sub_eq_zero.mpr tie.symm,sub_pos.mpr early⟩
    · exact .inl strict
  obtain ⟨ε,room,testsHold⟩ := affine_tests_open_right tests
    (fun _ member => each_round_trip_test_affine member) atEdge
  let leftEdge := max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)
  let η := (capCoordinate source H a-leftEdge)/(H-source.2)
  have d : 0<H-source.2 := sub_pos.mpr below
  have ηpos : 0<η := div_pos (sub_pos.mpr low) d
  refine ⟨min ε η,lt_min room ηpos,fun α above before => ?_⟩
  apply (round_trip_window_contains below).mpr
  have permissible := before.trans_le (add_le_add_right (min_le_right ε η) a)
  have lower := (lt_div_iff₀ d).mp (show α-a<η by linarith only [permissible])
  have changeAim := mul_pos (sub_pos.mpr above) d
  change (α-a)*(H-source.2)<capCoordinate source H a-leftEdge at lower
  dsimp only [capCoordinate] at lower high ⊢
  exact ⟨⟨by linarith only [lower],by linarith only [high,changeAim]⟩,
    testsHold α above (before.trans_le (add_le_add_right (min_le_left ε η) a))⟩

/-- After the initial round trip, mixed lower returns and a final
left reflection can be checked on one clipped interval. -/
noncomputable def roundTripLeftEscapeWindow {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (source : Point) (p q H K sign : ℝ) (turns : List TiltReturn)
    (falling toRight above : Bool) : OpenSlopeWindow :=
  let start := secondTripState source p q H
  let after := fun α => mixedReturns p q H turns (start α)
  ((initialRoundTripWindow ms P Q C source p q H).forTests
    (mixedReturnTests ms P Q C p q H turns start)).forTests
    (oneTiltEndingTestsWithClearance ms P Q C D p q H K sign after falling toRight above)

theorem round_trip_left_escape_window_sound {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K α sign : ℝ} (turns : List TiltReturn) (falling toRight above : Bool)
    (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (inside : (roundTripLeftEscapeWindow ms P Q C D source p q H K sign turns falling toRight above).Contains α) :
    EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H) := by
  let s := secondTripState source p q H
  let after := fun β => mixedReturns p q H turns (s β)
  have sAffine := second_trip_state_affine source p q H
  have afterAffine := mixed_returns_affine p q H turns sAffine
  obtain ⟨throughMixed,finish⟩ := (OpenSlopeWindow.forTests_contains _
    (oneTiltEndingTestsWithClearance ms P Q C D p q H K sign after falling toRight above)
    (fun _ member => one_tilt_ending_test_affine afterAffine falling toRight above false member) α).mp inside
  obtain ⟨start,steps⟩ := (OpenSlopeWindow.forTests_contains _
    (mixedReturnTests ms P Q C p q H turns s)
    (fun _ member => every_mixed_return_test_affine turns sAffine member) α).mp throughMixed
  obtain ⟨⟨lo,hi⟩,trip⟩ := (round_trip_window_contains below).mp start
  obtain ⟨ε,room,escape⟩ := open_escape_with_clearance_ending ms P Q C D positive ordered levels
    complete left right near far below sourceLeft sourceRight lo hi turns trip steps
    (.inl ⟨sign,falling,toRight,above,finish⟩)
  exact escape α (by simpa using room)

/-- A sample from the layouts where the right tilt is missed on the
upward leg after the first left turn. -/
noncomputable def delayedSampleScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨((2618/625),(-56/25)),((-3366/625),(72/25)),by intro h; norm_num at h⟩
  | 1 => ⟨((2873/10000),(17/100)),((46137/5000),(273/50)),by intro h; norm_num at h⟩
  | 2 => ⟨((-169/100),1),((7/5),1),by intro h; norm_num at h⟩
  | _ => ⟨((-47301/5000),(223/50)),((35137/5000),(223/50)),by intro h; norm_num at h⟩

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

noncomputable def delayedSampleSource : Point := (17/20,23/25)

theorem delayed_sample_round_trip_window :
    initialRoundTripWindow delayedSampleScene 0 1 2 delayedSampleSource (-187/100) (169/100) 1 =
      ⟨5627/9100,85/108⟩ := by
  norm_num [initialRoundTripWindow,OpenSlopeWindow.forTests,OpenSlopeWindow.clip,capAimWindow,
    roundTripTests,capCoordinate,gapAtApex,rightReturnVelocity,rightApproach,returnVelocity,
    sideValue,AcuteCapRates.turn,AcuteCapRates.kick,delayedSampleSource,delayedSampleScene,
    val_zero,val_one,val_two,min_def,max_def]

set_option maxHeartbeats 1200000 in
theorem delayed_sample_escape_window :
    roundTripLeftEscapeWindow delayedSampleScene 0 1 2 3 delayedSampleSource (-187/100) (169/100)
      1 (223/50) (-1) [.leftFromInside true false] false true false =
      ⟨2799111587516649867/4328631726991793300,145550331317872132429123/198317748848023402228500⟩ := by
  unfold roundTripLeftEscapeWindow
  rw [delayed_sample_round_trip_window]
  norm_num [OpenSlopeWindow.forTests,OpenSlopeWindow.clip,mixedReturnTests,returnStepTests,
    leftReturnTestsWithInterior,oneTiltEndingTestsWithClearance,oneTiltEndingTestsWithInterior,
    mixedReturns,TiltReturn.slope,CapState.reflect,secondTripState,secondCapGap,capLeftVelocity,
    capCoordinate,gapAtApex,rightReturnVelocity,returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick,
    delayedSampleSource,delayedSampleScene,val_zero,val_one,val_two,val_three,min_def,max_def]

theorem delayed_sample_escape_interval {α : ℝ} (lo : (13/20:ℝ)≤α) (hi : α≤7/10) :
    EscapesWithReflectingTips delayedSampleScene
      (capAim delayedSampleSource (capCoordinate delayedSampleSource 1 α) 1) := by
  apply round_trip_left_escape_window_sound delayedSampleScene 0 1 2 3
    (p:= -187/100) (q:=169/100) (K:=223/50) (sign:= -1) [.leftFromInside true false] false true false
    (by norm_num) (by norm_num) (by norm_num) four_complete
  case inside =>
    let lo' : ℝ := 2799111587516649867/4328631726991793300
    let hi' : ℝ := 145550331317872132429123/198317748848023402228500
    have contains : (⟨lo',hi'⟩ : OpenSlopeWindow).Contains α :=
      ⟨(show lo'<13/20 by norm_num [lo']).trans_le lo,
        hi.trans_lt (show (7/10:ℝ)<hi' by norm_num [hi'])⟩
    exact (congrArg (fun w => w.Contains α) delayed_sample_escape_window).mpr contains
  all_goals norm_num [delayedSampleScene,delayedSampleSource,val_zero,val_one,val_two,val_three,side,base,sideValue]

#print axioms round_trip_window_contains
#print axioms initial_round_trip_window_sound
#print axioms affine_tests_open_right
#print axioms initial_round_trip_to_right_of_dividing_aim
#print axioms round_trip_left_escape_window_sound
#print axioms delayed_sample_round_trip_window
#print axioms delayed_sample_escape_window
#print axioms delayed_sample_escape_interval

end OMA.S_mo_286155.ObtuseRoundTripWindow
