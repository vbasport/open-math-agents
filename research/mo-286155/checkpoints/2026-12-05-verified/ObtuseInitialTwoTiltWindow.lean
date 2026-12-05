import ObtuseClosedCapTransport

namespace OMA.S_mo_286155.ObtuseInitialTwoTiltWindow

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseMixedProjection ObtuseFullCapInterval ObtuseNearTipEscapeInterval
open ObtuseThreeBounceWindow ObtuseUnderTipEscapeFan ObtuseMixedCapClearance
open ObtuseLeftFarEscapeWindow ObtuseAffineEscapeWindow ObtuseSignedCapRecurrence
open MirrorEndpointPerturbation

/-- Clip the cap launch interval by the exact first left and then
right contacts and by the chosen direction of the final escape. -/
noncomputable def initialTwoTiltWindow {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (source : Point) (p q H : ℝ) (rising : Bool) : OpenSlopeWindow :=
  (capAimWindow (ms C) source p q H).forTests
    (twoTiltEndingTests ms P Q p q H (initialCapState source H) rising)

theorem escape_of_initial_two_tilt_window {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K α : ℝ} (rising : Bool)
    (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (ends : rising=true → max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
      max (ms D).startPoint.1 (ms D).endPoint.1≤q*K)
    (inWindow : (initialTwoTiltWindow ms P Q C source p q H rising).Contains α) :
    EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H) := by
  let s := initialCapState source H
  have affine := initial_cap_state_affine source H
  obtain ⟨atCap,margins⟩ := (OpenSlopeWindow.forTests_contains _
    (twoTiltEndingTests ms P Q p q H s rising)
    (fun _ member => two_tilt_ending_test_affine affine rising member) α).mp inWindow
  obtain ⟨lo,hi⟩ := (cap_aim_window_contains below).mp atCap
  let X := capCoordinate source H α
  have onCap : (X,H)∈(ms C).closedSegment :=
    (ObtuseCornerReduction.horizontal_closed near X).mpr
      ⟨(le_max_right _ _).trans lo.le,hi.le.trans (min_le_right _ _)⟩
  have first := cap_aim_first ms P Q C D complete left right near far below levels sourceLeft sourceRight
    ((le_max_left _ _).trans_lt lo) (hi.trans_le (min_le_left _ _)) onCap
  obtain ⟨ε,room,escapes⟩ := two_tilt_ending_holds_near ms P Q C D positive ordered levels complete
    left right near far s affine rising ends margins
  have normalized := escapes α (by simpa using room)
  change EscapesWithReflectingTips ms ((initialCapState source H α).ray H) at normalized
  rw [initial_cap_state_ray] at normalized
  exact escape_through_cap_of_normalized_departure near below first normalized

/-- At the right lower-tip aim the comparison with that same tip
after a left reflection is governed by the normal-incidence slope. -/
theorem right_approach_change (p q α : ℝ) :
    (1+p*p)*(rightApproach p q α-(q-α))=2*(p-q)*(1+p*α) := by
  have kick := AcuteCapRates.kick_eq p (-α) (-1)
  have scaled := congrArg (fun z : ℝ => (1+p*q)*z) kick
  dsimp [rightApproach,sideValue,returnVelocity,AcuteCapRates.turn]
  nlinarith only [scaled]

theorem right_tip_landing_margin_at_tie {p q α L G : ℝ}
    (ordered : p<q) (tipAbove : 0<L) (tie : G=L*(q-α)) :
    L*rightApproach p q α<G ↔ 0<1+p*α := by
  have eq := right_approach_change p q α
  have positive : 0<1+p*p := AcuteCapRates.denom_pos p
  have negative : p-q<0 := sub_neg.mpr ordered
  rw [tie,mul_lt_mul_iff_of_pos_left tipAbove]
  constructor
  · intro smaller
    by_contra! nonpositive
    have leftNeg := mul_neg_of_pos_of_neg positive (sub_neg.mpr smaller)
    have rightNonnegative := mul_nonneg_of_nonpos_of_nonpos
      (show 2*(p-q)≤0 by linarith only [negative]) nonpositive
    linarith only [eq,leftNeg,rightNonnegative]
  · intro upward
    by_contra! no
    have leftNonnegative := mul_nonneg positive.le (sub_nonneg.mpr no)
    have rightNegative := mul_neg_of_neg_of_pos
      (show 2*(p-q)<0 by linarith only [negative]) upward
    linarith only [eq,leftNonnegative,rightNegative]

/-- On the steeper side of normal incidence at the left mirror,
there is a one-sided interval where both crossings pass below the
lower right tip. The equality case is excluded because the tip reflects. -/
theorem both_right_crossings_below_tip_near {source : Point} {p q H L a : ℝ}
    (ordered : p<q) (tipAbove : 0<L) (earlyTip : L<2*H-source.2)
    (tie : gapAtApex (capCoordinate source H a) H a=L*(q-a))
    (steeper : 1+p*a<0) :
    ∃ ε>0, ∀ α, a<α → α<a+ε →
      gapAtApex (capCoordinate source H α) H α<L*(q-α) ∧
      gapAtApex (capCoordinate source H α) H α<L*rightApproach p q α := by
  let margin := fun α => L*rightApproach p q α-gapAtApex (capCoordinate source H α) H α
  have wider : q-a<rightApproach p q a := by
    by_contra! wrong
    have sign := mul_nonpos_of_nonneg_of_nonpos (AcuteCapRates.denom_pos p).le (sub_nonpos.mpr wrong)
    have plus := mul_pos_of_neg_of_neg (show 2*(p-q)<0 by linarith only [ordered]) steeper
    linarith only [right_approach_change p q a,sign,plus]
  have positive : 0<margin a := by
    dsimp only [margin]
    rw [tie]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left wider tipAbove)
  have affine (α : ℝ) : margin α=margin 0+(margin 1-margin 0)*α := by
    dsimp [margin,capCoordinate,gapAtApex,rightApproach,returnVelocity,sideValue,
      AcuteCapRates.turn,AcuteCapRates.kick]
    simp only [div_eq_mul_inv]
    ring
  have near : HoldsNear a (fun α => 0<margin α) :=
    (affine_positive (affine a ▸ positive)).imp (fun α good => (affine α).symm ▸ good)
  obtain ⟨ε,room,neighborhood⟩ := near
  refine ⟨ε,room,fun α greater bound => ⟨?_,?_⟩⟩
  · have diff := mul_pos (sub_pos.mpr earlyTip) (sub_pos.mpr greater)
    dsimp [capCoordinate,gapAtApex] at tie ⊢
    nlinarith only [tie,diff]
  · apply sub_pos.mp (neighborhood α ?_)
    rw [abs_of_pos (sub_pos.mpr greater)]
    linarith only [bound]

/-- The narrow-angle example whose near-edge trajectory has 309
reflections in the rational survey. -/
noncomputable def longSampleScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨((5247/2500),(-99/100)),((-1749/250),(33/10)),by intro h; norm_num at h⟩
  | 1 => ⟨((504/625),(8/25)),((378/25),6),by intro h; norm_num at h⟩
  | 2 => ⟨((-181/100),1),((217/100),1),by intro h; norm_num at h⟩
  | _ => ⟨((-293/25),5),((1209/100),5),by intro h; norm_num at h⟩

private theorem val_zero : (0 : Fin 4).val=0 := rfl
private theorem val_one : (1 : Fin 4).val=1 := rfl
private theorem val_two : (2 : Fin 4).val=2 := rfl
private theorem val_three : (3 : Fin 4).val=3 := rfl

private theorem four_complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have bound := i.isLt
  have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases cases with eq | eq | eq | eq
  · exact .inl (Fin.ext eq)
  · exact .inr (.inl (Fin.ext eq))
  · exact .inr (.inr (.inl (Fin.ext eq)))
  · exact .inr (.inr (.inr (Fin.ext eq)))

noncomputable def longSampleSource : Point := (28/25,41/50)

/-- The complete strict launch interval for the descending short
route in this layout. -/
theorem long_sample_exact_window :
    initialTwoTiltWindow longSampleScene 0 1 2 longSampleSource (-53/25) (63/25) 1 false =
      ⟨392/1075,1833064/4304975⟩ := by
  norm_num [initialTwoTiltWindow, OpenSlopeWindow.forTests,capAimWindow, OpenSlopeWindow.clip,
    twoTiltEndingTests,capExitTests,capExitVelocity,initialCapState,capCoordinate,gapAtApex,
    AcuteCapRates.turn,AcuteCapRates.kick,sideValue,longSampleScene,longSampleSource,
    val_zero,val_one,val_two,min_def,max_def]

theorem long_sample_escape_interval {α : ℝ}
    (lo : (392/1075:ℝ)<α) (hi : α<(1833064/4304975:ℝ)) :
    EscapesWithReflectingTips longSampleScene
      (capAim longSampleSource (capCoordinate longSampleSource 1 α) 1) := by
  apply escape_of_initial_two_tilt_window longSampleScene 0 1 2 3 false
    (p:= -53/25) (q:=63/25) (K:=5) (by norm_num) (by norm_num) (by norm_num) four_complete
  case inWindow =>
    have inside : (⟨392/1075,1833064/4304975⟩ : OpenSlopeWindow).Contains α := ⟨lo,hi⟩
    exact (congrArg (fun w => w.Contains α) long_sample_exact_window).mpr inside
  all_goals norm_num [longSampleScene,longSampleSource,val_zero,val_one,val_two,val_three,side,base,sideValue]

private theorem affine_positive_on_closed_interval {f : ℝ → ℝ} {a l h : ℝ}
    (affine : ∀ u, f u=f 0+(f 1-f 0)*u) (lo : l≤a) (hi : a≤h)
    (left : 0<f l) (right : 0<f h) : 0<f a := by
  by_cases increasing : 0≤f 1-f 0
  · have nonnegative := mul_nonneg increasing (sub_nonneg.mpr lo)
    nlinarith only [affine l,affine a,left,nonnegative]
  · have nonnegative := mul_nonneg_of_nonpos_of_nonpos
      (le_of_not_ge increasing) (sub_nonpos.mpr hi)
    nlinarith only [affine h,affine a,right,nonnegative]

/-- The same interval works under simultaneous changes to the source
and the endpoints on these supporting lines. The far segment may
have any endpoints on its horizontal support. -/
theorem long_sample_perturbation_box {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {K α : ℝ}
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-53/25) 0) (right : side (ms Q) (63/25) 0)
    (near : base (ms C) 1) (far : base (ms D) K) (levels : 1<K)
    (sourceX : source.1∈Set.Icc (1119/1000:ℝ) (1121/1000))
    (sourceY : source.2∈Set.Icc (818/1000:ℝ) (822/1000))
    (leftLow : min (ms P).startPoint.2 (ms P).endPoint.2≤ -98/100)
    (leftHigh : 0≤max (ms P).startPoint.2 (ms P).endPoint.2)
    (rightLow : min (ms Q).startPoint.2 (ms Q).endPoint.2∈Set.Icc (318/1000:ℝ) (322/1000))
    (rightHigh : 1≤max (ms Q).startPoint.2 (ms Q).endPoint.2)
    (lowerLeft : min (ms C).startPoint.1 (ms C).endPoint.1≤ -9/5)
    (lowerRight : 2≤max (ms C).startPoint.1 (ms C).endPoint.1)
    (aim : α∈Set.Icc (19/50:ℝ) (41/100)) :
    EscapesWithReflectingTips ms (capAim source (capCoordinate source 1 α) 1) := by
  have ⟨xLo,xHi⟩ := sourceX
  have ⟨yLo,yHi⟩ := sourceY
  have ⟨qLo,qHi⟩ := rightLow
  let p : ℝ := -53/25
  let q : ℝ := 63/25
  let s := initialCapState source 1
  let tests := twoTiltEndingTests ms P Q p q 1 s false
  have below : source.2<1 := by linarith only [yHi]
  have sourceLeft : 0<sideValue p source := by dsimp [p,sideValue]; linarith only [xLo,yLo]
  have sourceRight : sideValue q source<0 := by dsimp [q,sideValue]; linarith only [xHi,yLo]
  have marginsAt (a : ℝ) (edge : a=19/50 ∨ a=41/100) : ∀ f∈tests, 0<f a := by
    rcases edge with rfl | rfl <;>
      simp only [tests,twoTiltEndingTests,capExitTests,Bool.false_eq_true,if_false, List.forall_mem_cons,
        List.forall_mem_append,List.not_mem_nil,IsEmpty.forall_iff] <;>
      norm_num [p,q,s,initialCapState,capCoordinate,gapAtApex,capExitVelocity,AcuteCapRates.turn,
        AcuteCapRates.kick,sideValue] <;>
      (repeat' constructor) <;>
      linarith only [xLo,xHi,yLo,yHi,qLo,qHi,leftLow,leftHigh,rightHigh]
  have allPositive : ∀ f∈tests, 0<f α := by
    intro f member
    exact affine_positive_on_closed_interval
      (two_tilt_ending_test_affine (initial_cap_state_affine source 1) false member)
      aim.1 aim.2 (marginsAt _ (.inl rfl) f member) (marginsAt _ (.inr rfl) f member)
  have aboveLeft : max (p*1) (min (ms C).startPoint.1 (ms C).endPoint.1) <
      capCoordinate source 1 α := by
    rw [max_lt_iff]
    have d := mul_nonneg (show 0≤α by linarith only [aim.1]) (sub_nonneg.mpr below.le)
    have limit := mul_le_mul_of_nonneg_right aim.2 (sub_nonneg.mpr below.le)
    dsimp [capCoordinate,p]
    constructor <;> linarith only [xLo,yLo,lowerLeft,limit]
  have belowRight : capCoordinate source 1 α <
      min (q*1) (max (ms C).startPoint.1 (ms C).endPoint.1) := by
    rw [lt_min_iff]
    have d := mul_nonneg (show 0≤α by linarith only [aim.1]) (sub_nonneg.mpr below.le)
    dsimp [capCoordinate,q]
    constructor <;> linarith only [xHi,lowerRight,d]
  have atCap : (capAimWindow (ms C) source p q 1).Contains α :=
    (cap_aim_window_contains below).mpr ⟨aboveLeft,belowRight⟩
  have window : (initialTwoTiltWindow ms P Q C source p q 1 false).Contains α := by
    exact (OpenSlopeWindow.forTests_contains _ tests
      (fun _ member => two_tilt_ending_test_affine (initial_cap_state_affine source 1) false member)
      α).mpr ⟨atCap,allPositive⟩
  exact escape_of_initial_two_tilt_window ms P Q C D false (by norm_num) (by norm_num [p,q])
    levels complete left right near far below sourceLeft sourceRight (by simp) window

#print axioms escape_of_initial_two_tilt_window
#print axioms right_approach_change
#print axioms right_tip_landing_margin_at_tie
#print axioms both_right_crossings_below_tip_near
#print axioms long_sample_exact_window
#print axioms long_sample_escape_interval
#print axioms long_sample_perturbation_box

end OMA.S_mo_286155.ObtuseInitialTwoTiltWindow
