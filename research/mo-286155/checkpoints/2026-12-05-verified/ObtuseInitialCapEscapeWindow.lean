import ObtuseAffineEscapeWindow

namespace OMA.S_mo_286155.ObtuseInitialCapEscapeWindow

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseMixedProjection ObtuseNearTipEscapeInterval MirrorEndpointPerturbation
open ObtuseSignedCapRecurrence ObtuseMixedCapRecurrence ObtuseMixedCapClearance
open ObtuseLeftFarEscapeWindow ObtuseAffineEscapeWindow

/-- The already verified terminal paths from a downward cap departure. -/
inductive CapEnding
  | belowTips
  | oneLeft (sign : ℝ) (falling toRight above interior : Bool)
  | twoTilts (rising : Bool)

noncomputable def CapEnding.tests {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K : ℝ) (s : ℝ → CapState) : CapEnding → List (ℝ → ℝ)
  | .belowTips => belowBothTipsTests ms P Q p q s
  | .oneLeft sign falling toRight above interior =>
      oneTiltEndingTestsWithInterior ms P Q C D p q H K sign s falling toRight above interior
  | .twoTilts rising => twoTiltEndingTests ms P Q p q H s rising

def CapEnding.clearanceAllowed {n : ℕ} (ms : Fin n → Mirror) (C D : Fin n)
    (q H K : ℝ) : CapEnding → Prop
  | .twoTilts rising => rising=true → max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
      max (ms D).startPoint.1 (ms D).endPoint.1≤q*K
  | _ => True

private theorem ending_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {p q H K : ℝ} {s : ℝ → CapState} (affine : CapState.IsAffine s) (ending : CapEnding)
    {f : ℝ → ℝ} (member : f∈ending.tests ms P Q C D p q H K s) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  cases ending with
  | belowTips => exact below_both_tips_test_affine affine member α
  | oneLeft sign falling toRight above interior =>
    exact one_tilt_ending_test_affine affine falling toRight above interior member α
  | twoTilts rising => exact two_tilt_ending_test_affine affine rising member α

private theorem ending_holds_near {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (s : ℝ → CapState) (affine : CapState.IsAffine s) (ending : CapEnding)
    (allowed : ending.clearanceAllowed ms C D q H K)
    (strict : ∀ f∈ending.tests ms P Q C D p q H K s, 0<f a) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms ((s α).ray H)) := by
  cases ending with
  | belowTips =>
    apply (list_positive_near_of_affine _
      (fun _ member => below_both_tips_test_affine affine member) strict).imp
    intro α margins
    simp only [belowBothTipsTests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at margins
    obtain ⟨down,leftRate,rightRate,leftMiss,rightMiss,_⟩ := margins
    exact escape_below_both_tips ms P Q C D levels (s α) complete left right near far
      down leftRate rightRate (by linarith only [leftMiss]) (sub_pos.mp rightMiss)
  | oneLeft sign falling toRight above interior =>
    exact one_tilt_ending_with_interior_holds_near ms P Q C D ordered levels complete
      left right near far s affine falling toRight above interior strict
  | twoTilts rising =>
    exact two_tilt_ending_holds_near ms P Q C D positive ordered levels complete
      left right near far s affine rising allowed strict

noncomputable def initialCapPlanTests {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (source : Point) (p q H K : ℝ) (turns : List TiltReturn) (ending : CapEnding) : List (ℝ → ℝ) :=
  let s := initialCapState source H
  mixedReturnTests ms P Q C p q H turns s ++
    ending.tests ms P Q C D p q H K (fun α => mixedReturns p q H turns (s α))

private theorem initial_cap_plan_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {source : Point} {p q H K : ℝ} (turns : List TiltReturn) (ending : CapEnding)
    {f : ℝ → ℝ} (member : f∈initialCapPlanTests ms P Q C D source p q H K turns ending) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  rcases List.mem_append.mp member with paths | tail
  · exact every_mixed_return_test_affine turns (initial_cap_state_affine source H) paths α
  · exact ending_test_affine (mixed_returns_affine p q H turns (initial_cap_state_affine source H))
      ending tail α

noncomputable def initialCapEscapeWindow {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (source : Point) (p q H K : ℝ) (turns : List TiltReturn) (ending : CapEnding) : OpenSlopeWindow :=
  (capAimWindow (ms C) source p q H).forTests (initialCapPlanTests ms P Q C D source p q H K turns ending)

theorem initial_cap_escape_window_contains {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (below : source.2<H)
    (turns : List TiltReturn) (ending : CapEnding) :
    (initialCapEscapeWindow ms P Q C D source p q H K turns ending).Contains a ↔
      max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a ∧
      capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1) ∧
      ∀ f∈initialCapPlanTests ms P Q C D source p q H K turns ending, 0<f a := by
  rw [initialCapEscapeWindow,OpenSlopeWindow.forTests_contains _
    _ (fun _ member => initial_cap_plan_test_affine turns ending member),cap_aim_window_contains below,and_assoc]

/-- A nonempty window for any verified sequence of cap returns
and terminal path gives an open interval of physical launches. -/
theorem escape_of_nonempty_initial_cap_window {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (turns : List TiltReturn) (ending : CapEnding)
    (allowed : ending.clearanceAllowed ms C D q H K)
    (nonempty : let w := initialCapEscapeWindow ms P Q C D source p q H K turns ending; w.lo<w.hi) :
    ∃ a, HoldsNear a (fun α => EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) := by
  let w := initialCapEscapeWindow ms P Q C D source p q H K turns ending
  let a := (w.lo+w.hi)/2
  change w.lo<w.hi at nonempty
  have point : w.Contains a := by
    constructor <;> dsimp only [a] <;> linarith only [nonempty]
  obtain ⟨aimLo,aimHi,tests⟩ := (initial_cap_escape_window_contains ms P Q C D below turns ending).mp point
  simp only [initialCapPlanTests,List.forall_mem_append] at tests
  have affine := initial_cap_state_affine source H
  have head := mixed_cap_returns_hold_near ms P Q C D ordered levels (initialCapState source H)
    affine complete left right near far turns tests.1
  have tail := ending_holds_near ms P Q C D positive ordered levels complete left right near far
    (fun α => mixedReturns p q H turns (initialCapState source H α))
    (mixed_returns_affine p q H turns affine) ending allowed tests.2
  refine ⟨a,cap_escape_fan_from_source ms P Q C D levels complete left right near far
    below sourceLeft sourceRight aimLo aimHi ?_⟩
  apply (head.and tail).imp
  intro α both
  have escaped := ObtuseCapTipHandoff.prepend_closed_prefix both.1 both.2
  rwa [initial_cap_state_ray] at escaped

/-- A putative trap must make the window of every admissible plan
empty. This is a purely affine obstruction for each chosen plan. -/
theorem initial_cap_window_empty_of_no_escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (turns : List TiltReturn) (ending : CapEnding)
    (allowed : ending.clearanceAllowed ms C D q H K)
    (blocked : ∀ α, ¬EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H)) :
    let w := initialCapEscapeWindow ms P Q C D source p q H K turns ending
    w.hi≤w.lo := by
  apply le_of_not_gt
  intro nonempty
  obtain ⟨a,ε,positiveWidth,clear⟩ := escape_of_nonempty_initial_cap_window ms P Q C D positive
    ordered levels complete left right near far below sourceLeft sourceRight turns ending allowed nonempty
  exact blocked a (clear a (by simpa using positiveWidth))

private theorem scene_index_0 : (0 : Fin 4).val=0 := rfl
private theorem scene_index_1 : (1 : Fin 4).val=1 := rfl
private theorem scene_index_2 : (2 : Fin 4).val=2 := rfl
private theorem scene_index_3 : (3 : Fin 4).val=3 := rfl

/-- A lower-cap, left, lower-cap, left route certified by its
nonempty affine window. -/
theorem four_reflection_initial_cap_example :
    ∃ a, HoldsNear a (fun α => EscapesWithReflectingTips ObtuseUnderTipRightReturn.roundTripScene
      (capAim ((7/10),(9/10)) (capCoordinate ((7/10),(9/10)) 1 α) 1)) := by
  let ms := ObtuseUnderTipRightReturn.roundTripScene
  let source : Point := ((7/10),(9/10))
  let finish : CapEnding := .oneLeft (-1) false true false false
  have complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have bound := i.isLt
    have choices : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases choices with equal | equal | equal | equal
    · exact .inl (Fin.ext equal)
    · exact .inr (.inl (Fin.ext equal))
    · exact .inr (.inr (.inl (Fin.ext equal)))
    · exact .inr (.inr (.inr (Fin.ext equal)))
  have point : (initialCapEscapeWindow ms 0 1 2 3 source (-2) 2 1 5 [.left] finish).Contains (4/5) := by
    apply (initial_cap_escape_window_contains ms 0 1 2 3 (by norm_num [source]) [.left] finish).mpr
    norm_num [ms,source,finish,ObtuseUnderTipRightReturn.roundTripScene,scene_index_0,scene_index_1,
      scene_index_2,scene_index_3,capCoordinate,initialCapPlanTests,mixedReturnTests,returnStepTests,
      initialCapState,ObtuseThreeBounceWindow.gapAtApex,
      leftReturnTests,leftReturnTestsWithClearance,leftReturnTestsWithInterior,
      CapEnding.tests,oneTiltEndingTestsWithInterior,capLeftVelocity,mixedReturns,
      TiltReturn.slope,CapState.reflect,AcuteCapRates.turn,AcuteCapRates.kick,List.forall_mem_cons]
  apply escape_of_nonempty_initial_cap_window ms 0 1 2 3
    (source := source) (p := -2) (q := 2) (K := 5) _ _ _ complete
    (turns := [.left]) (ending := finish)
  case nonempty => exact point.1.trans point.2
  all_goals norm_num [ms,source,finish,CapEnding.clearanceAllowed,ObtuseUnderTipRightReturn.roundTripScene,
    scene_index_0,scene_index_1,scene_index_2,scene_index_3,side,base,sideValue]

#print axioms initial_cap_escape_window_contains
#print axioms escape_of_nonempty_initial_cap_window
#print axioms initial_cap_window_empty_of_no_escape
#print axioms four_reflection_initial_cap_example

end OMA.S_mo_286155.ObtuseInitialCapEscapeWindow
