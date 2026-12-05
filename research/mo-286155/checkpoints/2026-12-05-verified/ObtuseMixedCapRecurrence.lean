import ObtuseSignedCapRecurrence

namespace OMA.S_mo_286155.ObtuseMixedCapRecurrence

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseThreeBounceWindow
open ObtuseUnderTipRightReturn ObtuseSignedCapRecurrence
open ObtuseNearTipEscapeInterval MirrorEndpointPerturbation

/-- A positive right contact is first when the competing left crossing
is behind the apex. The rising return must clear the left support. -/
def RightReturnFits {n : ℕ} (ms : Fin n → Mirror) (Q C : Fin n)
    (p q H : ℝ) (s : CapState) : Prop :=
  let u := s.velocity.1
  let d := s.velocity.2
  let B := s.gap
  let E := q*d+u
  let v := AcuteCapRates.turn q u (-d)
  0<d ∧ p*d+u≤0 ∧ 0<E ∧ 0<B ∧
    min (ms Q).startPoint.2 (ms Q).endPoint.2*E≤B ∧
    B≤max (ms Q).startPoint.2 (ms Q).endPoint.2*E ∧ B<H*E ∧
    0<v.2 ∧ p*H*v.2<H*v.1+B ∧
    min (ms C).startPoint.1 (ms C).endPoint.1*v.2≤H*v.1+B ∧
    H*v.1+B≤max (ms C).startPoint.1 (ms C).endPoint.1*v.2

/-- A positive right contact is first when the competing left crossing
is behind the apex. The rising return must clear the left support. -/
def RightReturnWithStartFits {n : ℕ} (ms : Fin n → Mirror) (Q C : Fin n)
    (p q H : ℝ) (s : CapState) : Prop :=
  let u := s.velocity.1
  let d := s.velocity.2
  let B := s.gap
  let E := q*d+u
  let v := AcuteCapRates.turn q u (-d)
  0<d ∧ (p*d+u≤0 ∨ H*(p*d+u)≤B) ∧ 0<E ∧ 0<B ∧
    min (ms Q).startPoint.2 (ms Q).endPoint.2*E≤B ∧
    B≤max (ms Q).startPoint.2 (ms Q).endPoint.2*E ∧ B<H*E ∧
    0<v.2 ∧ p*H*v.2<H*v.1+B ∧
    min (ms C).startPoint.1 (ms C).endPoint.1*v.2≤H*v.1+B ∧
    H*v.1+B≤max (ms C).startPoint.1 (ms C).endPoint.1*v.2

/-- The signed-state update also certifies a right tilt followed by
the lower horizontal mirror. -/
theorem follows_signed_right_return_with_start {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (ordered : p<q) (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (fits : RightReturnWithStartFits ms Q C p q H s) :
    ClosedFollows ms [Q,C] (s.ray H) ((s.reflect q H).ray H) := by
  let u := s.velocity.1
  let d := s.velocity.2
  let B := s.gap
  let X := (B-H*u)/d
  let E := q*d+u
  let Z := B/E
  let v := AcuteCapRates.turn q u (-d)
  let r : Ray := ⟨(q*Z,Z),v⟩
  obtain ⟨down,starts,rightRate,gap,rightLo,rightHi,below,up,leftClear,capLo,capHi⟩ := fits
  have gapEq : X*d+H*u=B := by
    dsimp only [X]
    rw [div_mul_cancel₀ _ down.ne']
    ring
  have clearLeft : p*d+u≤0 ∨ (p<q ∧ p*H≤X) := by
    refine starts.imp id (fun side => ⟨ordered,?_⟩)
    apply (le_div_iff₀ down).mpr
    change H*(p*d+u)≤B at side
    change p*H*d≤B-H*u
    nlinarith only [side]
  obtain ⟨first,position⟩ := first_right_of_positive_gap_with_clearance ms P Q C D levels down gapEq gap
    clearLeft rightRate ⟨rightLo,rightHi⟩ below complete left right near far
  change advance (s.ray H).origin (s.ray H).direction ((H-Z)/d)=(q*Z,Z) at position
  have physical : afterHit (s.ray H) (ms Q) ((H-Z)/d)=r := by
    change (⟨advance _ _ _,reflected (ms Q) (u,-d)⟩ : Ray)=r
    rw [position,AcuteCapRates.reflection right]
  have rate : q*v.2-v.1=E := by
    have kick := AcuteCapRates.kick_eq q u (-d)
    dsimp [v,E,AcuteCapRates.turn]
    linarith only [kick]
  have invariant : Z*(q*v.2-v.1)=B := by
    rw [rate]
    exact div_mul_cancel₀ _ rightRate.ne'
  have point : (q*Z,Z)∈(ms Q).closedSegment := tilted_closed right
    ((le_div_iff₀ rightRate).mpr rightLo) ((div_le_iff₀ rightRate).mpr rightHi)
  have next := follows_cap_after_rising_from_right ms P Q C D ordered levels
    (div_pos gap rightRate) ((div_lt_iff₀ rightRate).mpr below) up invariant point leftClear
    ⟨capLo,capHi⟩ complete left near far
  have arrive : (⟨((H*v.1+B)/v.2,H),(v.1,-v.2)⟩ : Ray)=(s.reflect q H).ray H := by
    change (⟨((H*v.1+B)/v.2,H),(v.1,-v.2)⟩ : Ray)=
      ⟨(((B+2*H*v.1)-H*v.1)/v.2,H),(v.1,-v.2)⟩
    have sameNumerator : B+2*H*v.1-H*v.1=H*v.1+B := by ring
    rw [sameNumerator]
  exact .hit first (physical.symm ▸ arrive ▸ next)

/-- The signed-state update also certifies a right tilt followed by
the lower horizontal mirror. -/
theorem follows_signed_right_return {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (ordered : p<q) (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (fits : RightReturnFits ms Q C p q H s) :
    ClosedFollows ms [Q,C] (s.ray H) ((s.reflect q H).ray H) := by
  obtain ⟨down,leftRate,rightRate,gap,rightLo,rightHi,below,up,leftClear,capLo,capHi⟩ := fits
  exact follows_signed_right_return_with_start ms P Q C D ordered levels s complete left right near far
    ⟨down,.inl leftRate,rightRate,gap,rightLo,rightHi,below,up,leftClear,capLo,capHi⟩

noncomputable def rightReturnTestsFromStart {n : ℕ} (ms : Fin n → Mirror) (Q C : Fin n)
    (p q H : ℝ) (inside : Bool) (s : ℝ → CapState) : List (ℝ → ℝ) :=
  let E := fun α => q*(s α).velocity.2+(s α).velocity.1
  let v := fun α => AcuteCapRates.turn q (s α).velocity.1 (-(s α).velocity.2)
  [ (fun α => (s α).velocity.2), (fun α => if inside then (s α).gap-H*(p*(s α).velocity.2+(s α).velocity.1)
      else -(p*(s α).velocity.2+(s α).velocity.1)),
    E, (fun α => (s α).gap),
    (fun α => (s α).gap-min (ms Q).startPoint.2 (ms Q).endPoint.2*E α),
    (fun α => max (ms Q).startPoint.2 (ms Q).endPoint.2*E α-(s α).gap),
    (fun α => H*E α-(s α).gap), (fun α => (v α).2),
    (fun α => H*(v α).1+(s α).gap-p*H*(v α).2),
    (fun α => H*(v α).1+(s α).gap-min (ms C).startPoint.1 (ms C).endPoint.1*(v α).2),
    (fun α => max (ms C).startPoint.1 (ms C).endPoint.1*(v α).2-(H*(v α).1+(s α).gap)) ]

noncomputable def rightReturnTests {n : ℕ} (ms : Fin n → Mirror) (Q C : Fin n)
    (p q H : ℝ) (s : ℝ → CapState) : List (ℝ → ℝ) :=
  rightReturnTestsFromStart ms Q C p q H false s

theorem right_return_from_start_test_affine {n : ℕ} {ms : Fin n → Mirror} {Q C : Fin n}
    {p q H : ℝ} {s : ℝ → CapState} (inside : Bool) (affine : CapState.IsAffine s)
    {f : ℝ → ℝ} (member : f∈rightReturnTestsFromStart ms Q C p q H inside s) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  cases inside <;> simp only [rightReturnTestsFromStart,Bool.false_eq_true,if_false,if_true,
    List.mem_cons,List.not_mem_nil,or_false] at member <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> rw [affine α] <;> dsimp [CapState.interpolate,AcuteCapRates.turn,AcuteCapRates.kick] <;>
    (try simp only [div_eq_mul_inv]) <;> ring

theorem right_return_test_affine {n : ℕ} {ms : Fin n → Mirror} {Q C : Fin n}
    {p q H : ℝ} {s : ℝ → CapState} (affine : CapState.IsAffine s)
    {f : ℝ → ℝ} (member : f∈rightReturnTests ms Q C p q H s) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α :=
  right_return_from_start_test_affine false affine member α

theorem strict_right_return_fits {n : ℕ} {ms : Fin n → Mirror} {Q C : Fin n}
    {p q H : ℝ} {s : ℝ → CapState} {α : ℝ}
    (strict : ∀ f∈rightReturnTests ms Q C p q H s, 0<f α) :
    RightReturnFits ms Q C p q H (s α) := by
  simp only [rightReturnTests,rightReturnTestsFromStart,Bool.false_eq_true,if_false,
    List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at strict
  obtain ⟨down,leftRate,rightRate,gap,rightLo,rightHi,below,up,clear,capLo,capHi,_⟩ := strict
  exact ⟨down,neg_nonneg.mp leftRate.le,rightRate,gap,(sub_pos.mp rightLo).le,
    (sub_pos.mp rightHi).le,sub_pos.mp below,up,sub_pos.mp clear,
    (sub_pos.mp capLo).le,(sub_pos.mp capHi).le⟩

theorem strict_right_return_from_inside_fits {n : ℕ} {ms : Fin n → Mirror} {Q C : Fin n}
    {p q H : ℝ} {s : ℝ → CapState} {α : ℝ}
    (strict : ∀ f∈rightReturnTestsFromStart ms Q C p q H true s, 0<f α) :
    RightReturnWithStartFits ms Q C p q H (s α) := by
  simp only [rightReturnTestsFromStart,if_true,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
    at strict
  obtain ⟨down,inside,rightRate,gap,rightLo,rightHi,below,up,clear,capLo,capHi,_⟩ := strict
  exact ⟨down,.inr (sub_pos.mp inside).le,rightRate,gap,(sub_pos.mp rightLo).le,
    (sub_pos.mp rightHi).le,sub_pos.mp below,up,sub_pos.mp clear,
    (sub_pos.mp capLo).le,(sub_pos.mp capHi).le⟩

inductive TiltReturn
  | left
  | right
  | leftWithClearance (positiveRate above : Bool)
  | rightFromInside
  | leftFromInside (positiveRate above : Bool)
  deriving DecidableEq

def TiltReturn.slope (p q : ℝ) : TiltReturn → ℝ
  | .left => p
  | .right => q
  | .leftWithClearance _ _ => p
  | .rightFromInside => q
  | .leftFromInside _ _ => p

def TiltReturn.mirror {n : ℕ} (P Q : Fin n) : TiltReturn → Fin n
  | .left => P
  | .right => Q
  | .leftWithClearance _ _ => P
  | .rightFromInside => Q
  | .leftFromInside _ _ => P

noncomputable def mixedReturns (p q H : ℝ) : List TiltReturn → CapState → CapState
  | [], s => s
  | turn::tail, s => mixedReturns p q H tail (s.reflect (turn.slope p q) H)

def capReturnWord {n : ℕ} (P Q C : Fin n) (turns : List TiltReturn) : List (Fin n) :=
  turns.flatMap (fun turn => [turn.mirror P Q,C])

noncomputable def returnStepTests {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (p q H : ℝ) (s : ℝ → CapState) : TiltReturn → List (ℝ → ℝ)
  | .left => leftReturnTests ms P Q C p q H s
  | .right => rightReturnTests ms Q C p q H s
  | .leftWithClearance positiveRate above =>
    leftReturnTestsWithClearance ms P Q C p q H (if positiveRate then 1 else -1) above s
  | .rightFromInside => rightReturnTestsFromStart ms Q C p q H true s
  | .leftFromInside positiveRate above =>
    leftReturnTestsWithInterior ms P Q C p q H (if positiveRate then 1 else -1) above true s

noncomputable def mixedReturnTests {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (p q H : ℝ) : List TiltReturn → (ℝ → CapState) → List (ℝ → ℝ)
  | [], _ => []
  | turn::tail, s => returnStepTests ms P Q C p q H s turn ++
      mixedReturnTests ms P Q C p q H tail (fun α => (s α).reflect (turn.slope p q) H)

theorem mixed_returns_affine (p q H : ℝ) (turns : List TiltReturn) {s : ℝ → CapState}
    (affine : CapState.IsAffine s) : CapState.IsAffine (fun α => mixedReturns p q H turns (s α)) := by
  induction turns generalizing s with
  | nil => exact affine
  | cons turn tail ih => exact ih (reflected_state_affine (turn.slope p q) H affine)

theorem every_mixed_return_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H : ℝ} (turns : List TiltReturn) {s : ℝ → CapState} (affine : CapState.IsAffine s)
    {f : ℝ → ℝ} (member : f∈mixedReturnTests ms P Q C p q H turns s) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  induction turns generalizing s with
  | nil => exact (List.not_mem_nil member).elim
  | cons turn tail ih =>
    rcases List.mem_append.mp member with head | rest
    · cases turn
      · exact left_return_test_affine affine head α
      · exact right_return_test_affine affine head α
      · exact left_return_with_clearance_test_affine _ affine head α
      · exact right_return_from_start_test_affine true affine head α
      · exact left_return_with_interior_test_affine _ true affine head α
    · exact ih (reflected_state_affine (turn.slope p q) H affine) rest

private theorem follows_cap_return_step {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K α : ℝ} (ordered : p<q) (levels : H<K) (s : ℝ → CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (turn : TiltReturn) (strict : ∀ f∈returnStepTests ms P Q C p q H s turn, 0<f α) :
    ClosedFollows ms [turn.mirror P Q,C] ((s α).ray H) (((s α).reflect (turn.slope p q) H).ray H) := by
  cases turn
  · exact follows_signed_left_return ms P Q C D levels (s α)
      complete left right near far (strict_left_return_fits strict)
  · exact follows_signed_right_return ms P Q C D ordered levels (s α)
      complete left right near far (strict_right_return_fits strict)
  · exact follows_signed_left_return_with_clearance ms P Q C D levels (s α)
      complete left right near far (strict_left_return_with_clearance_fits _ strict)
  · exact follows_signed_right_return_with_start ms P Q C D ordered levels (s α)
      complete left right near far (strict_right_return_from_inside_fits strict)
  · exact follows_signed_left_return_with_interior ms P Q C D levels (s α)
      complete left right near far (strict_left_return_with_interior_fits ordered _ strict)

theorem follows_mixed_cap_returns {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K α : ℝ} (ordered : p<q) (levels : H<K) (s : ℝ → CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (turns : List TiltReturn) (strict : ∀ f∈mixedReturnTests ms P Q C p q H turns s, 0<f α) :
    ClosedFollows ms (capReturnWord P Q C turns) ((s α).ray H)
      ((mixedReturns p q H turns (s α)).ray H) := by
  induction turns generalizing s with
  | nil => exact .nil _
  | cons turn tail ih =>
    have first := follows_cap_return_step ms P Q C D ordered levels s
      complete left right near far turn (fun f member => strict f (List.mem_append_left _ member))
    have rest := ih (fun α => (s α).reflect (turn.slope p q) H)
      (fun f member => strict f (List.mem_append_right _ member))
    exact append_itinerary first rest

/-- Strict tests for any prescribed sequence of left and right cap
returns hold on a common open interval of launch slopes. -/
theorem mixed_cap_returns_hold_near {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K a : ℝ} (ordered : p<q) (levels : H<K) (s : ℝ → CapState)
    (affine : CapState.IsAffine s)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (turns : List TiltReturn) (strict : ∀ f∈mixedReturnTests ms P Q C p q H turns s, 0<f a) :
    HoldsNear a (fun α => ClosedFollows ms (capReturnWord P Q C turns)
      ((s α).ray H) ((mixedReturns p q H turns (s α)).ray H)) := by
  have tests := list_positive_near_of_affine _
    (fun _ member => every_mixed_return_test_affine turns affine member) strict
  exact tests.imp (fun _ good => follows_mixed_cap_returns ms P Q C D ordered levels s
    complete left right near far turns good)

theorem round_trip_with_mixed_cap_returns {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (turns : List TiltReturn)
    (trip : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a)
    (strict : ∀ f∈mixedReturnTests ms P Q C p q H turns (secondTripState source p q H), 0<f a) :
    HoldsNear a (fun α => ClosedFollows ms ([P,C,Q,C]++capReturnWord P Q C turns)
      ⟨(capCoordinate source H α,H),(-α,-1)⟩
      ((mixedReturns p q H turns (secondTripState source p q H α)).ray H)) := by
  have head := round_trip_with_signed_state ms P Q C D positive ordered levels complete
    left right near far trip
  have tail := mixed_cap_returns_hold_near ms P Q C D ordered levels (secondTripState source p q H)
    (second_trip_state_affine source p q H) complete left right near far turns strict
  exact (head.and tail).imp (fun _ both => append_itinerary both.1 both.2)

/-- A downward ray that crosses both tilted supports below their
segments escapes directly from the lower cap. -/
theorem escape_below_both_tips {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (down : 0<s.velocity.2)
    (leftRate : 0< -(p*s.velocity.2+s.velocity.1))
    (rightRate : 0<q*s.velocity.2+s.velocity.1)
    (leftMiss : -s.gap<min (ms P).startPoint.2 (ms P).endPoint.2*(-(p*s.velocity.2+s.velocity.1)))
    (rightMiss : s.gap<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*s.velocity.2+s.velocity.1)) :
    EscapesWithReflectingTips ms (s.ray H) := by
  let d := s.velocity.2
  let u := s.velocity.1
  let X := (s.gap-H*u)/d
  have gapEq : X*d+H*u=s.gap := by
    dsimp only [X]
    rw [div_mul_cancel₀ _ down.ne']
    ring
  refine ⟨[],s.ray H,.nil _,?_,?_⟩
  · intro zero
    have y := congrArg Prod.snd zero
    exact (neg_ne_zero.mpr down.ne') y
  intro i t hit
  have carried : (X+t*u)*d+(H+t*(-d))*u=s.gap := by nlinarith only [gapEq]
  rcases complete i with same | same | same | same
  · subst i
    have support := side_at_closed_point left hit.2.1
    change X+t*u-p*(H+t*(-d))=0 at support
    rw [sub_eq_zero.mp support] at carried
    have height := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).1
    change min (ms P).startPoint.2 (ms P).endPoint.2≤H+t*(-d) at height
    have bound := mul_le_mul_of_nonneg_right height leftRate.le
    change -s.gap<min (ms P).startPoint.2 (ms P).endPoint.2*(-(p*d+u)) at leftMiss
    nlinarith only [carried,bound,leftMiss]
  · subst i
    have support := side_at_closed_point right hit.2.1
    change X+t*u-q*(H+t*(-d))=0 at support
    rw [sub_eq_zero.mp support] at carried
    have height := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).1
    change min (ms Q).startPoint.2 (ms Q).endPoint.2≤H+t*(-d) at height
    have bound := mul_le_mul_of_nonneg_right height rightRate.le
    change s.gap<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u) at rightMiss
    nlinarith only [carried,bound,rightMiss]
  · subst i
    have height := level_at_closed_point near hit.2.1
    change H+t*(-d)=H at height
    have falling := mul_pos hit.1 down
    change 0<t*d at falling
    linarith only [height,falling]
  · subst i
    have height := level_at_closed_point far hit.2.1
    change H+t*(-d)=K at height
    have falling := mul_pos hit.1 down
    change 0<t*d at falling
    linarith only [height,levels,falling]

noncomputable def belowBothTipsTests {n : ℕ} (ms : Fin n → Mirror) (P Q : Fin n)
    (p q : ℝ) (s : ℝ → CapState) : List (ℝ → ℝ) :=
  let L := fun α => -(p*(s α).velocity.2+(s α).velocity.1)
  let E := fun α => q*(s α).velocity.2+(s α).velocity.1
  [ (fun α => (s α).velocity.2), L, E,
    (fun α => (s α).gap+min (ms P).startPoint.2 (ms P).endPoint.2*L α),
    (fun α => min (ms Q).startPoint.2 (ms Q).endPoint.2*E α-(s α).gap) ]

theorem below_both_tips_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {p q : ℝ} {s : ℝ → CapState} (affine : CapState.IsAffine s)
    {f : ℝ → ℝ} (member : f∈belowBothTipsTests ms P Q p q s) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  simp only [belowBothTipsTests,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> rw [affine α] <;> dsimp [CapState.interpolate] <;> ring

open ObtuseFullCapInterval ObtuseMixedProjection

/-- The normalized cap continuation gives an escape interval from the
physical source when the first aim is inside the cap and wedge. -/
theorem cap_escape_fan_from_source {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (aimLo : max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a)
    (aimHi : capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (atCap : HoldsNear a (fun α =>
      EscapesWithReflectingTips ms ⟨(capCoordinate source H α,H),(-α,-1)⟩)) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) := by
  let low := max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)
  let high := min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1)
  have lowerEq (α : ℝ) : capCoordinate source H α-low=
      (source.1-low)+(source.2-H)*α := by dsimp [capCoordinate]; ring
  have upperEq (α : ℝ) : high-capCoordinate source H α=
      (high-source.1)+(H-source.2)*α := by dsimp [capCoordinate]; ring
  have nearLow : HoldsNear a (fun α => low<capCoordinate source H α) :=
    (affine_positive (lowerEq a ▸ sub_pos.mpr aimLo)).imp
      (fun α h => sub_pos.mp (lowerEq α ▸ h))
  have nearHigh : HoldsNear a (fun α => capCoordinate source H α<high) :=
    (affine_positive (upperEq a ▸ sub_pos.mpr aimHi)).imp
      (fun α h => sub_pos.mp (upperEq α ▸ h))
  apply ((nearLow.and nearHigh).and atCap).imp
  intro α shared
  obtain ⟨⟨aimLeft,aimRight⟩,escape⟩ := shared
  let X := capCoordinate source H α
  have onCap : (X,H)∈(ms C).closedSegment :=
    (ObtuseCornerReduction.horizontal_closed near X).mpr
      ⟨(le_max_right _ _).trans aimLeft.le,aimRight.le.trans (min_le_right _ _)⟩
  have first := cap_aim_first ms P Q C D complete left right near far below levels sourceLeft sourceRight
    ((le_max_left _ _).trans_lt aimLeft) (aimRight.trans_le (min_le_left _ _)) onCap
  exact escape_through_cap_of_normalized_departure near below first escape

theorem open_escape_below_tips_after_mixed_returns {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (aimLo : max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a)
    (aimHi : capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (turns : List TiltReturn)
    (trip : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a)
    (steps : ∀ f∈mixedReturnTests ms P Q C p q H turns (secondTripState source p q H), 0<f a)
    (clear : ∀ f∈belowBothTipsTests ms P Q p q
      (fun α => mixedReturns p q H turns (secondTripState source p q H α)), 0<f a) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) := by
  apply cap_escape_fan_from_source ms P Q C D levels complete left right near far
    below sourceLeft sourceRight aimLo aimHi
  have itinerary := round_trip_with_mixed_cap_returns ms P Q C D positive ordered levels
    complete left right near far turns trip steps
  have stateAffine := mixed_returns_affine p q H turns (second_trip_state_affine source p q H)
  have clearNear := list_positive_near_of_affine _
    (fun _ member => below_both_tips_test_affine stateAffine member) clear
  apply (itinerary.and clearNear).imp
  intro α shared
  obtain ⟨path,margins⟩ := shared
  simp only [belowBothTipsTests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at margins
  obtain ⟨down,leftRate,rightRate,leftMiss,rightMiss,_⟩ := margins
  have escape := escape_below_both_tips ms P Q C D levels _ complete left right near far
    down leftRate rightRate (by linarith only [leftMiss]) (sub_pos.mp rightMiss)
  exact ObtuseCapTipHandoff.prepend_closed_prefix path escape

private noncomputable def belowTipsScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨((2/5),-(1/5)),(-4,2),by intro same; norm_num at same⟩
  | 1 => ⟨((14/25),(7/25)),(12,6),by intro same; norm_num at same⟩
  | 2 => ⟨(-(17/10),1),((17/10),1),by intro same; norm_num at same⟩
  | _ => ⟨(-9,5),(9,5),by intro same; norm_num at same⟩

private theorem scene_index_0 : (0 : Fin 4).val=0 := rfl
private theorem scene_index_1 : (1 : Fin 4).val=1 := rfl
private theorem scene_index_2 : (2 : Fin 4).val=2 := rfl
private theorem scene_index_3 : (3 : Fin 4).val=3 := rfl

theorem below_tips_escape_example :
    HoldsNear (3/5) (fun α => EscapesWithReflectingTips belowTipsScene
      (capAim ((19/25),(9/10)) (capCoordinate ((19/25),(9/10)) 1 α) 1)) := by
  have complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have bound := i.isLt
    have choices : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases choices with equal | equal | equal | equal
    · exact .inl (Fin.ext equal)
    · exact .inr (.inl (Fin.ext equal))
    · exact .inr (.inr (.inl (Fin.ext equal)))
    · exact .inr (.inr (.inr (Fin.ext equal)))
  apply open_escape_below_tips_after_mixed_returns belowTipsScene 0 1 2 3
    (p := -2) (q := 2) (K := 5) _ _ _ complete
    (turns := [.left])
  all_goals
    norm_num [belowTipsScene,scene_index_0,scene_index_1,scene_index_2,scene_index_3,
      side,base,sideValue,roundTripTests,belowBothTipsTests,mixedReturnTests,returnStepTests,
      mixedReturns,TiltReturn.slope,leftReturnTests,leftReturnTestsWithClearance,leftReturnTestsWithInterior,CapState.reflect,secondTripState,
      ObtuseUnderTipSecondCapSplit.secondCapGap,capCoordinate,gapAtApex,rightApproach,rightReturnVelocity,returnVelocity,
      AcuteCapRates.turn,AcuteCapRates.kick,List.forall_mem_cons]

/-- Here the returning line crosses the right support on the
right segment, but the lower cap is encountered first. -/
theorem cap_before_right_support_example :
    let s : CapState := ⟨-(2/5),(3/10,1)⟩
    ClosedFollows roundTripScene [0,2] (s.ray 1) ((s.reflect (-2) 1).ray 1) := by
  let s : CapState := ⟨-(2/5),(3/10,1)⟩
  have complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have bound := i.isLt
    have choices : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases choices with equal | equal | equal | equal
    · exact .inl (Fin.ext equal)
    · exact .inr (.inl (Fin.ext equal))
    · exact .inr (.inr (.inl (Fin.ext equal)))
    · exact .inr (.inr (.inr (Fin.ext equal)))
  apply follows_signed_left_return_with_clearance roundTripScene 0 1 2 3
    (p := -2) (q := 2) (K := 5) (by norm_num) s complete
  all_goals try norm_num [roundTripScene,scene_index_0,scene_index_1,scene_index_2,scene_index_3,
    side,base,LeftReturnWithClearanceFits,s,AcuteCapRates.turn,AcuteCapRates.kick]
  refine ⟨-1,?_⟩
  norm_num

#print axioms every_mixed_return_test_affine
#print axioms below_both_tips_test_affine
#print axioms follows_signed_right_return
#print axioms follows_signed_right_return_with_start
#print axioms right_return_from_start_test_affine
#print axioms strict_right_return_from_inside_fits
#print axioms strict_right_return_fits
#print axioms right_return_test_affine
#print axioms mixed_returns_affine
#print axioms follows_mixed_cap_returns
#print axioms mixed_cap_returns_hold_near
#print axioms round_trip_with_mixed_cap_returns
#print axioms escape_below_both_tips
#print axioms cap_escape_fan_from_source
#print axioms open_escape_below_tips_after_mixed_returns
#print axioms below_tips_escape_example
#print axioms cap_before_right_support_example

end OMA.S_mo_286155.ObtuseMixedCapRecurrence
