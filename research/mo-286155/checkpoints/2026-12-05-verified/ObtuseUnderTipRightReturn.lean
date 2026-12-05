import ObtuseUnderTipCapReturn
import ObtuseNearTipEscapeInterval

namespace OMA.S_mo_286155.ObtuseUnderTipRightReturn

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseThreeReflectionExit
open ObtuseThreeBounceWindow ObtuseLeftNearLeftEscape ObtuseUnderTipCapReturn

private theorem follows_append {n : ℕ} {ms : Fin n → Mirror}
    {before after : List (Fin n)} {r a b : Ray} (path : ClosedFollows ms before r a)
    (rest : ClosedFollows ms after a b) : ClosedFollows ms (before++after) r b := by
  induction path with
  | nil => exact rest
  | hit first _ ih => exact .hit first (ih rest)

/-- On a downward flight from the lower cap, the right support is
reached at positive height and the left support is below the apex. -/
theorem first_right_from_cap_with_other_miss {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H X u d B : ℝ} (down : 0<d)
    (gapEq : X*d+H*u=B) (gap : 0<B) (leftClear : p*d+u≤0 ∨ (p<q ∧ p*H≤X)) (rightRate : 0<q*d+u)
    (rightEnds :
      min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u)≤B ∧
      B≤max (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u))
    (rightBelow : B<H*(q*d+u))
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H)
    (avoidOther : ∀ s<(H-B/(q*d+u))/d, ¬ClosedContact ⟨(X,H),(u,-d)⟩ (ms D) s) :
    let Z := B/(q*d+u)
    let τ := (H-Z)/d
    let r : Ray := ⟨(X,H),(u,-d)⟩
    ClosedFirst ms r Q τ ∧ advance r.origin r.direction τ=(q*Z,Z) := by
  let Z := B/(q*d+u)
  let τ := (H-Z)/d
  let r : Ray := ⟨(X,H),(u,-d)⟩
  have zEq : Z*(q*d+u)=B := div_mul_cancel₀ _ rightRate.ne'
  have zPos : 0<Z := div_pos gap rightRate
  have zLow : Z<H := (div_lt_iff₀ rightRate).mpr rightBelow
  have tEq : τ*d=H-Z := div_mul_cancel₀ _ down.ne'
  have tPos : 0<τ := div_pos (sub_pos.mpr zLow) down
  have invariant (s : ℝ) : (X+s*u)*d+(H+s*(-d))*u=B := by
    nlinarith only [gapEq]
  have point : advance r.origin r.direction τ=(q*Z,Z) := by
    have height : H+τ*(-d)=Z := by linarith only [tEq]
    refine Prod.ext ?_ height
    change X+τ*u=q*Z
    apply mul_right_cancel₀ down.ne'
    have carried := invariant τ
    rw [height] at carried
    nlinarith only [carried,zEq]
  have onQ : (q*Z,Z)∈(ms Q).closedSegment :=
    tilted_closed right ((le_div_iff₀ rightRate).mpr rightEnds.1)
      ((div_le_iff₀ rightRate).mpr rightEnds.2)
  have contact : ClosedContact r (ms Q) τ := ⟨tPos,point.symm ▸ onQ,
    transverse_to_tilt right (by
      change u-q*(-d)≠0
      exact (show 0<u-q*(-d) by linarith only [rightRate]).ne')⟩
  refine ⟨⟨contact,?_⟩,point⟩
  intro i s early hit
  rcases complete i with same | same | same | same
  · subst i
    rcases leftClear with leftRate | ⟨ordered,startLeft⟩
    · have onP := side_at_closed_point left hit.2.1
      change X+s*u-p*(H+s*(-d))=0 at onP
      have carried := invariant s
      rw [sub_eq_zero.mp onP] at carried
      have height : 0<H+s*(-d) := by
        linarith only [zPos,tEq,mul_lt_mul_of_pos_right early down]
      have nonpositive := mul_nonpos_of_nonneg_of_nonpos height.le leftRate
      nlinarith only [carried,nonpositive,gap]
    · have initial : 0≤sideValue p r.origin := sub_nonneg.mpr startLeft
      have endSide : 0<sideValue p (advance r.origin r.direction τ) := by
        rw [point]
        change 0<q*Z-p*Z
        rw [←sub_mul]
        exact mul_pos (sub_pos.mpr ordered) zPos
      have onLeft := side_at_closed_point left hit.2.1
      have interpolate : τ*sideValue p (advance r.origin r.direction s)=
          (τ-s)*sideValue p r.origin+s*sideValue p (advance r.origin r.direction τ) := by
        rw [sideValue_advance,sideValue_advance]
        ring
      have interior := add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr early.le) initial) (mul_pos hit.1 endSide)
      rw [onLeft,mul_zero] at interpolate
      exact interior.ne' interpolate.symm
  · subst i
    exact early.ne (closed_contact_time_unique hit contact)
  · subst i
    have level := level_at_closed_point near hit.2.1
    change H+s*(-d)=H at level
    linarith only [level,mul_pos hit.1 down]
  · subst i
    exact avoidOther s early hit

/-- On a downward flight from the lower cap, the right support is
reached at positive height and the left support is below the apex. -/
theorem first_right_of_positive_gap_with_clearance {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K X u d B : ℝ} (levels : H<K) (down : 0<d)
    (gapEq : X*d+H*u=B) (gap : 0<B) (leftClear : p*d+u≤0 ∨ (p<q ∧ p*H≤X)) (rightRate : 0<q*d+u)
    (rightEnds :
      min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u)≤B ∧
      B≤max (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u))
    (rightBelow : B<H*(q*d+u))
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) :
    let Z := B/(q*d+u)
    let τ := (H-Z)/d
    let r : Ray := ⟨(X,H),(u,-d)⟩
    ClosedFirst ms r Q τ ∧ advance r.origin r.direction τ=(q*Z,Z) := by
  apply first_right_from_cap_with_other_miss ms P Q C D down gapEq gap leftClear rightRate rightEnds rightBelow
    complete left right near
  intro s _ hit
  have level := level_at_closed_point far hit.2.1
  change H+s*(-d)=K at level
  linarith only [level,levels,mul_pos hit.1 down]

theorem first_right_of_positive_gap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K X u d B : ℝ} (levels : H<K) (down : 0<d)
    (gapEq : X*d+H*u=B) (gap : 0<B) (leftRate : p*d+u≤0) (rightRate : 0<q*d+u)
    (rightEnds :
      min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u)≤B ∧
      B≤max (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u))
    (rightBelow : B<H*(q*d+u))
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) :
    let Z := B/(q*d+u)
    let τ := (H-Z)/d
    let r : Ray := ⟨(X,H),(u,-d)⟩
    ClosedFirst ms r Q τ ∧ advance r.origin r.direction τ=(q*Z,Z) :=
  first_right_of_positive_gap_with_clearance ms P Q C D levels down gapEq gap (.inl leftRate)
    rightRate rightEnds rightBelow complete left right near far

/-- After the return from the left tilt to the lower cap, the next
right contact uses the updated gap numerator in the original time scale. -/
theorem follows_right_after_under_tip_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q h H K X α : ℝ} (levels : H<K)
    (upward : 0<(returnVelocity p α).2)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (path : ClosedFollows ms [P,C] ⟨(X,h),(-α,-1)⟩
      ⟨((H*(returnVelocity p α).1+gapAtApex X h α)/(returnVelocity p α).2,H),
        ((returnVelocity p α).1,-(returnVelocity p α).2)⟩)
    (leftRate : p*(returnVelocity p α).2+(returnVelocity p α).1≤0)
    (rightRate : 0<q*(returnVelocity p α).2+(returnVelocity p α).1)
    (gap : 0<2*H*(returnVelocity p α).1+gapAtApex X h α)
    (rightEnds :
      let B := 2*H*(returnVelocity p α).1+gapAtApex X h α
      let E := q*(returnVelocity p α).2+(returnVelocity p α).1
      min (ms Q).startPoint.2 (ms Q).endPoint.2*E≤B ∧
      B≤max (ms Q).startPoint.2 (ms Q).endPoint.2*E)
    (rightBelow : 2*H*(returnVelocity p α).1+gapAtApex X h α<
      H*(q*(returnVelocity p α).2+(returnVelocity p α).1)) :
    let v := returnVelocity p α
    let Z := (2*H*v.1+gapAtApex X h α)/(q*v.2+v.1)
    ClosedFollows ms [P,C,Q] ⟨(X,h),(-α,-1)⟩ ⟨(q*Z,Z),AcuteCapRates.turn q v.1 (-v.2)⟩ := by
  let v := returnVelocity p α
  let W := (H*v.1+gapAtApex X h α)/v.2
  let B := 2*H*v.1+gapAtApex X h α
  let Z := B/(q*v.2+v.1)
  let r : Ray := ⟨(W,H),(v.1,-v.2)⟩
  have gapEq : W*v.2+H*v.1=B := by
    dsimp only [W,B]
    rw [div_mul_cancel₀ _ upward.ne']
    ring
  obtain ⟨first,pos⟩ := first_right_of_positive_gap ms P Q C D levels upward gapEq gap
    leftRate rightRate rightEnds rightBelow complete left right near far
  have continuation : ClosedFollows ms [Q] r ⟨(q*Z,Z),AcuteCapRates.turn q v.1 (-v.2)⟩ := by
    have same : afterHit r (ms Q) ((H-Z)/v.2)=
        ⟨(q*Z,Z),AcuteCapRates.turn q v.1 (-v.2)⟩ := by
      change (⟨advance r.origin r.direction ((H-Z)/v.2),reflected (ms Q) (v.1,-v.2)⟩ : Ray)=_
      rw [pos,AcuteCapRates.reflection right]
    exact .hit first (same.symm ▸ .nil _)
  exact follows_append path continuation

/-- A ray rising from the right mirror reaches the lower cap when
its crossing lies on that cap and to the right of the left support. -/
theorem follows_cap_after_rising_from_right_with_other_miss {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H Z u d B : ℝ} (ordered : p<q)
    (zPos : 0<Z) (below : Z<H) (up : 0<d)
    (gapEq : Z*(q*d-u)=B)
    (atRight : (q*Z,Z)∈(ms Q).closedSegment)
    (leftClear : p*H*d<H*u+B)
    (capEnds :
      min (ms C).startPoint.1 (ms C).endPoint.1*d≤H*u+B ∧
      H*u+B≤max (ms C).startPoint.1 (ms C).endPoint.1*d)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (near : base (ms C) H)
    (avoidOther : ∀ s<(H-Z)/d, ¬ClosedContact ⟨(q*Z,Z),(u,d)⟩ (ms D) s) :
    ClosedFollows ms [C] ⟨(q*Z,Z),(u,d)⟩ ⟨((H*u+B)/d,H),(u,-d)⟩ := by
  let r : Ray := ⟨(q*Z,Z),(u,d)⟩
  let t := (H-Z)/d
  let A := (H*u+B)/d
  have tEq : t*d=H-Z := div_mul_cancel₀ _ up.ne'
  have aEq : A*d=H*u+B := div_mul_cancel₀ _ up.ne'
  have tPos : 0<t := div_pos (sub_pos.mpr below) up
  have xEq : xAtHeight r H=A := by
    apply mul_right_cancel₀ up.ne'
    change (q*Z+t*u)*d=A*d
    have factor := congrArg (fun y : ℝ => y*u) tEq
    change t*d*u=(H-Z)*u at factor
    nlinarith only [factor,gapEq,aEq]
  have pos : advance r.origin r.direction t=(A,H) := by
    refine Prod.ext xEq ?_
    change Z+t*d=H
    linarith only [tEq]
  have candidate : ClosedContact r (ms C) t :=
    (horizontal_contact_exact near).mpr ⟨up.ne',rfl,tPos,
      xEq.symm ▸ (le_div_iff₀ up).mpr capEnds.1,
      xEq.symm ▸ (div_le_iff₀ up).mpr capEnds.2⟩
  have first : ClosedFirst ms r C t := by
    refine ⟨candidate,?_⟩
    intro i s before hit
    rcases complete i with same | same | same | same
    · subst i
      have support := side_at_closed_point left hit.2.1
      rw [sideValue_advance] at support
      have startSide : 0<sideValue p r.origin := by
        change 0<q*Z-p*Z
        rw [←sub_mul]
        exact mul_pos (sub_pos.mpr ordered) zPos
      have endSide : 0<sideValue p (advance r.origin r.direction t) := by
        rw [pos]
        change 0<A-p*H
        exact sub_pos.mpr ((lt_div_iff₀ up).mpr leftClear)
      rw [sideValue_advance] at endSide
      by_cases rate : 0≤sideValue p r.direction
      · exact (add_pos_of_pos_of_nonneg startSide (mul_nonneg hit.1.le rate)).ne' support
      · have earlier := mul_lt_mul_of_neg_right before (lt_of_not_ge rate)
        linarith only [support,endSide,earlier]
    · subst i
      exact ObtuseProjectionTrimming.no_contact_from_own_segment atRight hit
    · subst i
      exact before.ne (closed_contact_time_unique hit candidate)
    · subst i
      exact avoidOther s before hit
  have reflectedAtCap : afterHit r (ms C) t=⟨(A,H),(u,-d)⟩ := by
    change (⟨advance r.origin r.direction t,reflected (ms C) (u,d)⟩ : Ray)=_
    rw [pos,reflected_base near]
  exact .hit first (reflectedAtCap.symm ▸ .nil _)

/-- A ray rising from the right mirror reaches the lower cap when
its crossing lies on that cap and to the right of the left support. -/
theorem follows_cap_after_rising_from_right {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K Z u d B : ℝ} (ordered : p<q) (levels : H<K)
    (zPos : 0<Z) (below : Z<H) (up : 0<d)
    (gapEq : Z*(q*d-u)=B)
    (atRight : (q*Z,Z)∈(ms Q).closedSegment)
    (leftClear : p*H*d<H*u+B)
    (capEnds :
      min (ms C).startPoint.1 (ms C).endPoint.1*d≤H*u+B ∧
      H*u+B≤max (ms C).startPoint.1 (ms C).endPoint.1*d)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (near : base (ms C) H) (far : base (ms D) K) :
    ClosedFollows ms [C] ⟨(q*Z,Z),(u,d)⟩ ⟨((H*u+B)/d,H),(u,-d)⟩ := by
  apply follows_cap_after_rising_from_right_with_other_miss ms P Q C D ordered zPos below up
    gapEq atRight leftClear capEnds complete left near
  intro s before hit
  have level := level_at_closed_point far hit.2.1
  change Z+s*d=K at level
  have clock : (H-Z)/d*d=H-Z := div_mul_cancel₀ _ up.ne'
  linarith only [level,clock,levels,mul_lt_mul_of_pos_right before up]

noncomputable def rightReturnVelocity (p q α : ℝ) : Point :=
  let v := returnVelocity p α
  AcuteCapRates.turn q v.1 (-v.2)

theorem right_return_support_rate (p q α : ℝ) :
    q*(rightReturnVelocity p q α).2-(rightReturnVelocity p q α).1=
      q*(returnVelocity p α).2+(returnVelocity p α).1 := by
  have kick := AcuteCapRates.kick_eq q (returnVelocity p α).1 (-(returnVelocity p α).2)
  dsimp [rightReturnVelocity,AcuteCapRates.turn]
  linarith only [kick]

/-- The two cap returns preserve a common numerator across the right
reflection, so the final cap coordinate has only one denominator. -/
theorem follows_second_cap_after_under_tip {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q h H K X α : ℝ} (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (gap : 0<2*H*(returnVelocity p α).1+gapAtApex X h α)
    (rightRate : 0<q*(returnVelocity p α).2+(returnVelocity p α).1)
    (rightEnds :
      let B := 2*H*(returnVelocity p α).1+gapAtApex X h α
      let E := q*(returnVelocity p α).2+(returnVelocity p α).1
      min (ms Q).startPoint.2 (ms Q).endPoint.2*E≤B ∧
      B≤max (ms Q).startPoint.2 (ms Q).endPoint.2*E)
    (rightBelow : 2*H*(returnVelocity p α).1+gapAtApex X h α<
      H*(q*(returnVelocity p α).2+(returnVelocity p α).1))
    (path :
      let v := returnVelocity p α
      let Z := (2*H*v.1+gapAtApex X h α)/(q*v.2+v.1)
      ClosedFollows ms [P,C,Q] ⟨(X,h),(-α,-1)⟩ ⟨(q*Z,Z),rightReturnVelocity p q α⟩)
    (rises : 0<(rightReturnVelocity p q α).2)
    (leftClear : p*H*(rightReturnVelocity p q α).2<
      H*(rightReturnVelocity p q α).1+(2*H*(returnVelocity p α).1+gapAtApex X h α))
    (capEnds :
      let w := rightReturnVelocity p q α
      let B := 2*H*(returnVelocity p α).1+gapAtApex X h α
      min (ms C).startPoint.1 (ms C).endPoint.1*w.2≤H*w.1+B ∧
      H*w.1+B≤max (ms C).startPoint.1 (ms C).endPoint.1*w.2) :
    let w := rightReturnVelocity p q α
    let B := 2*H*(returnVelocity p α).1+gapAtApex X h α
    ClosedFollows ms [P,C,Q,C] ⟨(X,h),(-α,-1)⟩ ⟨((H*w.1+B)/w.2,H),(w.1,-w.2)⟩ := by
  let v := returnVelocity p α
  let w := rightReturnVelocity p q α
  let E := q*v.2+v.1
  let B := 2*H*v.1+gapAtApex X h α
  let Z := B/E
  have same : Z*(q*w.2-w.1)=B := by
    rw [show q*w.2-w.1=E from right_return_support_rate p q α]
    exact div_mul_cancel₀ _ rightRate.ne'
  have atRight : (q*Z,Z)∈(ms Q).closedSegment := tilted_closed right
    ((le_div_iff₀ rightRate).mpr rightEnds.1) ((div_le_iff₀ rightRate).mpr rightEnds.2)
  exact follows_append path (follows_cap_after_rising_from_right ms P Q C D ordered levels
    (div_pos gap rightRate) ((div_lt_iff₀ rightRate).mpr rightBelow) rises same atRight
    leftClear capEnds complete left near far)

open MirrorEndpointPerturbation ObtuseNearTipEscapeInterval

/-- The strict crossing inequalities after launch from the lower cap.
Clearing positive denominators keeps every test affine in the launch slope. -/
noncomputable def roundTripTests {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (source : Point) (p q H : ℝ) : List (ℝ → ℝ) :=
  let G := fun α => gapAtApex (capCoordinate source H α) H α
  let v := returnVelocity p
  let w := rightReturnVelocity p q
  let B := fun α => 2*H*(v α).1+G α
  let E := fun α => q*(v α).2+(v α).1
  let pLo := min (ms P).startPoint.2 (ms P).endPoint.2
  let pHi := max (ms P).startPoint.2 (ms P).endPoint.2
  let qLo := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let qHi := max (ms Q).startPoint.2 (ms Q).endPoint.2
  let cLo := min (ms C).startPoint.1 (ms C).endPoint.1
  let cHi := max (ms C).startPoint.1 (ms C).endPoint.1
  [ (fun α => α-p), (fun α => q-α), G,
    (fun α => (v α).2), rightApproach p q,
    (fun α => -G α-pLo*(α-p)), (fun α => pHi*(α-p)+G α),
    (fun α => qLo*(q-α)-G α), (fun α => qLo*rightApproach p q α-G α),
    (fun α => H*(v α).1+G α-cLo*(v α).2),
    (fun α => cHi*(v α).2-(H*(v α).1+G α)),
    (fun α => -(p*(v α).2+(v α).1)), E, B,
    (fun α => B α-qLo*E α), (fun α => qHi*E α-B α), (fun α => H*E α-B α),
    (fun α => (w α).2), (fun α => H*(w α).1+B α-p*H*(w α).2),
    (fun α => H*(w α).1+B α-cLo*(w α).2),
    (fun α => cHi*(w α).2-(H*(w α).1+B α)) ]

theorem each_round_trip_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {source : Point} {p q H : ℝ} {f : ℝ → ℝ}
    (member : f∈roundTripTests ms P Q C source p q H) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  simp only [roundTripTests,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp [capCoordinate,gapAtApex,rightReturnVelocity,rightApproach,returnVelocity,sideValue,
      AcuteCapRates.turn,AcuteCapRates.kick] <;>
    (try simp only [div_eq_mul_inv]) <;> ring

private theorem finite_round_trip_tests_near {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {source : Point} {p q H a : ℝ}
    (strict : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a) :
    HoldsNear a (fun α => ∀ f∈roundTripTests ms P Q C source p q H, 0<f α) := by
  let all := roundTripTests ms P Q C source p q H
  have enough (tests : List (ℝ → ℝ)) (subset : ∀ f∈tests, f∈all) :
      HoldsNear a (fun α => ∀ f∈tests, 0<f α) := by
    induction tests with
    | nil => exact ⟨1,zero_lt_one,by simp⟩
    | cons head tail ih =>
      have member : head∈all := subset head (by simp)
      have eq := each_round_trip_test_affine member a
      have positive : 0<head 0+(head 1-head 0)*a := eq ▸ strict head member
      have near := (affine_positive positive).imp (fun α sign =>
        (each_round_trip_test_affine member α).symm ▸ sign)
      have tailNear := ih (fun f belongs => subset f (List.mem_cons_of_mem _ belongs))
      exact (near.and tailNear).imp (fun α signs f found => by
        rcases List.mem_cons.mp found with rfl | inTail
        · exact signs.1
        · exact signs.2 f inTail)
  exact enough all (fun _ member => member)

/-- An open interval of normalized cap launches follows the same
four reflections whenever the crossing tests hold strictly at its center. -/
theorem under_tip_round_trip_interval {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (strict : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a) :
    HoldsNear a (fun α =>
      let X := capCoordinate source H α
      let v := returnVelocity p α
      let w := rightReturnVelocity p q α
      let B := 2*H*v.1+gapAtApex X H α
      ClosedFollows ms [P,C,Q,C] ⟨(X,H),(-α,-1)⟩ ⟨((H*w.1+B)/w.2,H),(w.1,-w.2)⟩) := by
  apply (finite_round_trip_tests_near strict).imp
  intro α tests
  simp only [roundTripTests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at tests
  obtain ⟨leftDen,rightDen,gap,up,approaches,leftLo,leftHi,miss,missReturn,
    capLo,capHi,leftRate,rightRate,secondGap,rightLo,rightHi,below,upRight,
    clearLeft,capRightLo,capRightHi,_⟩ := tests
  have firstPair := follows_left_and_cap_of_under_tip ms P Q C D positive le_rfl levels
    leftDen rightDen gap up approaches complete left right near far
    ⟨(sub_pos.mp leftLo).le,by linarith only [leftHi]⟩ (sub_pos.mp miss) (sub_pos.mp missReturn)
    ⟨(sub_pos.mp capLo).le,(sub_pos.mp capHi).le⟩
  have nextRight := follows_right_after_under_tip_cap ms P Q C D levels up complete left right near far
    firstPair (neg_nonneg.mp leftRate.le) rightRate secondGap
    ⟨(sub_pos.mp rightLo).le,(sub_pos.mp rightHi).le⟩ (sub_pos.mp below)
  exact follows_second_cap_after_under_tip ms P Q C D ordered levels complete left right near far
    secondGap rightRate ⟨(sub_pos.mp rightLo).le,(sub_pos.mp rightHi).le⟩ (sub_pos.mp below)
    nextRight upRight (sub_pos.mp clearLeft) ⟨(sub_pos.mp capRightLo).le,(sub_pos.mp capRightHi).le⟩

noncomputable def roundTripScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨(1,-(1/2)),(-4,2),by intro same; norm_num at same⟩
  | 1 => ⟨((2/5),(1/5)),(12,6),by intro same; norm_num at same⟩
  | 2 => ⟨(-(17/10),1),((17/10),1),by intro same; norm_num at same⟩
  | _ => ⟨(-9,5),(9,5),by intro same; norm_num at same⟩

private theorem scene_index_0 : (0 : Fin 4).val=0 := rfl
private theorem scene_index_1 : (1 : Fin 4).val=1 := rfl
private theorem scene_index_2 : (2 : Fin 4).val=2 := rfl
private theorem scene_index_3 : (3 : Fin 4).val=3 := rfl

theorem under_tip_round_trip_example :
    HoldsNear (4/5) (fun α =>
      ∃ a, ClosedFollows roundTripScene [0,2,1,2]
        ⟨(capCoordinate ((103/100),(9/10)) 1 α,1),(-α,-1)⟩ a) := by
  have intervals := under_tip_round_trip_interval roundTripScene 0 1 2 3
    (source := ((103/100),(9/10))) (a := (4/5)) (p := -2) (q := 2) (H := 1) (K := 5)
  have holds : HoldsNear (4/5) (fun α =>
      let X := capCoordinate ((103/100),(9/10)) 1 α
      let v := returnVelocity (-2) α
      let w := rightReturnVelocity (-2) 2 α
      let B := 2*1*v.1+gapAtApex X 1 α
      ClosedFollows roundTripScene [0,2,1,2] ⟨(X,1),(-α,-1)⟩
        ⟨((1*w.1+B)/w.2,1),(w.1,-w.2)⟩) := by
    apply intervals
    · norm_num
    · norm_num
    · norm_num
    · intro i
      have bound := i.isLt
      have choices : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
      rcases choices with equal | equal | equal | equal
      · exact .inl (Fin.ext equal)
      · exact .inr (.inl (Fin.ext equal))
      · exact .inr (.inr (.inl (Fin.ext equal)))
      · exact .inr (.inr (.inr (Fin.ext equal)))
    all_goals try norm_num [roundTripScene,scene_index_0,scene_index_1,scene_index_2,scene_index_3,side,base]
    simp only [roundTripTests,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    norm_num [roundTripScene,scene_index_0,scene_index_1,scene_index_2,scene_index_3,capCoordinate,
      gapAtApex,rightApproach,returnVelocity,rightReturnVelocity,sideValue,AcuteCapRates.turn,
      AcuteCapRates.kick]
  exact holds.imp (fun _ path => ⟨_,path⟩)

#print axioms first_right_of_positive_gap
#print axioms first_right_of_positive_gap_with_clearance
#print axioms first_right_from_cap_with_other_miss
#print axioms follows_right_after_under_tip_cap
#print axioms follows_cap_after_rising_from_right
#print axioms follows_cap_after_rising_from_right_with_other_miss
#print axioms right_return_support_rate
#print axioms follows_second_cap_after_under_tip
#print axioms under_tip_round_trip_interval
#print axioms under_tip_round_trip_example

#print axioms each_round_trip_test_affine

end OMA.S_mo_286155.ObtuseUnderTipRightReturn
