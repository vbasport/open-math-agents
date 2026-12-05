import ObtuseMixedCapClearance

namespace OMA.S_mo_286155.ObtuseLeftFarEscapeWindow

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseLeftNearLeftEscape
open ObtuseUnderTipRightReturn ObtuseUnderTipSecondCapSplit ObtuseSignedCapRecurrence ObtuseMixedCapRecurrence
open ObtuseMixedCapClearance ObtuseNearTipEscapeInterval MirrorEndpointPerturbation
open ObtuseThreeBounceWindow ObtuseMixedProjection

/-- A departure from the lower cap can hit the left tilt above
the apex, bypass the lower cap on ascent and descent, and leave
above the upper left tip and below the lower right tip. -/
theorem follows_left_to_far_from_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (ordered : p<q) (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (tests :
      let d := s.velocity.2
      let u := s.velocity.1
      let G := s.gap
      let L := -(p*d+u)
      let v := capLeftVelocity p s
      0<d ∧ 0<L ∧ G<0 ∧ G<H*(q*d+u) ∧
      min (ms P).startPoint.2 (ms P).endPoint.2*L< -G ∧
      -G<max (ms P).startPoint.2 (ms P).endPoint.2*L ∧ -G<H*L ∧
      0<v.2 ∧ K*v.1+G<q*K*v.2 ∧
      H*v.1+G<min (ms C).startPoint.1 (ms C).endPoint.1*v.2 ∧
      min (ms D).startPoint.1 (ms D).endPoint.1*v.2<K*v.1+G ∧
      K*v.1+G<max (ms D).startPoint.1 (ms D).endPoint.1*v.2) :
    ClosedFollows ms [P,D] (s.ray H) ((s.reflect p K).ray K) := by
  let d := s.velocity.2
  let u := s.velocity.1
  let G := s.gap
  let L := -(p*d+u)
  let X := (G-H*u)/d
  let Y := -G/L
  let v := capLeftVelocity p s
  let r : Ray := ⟨(p*Y,Y),v⟩
  let t := (K-Y)/v.2
  let W := (K*v.1+G)/v.2
  let z : Ray := ⟨(W,K),(v.1,-v.2)⟩
  obtain ⟨down,leftRate,gap,inside,leftLo,leftHi,leftBelow,up,qClear,capMiss,farLo,farHi⟩ := tests
  have gapEq : X*d+H*u=G := by
    dsimp only [X]
    rw [div_mul_cancel₀ _ down.ne']
    ring
  have xInside : X<q*H := by
    apply (div_lt_iff₀ down).mpr
    change G-H*u<q*H*d
    change G<H*(q*d+u) at inside
    nlinarith only [inside]
  have leftEnds : min (ms P).startPoint.2 (ms P).endPoint.2*L≤ -G ∧
     -G≤max (ms P).startPoint.2 (ms P).endPoint.2*L := ⟨leftLo.le,leftHi.le⟩
  obtain ⟨first,point⟩ := first_left_after_cap_with_clearance ms P Q C D
    levels down gapEq leftRate leftEnds leftBelow (.inr ⟨ordered,xInside,gap.le⟩)
    complete left right near far
  change advance (s.ray H).origin (s.ray H).direction ((H-Y)/d)=(p*Y,Y) at point
  have firstRay : afterHit (s.ray H) (ms P) ((H-Y)/d)=r := by
    change (⟨advance _ _ _,reflected (ms P) (u,-d)⟩ : Ray)=r
    rw [point,AcuteCapRates.reflection left]
    rfl
  have yPositive : 0<Y := div_pos (neg_pos.mpr gap) leftRate
  have yBelow : Y<H := (div_lt_iff₀ leftRate).mpr leftBelow
  have yEq : Y*L= -G := div_mul_cancel₀ _ leftRate.ne'
  have atLeft : (p*Y,Y)∈(ms P).closedSegment :=
    tilted_closed left ((le_div_iff₀ leftRate).mpr leftEnds.1) ((div_le_iff₀ leftRate).mpr leftEnds.2)
  have normal : v.1-p*v.2=L := by
    have kick := AcuteCapRates.kick_eq p u (-d)
    dsimp [v,L,capLeftVelocity,AcuteCapRates.turn]
    linarith only [kick]
  have invariant (k : ℝ) : (p*Y+k*v.1)*v.2-(Y+k*v.2)*v.1=G := by
    have mul := congrArg (fun x : ℝ => Y*x) normal
    change Y*(v.1-p*v.2)=Y*L at mul
    nlinarith only [mul,yEq]
  have tEq : t*v.2=K-Y := div_mul_cancel₀ _ up.ne'
  have tPositive : 0<t := div_pos (sub_pos.mpr (yBelow.trans levels)) up
  have wEq : W*v.2=K*v.1+G := div_mul_cancel₀ _ up.ne'
  have yAtFar : Y+t*v.2=K := by linarith only [tEq]
  have xAtFar : xAtHeight r K=W := by
    apply mul_right_cancel₀ up.ne'
    have carried := invariant t
    rw [yAtFar] at carried
    change (p*Y+t*v.1)*v.2=W*v.2
    linarith only [carried,wEq]
  have farPosition : advance r.origin r.direction t=(W,K) := Prod.ext xAtFar yAtFar
  have farContact : ClosedContact r (ms D) t := (horizontal_contact_exact far).mpr
    ⟨up.ne',rfl,tPositive,xAtFar.symm ▸ (le_div_iff₀ up).mpr farLo.le,
      xAtFar.symm ▸ (div_le_iff₀ up).mpr farHi.le⟩
  have second : ClosedFirst ms r D t := by
    refine ⟨farContact,?_⟩
    intro i τ before hit
    rcases complete i with eq | eq | eq | eq
    · subst i
      exact ObtuseProjectionTrimming.no_contact_from_own_segment atLeft hit
    · subst i
      have atStart : sideValue q r.origin<0 := by
        change p*Y-q*Y<0
        rw [←sub_mul]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr ordered) yPositive
      have atFar : sideValue q (advance r.origin r.direction t)<0 := by
        rw [farPosition]
        change W-q*K<0
        exact sub_neg.mpr ((div_lt_iff₀ up).mpr (by simpa [mul_comm q K] using qClear))
      have eq := side_at_closed_point right hit.2.1
      have interpolate : t*sideValue q (advance r.origin r.direction τ)=
          (t-τ)*sideValue q r.origin+τ*sideValue q (advance r.origin r.direction t) := by
        rw [sideValue_advance,sideValue_advance]
        ring
      have inside := add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr before) atStart)
        (mul_neg_of_pos_of_neg hit.1 atFar)
      rw [eq,mul_zero] at interpolate
      exact inside.ne interpolate.symm
    · subst i
      have height := level_at_closed_point near hit.2.1
      change Y+τ*v.2=H at height
      have projected := invariant τ
      rw [height] at projected
      have member := hit.2.1
      change (p*Y+τ*v.1,Y+τ*v.2)∈(ms C).closedSegment at member
      rw [height] at member
      have low := ((ObtuseCornerReduction.horizontal_closed near _).mp member).1
      linarith only [projected,capMiss,mul_le_mul_of_nonneg_right low up.le]
    · subst i
      exact before.ne (closed_contact_time_unique hit farContact)
  have farRay : afterHit r (ms D) t=z := by
    change (⟨advance _ _ _,reflected (ms D) v⟩ : Ray)=z
    rw [farPosition,reflected_base far]
  have endState : z=(s.reflect p K).ray K := by
    change (⟨(W,K),(v.1,-v.2)⟩ : Ray)=
      ⟨(((G+2*K*v.1)-K*v.1)/v.2,K),(v.1,-v.2)⟩
    have numerator : G+2*K*v.1-K*v.1=K*v.1+G := by ring
    rw [numerator]
  exact .hit first (firstRay.symm ▸ .hit second ((farRay.trans endState).symm ▸ .nil _))

/-- A departure from the lower cap can hit the left tilt above
the apex, bypass the lower cap on ascent and descent, and leave
above the upper left tip and below the lower right tip. -/
theorem escape_left_far_from_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (ordered : p<q) (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (tests :
      let d := s.velocity.2
      let u := s.velocity.1
      let G := s.gap
      let L := -(p*d+u)
      let v := capLeftVelocity p s
      let J := G+2*K*v.1
      0<d ∧ 0<L ∧ G<0 ∧ G<H*(q*d+u) ∧
      min (ms P).startPoint.2 (ms P).endPoint.2*L< -G ∧
      -G<max (ms P).startPoint.2 (ms P).endPoint.2*L ∧ -G<H*L ∧
      0<v.2 ∧ K*v.1+G<q*K*v.2 ∧
      H*v.1+G<min (ms C).startPoint.1 (ms C).endPoint.1*v.2 ∧
      min (ms D).startPoint.1 (ms D).endPoint.1*v.2<K*v.1+G ∧
      K*v.1+G<max (ms D).startPoint.1 (ms D).endPoint.1*v.2 ∧
      0< -(p*v.2+v.1) ∧ 0<q*v.2+v.1 ∧
      max (ms P).startPoint.2 (ms P).endPoint.2*(-(p*v.2+v.1))< -J ∧
      J<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*v.2+v.1) ∧
      J-H*v.1<min (ms C).startPoint.1 (ms C).endPoint.1*v.2) :
    EscapesWithReflectingTips ms (s.ray H) := by
  let v := capLeftVelocity p s
  let G := s.gap
  let J := G+2*K*v.1
  let W := (K*v.1+G)/v.2
  let z : Ray := ⟨(W,K),(v.1,-v.2)⟩
  obtain ⟨down,leftRate,gap,inside,leftLo,leftHi,leftBelow,up,qClear,capMiss,farLo,farHi,
    exitP,exitQ,missP,missQ,missC⟩ := tests
  have paths := follows_left_to_far_from_cap ms P Q C D ordered levels s complete left right near far
    ⟨down,leftRate,gap,inside,leftLo,leftHi,leftBelow,up,qClear,capMiss,farLo,farHi⟩
  have endState : (s.reflect p K).ray K=z := by
    change (⟨(((G+2*K*v.1)-K*v.1)/v.2,K),(v.1,-v.2)⟩ : Ray)=
      ⟨(W,K),(v.1,-v.2)⟩
    have numerator : G+2*K*v.1-K*v.1=K*v.1+G := by ring
    rw [numerator]
  rw [endState] at paths
  have wEq : W*v.2=K*v.1+G := div_mul_cancel₀ _ up.ne'
  refine ⟨[P,D],z,paths,fun zero => (neg_ne_zero.mpr up.ne') (congrArg Prod.snd zero),?_⟩
  intro i τ hit
  have carried : (W+τ*v.1)*v.2+(K+τ*(-v.2))*v.1=J := by
    dsimp only [J]
    nlinarith only [wEq]
  rcases complete i with eq | eq | eq | eq
  · subst i
    have support := side_at_closed_point left hit.2.1
    change W+τ*v.1-p*(K+τ*(-v.2))=0 at support
    rw [sub_eq_zero.mp support] at carried
    have high := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).2
    change K+τ*(-v.2)≤max (ms P).startPoint.2 (ms P).endPoint.2 at high
    have bound := mul_le_mul_of_nonneg_right high exitP.le
    nlinarith only [carried,bound,missP]
  · subst i
    have support := side_at_closed_point right hit.2.1
    change W+τ*v.1-q*(K+τ*(-v.2))=0 at support
    rw [sub_eq_zero.mp support] at carried
    have low := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).1
    change min (ms Q).startPoint.2 (ms Q).endPoint.2≤K+τ*(-v.2) at low
    have bound := mul_le_mul_of_nonneg_right low exitQ.le
    nlinarith only [carried,bound,missQ]
  · subst i
    have level := level_at_closed_point near hit.2.1
    change K+τ*(-v.2)=H at level
    rw [level] at carried
    have member := hit.2.1
    change (W+τ*v.1,K+τ*(-v.2))∈(ms C).closedSegment at member
    rw [level] at member
    have low := ((ObtuseCornerReduction.horizontal_closed near _).mp member).1
    linarith only [carried,missC,mul_le_mul_of_nonneg_right low up.le]
  · subst i
    have height := level_at_closed_point far hit.2.1
    change K+τ*(-v.2)=K at height
    linarith only [height,mul_pos hit.1 up]

noncomputable def initialCapState (source : Point) (H α : ℝ) : CapState :=
  ⟨gapAtApex (capCoordinate source H α) H α,(-α,1)⟩

noncomputable def leftFarEscapeTests {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K : ℝ) (source : Point) : List (ℝ → ℝ) :=
  let G := fun α => (initialCapState source H α).gap
  let L := fun α => α-p
  let v := fun α => returnVelocity p α
  let J := fun α => G α+2*K*(v α).1
  let LP := fun α => -(p*(v α).2+(v α).1)
  let RQ := fun α => q*(v α).2+(v α).1
  [ L, (fun α => -G α), (fun α => H*(q-α)-G α),
    (fun α => -G α-min (ms P).startPoint.2 (ms P).endPoint.2*L α),
    (fun α => max (ms P).startPoint.2 (ms P).endPoint.2*L α+G α),
    (fun α => H*L α+G α), (fun α => (v α).2),
    (fun α => q*K*(v α).2-(K*(v α).1+G α)),
    (fun α => min (ms C).startPoint.1 (ms C).endPoint.1*(v α).2-(H*(v α).1+G α)),
    (fun α => K*(v α).1+G α-min (ms D).startPoint.1 (ms D).endPoint.1*(v α).2),
    (fun α => max (ms D).startPoint.1 (ms D).endPoint.1*(v α).2-(K*(v α).1+G α)),
    LP, RQ, (fun α => -J α-max (ms P).startPoint.2 (ms P).endPoint.2*LP α),
    (fun α => min (ms Q).startPoint.2 (ms Q).endPoint.2*RQ α-J α),
    (fun α => min (ms C).startPoint.1 (ms C).endPoint.1*(v α).2-(J α-H*(v α).1)) ]

theorem left_far_escape_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {p q H K : ℝ} {source : Point}
    {f : ℝ → ℝ} (member : f∈leftFarEscapeTests ms P Q C D p q H K source) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  simp only [leftFarEscapeTests,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    dsimp [initialCapState,capCoordinate,gapAtApex,returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick] <;>
    (try simp only [div_eq_mul_inv]) <;> ring

theorem initial_cap_state_affine (source : Point) (H : ℝ) :
    CapState.IsAffine (initialCapState source H) := by
  intro α
  dsimp [initialCapState,CapState.interpolate,gapAtApex,capCoordinate]
  congr 1
  · ring
  · apply Prod.ext <;> dsimp <;> ring

theorem initial_cap_state_ray (source : Point) (H α : ℝ) :
    (initialCapState source H α).ray H=⟨(capCoordinate source H α,H),(-α,-1)⟩ := by
  dsimp [initialCapState,CapState.ray,gapAtApex]
  congr 1
  apply Prod.ext
  · simp only [div_one]
    ring
  · rfl

/-- A strict three-reflection witness certifies an open interval of
escaping launch directions from the physical source. -/
theorem open_escape_left_far_from_source {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (aimLo : max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a)
    (aimHi : capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (strict : ∀ f∈leftFarEscapeTests ms P Q C D p q H K source, 0<f a) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) := by
  apply cap_escape_fan_from_source ms P Q C D levels complete left right near far
    below sourceLeft sourceRight aimLo aimHi
  apply (list_positive_near_of_affine _
    (fun _ member => left_far_escape_test_affine member) strict).imp
  intro α tests
  simp only [leftFarEscapeTests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at tests
  obtain ⟨leftRate,gap,inside,leftLo,leftHi,leftBelow,up,qClear,capMiss,farLo,farHi,
    exitP,exitQ,missP,missQ,missC,_⟩ := tests
  have raw := escape_left_far_from_cap ms P Q C D ordered levels (initialCapState source H α)
    complete left right near far
  have escaped := raw (by
    dsimp [initialCapState,capLeftVelocity,returnVelocity] at *
    simp only [mul_one,neg_add_rev,neg_neg,sub_eq_add_neg] at *
    refine ⟨zero_lt_one,by linarith only [leftRate],neg_pos.mp gap,?_,?_,?_,?_,up,
      by linarith only [qClear],by linarith only [capMiss],sub_pos.mp farLo,by linarith only [farHi],exitP,exitQ,
      sub_pos.mp missP,by linarith only [missQ],by linarith only [missC]⟩ <;>
      linarith only [inside,leftLo,leftHi,leftBelow])
  rwa [initial_cap_state_ray] at escaped

#print axioms initial_cap_state_affine
#print axioms initial_cap_state_ray
#print axioms follows_left_to_far_from_cap
#print axioms escape_left_far_from_cap
#print axioms open_escape_left_far_from_source

end OMA.S_mo_286155.ObtuseLeftFarEscapeWindow
