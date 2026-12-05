import ObtuseUnderTipSecondCapSplit

namespace OMA.S_mo_286155.ObtuseUnderTipEscapeFan

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseThreeBounceWindow ObtuseUnderTipRightReturn ObtuseUnderTipSecondCapSplit
open ObtuseNearTipEscapeInterval MirrorEndpointPerturbation ObtuseHorizontalFrequency
open ObtuseMixedProjection ObtuseFullCapInterval

noncomputable def finalLeftVelocity (p q α : ℝ) : Point :=
  let w := rightReturnVelocity p q α
  AcuteCapRates.turn p w.1 (-w.2)

noncomputable def finalRightVelocity (p q α : ℝ) : Point :=
  let u := finalLeftVelocity p q α
  AcuteCapRates.turn q u.1 u.2

noncomputable def capExitVelocity (p q : ℝ) (w : Point) : Point :=
  let u := AcuteCapRates.turn p w.1 (-w.2)
  AcuteCapRates.turn q u.1 u.2

/-- Strict margins for the final two contacts, with the common
positive vertical-speed denominator removed. -/
noncomputable def capExitTests {n : ℕ} (ms : Fin n → Mirror) (P Q : Fin n)
    (p q H : ℝ) (B : ℝ → ℝ) (w : ℝ → Point) : List (ℝ → ℝ) :=
  let u := fun α => AcuteCapRates.turn p (w α).1 (-(w α).2)
  let EL := fun α => -(p*(w α).2+(w α).1)
  let ER := fun α => q*(w α).2+(w α).1
  let R := fun α => q*(u α).2-(u α).1
  [ (fun α => (w α).2), EL, ER, B, (fun α => (u α).2), R,
    (fun α => -B α-min (ms P).startPoint.2 (ms P).endPoint.2*EL α),
    (fun α => max (ms P).startPoint.2 (ms P).endPoint.2*EL α+B α),
    (fun α => B α-min (ms Q).startPoint.2 (ms Q).endPoint.2*R α),
    (fun α => max (ms Q).startPoint.2 (ms Q).endPoint.2*R α-B α),
    (fun α => H*R α-B α) ]

noncomputable def finalContactTests {n : ℕ} (ms : Fin n → Mirror) (P Q : Fin n)
    (source : Point) (p q H : ℝ) : List (ℝ → ℝ) :=
  capExitTests ms P Q p q H (secondCapGap source p q H) (rightReturnVelocity p q)

theorem turn_divide (k d x y : ℝ) :
    AcuteCapRates.turn k (x/d) (y/d)=
      ((AcuteCapRates.turn k x y).1/d,(AcuteCapRates.turn k x y).2/d) := by
  apply Prod.ext <;> dsimp [AcuteCapRates.turn,AcuteCapRates.kick] <;>
    simp only [div_eq_mul_inv] <;> ring

/-- A positive gap and two tilted contacts give escape from an
arbitrary signed cap departure with the indicated clearance. -/
theorem escape_two_tilts_from_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K α : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (g : ℝ → ℝ) (velocity : ℝ → Point)
    (strict : ∀ f∈capExitTests ms P Q p q H g velocity, 0<f α)
    (belowTip : g α<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*(velocity α).2+(velocity α).1))
    (exit : (0<(capExitVelocity p q (velocity α)).2 ∧
       max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
       max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∨
      ((capExitVelocity p q (velocity α)).2≤0 ∧ 0≤sideValue p (capExitVelocity p q (velocity α)))) :
    let w := velocity α
    EscapesWithReflectingTips ms ⟨((g α-H*w.1)/w.2,H),(w.1,-w.2)⟩ := by
  let w := velocity α
  let G := g α
  let W := (G-H*w.1)/w.2
  let β := -w.1/w.2
  let u := AcuteCapRates.turn p w.1 (-w.2)
  let z := capExitVelocity p q w
  let EL := -(p*w.2+w.1)
  let ER := q*w.2+w.1
  let R := q*u.2-u.1
  simp only [capExitTests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at strict
  obtain ⟨dPos,leftRate,rightRate,gap,leftUp,rightApproachPos,leftLo,leftHi,rightLo,rightHi,rightH,_⟩ := strict
  have d : 0<w.2 := dPos
  have leftNorm : β-p=EL/w.2 := by
    apply (eq_div_iff d.ne').mpr
    dsimp [β,EL]
    rw [sub_mul,div_mul_cancel₀ _ d.ne']
    ring
  have rightNorm : q-β=ER/w.2 := by
    apply (eq_div_iff d.ne').mpr
    dsimp [β,ER]
    rw [sub_mul,div_mul_cancel₀ _ d.ne']
    ring
  have gapNorm : gapAtApex W H β=G/w.2 := by
    apply (eq_div_iff d.ne').mpr
    have wEq : W*w.2=G-H*w.1 := div_mul_cancel₀ _ d.ne'
    have bEq : β*w.2= -w.1 := div_mul_cancel₀ _ d.ne'
    dsimp only [gapAtApex]
    have product := congrArg (fun a : ℝ => H*a) bEq
    change H*(β*w.2)=H*(-w.1) at product
    nlinarith only [product,wEq]
  have reflectedNorm : returnVelocity p β=(u.1/w.2,u.2/w.2) := by
    change AcuteCapRates.turn p (-β) (-1)=_
    rw [show -β=w.1/w.2 by simp [β,neg_div],show (-1:ℝ)=(-w.2)/w.2 by rw [neg_div,div_self d.ne']]
    exact turn_divide p w.2 w.1 (-w.2)
  have finalNorm : exitVelocity p q β=(z.1/w.2,z.2/w.2) := by
    dsimp only [exitVelocity]
    rw [reflectedNorm]
    exact turn_divide q w.2 u.1 u.2
  have approachNorm : rightApproach p q β=R/w.2 := by
    dsimp only [rightApproach]
    rw [reflectedNorm]
    change -(u.1/w.2-q*(u.2/w.2))=R/w.2
    rw [←mul_div_assoc,←sub_div,←neg_div]
    congr 1
    dsimp [R]
    ring
  have leftDen : 0<β-p := leftNorm.symm ▸ div_pos leftRate d
  have rightDen : 0<q-β := rightNorm.symm ▸ div_pos rightRate d
  have gapPositive : 0<gapAtApex W H β := gapNorm.symm ▸ div_pos gap d
  have upward : 0<(returnVelocity p β).2 := by rw [reflectedNorm]; exact div_pos leftUp d
  have approaches : 0<rightApproach p q β := approachNorm.symm ▸ div_pos rightApproachPos d
  have leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(β-p)≤ -gapAtApex W H β ∧
      -gapAtApex W H β≤max (ms P).startPoint.2 (ms P).endPoint.2*(β-p) := by
    rw [leftNorm,gapNorm,←neg_div,←mul_div_assoc,←mul_div_assoc]
    refine ⟨(div_le_div_iff_of_pos_right d).mpr (sub_pos.mp leftLo).le,?_⟩
    apply (div_le_div_iff_of_pos_right d).mpr
    change 0<max (ms P).startPoint.2 (ms P).endPoint.2*EL+G at leftHi
    linarith only [leftHi]
  have miss : gapAtApex W H β<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-β) := by
    rw [gapNorm,rightNorm,←mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right d).mpr belowTip
  have rightEnds :
      min (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q β≤gapAtApex W H β ∧
      gapAtApex W H β≤max (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q β := by
    rw [gapNorm,approachNorm,←mul_div_assoc,←mul_div_assoc]
    exact ⟨(div_le_div_iff_of_pos_right d).mpr (sub_pos.mp rightLo).le,
      (div_le_div_iff_of_pos_right d).mpr (sub_pos.mp rightHi).le⟩
  have rightBelow : gapAtApex W H β<H*rightApproach p q β := by
    rw [gapNorm,approachNorm,←mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right d).mpr (sub_pos.mp rightH)
  have normalized : EscapesWithReflectingTips ms ⟨(W,H),(-β,-1)⟩ := by
    rcases exit with ⟨rises,nearEnd,farEnd⟩ | ⟨descends,away⟩
    · apply escape_rising_of_right_tip_window ms P Q C D positive le_rfl levels ordered
        leftDen rightDen gapPositive upward approaches complete left right near far
        leftEnds miss rightEnds rightBelow _ nearEnd farEnd
      rw [finalNorm]
      exact div_pos rises d
    · apply escape_of_right_tip_window_below_near ms P Q C D positive le_rfl levels ordered
        leftDen rightDen gapPositive upward approaches complete left right near far
        leftEnds miss rightEnds rightBelow
      · rw [finalNorm]
        exact div_nonpos_of_nonpos_of_nonneg descends d.le
      · rw [finalNorm]
        change 0≤z.1/w.2-p*(z.2/w.2)
        rw [←mul_div_assoc,←sub_div]
        exact div_nonneg away d.le
  have scaled := ObtuseNearApexEscape.rescale_tip_escape d normalized
  have same : rescale w.2 ⟨(W,H),(-β,-1)⟩=⟨(W,H),(w.1,-w.2)⟩ := by
    dsimp [rescale]
    congr 1
    rw [mul_comm w.2,neg_mul,div_mul_cancel₀ _ d.ne']
    simp
  change EscapesWithReflectingTips ms ⟨(W,H),(w.1,-w.2)⟩
  rwa [same] at scaled

/-- After the four-reflection round trip, these margins give the
same two-reflection escape test as a normalized launch from the cap. -/
theorem escape_from_second_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K α : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (strict : ∀ f∈finalContactTests ms P Q source p q H, 0<f α)
    (belowTip : secondCapTipTest source p q H (min (ms Q).startPoint.2 (ms Q).endPoint.2) α<0)
    (exit : (0<(finalRightVelocity p q α).2 ∧
       max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
       max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∨
      ((finalRightVelocity p q α).2≤0 ∧ 0≤sideValue p (finalRightVelocity p q α))) :
    let X := capCoordinate source H α
    let w := rightReturnVelocity p q α
    let B := 2*H*(returnVelocity p α).1+gapAtApex X H α
    EscapesWithReflectingTips ms ⟨((H*w.1+B)/w.2,H),(w.1,-w.2)⟩ := by
  let X := capCoordinate source H α
  let w := rightReturnVelocity p q α
  let B := 2*H*(returnVelocity p α).1+gapAtApex X H α
  have same : secondCapGap source p q H α-H*w.1=H*w.1+B := by
    dsimp [secondCapGap,w,B,X]
    ring
  have miss := sub_neg.mp belowTip
  have escaped := escape_two_tilts_from_cap ms P Q C D positive ordered levels complete left right near far
    (secondCapGap source p q H) (rightReturnVelocity p q) strict miss exit
  change EscapesWithReflectingTips ms ⟨((secondCapGap source p q H α-H*w.1)/w.2,H),(w.1,-w.2)⟩ at escaped
  rwa [same] at escaped

private theorem final_contact_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {source : Point} {p q H : ℝ} {f : ℝ → ℝ}
    (member : f∈finalContactTests ms P Q source p q H) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  simp only [finalContactTests,capExitTests,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp [secondCapGap,capCoordinate,gapAtApex,finalLeftVelocity,rightReturnVelocity,
      returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick] <;>
    simp only [div_eq_mul_inv] <;> ring

private theorem final_velocity_affine (p q : ℝ) (coordinate : Point → ℝ)
    (linear : ∀ a : Point, coordinate a=a.1*coordinate (1,0)+a.2*coordinate (0,1))
    (α : ℝ) :
    coordinate (finalRightVelocity p q α)=coordinate (finalRightVelocity p q 0)+
      (coordinate (finalRightVelocity p q 1)-coordinate (finalRightVelocity p q 0))*α := by
  rw [linear (finalRightVelocity p q α),linear (finalRightVelocity p q 0),linear (finalRightVelocity p q 1)]
  dsimp [finalRightVelocity,finalLeftVelocity,rightReturnVelocity,returnVelocity,
    AcuteCapRates.turn,AcuteCapRates.kick]
  simp only [div_eq_mul_inv]
  ring

private theorem preserve_positive {f : ℝ → ℝ} {a : ℝ}
    (affine : ∀ α, f α=f 0+(f 1-f 0)*α) (positive : 0<f a) :
    HoldsNear a (fun α => 0<f α) := by
  exact (affine_positive (affine a ▸ positive)).imp (fun α h => (affine α).symm ▸ h)

/-- The final escape conditions persist near a verified round trip. -/
theorem escape_near_second_cap_while_missing_tip {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (aimLo : max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a)
    (aimHi : capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (trip : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a)
    (strict : ∀ f∈finalContactTests ms P Q source p q H, 0<f a)
    (exit : (0<(finalRightVelocity p q a).2 ∧
       max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
       max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∨
      ((finalRightVelocity p q a).2<0 ∧ 0<sideValue p (finalRightVelocity p q a))): 
    HoldsNear a (fun α =>
      secondCapTipTest source p q H (min (ms Q).startPoint.2 (ms Q).endPoint.2) α<0 →
      EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H)) := by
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
  have tripNear := under_tip_round_trip_interval ms P Q C D positive ordered levels complete
    left right near far trip
  have finalNear := list_positive_near_of_affine _ (fun _ member => final_contact_test_affine member) strict
  have exits : HoldsNear a (fun α =>
      (0<(finalRightVelocity p q α).2 ∧ max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
       max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∨
      ((finalRightVelocity p q α).2≤0 ∧ 0≤sideValue p (finalRightVelocity p q α))) := by
    rcases exit with ⟨up,nearEnd,farEnd⟩ | ⟨down,away⟩
    · apply (preserve_positive (final_velocity_affine p q Prod.snd (fun _ => by dsimp; ring)) up).imp
      exact fun _ rising => .inl ⟨rising,nearEnd,farEnd⟩
    · have desc := preserve_positive
        (final_velocity_affine p q (fun z => -z.2) (fun _ => by dsimp; ring)) (neg_pos.mpr down)
      have side := preserve_positive
        (final_velocity_affine p q (sideValue p) (fun _ => by dsimp [sideValue]; ring)) away
      exact (desc.and side).imp (fun _ both => .inr ⟨(neg_pos.mp both.1).le,both.2.le⟩)
  apply ((nearLow.and nearHigh).and (tripNear.and (finalNear.and exits))).imp
  intro α shared avoiding
  obtain ⟨⟨aimLeft,aimRight⟩,walk,margins,exitTest⟩ := shared
  let X := capCoordinate source H α
  have onCap : (X,H)∈(ms C).closedSegment :=
    (ObtuseCornerReduction.horizontal_closed near X).mpr
      ⟨(le_max_right _ _).trans aimLeft.le,aimRight.le.trans (min_le_right _ _)⟩
  have first := cap_aim_first ms P Q C D complete left right near far below levels sourceLeft sourceRight
    ((le_max_left _ _).trans_lt aimLeft) (aimRight.trans_le (min_le_left _ _)) onCap
  have tail := escape_from_second_cap ms P Q C D positive ordered levels complete left right near far
    margins avoiding exitTest
  exact escape_through_cap_of_normalized_departure near below first
    (ObtuseCapTipHandoff.prepend_closed_prefix walk tail)

/-- On the side of the second right-tip dividing aim that
misses the tip, the verified round trip can be followed by
two more tilted reflections and escape from the original source. -/
theorem escape_interval_after_second_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (aimLo : max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a)
    (aimHi : capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (trip : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a)
    (strict : ∀ f∈finalContactTests ms P Q source p q H, 0<f a)
    (atTip : secondCapTipTest source p q H (min (ms Q).startPoint.2 (ms Q).endPoint.2) a=0)
    (exit : (0<(finalRightVelocity p q a).2 ∧
       max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
       max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∨
      ((finalRightVelocity p q a).2<0 ∧ 0<sideValue p (finalRightVelocity p q a))) :
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    let σ := secondCapTipTest source p q H L 1-secondCapTipTest source p q H L 0
    HoldsNear a (fun α => σ*(α-a)<0 →
      EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H)) := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let S := secondCapTipTest source p q H L
  let σ := S 1-S 0
  have sign (α : ℝ) : S α=σ*(α-a) := by
    have here := second_cap_tip_test_affine source p q H L α
    have center := second_cap_tip_test_affine source p q H L a
    change S α=S 0+σ*α at here
    change S a=S 0+σ*a at center
    change S a=0 at atTip
    nlinarith only [here,center,atTip]
  apply (escape_near_second_cap_while_missing_tip ms P Q C D positive ordered levels complete
    left right near far below sourceLeft sourceRight aimLo aimHi trip strict exit).imp
  intro α escape avoiding
  apply escape
  change S α<0
  rw [sign]
  exact avoiding

/-- Any strict below-tip witness lies in an open interval of escape. -/
theorem open_escape_after_second_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (aimLo : max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a)
    (aimHi : capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (trip : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a)
    (strict : ∀ f∈finalContactTests ms P Q source p q H, 0<f a)
    (misses : secondCapTipTest source p q H (min (ms Q).startPoint.2 (ms Q).endPoint.2) a<0)
    (exit : (0<(finalRightVelocity p q a).2 ∧
       max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
       max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∨
      ((finalRightVelocity p q a).2<0 ∧ 0<sideValue p (finalRightVelocity p q a))):
    HoldsNear a (fun α => EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H)) := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let S := secondCapTipTest source p q H L
  have affine (α : ℝ) : -S α= -S 0+(-S 1-(-S 0))*α := by
    have eq : S α=S 0+(S 1-S 0)*α := second_cap_tip_test_affine source p q H L α
    nlinarith only [eq]
  have missNear := preserve_positive affine (neg_pos.mpr misses)
  have escapeNear := escape_near_second_cap_while_missing_tip ms P Q C D positive ordered levels
    complete left right near far below sourceLeft sourceRight aimLo aimHi trip strict exit
  exact (escapeNear.and missNear).imp (fun _ h => h.1 (neg_pos.mp h.2))

private theorem scene_index_0 : (0 : Fin 4).val=0 := rfl
private theorem scene_index_1 : (1 : Fin 4).val=1 := rfl
private theorem scene_index_2 : (2 : Fin 4).val=2 := rfl
private theorem scene_index_3 : (3 : Fin 4).val=3 := rfl

/-- A rational scene has a nonempty one-sided escape interval
immediately beyond the second aim at the lower right tip. -/
theorem seven_reflection_escape_example :
    ∃ ε>0, ∀ α : ℝ, 9/20<α → α<9/20+ε →
      EscapesWithReflectingTips roundTripScene
        (capAim ((129/200),(9/10)) (capCoordinate ((129/200),(9/10)) 1 α) 1) := by
  let O : Point := ((129/200),(9/10))
  let S := secondCapTipTest O (-2) 2 1 (1/5)
  have complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have bound := i.isLt
    have choices : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases choices with equal | equal | equal | equal
    · exact .inl (Fin.ext equal)
    · exact .inr (.inl (Fin.ext equal))
    · exact .inr (.inr (.inl (Fin.ext equal)))
    · exact .inr (.inr (.inr (Fin.ext equal)))
  have sign : S 1-S 0<0 := by
    norm_num [S,O,secondCapTipTest,secondCapGap,capCoordinate,gapAtApex,rightReturnVelocity,
      returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
  have fan : HoldsNear (9/20) (fun α =>
      (S 1-S 0)*(α-9/20)<0 → EscapesWithReflectingTips roundTripScene (capAim O (capCoordinate O 1 α) 1)) := by
    have result := escape_interval_after_second_cap roundTripScene 0 1 2 3
      (source := O) (a := (9/20)) (p := -2) (q := 2) (H := 1) (K := 5)
    simp only [roundTripScene,scene_index_1] at result
    norm_num only [min_def,show ¬ (6:ℝ)<1/5 by norm_num,show (1:ℝ)/5≤6 by norm_num,
      if_true] at result
    apply result _ _ _ complete
    all_goals
      norm_num [roundTripScene,scene_index_0,scene_index_1,scene_index_2,scene_index_3,O,side,base,
        sideValue,roundTripTests,finalContactTests,capExitTests,secondCapGap,secondCapTipTest,
        capCoordinate,gapAtApex,rightApproach,rightReturnVelocity,returnVelocity,finalLeftVelocity,
        finalRightVelocity,AcuteCapRates.turn,AcuteCapRates.kick,List.forall_mem_cons]
  obtain ⟨ε,room,paths⟩ := fan
  refine ⟨ε,room,fun α later upper => paths α ?_ (mul_neg_of_neg_of_pos sign (sub_pos.mpr later))⟩
  rw [abs_of_pos (sub_pos.mpr later)]
  linarith only [upper]

#print axioms turn_divide
#print axioms escape_two_tilts_from_cap
#print axioms escape_from_second_cap
#print axioms escape_interval_after_second_cap
#print axioms open_escape_after_second_cap
#print axioms seven_reflection_escape_example

end OMA.S_mo_286155.ObtuseUnderTipEscapeFan
