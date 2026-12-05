import ObtuseMixedCapRecurrence

namespace OMA.S_mo_286155.ObtuseMixedCapClearance

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseThreeBounceWindow
open ObtuseUnderTipSecondCapSplit ObtuseUnderTipRightReturn ObtuseUnderTipEscapeFan
open ObtuseSignedCapRecurrence ObtuseMixedCapRecurrence
open ObtuseNearTipEscapeInterval MirrorEndpointPerturbation ObtuseMixedProjection

noncomputable def capLeftVelocity (p : ℝ) (s : CapState) : Point :=
  AcuteCapRates.turn p s.velocity.1 (-s.velocity.2)

/-- After a left hit, a descending ray stays below both horizontal
mirrors. A signed projected height test rules out the right segment. -/
theorem escape_after_left_from_cap_with_interior {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (down : 0<s.velocity.2)
    (leftRate : 0< -(p*s.velocity.2+s.velocity.1))
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(-(p*s.velocity.2+s.velocity.1))≤ -s.gap ∧
      -s.gap≤max (ms P).startPoint.2 (ms P).endPoint.2*(-(p*s.velocity.2+s.velocity.1)))
    (leftBelow : -s.gap<H*(-(p*s.velocity.2+s.velocity.1)))
    (clearDown : (0<q*s.velocity.2+s.velocity.1 ∧
      s.gap<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*s.velocity.2+s.velocity.1)) ∨
      (p<q ∧ s.gap<H*(q*s.velocity.2+s.velocity.1) ∧ s.gap≤0))
    (clearRight : ProjectedHeightOutside (min (ms Q).startPoint.2 (ms Q).endPoint.2)
      (max (ms Q).startPoint.2 (ms Q).endPoint.2) s.gap
      (q*(capLeftVelocity p s).2-(capLeftVelocity p s).1))
    (verticalClear :
      let v := capLeftVelocity p s
      v.2<0 ∨ (0<v.2 ∧
        (H*v.1+s.gap<min (ms C).startPoint.1 (ms C).endPoint.1*v.2 ∨
          max (ms C).startPoint.1 (ms C).endPoint.1*v.2<H*v.1+s.gap) ∧
        (K*v.1+s.gap<min (ms D).startPoint.1 (ms D).endPoint.1*v.2 ∨
          max (ms D).startPoint.1 (ms D).endPoint.1*v.2<K*v.1+s.gap))) :
    EscapesWithReflectingTips ms (s.ray H) := by
  let d := s.velocity.2
  let u := s.velocity.1
  let G := s.gap
  let X := (G-H*u)/d
  let L := -(p*d+u)
  let Y := -G/L
  let v := capLeftVelocity p s
  let r : Ray := ⟨(p*Y,Y),v⟩
  have gapEq : X*d+H*u=G := by
    dsimp only [X]
    rw [div_mul_cancel₀ _ down.ne']
    ring
  have clearStart : (0<q*d+u ∧ G<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u)) ∨
      (p<q ∧ X<q*H ∧ G≤0) := by
    refine clearDown.imp id (fun ⟨ordered,inside,gap⟩ => ⟨ordered,?_,gap⟩)
    apply (div_lt_iff₀ down).mpr
    change G<H*(q*d+u) at inside
    change G-H*u<q*H*d
    nlinarith only [inside]
  obtain ⟨first,point⟩ := first_left_after_cap_with_clearance ms P Q C D levels
    down gapEq leftRate leftEnds leftBelow clearStart complete left right near far
  change advance (s.ray H).origin (s.ray H).direction ((H-Y)/d)=(p*Y,Y) at point
  have same : afterHit (s.ray H) (ms P) ((H-Y)/d)=r := by
    change (⟨advance _ _ _,reflected (ms P) (u,-d)⟩ : Ray)=r
    rw [point,AcuteCapRates.reflection left]
    rfl
  have onLeft : (p*Y,Y)∈(ms P).closedSegment := tilted_closed left
    ((le_div_iff₀ leftRate).mpr leftEnds.1) ((div_le_iff₀ leftRate).mpr leftEnds.2)
  have below : Y<H := (div_lt_iff₀ leftRate).mpr leftBelow
  have yEq : Y*L= -G := div_mul_cancel₀ _ leftRate.ne'
  have reflectedRate : v.1-p*v.2=L := by
    have kick := AcuteCapRates.kick_eq p u (-d)
    dsimp [v,L,capLeftVelocity,AcuteCapRates.turn]
    linarith only [kick]
  have invariant (t : ℝ) : (p*Y+t*v.1)*v.2-(Y+t*v.2)*v.1=G := by
    have product := congrArg (fun z : ℝ => Y*z) reflectedRate
    change Y*(v.1-p*v.2)=Y*L at product
    nlinarith only [product,yEq]
  have nonzero : v.2≠0 := verticalClear.elim LT.lt.ne (fun h => h.1.ne')
  refine ⟨[P],r,.hit first (same.symm ▸ .nil _),fun zero => nonzero (congrArg Prod.snd zero),?_⟩
  intro i t contact
  have horizontalClear {m : Mirror} {h : ℝ} (line : base m h)
      (tall : H≤h)
      (clears : v.2<0 ∨ (0<v.2 ∧
        (h*v.1+G<min m.startPoint.1 m.endPoint.1*v.2 ∨ max m.startPoint.1 m.endPoint.1*v.2<h*v.1+G)))
      (hit : ClosedContact r m t) : False := by
    have height := level_at_closed_point line hit.2.1
    change Y+t*v.2=h at height
    rcases clears with falling | ⟨rising,missSpan⟩
    · have motion := mul_neg_of_pos_of_neg hit.1 falling
      linarith only [motion,height,below,tall]
    · have projected := invariant t
      rw [height] at projected
      have onSegment := hit.2.1
      change (p*Y+t*v.1,Y+t*v.2)∈m.closedSegment at onSegment
      rw [height] at onSegment
      have limits := (ObtuseCornerReduction.horizontal_closed line _).mp onSegment
      rcases missSpan with onWest | onEast
      · linarith only [projected,onWest,mul_le_mul_of_nonneg_right limits.1 rising.le]
      · linarith only [projected,onEast,mul_le_mul_of_nonneg_right limits.2 rising.le]
  rcases complete i with eq | eq | eq | eq
  · subst i
    exact ObtuseProjectionTrimming.no_contact_from_own_segment onLeft contact
  · subst i
    have support := side_at_closed_point right contact.2.1
    change p*Y+t*v.1-q*(Y+t*v.2)=0 at support
    have carried := invariant t
    rw [sub_eq_zero.mp support] at carried
    have height := ObtuseBelowTipMargin.closed_height_bounds contact.2.1
    have crossing : (Y+t*v.2)*(q*v.2-v.1)=G := by nlinarith only [carried]
    exact clearRight.excludes height.1 height.2 crossing
  · subst i
    exact horizontalClear near le_rfl (verticalClear.imp_right (fun h => ⟨h.1,h.2.1⟩)) contact
  · subst i
    exact horizontalClear far levels.le (verticalClear.imp_right (fun h => ⟨h.1,h.2.2⟩)) contact

/-- After a left hit, a descending ray stays below both horizontal
mirrors. A signed projected height test rules out the right segment. -/
theorem escape_after_left_from_cap_with_clearance {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (down : 0<s.velocity.2)
    (leftRate : 0< -(p*s.velocity.2+s.velocity.1))
    (rightRate : 0<q*s.velocity.2+s.velocity.1)
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(-(p*s.velocity.2+s.velocity.1))≤ -s.gap ∧
      -s.gap≤max (ms P).startPoint.2 (ms P).endPoint.2*(-(p*s.velocity.2+s.velocity.1)))
    (leftBelow : -s.gap<H*(-(p*s.velocity.2+s.velocity.1)))
    (miss : s.gap<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*s.velocity.2+s.velocity.1))
    (clearRight : ProjectedHeightOutside (min (ms Q).startPoint.2 (ms Q).endPoint.2)
      (max (ms Q).startPoint.2 (ms Q).endPoint.2) s.gap
      (q*(capLeftVelocity p s).2-(capLeftVelocity p s).1))
    (verticalClear :
      let v := capLeftVelocity p s
      v.2<0 ∨ (0<v.2 ∧
        (H*v.1+s.gap<min (ms C).startPoint.1 (ms C).endPoint.1*v.2 ∨
          max (ms C).startPoint.1 (ms C).endPoint.1*v.2<H*v.1+s.gap) ∧
        (K*v.1+s.gap<min (ms D).startPoint.1 (ms D).endPoint.1*v.2 ∨
          max (ms D).startPoint.1 (ms D).endPoint.1*v.2<K*v.1+s.gap))) :
    EscapesWithReflectingTips ms (s.ray H) :=
  escape_after_left_from_cap_with_interior ms P Q C D levels s complete left right near far
    down leftRate leftEnds leftBelow (.inl ⟨rightRate,miss⟩) clearRight verticalClear

theorem escape_after_left_from_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (down : 0<s.velocity.2)
    (leftRate : 0< -(p*s.velocity.2+s.velocity.1))
    (rightRate : 0<q*s.velocity.2+s.velocity.1)
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(-(p*s.velocity.2+s.velocity.1))≤ -s.gap ∧
      -s.gap≤max (ms P).startPoint.2 (ms P).endPoint.2*(-(p*s.velocity.2+s.velocity.1)))
    (leftBelow : -s.gap<H*(-(p*s.velocity.2+s.velocity.1)))
    (miss : s.gap<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*s.velocity.2+s.velocity.1))
    {sign : ℝ}
    (rightCross : 0<sign*(q*(capLeftVelocity p s).2-(capLeftVelocity p s).1))
    (rightClear : sign*s.gap<
      min (ms Q).startPoint.2 (ms Q).endPoint.2*(sign*(q*(capLeftVelocity p s).2-(capLeftVelocity p s).1)))
    (verticalClear :
      let v := capLeftVelocity p s
      v.2<0 ∨ (0<v.2 ∧
        (H*v.1+s.gap<min (ms C).startPoint.1 (ms C).endPoint.1*v.2 ∨
          max (ms C).startPoint.1 (ms C).endPoint.1*v.2<H*v.1+s.gap) ∧
        (K*v.1+s.gap<min (ms D).startPoint.1 (ms D).endPoint.1*v.2 ∨
          max (ms D).startPoint.1 (ms D).endPoint.1*v.2<K*v.1+s.gap))) :
    EscapesWithReflectingTips ms (s.ray H) :=
  escape_after_left_from_cap_with_clearance ms P Q C D levels s complete left right near far
    down leftRate rightRate leftEnds leftBelow miss ⟨sign,rightCross,.inl rightClear⟩ verticalClear

/-- A terminal escape neighborhood composes with any checked mixed
cap itinerary and the first physical reflection from the source. -/
theorem open_escape_after_mixed_returns {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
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
    (clear : HoldsNear a (fun α => EscapesWithReflectingTips ms
      ((mixedReturns p q H turns (secondTripState source p q H α)).ray H))) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) := by
  apply cap_escape_fan_from_source ms P Q C D levels complete left right near far
    below sourceLeft sourceRight aimLo aimHi
  have paths := round_trip_with_mixed_cap_returns ms P Q C D positive ordered levels
    complete left right near far turns trip steps
  exact (paths.and clear).imp (fun _ h => ObtuseCapTipHandoff.prepend_closed_prefix h.1 h.2)

noncomputable def twoTiltEndingTests {n : ℕ} (ms : Fin n → Mirror) (P Q : Fin n)
    (p q H : ℝ) (s : ℝ → CapState) (rising : Bool) : List (ℝ → ℝ) :=
  let z := fun α => capExitVelocity p q (s α).velocity
  (fun α => min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*(s α).velocity.2+(s α).velocity.1)-(s α).gap) ::
  (capExitTests ms P Q p q H (fun α => (s α).gap) (fun α => (s α).velocity) ++
    if rising then [fun α => (z α).2]
    else [ (fun α => -(z α).2), (fun α => sideValue p (z α)) ])

theorem two_tilt_ending_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {p q H : ℝ} {s : ℝ → CapState} (affine : CapState.IsAffine s) (rising : Bool)
    {f : ℝ → ℝ} (member : f∈twoTiltEndingTests ms P Q p q H s rising) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  simp only [twoTiltEndingTests,List.mem_cons,List.mem_append] at member
  rcases member with rfl | landing | exit
  · dsimp only
    rw [affine α]
    dsimp [CapState.interpolate]
    ring
  · simp only [capExitTests,List.mem_cons,List.not_mem_nil,or_false] at landing
    rcases landing with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> rw [affine α] <;> dsimp [CapState.interpolate,AcuteCapRates.turn,AcuteCapRates.kick] <;>
      (try simp only [div_eq_mul_inv]) <;> ring
  · cases rising <;> simp only [Bool.false_eq_true,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false] at exit
    · rcases exit with rfl | rfl <;> dsimp only <;> rw [affine α] <;>
        dsimp [CapState.interpolate,capExitVelocity,sideValue,AcuteCapRates.turn,AcuteCapRates.kick] <;>
        simp only [div_eq_mul_inv] <;> ring
    · subst f
      dsimp only
      rw [affine α]
      dsimp [CapState.interpolate,capExitVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
      simp only [div_eq_mul_inv]
      ring

theorem two_tilt_ending_holds_near {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (s : ℝ → CapState) (affine : CapState.IsAffine s) (rising : Bool)
    (ends : rising=true → max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
      max (ms D).startPoint.1 (ms D).endPoint.1≤q*K)
    (strict : ∀ f∈twoTiltEndingTests ms P Q p q H s rising, 0<f a) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms ((s α).ray H)) := by
  apply (list_positive_near_of_affine _
    (fun _ member => two_tilt_ending_test_affine affine rising member) strict).imp
  intro α tests
  simp only [twoTiltEndingTests,List.forall_mem_cons,List.forall_mem_append] at tests
  obtain ⟨miss,contacts,exit⟩ := tests
  have clears : (0<(capExitVelocity p q (s α).velocity).2 ∧
      max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
      max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∨
      ((capExitVelocity p q (s α).velocity).2≤0 ∧ 0≤sideValue p (capExitVelocity p q (s α).velocity)) := by
    cases rising
    · simp only [Bool.false_eq_true,if_false,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at exit
      exact .inr ⟨(neg_pos.mp exit.1).le,exit.2.1.le⟩
    · exact .inl ⟨exit (fun a => (capExitVelocity p q (s a).velocity).2) (by simp),ends rfl⟩
  exact escape_two_tilts_from_cap ms P Q C D positive ordered levels complete left right near far
    (fun α => (s α).gap) (fun α => (s α).velocity) contacts (sub_pos.mp miss) clears

noncomputable def oneTiltEndingTestsWithInterior {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K sign : ℝ) (s : ℝ → CapState) (falling toRight above interior : Bool) : List (ℝ → ℝ) :=
  let L := fun α => -(p*(s α).velocity.2+(s α).velocity.1)
  let E := fun α => q*(s α).velocity.2+(s α).velocity.1
  let v := fun α => capLeftVelocity p (s α)
  let R := fun α => sign*(q*(v α).2-(v α).1)
  let clears := fun (m : Mirror) h α => if toRight then
    h*(v α).1+(s α).gap-max m.startPoint.1 m.endPoint.1*(v α).2
    else min m.startPoint.1 m.endPoint.1*(v α).2-(h*(v α).1+(s α).gap)
  [ (fun α => (s α).velocity.2), L, (fun α => if interior then H*E α-(s α).gap else E α),
    (fun α => -(s α).gap-min (ms P).startPoint.2 (ms P).endPoint.2*L α),
    (fun α => max (ms P).startPoint.2 (ms P).endPoint.2*L α+(s α).gap),
    (fun α => H*L α+(s α).gap),
    (fun α => if interior then -(s α).gap else min (ms Q).startPoint.2 (ms Q).endPoint.2*E α-(s α).gap),
    R, (fun α => if above then sign*(s α).gap-max (ms Q).startPoint.2 (ms Q).endPoint.2*R α
      else min (ms Q).startPoint.2 (ms Q).endPoint.2*R α-sign*(s α).gap) ] ++
    if falling then [fun α => -(v α).2]
    else [(fun α => (v α).2),clears (ms C) H,clears (ms D) K]

noncomputable def oneTiltEndingTestsWithClearance {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K sign : ℝ) (s : ℝ → CapState) (falling toRight above : Bool) : List (ℝ → ℝ) :=
  oneTiltEndingTestsWithInterior ms P Q C D p q H K sign s falling toRight above false

noncomputable def oneTiltEndingTests {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K sign : ℝ) (s : ℝ → CapState) (falling toRight : Bool) : List (ℝ → ℝ) :=
  oneTiltEndingTestsWithClearance ms P Q C D p q H K sign s falling toRight false

theorem one_tilt_ending_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {p q H K sign : ℝ} {s : ℝ → CapState} (affine : CapState.IsAffine s) (falling toRight above interior : Bool)
    {f : ℝ → ℝ} (member : f∈oneTiltEndingTestsWithInterior ms P Q C D p q H K sign s falling toRight above interior) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  simp only [oneTiltEndingTestsWithInterior,List.mem_append] at member
  rcases member with common | exit
  · cases above <;> cases interior <;>
      simp only [Bool.false_eq_true,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false] at common <;>
      rcases common with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> rw [affine α] <;> dsimp [CapState.interpolate,capLeftVelocity,AcuteCapRates.turn,AcuteCapRates.kick] <;>
      (try simp only [div_eq_mul_inv]) <;> ring
  · cases falling <;> cases toRight <;>
      simp only [Bool.false_eq_true,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false] at exit
    all_goals
      rcases exit with rfl | rfl | rfl <;> dsimp only <;> rw [affine α] <;>
        dsimp [CapState.interpolate,capLeftVelocity,AcuteCapRates.turn,AcuteCapRates.kick] <;>
        simp only [div_eq_mul_inv] <;> ring

theorem one_tilt_ending_with_interior_holds_near {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K a sign : ℝ} (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (s : ℝ → CapState) (affine : CapState.IsAffine s) (falling toRight above interior : Bool)
    (strict : ∀ f∈oneTiltEndingTestsWithInterior ms P Q C D p q H K sign s falling toRight above interior, 0<f a) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms ((s α).ray H)) := by
  apply (list_positive_near_of_affine _
    (fun _ member => one_tilt_ending_test_affine affine falling toRight above interior member) strict).imp
  intro α tests
  simp only [oneTiltEndingTestsWithInterior,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff] at tests
  obtain ⟨⟨down,leftRate,rightRate,leftLo,leftHi,leftBelow,miss,cross,clear,_⟩,exit⟩ := tests
  have rightClear : ProjectedHeightOutside (min (ms Q).startPoint.2 (ms Q).endPoint.2)
      (max (ms Q).startPoint.2 (ms Q).endPoint.2) (s α).gap
      (q*(capLeftVelocity p (s α)).2-(capLeftVelocity p (s α)).1) := by
    refine ⟨sign,cross,?_⟩
    cases above
    · exact .inl (sub_pos.mp clear)
    · exact .inr (sub_pos.mp clear)
  have clearStart : (0<q*(s α).velocity.2+(s α).velocity.1 ∧
      (s α).gap<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*(s α).velocity.2+(s α).velocity.1)) ∨
      (p<q ∧ (s α).gap<H*(q*(s α).velocity.2+(s α).velocity.1) ∧ (s α).gap≤0) := by
    cases interior
    · exact .inl ⟨rightRate,sub_pos.mp miss⟩
    · exact .inr ⟨ordered,sub_pos.mp rightRate,(neg_pos.mp miss).le⟩
  refine escape_after_left_from_cap_with_interior ms P Q C D levels (s α) complete left right near far
    down leftRate ⟨(sub_pos.mp leftLo).le,by linarith only [leftHi]⟩
    (by linarith only [leftBelow]) clearStart rightClear ?_
  cases falling
  · cases toRight <;> simp only [Bool.false_eq_true,if_false,if_true,List.forall_mem_cons,
      List.not_mem_nil,IsEmpty.forall_iff] at exit
    · exact .inr ⟨exit.1,.inl (sub_pos.mp exit.2.1),.inl (sub_pos.mp exit.2.2.1)⟩
    · exact .inr ⟨exit.1,.inr (sub_pos.mp exit.2.1),.inr (sub_pos.mp exit.2.2.1)⟩
  · exact .inl (neg_pos.mp (exit (fun a => -(capLeftVelocity p (s a)).2) (by simp)))

theorem one_tilt_ending_with_clearance_holds_near {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K a sign : ℝ} (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (s : ℝ → CapState) (affine : CapState.IsAffine s) (falling toRight above : Bool)
    (strict : ∀ f∈oneTiltEndingTestsWithClearance ms P Q C D p q H K sign s falling toRight above, 0<f a) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms ((s α).ray H)) := by
  apply (list_positive_near_of_affine _
    (fun _ member => one_tilt_ending_test_affine affine falling toRight above false member) strict).imp
  intro α tests
  simp only [oneTiltEndingTestsWithInterior,Bool.false_eq_true,if_false,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff] at tests
  obtain ⟨⟨down,leftRate,rightRate,leftLo,leftHi,leftBelow,miss,cross,clear,_⟩,exit⟩ := tests
  have rightClear : ProjectedHeightOutside (min (ms Q).startPoint.2 (ms Q).endPoint.2)
      (max (ms Q).startPoint.2 (ms Q).endPoint.2) (s α).gap
      (q*(capLeftVelocity p (s α)).2-(capLeftVelocity p (s α)).1) := by
    refine ⟨sign,cross,?_⟩
    cases above
    · exact .inl (sub_pos.mp clear)
    · exact .inr (sub_pos.mp clear)
  refine escape_after_left_from_cap_with_clearance ms P Q C D levels (s α) complete left right near far
    down leftRate rightRate ⟨(sub_pos.mp leftLo).le,by linarith only [leftHi]⟩
    (by linarith only [leftBelow]) (sub_pos.mp miss) rightClear ?_
  cases falling
  · cases toRight <;> simp only [Bool.false_eq_true,if_false,if_true,List.forall_mem_cons,
      List.not_mem_nil,IsEmpty.forall_iff] at exit
    · exact .inr ⟨exit.1,.inl (sub_pos.mp exit.2.1),.inl (sub_pos.mp exit.2.2.1)⟩
    · exact .inr ⟨exit.1,.inr (sub_pos.mp exit.2.1),.inr (sub_pos.mp exit.2.2.1)⟩
  · exact .inl (neg_pos.mp (exit (fun a => -(capLeftVelocity p (s a)).2) (by simp)))

theorem one_tilt_ending_holds_near {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K a sign : ℝ} (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (s : ℝ → CapState) (affine : CapState.IsAffine s) (falling toRight : Bool)
    (strict : ∀ f∈oneTiltEndingTests ms P Q C D p q H K sign s falling toRight, 0<f a) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms ((s α).ray H)) :=
  one_tilt_ending_with_clearance_holds_near ms P Q C D levels complete left right near far
    s affine falling toRight false strict

/-- Strict tests for either terminal itinerary certify an open escape
interval from the real source after the selected mixed cap returns. -/
theorem open_escape_with_tilt_ending {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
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
    (finish :
      let s := fun α => mixedReturns p q H turns (secondTripState source p q H α)
      (∃ (sign : ℝ) (falling toRight : Bool),
        ∀ f∈oneTiltEndingTests ms P Q C D p q H K sign s falling toRight, 0<f a) ∨
      (∃ rising : Bool,
        (rising=true → max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
          max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∧
        ∀ f∈twoTiltEndingTests ms P Q p q H s rising, 0<f a)) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) := by
  apply open_escape_after_mixed_returns ms P Q C D positive ordered levels complete
    left right near far below sourceLeft sourceRight aimLo aimHi turns trip steps
  let s := fun α => mixedReturns p q H turns (secondTripState source p q H α)
  have affine : CapState.IsAffine s := mixed_returns_affine p q H turns (second_trip_state_affine source p q H)
  rcases finish with ⟨sign,falling,toRight,strict⟩ | ⟨rising,ends,strict⟩
  · exact one_tilt_ending_holds_near ms P Q C D levels complete left right near far s affine falling toRight strict
  · exact two_tilt_ending_holds_near ms P Q C D positive ordered levels complete left right near far
      s affine rising ends strict

/-- Strict tests for either terminal itinerary certify an open escape
interval from the real source after the selected mixed cap returns. -/
theorem open_escape_with_clearance_ending {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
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
    (finish :
      let s := fun α => mixedReturns p q H turns (secondTripState source p q H α)
      (∃ (sign : ℝ) (falling toRight above : Bool),
        ∀ f∈oneTiltEndingTestsWithClearance ms P Q C D p q H K sign s falling toRight above, 0<f a) ∨
      (∃ rising : Bool,
        (rising=true → max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
          max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∧
        ∀ f∈twoTiltEndingTests ms P Q p q H s rising, 0<f a)) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) := by
  apply open_escape_after_mixed_returns ms P Q C D positive ordered levels complete
    left right near far below sourceLeft sourceRight aimLo aimHi turns trip steps
  let s := fun α => mixedReturns p q H turns (secondTripState source p q H α)
  have affine : CapState.IsAffine s := mixed_returns_affine p q H turns (second_trip_state_affine source p q H)
  rcases finish with ⟨sign,falling,toRight,above,strict⟩ | ⟨rising,ends,strict⟩
  · exact one_tilt_ending_with_clearance_holds_near ms P Q C D levels complete left right near far
      s affine falling toRight above strict
  · exact two_tilt_ending_holds_near ms P Q C D positive ordered levels complete left right near far
      s affine rising ends strict

/-- Strict tests for either terminal itinerary certify an open escape
interval from the real source after the selected mixed cap returns. -/
theorem open_escape_with_interior_ending {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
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
    (finish :
      let s := fun α => mixedReturns p q H turns (secondTripState source p q H α)
      (∃ (sign : ℝ) (falling toRight above interior : Bool),
        ∀ f∈oneTiltEndingTestsWithInterior ms P Q C D p q H K sign s falling toRight above interior, 0<f a) ∨
      (∃ rising : Bool,
        (rising=true → max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
          max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∧
        ∀ f∈twoTiltEndingTests ms P Q p q H s rising, 0<f a)) :
    HoldsNear a (fun α => EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) := by
  apply open_escape_after_mixed_returns ms P Q C D positive ordered levels complete
    left right near far below sourceLeft sourceRight aimLo aimHi turns trip steps
  let s := fun α => mixedReturns p q H turns (secondTripState source p q H α)
  have affine : CapState.IsAffine s := mixed_returns_affine p q H turns (second_trip_state_affine source p q H)
  rcases finish with ⟨sign,falling,toRight,above,interior,strict⟩ | ⟨rising,ends,strict⟩
  · exact one_tilt_ending_with_interior_holds_near ms P Q C D ordered levels complete left right near far
      s affine falling toRight above interior strict
  · exact two_tilt_ending_holds_near ms P Q C D positive ordered levels complete left right near far
      s affine rising ends strict

private noncomputable def risingClearanceScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨(1,-(1/2)),(-4,2),by intro same; norm_num at same⟩
  | 1 => ⟨((16/25),(8/25)),(12,6),by intro same; norm_num at same⟩
  | 2 => ⟨(-(17/10),1),((17/10),1),by intro same; norm_num at same⟩
  | _ => ⟨(-9,5),(9,5),by intro same; norm_num at same⟩

private theorem scene_index_0 : (0 : Fin 4).val=0 := rfl
private theorem scene_index_1 : (1 : Fin 4).val=1 := rfl
private theorem scene_index_2 : (2 : Fin 4).val=2 := rfl
private theorem scene_index_3 : (3 : Fin 4).val=3 := rfl

/-- A rational example of the rising clearance branch with a
negative rate across the right support. -/
theorem rising_clearance_example :
    HoldsNear (4/5) (fun α => EscapesWithReflectingTips risingClearanceScene
      (capAim ((123/100),(9/10)) (capCoordinate ((123/100),(9/10)) 1 α) 1)) := by
  have complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have bound := i.isLt
    have choices : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases choices with equal | equal | equal | equal
    · exact .inl (Fin.ext equal)
    · exact .inr (.inl (Fin.ext equal))
    · exact .inr (.inr (.inl (Fin.ext equal)))
    · exact .inr (.inr (.inr (Fin.ext equal)))
  apply open_escape_with_clearance_ending risingClearanceScene 0 1 2 3
    (p := -2) (q := 2) (K := 5) _ _ _ complete (turns := [.left])
  case finish =>
    refine .inl ⟨-1,false,true,false,?_⟩
    norm_num [oneTiltEndingTestsWithClearance,oneTiltEndingTestsWithInterior,mixedReturns,TiltReturn.slope,capLeftVelocity,
      risingClearanceScene,scene_index_0,scene_index_1,scene_index_2,scene_index_3,
      CapState.reflect,secondTripState,secondCapGap,capCoordinate,gapAtApex,
      rightReturnVelocity,returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick,List.forall_mem_cons]
  all_goals norm_num [risingClearanceScene,scene_index_0,scene_index_1,scene_index_2,scene_index_3,
    side,base,sideValue,roundTripTests,mixedReturnTests,returnStepTests,
    leftReturnTests,leftReturnTestsWithClearance,leftReturnTestsWithInterior,CapState.reflect,secondTripState,
    secondCapGap,capCoordinate,gapAtApex,rightApproach,rightReturnVelocity,returnVelocity,
    AcuteCapRates.turn,AcuteCapRates.kick,List.forall_mem_cons]

#print axioms two_tilt_ending_test_affine
#print axioms one_tilt_ending_test_affine
#print axioms escape_after_left_from_cap
#print axioms escape_after_left_from_cap_with_clearance
#print axioms escape_after_left_from_cap_with_interior
#print axioms one_tilt_ending_with_interior_holds_near
#print axioms open_escape_with_interior_ending
#print axioms open_escape_after_mixed_returns
#print axioms two_tilt_ending_holds_near
#print axioms one_tilt_ending_holds_near
#print axioms open_escape_with_tilt_ending
#print axioms open_escape_with_clearance_ending
#print axioms rising_clearance_example
#print axioms one_tilt_ending_with_clearance_holds_near

end OMA.S_mo_286155.ObtuseMixedCapClearance
