import ObtuseUnderTipEscapeFan

namespace OMA.S_mo_286155.ObtuseSignedCapRecurrence

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseLeftNearLeftEscape
open ObtuseUnderTipSecondCapSplit ObtuseUnderTipRightReturn ObtuseThreeBounceWindow
open ObtuseNearTipEscapeInterval MirrorEndpointPerturbation
open ObtuseUnderTipCapReturn ObtuseUnderTipEscapeFan

/-- A downward cap departure in its original time scale. The velocity
field stores the horizontal component and the downward speed. -/
structure CapState where
  gap : ℝ
  velocity : Point

noncomputable def CapState.ray (s : CapState) (H : ℝ) : Ray :=
  ⟨((s.gap-H*s.velocity.1)/s.velocity.2,H),(s.velocity.1,-s.velocity.2)⟩

noncomputable def CapState.reflect (s : CapState) (p H : ℝ) : CapState :=
  let v := AcuteCapRates.turn p s.velocity.1 (-s.velocity.2)
  ⟨s.gap+2*H*v.1,v⟩

/-- The tests for one left reflection and one lower-cap reflection.
The gap can have either sign, so the left contact can lie above or
below the apex. -/
def LeftReturnFits {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (p q H : ℝ) (s : CapState) : Prop :=
  let u := s.velocity.1
  let d := s.velocity.2
  let B := s.gap
  let L := -(p*d+u)
  let E := q*d+u
  let v := AcuteCapRates.turn p u (-d)
  let R := q*v.2-v.1
  0<d ∧ 0<L ∧ 0<E ∧
    min (ms P).startPoint.2 (ms P).endPoint.2*L≤ -B ∧
    -B≤max (ms P).startPoint.2 (ms P).endPoint.2*L ∧ -B<H*L ∧
    B<min (ms Q).startPoint.2 (ms Q).endPoint.2*E ∧
    0<v.2 ∧ 0<R ∧ B<min (ms Q).startPoint.2 (ms Q).endPoint.2*R ∧
    min (ms C).startPoint.1 (ms C).endPoint.1*v.2≤H*v.1+B ∧
    H*v.1+B≤max (ms C).startPoint.1 (ms C).endPoint.1*v.2

/-- The crossing height B/R lies outside the closed height window,
using a signed positive denominator. -/
def ProjectedHeightOutside (low high B R : ℝ) : Prop :=
  ∃ sign : ℝ, 0<sign*R ∧ (sign*B<low*(sign*R) ∨ high*(sign*R)<sign*B)

theorem ProjectedHeightOutside.excludes {lo hi B R y : ℝ}
    (clear : ProjectedHeightOutside lo hi B R) (low : lo≤y) (high : y≤hi)
    (crossing : y*R=B) : False := by
  obtain ⟨sign,positive,side⟩ := clear
  have scaled : y*(sign*R)=sign*B := by
    rw [←crossing]
    ring
  rcases side with below | above
  · exact below.not_ge (scaled ▸ mul_le_mul_of_nonneg_right low positive.le)
  · exact above.not_ge (scaled ▸ mul_le_mul_of_nonneg_right high positive.le)

def LeftReturnWithClearanceFits {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (p q H : ℝ) (s : CapState) : Prop :=
  let u := s.velocity.1
  let d := s.velocity.2
  let B := s.gap
  let L := -(p*d+u)
  let E := q*d+u
  let v := AcuteCapRates.turn p u (-d)
  let R := q*v.2-v.1
  0<d ∧ 0<L ∧ 0<E ∧
    min (ms P).startPoint.2 (ms P).endPoint.2*L≤ -B ∧
    -B≤max (ms P).startPoint.2 (ms P).endPoint.2*L ∧ -B<H*L ∧
    B<min (ms Q).startPoint.2 (ms Q).endPoint.2*E ∧
    0<v.2 ∧ ProjectedHeightOutside (min (ms Q).startPoint.2 (ms Q).endPoint.2)
      (min (max (ms Q).startPoint.2 (ms Q).endPoint.2) H) B R ∧
    min (ms C).startPoint.1 (ms C).endPoint.1*v.2≤H*v.1+B ∧
    H*v.1+B≤max (ms C).startPoint.1 (ms C).endPoint.1*v.2

def LeftReturnWithInteriorFits {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (p q H : ℝ) (s : CapState) : Prop :=
  let u := s.velocity.1
  let d := s.velocity.2
  let B := s.gap
  let L := -(p*d+u)
  let E := q*d+u
  let v := AcuteCapRates.turn p u (-d)
  let R := q*v.2-v.1
  0<d ∧ 0<L ∧
    min (ms P).startPoint.2 (ms P).endPoint.2*L≤ -B ∧
    -B≤max (ms P).startPoint.2 (ms P).endPoint.2*L ∧ -B<H*L ∧
    ((0<E ∧ B<min (ms Q).startPoint.2 (ms Q).endPoint.2*E) ∨ (p<q ∧ B<H*E ∧ B≤0)) ∧
    0<v.2 ∧ ProjectedHeightOutside (min (ms Q).startPoint.2 (ms Q).endPoint.2)
      (min (max (ms Q).startPoint.2 (ms Q).endPoint.2) H) B R ∧
    min (ms C).startPoint.1 (ms C).endPoint.1*v.2≤H*v.1+B ∧
    H*v.1+B≤max (ms C).startPoint.1 (ms C).endPoint.1*v.2

/-- The signed cap coordinates give the exact physical state after
the next two reflections. -/
theorem follows_signed_left_return_with_interior {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (fits : LeftReturnWithInteriorFits ms P Q C p q H s) :
    ClosedFollows ms [P,C] (s.ray H) ((s.reflect p H).ray H) := by
  let u := s.velocity.1
  let d := s.velocity.2
  let B := s.gap
  let X := (B-H*u)/d
  let v := AcuteCapRates.turn p u (-d)
  let L := -(p*d+u)
  let Y := -B/L
  let a : Point := (p*Y,Y)
  let r : Ray := ⟨a,v⟩
  let t := (H-Y)/v.2
  let W := (H*v.1+B)/v.2
  obtain ⟨down,leftRate,lo,hi,forward,clearDown,up,clearReturning,capLo,capHi⟩ := fits
  have gapEq : X*d+H*u=B := by
    dsimp only [X]
    rw [div_mul_cancel₀ _ down.ne']
    ring
  have clearStart : (0<q*d+u ∧ B<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u)) ∨
      (p<q ∧ X<q*H ∧ B≤0) := by
    refine clearDown.imp id (fun ⟨ordered,inside,gap⟩ => ⟨ordered,?_,gap⟩)
    apply (div_lt_iff₀ down).mpr
    change B<H*(q*d+u) at inside
    change B-H*u<q*H*d
    nlinarith only [inside]
  obtain ⟨first,position⟩ := first_left_after_cap_with_clearance ms P Q C D
    levels down gapEq leftRate ⟨lo,hi⟩ forward clearStart complete left right near far
  change advance (s.ray H).origin (s.ray H).direction ((H-Y)/d)=a at position
  have state : afterHit (s.ray H) (ms P) ((H-Y)/d)=r := by
    change (⟨advance _ _ _,reflected (ms P) (u,-d)⟩ : Ray)=r
    rw [position,AcuteCapRates.reflection left]
  have yEq : Y*L= -B := div_mul_cancel₀ _ leftRate.ne'
  have yBelow : Y<H := (div_lt_iff₀ leftRate).mpr forward
  have atLeft : a∈(ms P).closedSegment :=
    tilted_closed left ((le_div_iff₀ leftRate).mpr lo) ((div_le_iff₀ leftRate).mpr hi)
  have normal : v.1-p*v.2=L := by
    have kick := AcuteCapRates.kick_eq p u (-d)
    dsimp [v,L,AcuteCapRates.turn]
    linarith only [kick]
  have invariant (t : ℝ) : (p*Y+t*v.1)*v.2-(Y+t*v.2)*v.1=B := by
    have product := congrArg (fun z : ℝ => Y*z) normal
    change Y*(v.1-p*v.2)=Y*L at product
    nlinarith only [product,yEq]
  have tEq : t*v.2=H-Y := div_mul_cancel₀ _ up.ne'
  have tPos : 0<t := div_pos (sub_pos.mpr yBelow) up
  have xEq : xAtHeight r H=W := by
    apply mul_right_cancel₀ up.ne'
    have wEq : W*v.2=H*v.1+B := div_mul_cancel₀ _ up.ne'
    have atHeight : Y+t*v.2=H := by linarith only [tEq]
    have comes := invariant t
    rw [atHeight] at comes
    change (p*Y+t*v.1)*v.2=W*v.2
    linarith only [comes,wEq]
  have candidate : ClosedContact r (ms C) t := (horizontal_contact_exact near).mpr
    ⟨up.ne',rfl,tPos,xEq.symm ▸ (le_div_iff₀ up).mpr capLo,
      xEq.symm ▸ (div_le_iff₀ up).mpr capHi⟩
  have second : ClosedFirst ms r C t := by
    refine ⟨candidate,?_⟩
    intro i k early hit
    rcases complete i with same | same | same | same
    · subst i
      exact ObtuseProjectionTrimming.no_contact_from_own_segment atLeft hit
    · subst i
      have support := side_at_closed_point right hit.2.1
      change p*Y+k*v.1-q*(Y+k*v.2)=0 at support
      have bounds := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).1
      change min (ms Q).startPoint.2 (ms Q).endPoint.2≤Y+k*v.2 at bounds
      have fromSegment := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).2
      change Y+k*v.2≤max (ms Q).startPoint.2 (ms Q).endPoint.2 at fromSegment
      have beforeCap : Y+k*v.2≤H := by
        linarith only [tEq,mul_lt_mul_of_pos_right early up]
      have carried := invariant k
      rw [sub_eq_zero.mp support] at carried
      exact clearReturning.excludes bounds (le_min fromSegment beforeCap) (by nlinarith only [carried])
    · subst i
      exact early.ne (closed_contact_time_unique hit candidate)
    · subst i
      have height := level_at_closed_point far hit.2.1
      change Y+k*v.2=K at height
      linarith only [height,tEq,levels,mul_lt_mul_of_pos_right early up]
  have capPoint : advance r.origin r.direction t=(W,H) := by
    refine Prod.ext xEq ?_
    change Y+t*v.2=H
    linarith only [tEq]
  have stop : afterHit r (ms C) t=(s.reflect p H).ray H := by
    change (⟨advance _ _ _,reflected (ms C) v⟩ : Ray)=_
    rw [capPoint,reflected_base near]
    change (⟨(W,H),(v.1,-v.2)⟩ : Ray)=
      ⟨(((B+2*H*v.1)-H*v.1)/v.2,H),(v.1,-v.2)⟩
    congr 1
    apply Prod.ext
    · dsimp [W]
      congr 1
      ring
    · rfl
  exact .hit first (state.symm ▸ .hit second (stop.symm ▸ .nil _))

/-- The signed cap coordinates give the exact physical state after
the next two reflections. -/
theorem follows_signed_left_return_with_clearance {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (fits : LeftReturnWithClearanceFits ms P Q C p q H s) :
    ClosedFollows ms [P,C] (s.ray H) ((s.reflect p H).ray H) := by
  obtain ⟨down,leftRate,rightRate,lo,hi,forward,miss,up,clearReturning,capLo,capHi⟩ := fits
  exact follows_signed_left_return_with_interior ms P Q C D levels s complete left right near far
    ⟨down,leftRate,lo,hi,forward,.inl ⟨rightRate,miss⟩,up,clearReturning,capLo,capHi⟩

/-- The signed cap coordinates give the exact physical state after
the next two reflections. -/
theorem follows_signed_left_return {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (levels : H<K) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (fits : LeftReturnFits ms P Q C p q H s) :
    ClosedFollows ms [P,C] (s.ray H) ((s.reflect p H).ray H) := by
  obtain ⟨down,leftRate,rightRate,lo,hi,forward,miss,up,approaches,missReturning,capLo,capHi⟩ := fits
  have clear : ProjectedHeightOutside (min (ms Q).startPoint.2 (ms Q).endPoint.2)
      (min (max (ms Q).startPoint.2 (ms Q).endPoint.2) H) s.gap
      (q*(AcuteCapRates.turn p s.velocity.1 (-s.velocity.2)).2-
        (AcuteCapRates.turn p s.velocity.1 (-s.velocity.2)).1) :=
    ⟨1,by simpa only [one_mul] using approaches,.inl (by simpa only [one_mul] using missReturning)⟩
  exact follows_signed_left_return_with_clearance ms P Q C D levels s complete left right near far
    ⟨down,leftRate,rightRate,lo,hi,forward,miss,up,clear,capLo,capHi⟩

noncomputable def leftReturns (p H : ℝ) : ℕ → CapState → CapState
  | 0, s => s
  | k+1, s => leftReturns p H k (s.reflect p H)

theorem append_itinerary {n : ℕ} {ms : Fin n → Mirror}
    {before after : List (Fin n)} {r a b : Ray}
    (path : ClosedFollows ms before r a) (tail : ClosedFollows ms after a b) :
    ClosedFollows ms (before++after) r b := by
  induction path with
  | nil => exact tail
  | hit first _ ih => exact .hit first (ih tail)

/-- Each repetition is certified using the original first-contact
definition. The recurrence retains the physical velocity scale. -/
theorem follows_signed_left_returns {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (levels : H<K) (count : ℕ) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (fits : ∀ k<count, LeftReturnFits ms P Q C p q H (leftReturns p H k s)) :
    ClosedFollows ms (List.replicate count [P,C]).flatten (s.ray H) ((leftReturns p H count s).ray H) := by
  induction count generalizing s with
  | zero => exact .nil _
  | succ k ih =>
    have first := follows_signed_left_return ms P Q C D levels s complete left right near far
      (fits 0 (Nat.zero_lt_succ k))
    have rest := ih (s.reflect p H) (fun j within => fits (j+1) (Nat.succ_lt_succ within))
    exact append_itinerary first rest

noncomputable def secondTripState (source : Point) (p q H α : ℝ) : CapState :=
  ⟨secondCapGap source p q H α,rightReturnVelocity p q α⟩

theorem round_trip_with_signed_state {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (strict : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a) :
    HoldsNear a (fun α => ClosedFollows ms [P,C,Q,C]
      ⟨(capCoordinate source H α,H),(-α,-1)⟩ ((secondTripState source p q H α).ray H)) := by
  apply (under_tip_round_trip_interval ms P Q C D positive ordered levels complete left right near far strict).imp
  intro α path
  let w := rightReturnVelocity p q α
  let v := returnVelocity p α
  let G := gapAtApex (capCoordinate source H α) H α
  have gapEq : secondCapGap source p q H α-H*w.1=H*w.1+(2*H*v.1+G) := by
    dsimp [secondCapGap,w,v,G]
    ring
  change ClosedFollows ms [P,C,Q,C] _
    ⟨((secondCapGap source p q H α-H*w.1)/w.2,H),(w.1,-w.2)⟩
  rw [gapEq]
  exact path

noncomputable def CapState.interpolate (a b : CapState) (α : ℝ) : CapState :=
  ⟨a.gap+(b.gap-a.gap)*α,
    (a.velocity.1+(b.velocity.1-a.velocity.1)*α,a.velocity.2+(b.velocity.2-a.velocity.2)*α)⟩

def CapState.IsAffine (s : ℝ → CapState) : Prop :=
  ∀ α, s α=(s 0).interpolate (s 1) α

theorem second_trip_state_affine (source : Point) (p q H : ℝ) :
    CapState.IsAffine (secondTripState source p q H) := by
  intro α
  dsimp [secondTripState,CapState.interpolate]
  congr 1
  · dsimp [secondCapGap,capCoordinate,gapAtApex,rightReturnVelocity,returnVelocity,
      AcuteCapRates.turn,AcuteCapRates.kick]
    simp only [div_eq_mul_inv]
    ring
  · apply Prod.ext <;> dsimp [rightReturnVelocity,returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick] <;>
      simp only [div_eq_mul_inv] <;> ring

theorem reflected_state_affine (p H : ℝ) {s : ℝ → CapState}
    (affine : CapState.IsAffine s) : CapState.IsAffine (fun α => (s α).reflect p H) := by
  intro α
  change (s α).reflect p H=((s 0).reflect p H).interpolate ((s 1).reflect p H) α
  rw [affine α]
  dsimp [CapState.interpolate,CapState.reflect]
  congr 1
  · dsimp [AcuteCapRates.turn,AcuteCapRates.kick]
    simp only [div_eq_mul_inv]
    ring
  · apply Prod.ext <;> dsimp [AcuteCapRates.turn,AcuteCapRates.kick] <;>
      simp only [div_eq_mul_inv] <;> ring

theorem left_returns_affine (p H : ℝ) (count : ℕ) {s : ℝ → CapState}
    (affine : CapState.IsAffine s) : CapState.IsAffine (fun α => leftReturns p H count (s α)) := by
  induction count generalizing s with
  | zero => exact affine
  | succ k ih => exact ih (reflected_state_affine p H affine)

/-- Strict versions of the landing and clearance tests for a
single return. For an affine state these are affine inequalities. -/
noncomputable def leftReturnTestsWithInterior {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (p q H sign : ℝ) (above interior : Bool) (s : ℝ → CapState) : List (ℝ → ℝ) :=
  let L := fun α => -(p*(s α).velocity.2+(s α).velocity.1)
  let E := fun α => q*(s α).velocity.2+(s α).velocity.1
  let v := fun α => AcuteCapRates.turn p (s α).velocity.1 (-(s α).velocity.2)
  let R := fun α => q*(v α).2-(v α).1
  [ (fun α => (s α).velocity.2), L, (fun α => if interior then H*E α-(s α).gap else E α),
    (fun α => -(s α).gap-min (ms P).startPoint.2 (ms P).endPoint.2*L α),
    (fun α => max (ms P).startPoint.2 (ms P).endPoint.2*L α+(s α).gap),
    (fun α => H*L α+(s α).gap),
    (fun α => if interior then -(s α).gap else min (ms Q).startPoint.2 (ms Q).endPoint.2*E α-(s α).gap),
    (fun α => (v α).2), (fun α => sign*R α),
    (fun α => if above then
      sign*(s α).gap-min (max (ms Q).startPoint.2 (ms Q).endPoint.2) H*(sign*R α)
      else min (ms Q).startPoint.2 (ms Q).endPoint.2*(sign*R α)-sign*(s α).gap),
    (fun α => H*(v α).1+(s α).gap-min (ms C).startPoint.1 (ms C).endPoint.1*(v α).2),
    (fun α => max (ms C).startPoint.1 (ms C).endPoint.1*(v α).2-(H*(v α).1+(s α).gap)) ]

noncomputable def leftReturnTestsWithClearance {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (p q H sign : ℝ) (above : Bool) (s : ℝ → CapState) : List (ℝ → ℝ) :=
  leftReturnTestsWithInterior ms P Q C p q H sign above false s

noncomputable def leftReturnTests {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n)
    (p q H : ℝ) (s : ℝ → CapState) : List (ℝ → ℝ) :=
  leftReturnTestsWithClearance ms P Q C p q H 1 false s

theorem left_return_with_interior_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H sign : ℝ} (above interior : Bool) {s : ℝ → CapState} (affine : CapState.IsAffine s)
    {f : ℝ → ℝ} (member : f∈leftReturnTestsWithInterior ms P Q C p q H sign above interior s) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  cases above <;> cases interior <;> simp only [leftReturnTestsWithInterior,Bool.false_eq_true,if_false,if_true,
    List.mem_cons,List.not_mem_nil,or_false] at member <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> rw [affine α] <;> dsimp [CapState.interpolate,AcuteCapRates.turn,AcuteCapRates.kick] <;>
    (try simp only [div_eq_mul_inv]) <;> ring

theorem left_return_with_clearance_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H sign : ℝ} (above : Bool) {s : ℝ → CapState} (affine : CapState.IsAffine s)
    {f : ℝ → ℝ} (member : f∈leftReturnTestsWithClearance ms P Q C p q H sign above s) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α :=
  left_return_with_interior_test_affine above false affine member α

theorem left_return_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H : ℝ} {s : ℝ → CapState} (affine : CapState.IsAffine s)
    {f : ℝ → ℝ} (member : f∈leftReturnTests ms P Q C p q H s) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α :=
  left_return_with_clearance_test_affine false affine member α

theorem strict_left_return_fits {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H : ℝ} {s : ℝ → CapState} {α : ℝ}
    (strict : ∀ f∈leftReturnTests ms P Q C p q H s, 0<f α) :
    LeftReturnFits ms P Q C p q H (s α) := by
  simp only [leftReturnTests,leftReturnTestsWithClearance,leftReturnTestsWithInterior,Bool.false_eq_true,if_false,one_mul,
    List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at strict
  obtain ⟨down,leftRate,rightRate,leftLo,leftHi,forward,miss,up,approach,missReturn,capLo,capHi,_⟩ := strict
  refine ⟨down,leftRate,rightRate,(sub_pos.mp leftLo).le,?_,?_,sub_pos.mp miss,
    up,approach,sub_pos.mp missReturn,(sub_pos.mp capLo).le,(sub_pos.mp capHi).le⟩
  · linarith only [leftHi]
  · linarith only [forward]

theorem strict_left_return_with_clearance_fits {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H sign : ℝ} (above : Bool) {s : ℝ → CapState} {α : ℝ}
    (strict : ∀ f∈leftReturnTestsWithClearance ms P Q C p q H sign above s, 0<f α) :
    LeftReturnWithClearanceFits ms P Q C p q H (s α) := by
  simp only [leftReturnTestsWithClearance,leftReturnTestsWithInterior,Bool.false_eq_true,if_false,
    List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at strict
  obtain ⟨down,leftRate,rightRate,leftLo,leftHi,forward,miss,up,approach,missReturn,capLo,capHi,_⟩ := strict
  refine ⟨down,leftRate,rightRate,(sub_pos.mp leftLo).le,?_,?_,sub_pos.mp miss,
    up,⟨sign,approach,?_⟩,(sub_pos.mp capLo).le,(sub_pos.mp capHi).le⟩
  · linarith only [leftHi]
  · linarith only [forward]
  · cases above
    · exact .inl (sub_pos.mp missReturn)
    · exact .inr (sub_pos.mp missReturn)

theorem strict_left_return_with_interior_fits {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H sign : ℝ} (ordered : p<q) (above : Bool) {s : ℝ → CapState} {α : ℝ}
    (strict : ∀ f∈leftReturnTestsWithInterior ms P Q C p q H sign above true s, 0<f α) :
    LeftReturnWithInteriorFits ms P Q C p q H (s α) := by
  simp only [leftReturnTestsWithInterior,if_true,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at strict
  obtain ⟨down,leftRate,inside,leftLo,leftHi,forward,gap,up,approach,missReturn,capLo,capHi,_⟩ := strict
  refine ⟨down,leftRate,(sub_pos.mp leftLo).le,?_,?_,.inr ⟨ordered,sub_pos.mp inside,(neg_pos.mp gap).le⟩,
    up,⟨sign,approach,?_⟩,(sub_pos.mp capLo).le,(sub_pos.mp capHi).le⟩
  · linarith only [leftHi]
  · linarith only [forward]
  · cases above
    · exact .inl (sub_pos.mp missReturn)
    · exact .inr (sub_pos.mp missReturn)

/-- Any finite sequence of strict left-cap returns persists on an
open interval of the original launch slopes. -/
theorem signed_left_returns_hold_near {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K a : ℝ} (levels : H<K) (count : ℕ) (s : ℝ → CapState)
    (affine : CapState.IsAffine s)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (strict : ∀ k<count, ∀ f∈leftReturnTests ms P Q C p q H (fun α => leftReturns p H k (s α)), 0<f a) :
    HoldsNear a (fun α => ClosedFollows ms (List.replicate count [P,C]).flatten
      ((s α).ray H) ((leftReturns p H count (s α)).ray H)) := by
  have common (m : ℕ) (within : m≤count) :
      HoldsNear a (fun α => ∀ k<m, LeftReturnFits ms P Q C p q H (leftReturns p H k (s α))) := by
    induction m with
    | zero => exact ⟨1,zero_lt_one,by simp⟩
    | succ k ih =>
      have earlier := ih (Nat.le_trans (Nat.le_succ k) within)
      have atK := list_positive_near_of_affine _
        (fun _ member => left_return_test_affine (left_returns_affine p H k affine) member)
        (strict k (Nat.lt_of_succ_le within))
      apply (earlier.and atK).imp
      intro α available j smaller
      rcases Nat.lt_succ_iff_lt_or_eq.mp smaller with less | rfl
      · exact available.1 j less
      · exact strict_left_return_fits available.2
  exact (common count le_rfl).imp (fun α fits =>
    follows_signed_left_returns ms P Q C D levels count (s α) complete left right near far fits)

/-- Add any number of signed returns to the earlier four-reflection itinerary. -/
theorem round_trip_with_extra_left_returns {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (count : ℕ) (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (trip : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a)
    (strict : ∀ k<count,
      ∀ f∈leftReturnTests ms P Q C p q H (fun α => leftReturns p H k (secondTripState source p q H α)), 0<f a) :
    HoldsNear a (fun α => ClosedFollows ms ([P,C,Q,C]++(List.replicate count [P,C]).flatten)
      ⟨(capCoordinate source H α,H),(-α,-1)⟩
      ((leftReturns p H count (secondTripState source p q H α)).ray H)) := by
  have head := round_trip_with_signed_state ms P Q C D positive ordered levels complete
    left right near far trip
  have tail := signed_left_returns_hold_near ms P Q C D levels count (secondTripState source p q H)
    (second_trip_state_affine source p q H) complete left right near far strict
  exact (head.and tail).imp (fun _ both => append_itinerary both.1 both.2)

noncomputable def CapState.slope (s : CapState) : ℝ :=
  -s.velocity.1/s.velocity.2

theorem reflected_left_slope {p H : ℝ} {s : CapState}
    (down : 0<s.velocity.2) (up : 0<(s.reflect p H).velocity.2) :
    0<(returnVelocity p s.slope).2 ∧
      (s.reflect p H).slope=capReturnSlope p s.slope := by
  let u := s.velocity.1
  let d := s.velocity.2
  let v := AcuteCapRates.turn p u (-d)
  have down' : 0<d := down
  have up' : 0<v.2 := up
  have norm : returnVelocity p s.slope=(v.1/d,v.2/d) := by
    change AcuteCapRates.turn p (-(-u/d)) (-1)=_
    rw [show -(-u/d)=u/d by simp [neg_div],show (-1:ℝ)=(-d)/d by rw [neg_div,div_self down'.ne']]
    exact turn_divide p d u (-d)
  refine ⟨?_,?_⟩
  · rw [norm]
    exact div_pos up' down'
  · dsimp only [CapState.reflect,CapState.slope,capReturnSlope]
    change -v.1/v.2= -(returnVelocity p s.slope).1/(returnVelocity p s.slope).2
    rw [norm]
    field_simp [down'.ne',up'.ne']

private theorem return_slope_data {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H : ℝ} {s : CapState} (fits : LeftReturnFits ms P Q C p q H s) :
    p<s.slope ∧ s.slope<q ∧ 0<(returnVelocity p s.slope).2 ∧
      (s.reflect p H).slope=capReturnSlope p s.slope := by
  obtain ⟨down,leftRate,rightRate,_,_,_,_,up,_,_,_,_⟩ := fits
  refine ⟨(lt_div_iff₀ down).mpr ?_,(div_lt_iff₀ down).mpr ?_,reflected_left_slope down up⟩
  · linarith only [leftRate]
  · linarith only [rightRate]

theorem left_returns_succ (p H : ℝ) (count : ℕ) (s : CapState) :
    leftReturns p H (count+1) s=(leftReturns p H count s).reflect p H := by
  induction count generalizing s with
  | zero => rfl
  | succ k ih =>
    change leftReturns p H (k+1) (s.reflect p H)=
      (leftReturns p H k (s.reflect p H)).reflect p H
    exact ih _

/-- A bound on how many successive signed returns can stay in the
slope range required by the two tilted supports. -/
theorem signed_left_return_count_bound {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H : ℝ} (pNeg : p<0) (count : ℕ) (s : CapState)
    (fits : ∀ k≤count, LeftReturnFits ms P Q C p q H (leftReturns p H k s)) :
    (count:ℝ)*((-2*p)/(p*p-1-2*p*q))≤q-p := by
  let slopes := fun k => (leftReturns p H k s).slope
  have range (k : ℕ) (within : k≤count) := return_slope_data (fits k within)
  refine cap_return_count_bound pNeg slopes count (range 0 (Nat.zero_le count)).2.1.le
    (range count le_rfl).1.le ?_
  intro k before
  obtain ⟨_,upper,upward,update⟩ := range k before.le
  exact ⟨upper.le,upward,by
    change (leftReturns p H (k+1) s).slope=_
    rw [left_returns_succ]
    exact update⟩

theorem no_infinite_signed_left_returns {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H : ℝ} (pNeg : p<0) (s : CapState)
    (fits : ∀ k, LeftReturnFits ms P Q C p q H (leftReturns p H k s)) : False := by
  obtain ⟨_,upper,upward,_⟩ := return_slope_data (fits 0)
  have den := (cap_return_slope_drop_uniform pNeg upper.le upward).1
  let δ := (-2*p)/(p*p-1-2*p*q)
  have positive : 0<δ := div_pos (by linarith only [pNeg]) den
  obtain ⟨count,large⟩ := exists_nat_gt ((q-p)/δ)
  have bound := signed_left_return_count_bound pNeg count s (fun k _ => fits k)
  exact ((div_lt_iff₀ positive).mp large).not_ge bound

#print axioms ProjectedHeightOutside.excludes
#print axioms follows_signed_left_return_with_clearance
#print axioms follows_signed_left_return_with_interior
#print axioms left_return_with_interior_test_affine
#print axioms strict_left_return_with_interior_fits
#print axioms follows_signed_left_return
#print axioms append_itinerary
#print axioms reflected_state_affine
#print axioms left_return_test_affine
#print axioms left_return_with_clearance_test_affine
#print axioms strict_left_return_with_clearance_fits
#print axioms follows_signed_left_returns
#print axioms round_trip_with_signed_state
#print axioms second_trip_state_affine
#print axioms left_returns_affine
#print axioms strict_left_return_fits
#print axioms signed_left_returns_hold_near
#print axioms round_trip_with_extra_left_returns
#print axioms signed_left_return_count_bound
#print axioms reflected_left_slope
#print axioms left_returns_succ
#print axioms no_infinite_signed_left_returns

end OMA.S_mo_286155.ObtuseSignedCapRecurrence
