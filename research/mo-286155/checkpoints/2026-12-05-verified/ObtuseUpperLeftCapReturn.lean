import ObtuseInitialCapEscapeWindow

namespace OMA.S_mo_286155.ObtuseUpperLeftCapReturn

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseLeftNearLeftEscape
open ObtuseUnderTipSecondCapSplit ObtuseSignedCapRecurrence ObtuseMixedCapRecurrence
open ObtuseMixedCapClearance ObtuseLeftFarEscapeWindow ObtuseAffineEscapeWindow
open MirrorEndpointPerturbation

def UpperLeftDescentFits {n : ℕ} (ms : Fin n → Mirror) (P : Fin n)
    (p q H K : ℝ) (s : CapState) : Prop :=
let d := s.velocity.2
      let u := s.velocity.1
      let G := s.gap
      let L := -(p*d+u)
      0<d ∧ 0<L ∧ G<0 ∧ G<K*(q*d+u) ∧
      min (ms P).startPoint.2 (ms P).endPoint.2*L≤ -G ∧
      -G≤max (ms P).startPoint.2 (ms P).endPoint.2*L ∧ H*L< -G ∧ -G<K*L

/-- A far-cap departure that reaches the left tilt above the lower
cap has this first physical reflection and signed crossing height. -/
theorem first_upper_left_from_far_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (ordered : p<q) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (tests : UpperLeftDescentFits ms P p q H K s) :
    let Y := -s.gap/(-(p*s.velocity.2+s.velocity.1))
    ClosedFollows ms [P] (s.ray K) ⟨(p*Y,Y),capLeftVelocity p s⟩ := by
  let d := s.velocity.2
  let u := s.velocity.1
  let G := s.gap
  let L := -(p*d+u)
  let X := (G-K*u)/d
  let Y := -G/L
  let t := (K-Y)/d
  obtain ⟨down,leftRate,gap,inside,lo,hi,above,below⟩ := tests
  have gapEq : X*d+K*u=G := by
    dsimp only [X]
    rw [div_mul_cancel₀ _ down.ne']
    ring
  have xInside : X<q*K := by
    apply (div_lt_iff₀ down).mpr
    change G-K*u<q*K*d
    change G<K*(q*d+u) at inside
    nlinarith only [inside]
  have yAbove : H<Y := (lt_div_iff₀ leftRate).mpr above
  have tEq : t*d=K-Y := div_mul_cancel₀ _ down.ne'
  have reordered (i : Fin n) : i=P ∨ i=Q ∨ i=D ∨ i=C := by
    rcases complete i with atP | atQ | atC | atD
    · exact .inl atP
    · exact .inr (.inl atQ)
    · exact .inr (.inr (.inr atC))
    · exact .inr (.inr (.inl atD))
  have avoidNear (τ : ℝ) (early : τ<t) (hit : ClosedContact (s.ray K) (ms C) τ) : False := by
    have level := level_at_closed_point near hit.2.1
    change K+τ*(-d)=H at level
    linarith only [level,yAbove,tEq,mul_lt_mul_of_pos_right early down]
  obtain ⟨first,point⟩ := first_left_from_cap_with_other_miss ms P Q D C down gapEq leftRate
    ⟨lo,hi⟩ below (.inr ⟨ordered,xInside,gap.le⟩) reordered left right far avoidNear
  change advance (s.ray K).origin (s.ray K).direction t=(p*Y,Y) at point
  have state : afterHit (s.ray K) (ms P) t=⟨(p*Y,Y),capLeftVelocity p s⟩ := by
    change (⟨advance _ _ _,reflected (ms P) (u,-d)⟩ : Ray)=_
    rw [point,AcuteCapRates.reflection left]
    rfl
  exact .hit first (state.symm ▸ .nil _)

/-- After the upper left reflection the only possible next contact
is the far cap if the ray rises while clearing the right mirror.
The far-cap coordinate is exact, and an uncovered aim escapes. -/
theorem far_contact_or_escape_after_upper_left {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K Y G : ℝ} {v : Point} (ordered : p<q)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (leftPoint : (p*Y,Y)∈(ms P).closedSegment) (yPos : 0<Y)
    (yAbove : H≤Y) (yBelow : Y<K) (up : 0<v.2)
    (gapEq : Y*(p*v.2-v.1)=G)
    (rightClear : v.1≤q*v.2 ∨
      ProjectedHeightOutside (min (ms Q).startPoint.2 (ms Q).endPoint.2)
        (max (ms Q).startPoint.2 (ms Q).endPoint.2) G (q*v.2-v.1)) :
    let W := (K*v.1+G)/v.2
    let r : Ray := ⟨(p*Y,Y),v⟩
    ((W,K)∈(ms D).closedSegment ∧ ClosedFollows ms [D] r ⟨(W,K),(v.1,-v.2)⟩) ∨
      EscapesWithReflectingTips ms r := by
  let W := (K*v.1+G)/v.2
  let r : Ray := ⟨(p*Y,Y),v⟩
  let t := (K-Y)/v.2
  have invariant (s : ℝ) : (p*Y+s*v.1)*v.2-(Y+s*v.2)*v.1=G := by
    nlinarith only [gapEq]
  have tEq : t*v.2=K-Y := div_mul_cancel₀ _ up.ne'
  have tPos : 0<t := div_pos (sub_pos.mpr yBelow) up
  have yFar : Y+t*v.2=K := by linarith only [tEq]
  have xEq : xAtHeight r K=W := by
    apply mul_right_cancel₀ up.ne'
    have wEq : W*v.2=K*v.1+G := div_mul_cancel₀ _ up.ne'
    have carried := invariant t
    rw [yFar] at carried
    change (p*Y+t*v.1)*v.2=W*v.2
    linarith only [carried,wEq]
  have missesRight (s : ℝ) (hit : ClosedContact r (ms Q) s) : False := by
    have wall := side_at_closed_point right hit.2.1
    rcases rightClear with stays | beyond
    · have initial : sideValue q r.origin<0 := by
        change p*Y-q*Y<0
        rw [←sub_mul]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr ordered) yPos
      have rate : sideValue q r.direction≤0 := sub_nonpos.mpr stays
      rw [sideValue_advance] at wall
      exact (add_neg_of_neg_of_nonpos initial (mul_nonpos_of_nonneg_of_nonpos hit.1.le rate)).ne wall
    · change p*Y+s*v.1-q*(Y+s*v.2)=0 at wall
      have carried := invariant s
      rw [sub_eq_zero.mp wall] at carried
      have eq : (Y+s*v.2)*(q*v.2-v.1)=G := by nlinarith only [carried]
      have bounds := ObtuseBelowTipMargin.closed_height_bounds hit.2.1
      exact beyond.excludes bounds.1 bounds.2 eq
  have missesNear (s : ℝ) (hit : ClosedContact r (ms C) s) : False := by
    have height := level_at_closed_point near hit.2.1
    change Y+s*v.2=H at height
    linarith only [height,yAbove,mul_pos hit.1 up]
  by_cases onFar : (W,K)∈(ms D).closedSegment
  · have span := (ObtuseCornerReduction.horizontal_closed far W).mp onFar
    have contact : ClosedContact r (ms D) t := (horizontal_contact_exact far).mpr
      ⟨up.ne',rfl,tPos,xEq.symm ▸ span.1,xEq.symm ▸ span.2⟩
    have first : ClosedFirst ms r D t := by
      refine ⟨contact,?_⟩
      intro i s earlier hit
      rcases complete i with atP | atQ | atC | atD
      · subst i
        exact ObtuseProjectionTrimming.no_contact_from_own_segment leftPoint hit
      · subst i
        exact missesRight s hit
      · subst i
        exact missesNear s hit
      · subst i
        exact earlier.ne (closed_contact_time_unique hit contact)
    have position : advance r.origin r.direction t=(W,K) := Prod.ext xEq yFar
    have state : afterHit r (ms D) t=⟨(W,K),(v.1,-v.2)⟩ := by
      change (⟨advance _ _ _,reflected (ms D) v⟩ : Ray)=_
      rw [position,reflected_base far]
    exact .inl ⟨onFar,.hit first (state.symm ▸ .nil _)⟩
  · refine .inr ⟨[],r,.nil _,fun zero => up.ne' (congrArg Prod.snd zero),?_⟩
    intro i s hit
    rcases complete i with atP | atQ | atC | atD
    · subst i
      exact ObtuseProjectionTrimming.no_contact_from_own_segment leftPoint hit
    · subst i
      exact missesRight s hit
    · subst i
      exact missesNear s hit
    · subst i
      obtain ⟨_,_,_,lo,hi⟩ := (horizontal_contact_exact far).mp hit
      exact onFar ((ObtuseCornerReduction.horizontal_closed far W).mpr ⟨xEq ▸ lo,xEq ▸ hi⟩)

/-- If the preceding path has reached the far cap and no ray
along this path escapes, the next upper-left rebound forces an
exact landing on the far cap and two further physical hits. -/
theorem far_cap_covers_upper_left_return_of_no_escape {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (ordered : p<q) (s : CapState)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (tests : UpperLeftDescentFits ms P p q H K s)
    (up : 0<(capLeftVelocity p s).2)
    (rightClear :
      let v := capLeftVelocity p s
      v.1≤q*v.2 ∨ ProjectedHeightOutside (min (ms Q).startPoint.2 (ms Q).endPoint.2)
        (max (ms Q).startPoint.2 (ms Q).endPoint.2) s.gap (q*v.2-v.1))
    {start : Ray} {word : List (Fin n)} (prefixPath : ClosedFollows ms word start (s.ray K))
    (blocked : ¬EscapesWithReflectingTips ms start) :
    let v := capLeftVelocity p s
    let X := (K*v.1+s.gap)/v.2
    min (ms D).startPoint.1 (ms D).endPoint.1≤X ∧ X≤max (ms D).startPoint.1 (ms D).endPoint.1 ∧
      ClosedFollows ms (word++[P,D]) start ((s.reflect p K).ray K) := by
  let u := s.velocity.1
  let d := s.velocity.2
  let B := s.gap
  let L := -(p*d+u)
  let Y := -B/L
  let v := capLeftVelocity p s
  let X := (K*v.1+B)/v.2
  have upperLeft := first_upper_left_from_far_cap ms P Q C D ordered s complete left right near far tests
  obtain ⟨_,leftRate,gap,_,lo,hi,above,below⟩ := tests
  have yPos : 0<Y := div_pos (neg_pos.mpr gap) leftRate
  have yAbove : H<Y := (lt_div_iff₀ leftRate).mpr above
  have yBelow : Y<K := (div_lt_iff₀ leftRate).mpr below
  have atLeft : (p*Y,Y)∈(ms P).closedSegment :=
    tilted_closed left ((le_div_iff₀ leftRate).mpr lo) ((div_le_iff₀ leftRate).mpr hi)
  have yEq : Y*L= -B := div_mul_cancel₀ _ leftRate.ne'
  have normal : v.1-p*v.2=L := by
    have kick := AcuteCapRates.kick_eq p u (-d)
    dsimp [v,L,capLeftVelocity,AcuteCapRates.turn]
    linarith only [kick]
  have gapEq : Y*(p*v.2-v.1)=B := by
    rw [show p*v.2-v.1= -L by linarith only [normal],mul_neg,yEq,neg_neg]
  have next := far_contact_or_escape_after_upper_left ms P Q C D ordered complete right near far
    atLeft yPos yAbove.le yBelow up gapEq rightClear
  rcases next with ⟨land,tail⟩ | clears
  · have span := (ObtuseCornerReduction.horizontal_closed far X).mp land
    have same : (⟨(X,K),(v.1,-v.2)⟩ : Ray)=(s.reflect p K).ray K := by
      change (⟨((K*v.1+B)/v.2,K),(v.1,-v.2)⟩ : Ray)=
        ⟨(((B+2*K*v.1)-K*v.1)/v.2,K),(v.1,-v.2)⟩
      have numerator : B+2*K*v.1-K*v.1=K*v.1+B := by ring
      rw [numerator]
    exact ⟨span.1,span.2,append_itinerary prefixPath (append_itinerary upperLeft (same ▸ tail))⟩
  · exact (blocked (ObtuseCapTipHandoff.prepend_closed_prefix
      (append_itinerary prefixPath upperLeft) clears)).elim

#print axioms first_upper_left_from_far_cap
#print axioms far_contact_or_escape_after_upper_left
#print axioms far_cap_covers_upper_left_return_of_no_escape

/-- A nonconstant ratio of affine functions takes values on both
sides of its central value in every open launch neighborhood. -/
theorem interior_landing_of_affine_ratio_near {a low high f₀ f₁ g₀ g₁ : ℝ}
    (nonconstant : f₁*g₀-f₀*g₁≠0)
    (covered : HoldsNear a (fun α =>
      0<g₀+g₁*α ∧ low≤(f₀+f₁*α)/(g₀+g₁*α) ∧ (f₀+f₁*α)/(g₀+g₁*α)≤high)) :
    low<(f₀+f₁*a)/(g₀+g₁*a) ∧ (f₀+f₁*a)/(g₀+g₁*a)<high := by
  obtain ⟨ε,room,coverage⟩ := covered
  have center := coverage a (by simpa using room)
  let A := f₁*g₀-f₀*g₁
  have different : A≠0 := nonconstant
  have crossed (α : ℝ) :
      (f₀+f₁*α)*(g₀+g₁*a)-(f₀+f₁*a)*(g₀+g₁*α)=A*(α-a) := by
    dsimp [A]
    ring
  obtain ⟨larger,closeL,diffL⟩ := choose_on_side room different
  obtain ⟨smaller,closeS,diffS⟩ := choose_on_side room (neg_ne_zero.mpr different)
  obtain ⟨positiveL,_,boundL⟩ := coverage larger closeL
  obtain ⟨positiveS,boundS,_⟩ := coverage smaller closeS
  have lower : (f₀+f₁*smaller)/(g₀+g₁*smaller)<(f₀+f₁*a)/(g₀+g₁*a) := by
    apply (div_lt_div_iff₀ positiveS center.1).mpr
    have shifted := crossed smaller
    have sign : -(A*(smaller-a))>0 := by simpa only [neg_mul] using diffS
    linarith only [shifted,sign]
  have upper : (f₀+f₁*a)/(g₀+g₁*a)<(f₀+f₁*larger)/(g₀+g₁*larger) := by
    apply (div_lt_div_iff₀ center.1 positiveL).mpr
    have shifted := crossed larger
    linarith only [shifted,diffL]
  exact ⟨boundS.trans_lt lower,upper.trans_le boundL⟩

#print axioms interior_landing_of_affine_ratio_near

end OMA.S_mo_286155.ObtuseUpperLeftCapReturn
