import ObtuseThreeReflectionExit

namespace OMA.S_mo_286155.ObtuseThreeBounceWindow

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseThreeReflectionExit

/-- Horizontal displacement from the apex at the level where the
downward leg would cross height zero. -/
noncomputable def gapAtApex (X H α : ℝ) : ℝ := X-α*H

noncomputable def returnVelocity (p α : ℝ) : Point := AcuteCapRates.turn p (-α) (-1)

noncomputable def rightApproach (p q α : ℝ) : ℝ := -sideValue q (returnVelocity p α)

noncomputable def exitVelocity (p q α : ℝ) : Point :=
  let v := returnVelocity p α
  AcuteCapRates.turn q v.1 v.2

private theorem turn_flips_side (k vx vy : ℝ) :
    sideValue k (AcuteCapRates.turn k vx vy)= -sideValue k (vx,vy) := by
  have kick := AcuteCapRates.kick_eq k vx vy
  dsimp [sideValue,AcuteCapRates.turn]
  linarith only [kick]

/-- The support crossing rates give the right-tip window for the
two flights. Before the left reflection the rate is q - α. After
it the same numerator is divided by the new approach rate. -/
theorem right_approach_formula (p q α : ℝ) :
    rightApproach p q α=α-q-(1+p*q)*AcuteCapRates.kick p (-α) (-1) := by
  dsimp [rightApproach,sideValue,returnVelocity,AcuteCapRates.turn]
  ring

/-- On a downward flight below both caps, a candidate left hit
is first when the line crosses the right support below that tip. -/
theorem first_left_of_downward_miss_right_tip {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {q h H K X α t : ℝ} (underNear : h≤H) (higher : H<K) (rightDen : 0<q-α)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (contact : ClosedContact ⟨(X,h),(-α,-1)⟩ (ms P) t)
    (missTip : gapAtApex X h α<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-α)) :
    ClosedFirst ms ⟨(X,h),(-α,-1)⟩ P t := by
  refine ⟨contact,?_⟩
  intro i τ earlier hit
  rcases complete i with same | same | same | same
  · subst i
    exact earlier.ne (closed_contact_time_unique hit contact)
  · subst i
    have onRight := side_at_closed_point right hit.2.1
    change X+τ*(-α)-q*(h+τ*(-1))=0 at onRight
    have hitHeight := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).1
    change min (ms Q).startPoint.2 (ms Q).endPoint.2≤h+τ*(-1) at hitHeight
    have before := mul_le_mul_of_nonneg_right hitHeight rightDen.le
    dsimp [gapAtApex] at missTip
    nlinarith only [before,onRight,missTip]
  · subst i
    have level := level_at_closed_point near hit.2.1
    change h+τ*(-1)=H at level
    linarith only [level,hit.1,underNear]
  · subst i
    have level := level_at_closed_point far hit.2.1
    change h+τ*(-1)=K at level
    linarith only [level,hit.1,underNear,higher]

/-- The two tilted reflections from a downward launch below the
lower horizontal mirror can be
certified by their projected landing heights. The same gap
numerator controls the descent past the right tip and the
ascending return to that mirror. -/
theorem follows_two_tilts_of_right_tip_window {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q h H K X α : ℝ}
    (launchPositive : 0<h) (underNear : h≤H) (higher : H<K)
    (leftDen : 0<α-p) (rightDen : 0<q-α)
    (positiveGap : 0<gapAtApex X h α)
    (upward : 0<(returnVelocity p α).2)
    (approaches : 0<rightApproach p q α)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(α-p)≤ -gapAtApex X h α ∧
      -gapAtApex X h α≤max (ms P).startPoint.2 (ms P).endPoint.2*(α-p))
    (missTip : gapAtApex X h α<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-α))
    (rightEnds :
      min (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α≤gapAtApex X h α ∧
      gapAtApex X h α≤max (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α)
    (returnBelow : gapAtApex X h α<H*rightApproach p q α) :
    ClosedFollows ms [P,Q] ⟨(X,h),(-α,-1)⟩
      ⟨(q*(gapAtApex X h α/rightApproach p q α),gapAtApex X h α/rightApproach p q α),
        exitVelocity p q α⟩ := by
  let G := gapAtApex X h α
  let E := rightApproach p q α
  let v := returnVelocity p α
  let w := exitVelocity p q α
  let Y := -G/(α-p)
  let Z := G/E
  let t := h-Y
  let s := (Z-Y)/v.2
  let a : Point := (p*Y,Y)
  let b : Point := (q*Z,Z)
  let start : Ray := ⟨(X,h),(-α,-1)⟩
  let middle : Ray := ⟨a,v⟩
  let finish : Ray := ⟨b,w⟩
  have yEq : Y*(α-p)= -G := div_mul_cancel₀ _ leftDen.ne'
  have zEq : Z*E=G := div_mul_cancel₀ _ approaches.ne'
  have yNegative : Y<0 := div_neg_of_neg_of_pos (neg_neg_of_pos positiveGap) leftDen
  have zPositive : 0<Z := div_pos positiveGap approaches
  have tPositive : 0<t := sub_pos.mpr (yNegative.trans launchPositive)
  have sPositive : 0<s := div_pos (sub_pos.mpr (yNegative.trans zPositive)) upward
  have zBelow : Z<H := (div_lt_iff₀ approaches).mpr returnBelow
  have firstPosition : advance start.origin start.direction t=a := by
    apply Prod.ext
    · change X+(h-Y)*(-α)=p*Y
      dsimp [G,gapAtApex] at yEq
      nlinarith only [yEq]
    · change h+(h-Y)*(-1)=Y
      ring
  have leftPoint : a∈(ms P).closedSegment := tilted_closed left
    ((le_div_iff₀ leftDen).mpr leftEnds.1) ((div_le_iff₀ leftDen).mpr leftEnds.2)
  have contact : ClosedContact start (ms P) t :=
    ⟨tPositive,firstPosition.symm ▸ leftPoint,transverse_to_tilt left (by
      change -α-p*(-1)≠0
      exact (show -α-p*(-1)<0 by linarith only [leftDen]).ne)⟩
  have first : ClosedFirst ms start P t :=
    first_left_of_downward_miss_right_tip ms P Q C D underNear higher rightDen complete
      right near far contact missTip
  have leftRay : afterHit start (ms P) t=middle := by
    change (⟨advance start.origin start.direction t,reflected (ms P) (-α,-1)⟩ : Ray)=⟨a,v⟩
    rw [firstPosition,AcuteCapRates.reflection left]
    rfl
  have vEq : v.1-p*v.2=α-p := by
    have changes := turn_flips_side p (-α) (-1)
    change v.1-p*v.2= -(-α-p*(-1)) at changes
    linarith only [changes]
  have eEq : E=q*v.2-v.1 := by dsimp [E,rightApproach,sideValue,v]; ring
  have sEq : s*v.2=Z-Y := div_mul_cancel₀ _ upward.ne'
  have secondPosition : advance middle.origin middle.direction s=b := by
    apply Prod.ext
    · change p*Y+s*v.1=q*Z
      apply mul_right_cancel₀ upward.ne'
      have A := congrArg (fun value : ℝ => value*Y) vEq
      have B := congrArg (fun value : ℝ => value*Z) eEq
      have C := congrArg (fun value : ℝ => value*v.1) sEq
      nlinarith only [A,B,C,yEq,zEq]
    · change Y+s*v.2=Z
      linarith only [sEq]
  have rightPoint : b∈(ms Q).closedSegment := tilted_closed right
    ((le_div_iff₀ approaches).mpr rightEnds.1) ((div_le_iff₀ approaches).mpr rightEnds.2)
  have second : ClosedFirst ms middle Q s := by
    have trans : sideValue q middle.direction≠0 := by
      intro zero
      change sideValue q v=0 at zero
      exact approaches.ne' (neg_eq_zero.mpr zero)
    refine ⟨⟨sPositive,secondPosition.symm ▸ rightPoint,transverse_to_tilt right trans⟩,?_⟩
    intro i τ earlier hit
    have height : (advance middle.origin middle.direction τ).2<Z := by
      change Y+τ*v.2<Z
      linarith only [sEq,mul_lt_mul_of_pos_right earlier upward]
    rcases complete i with same | same | same | same
    · subst i
      exact ObtuseProjectionTrimming.no_contact_from_own_segment leftPoint hit
    · subst i
      have onLine := side_at_closed_point right hit.2.1
      have atRight := side_at_closed_point right rightPoint
      rw [←secondPosition,sideValue_advance] at atRight
      rw [sideValue_advance] at onLine
      change sideValue q middle.origin+s*sideValue q middle.direction=0 at atRight
      apply earlier.ne
      apply mul_right_cancel₀ trans
      linarith only [atRight,onLine]
    · subst i
      exact (height.trans zBelow).ne (level_at_closed_point near hit.2.1)
    · subst i
      exact (height.trans (zBelow.trans higher)).ne (level_at_closed_point far hit.2.1)
  have rightRay : afterHit middle (ms Q) s=finish := by
    change (⟨advance middle.origin middle.direction s,reflected (ms Q) v⟩ : Ray)=⟨b,w⟩
    rw [secondPosition]
    have law := AcuteCapRates.reflection right v.1 v.2
    rw [Prod.eta] at law
    rw [law]
    rfl
  exact .hit first (leftRay.symm ▸ .hit second (rightRay.symm ▸ .nil _))

private theorem exit_side_rate (p q α : ℝ) :
    sideValue q (exitVelocity p q α)=rightApproach p q α :=
  turn_flips_side q (returnVelocity p α).1 (returnVelocity p α).2

/-- A downward departure on the right clears both horizontal levels
and both tilted supports under the indicated side conditions. -/
theorem escape_of_right_tip_window_below_near {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q h H K X α : ℝ}
    (launchPositive : 0<h) (underNear : h≤H) (higher : H<K) (tiltOrder : p<q)
    (leftDen : 0<α-p) (rightDen : 0<q-α)
    (positiveGap : 0<gapAtApex X h α)
    (upward : 0<(returnVelocity p α).2)
    (approaches : 0<rightApproach p q α)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(α-p)≤ -gapAtApex X h α ∧
      -gapAtApex X h α≤max (ms P).startPoint.2 (ms P).endPoint.2*(α-p))
    (missTip : gapAtApex X h α<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-α))
    (rightEnds :
      min (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α≤gapAtApex X h α ∧
      gapAtApex X h α≤max (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α)
    (returnBelow : gapAtApex X h α<H*rightApproach p q α)
    (descends : (exitVelocity p q α).2≤0)
    (awayLeft : 0≤sideValue p (exitVelocity p q α)) :
    EscapesWithReflectingTips ms ⟨(X,h),(-α,-1)⟩ := by
  let Z := gapAtApex X h α/rightApproach p q α
  let finish : Ray := ⟨(q*Z,Z),exitVelocity p q α⟩
  have path : ClosedFollows ms [P,Q] ⟨(X,h),(-α,-1)⟩ finish :=
    follows_two_tilts_of_right_tip_window ms P Q C D launchPositive underNear higher leftDen rightDen
      positiveGap upward approaches complete left right near far leftEnds missTip rightEnds returnBelow
  have zPositive : 0<Z := div_pos positiveGap approaches
  have zBelow : Z<H := (div_lt_iff₀ approaches).mpr returnBelow
  have supports : ObtuseCornerDrift.Supports ms p q H K := by
    intro i
    rcases complete i with same | same | same | same
    · subst i; exact .inr (.inr (.inl left))
    · subst i; exact .inr (.inr (.inr right))
    · subst i; exact .inl near
    · subst i; exact .inr (.inl far)
  have rightSide : sideValue q finish.direction=rightApproach p q α := exit_side_rate p q α
  have moves : finish.direction≠(0,0) := by
    intro still
    rw [still] at rightSide
    simp [sideValue] at rightSide
    exact approaches.ne' rightSide.symm
  have leftSide : 0<sideValue p finish.origin := by
    change 0<q*Z-p*Z
    rw [←sub_mul]
    exact mul_pos (sub_pos.mpr tiltOrder) zPositive
  have onRight : 0≤sideValue q finish.origin := by
    change 0≤q*Z-q*Z
    simp
  have clear := descending_right_exit_clear supports zBelow (zBelow.trans higher) descends leftSide awayLeft
    onRight (rightSide.symm ▸ approaches)
  exact ⟨[P,Q],finish,path,moves,clear⟩

/-- A rising departure also escapes if the horizontal mirrors
end at or to the left of the right tilted support. -/
theorem escape_rising_of_right_tip_window {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q h H K X α : ℝ}
    (launchPositive : 0<h) (underNear : h≤H) (higher : H<K) (tiltOrder : p<q)
    (leftDen : 0<α-p) (rightDen : 0<q-α)
    (positiveGap : 0<gapAtApex X h α)
    (upward : 0<(returnVelocity p α).2)
    (approaches : 0<rightApproach p q α)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(α-p)≤ -gapAtApex X h α ∧
      -gapAtApex X h α≤max (ms P).startPoint.2 (ms P).endPoint.2*(α-p))
    (missTip : gapAtApex X h α<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-α))
    (rightEnds :
      min (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α≤gapAtApex X h α ∧
      gapAtApex X h α≤max (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α)
    (returnBelow : gapAtApex X h α<H*rightApproach p q α)
    (exitUp : 0<(exitVelocity p q α).2)
    (nearEnd : max (ms C).startPoint.1 (ms C).endPoint.1≤q*H)
    (farEnd : max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) :
    EscapesWithReflectingTips ms ⟨(X,h),(-α,-1)⟩ := by
  let Z := gapAtApex X h α/rightApproach p q α
  let finish : Ray := ⟨(q*Z,Z),exitVelocity p q α⟩
  have path : ClosedFollows ms [P,Q] ⟨(X,h),(-α,-1)⟩ finish :=
    follows_two_tilts_of_right_tip_window ms P Q C D launchPositive underNear higher leftDen rightDen
      positiveGap upward approaches complete left right near far leftEnds missTip rightEnds returnBelow
  have zPositive : 0<Z := div_pos positiveGap approaches
  have zBelow : Z<H := (div_lt_iff₀ approaches).mpr returnBelow
  have sideQ : sideValue q finish.direction=rightApproach p q α := exit_side_rate p q α
  have sideP : 0<sideValue p finish.direction := by
    have gap := mul_pos (sub_pos.mpr tiltOrder) exitUp
    dsimp [sideValue,finish] at sideQ ⊢
    linarith only [sideQ,approaches,gap]
  have startP : 0<sideValue p finish.origin := by
    change 0<q*Z-p*Z
    rw [←sub_mul]
    exact mul_pos (sub_pos.mpr tiltOrder) zPositive
  have startQ : sideValue q finish.origin=0 := by
    change q*Z-q*Z=0
    simp
  refine ⟨[P,Q],finish,path,fun still => exitUp.ne' (congrArg Prod.snd still),?_⟩
  intro i t contact
  have strictlyRight : 0<sideValue q (advance finish.origin finish.direction t) := by
    rw [sideValue_advance,startQ,sideQ,zero_add]
    exact mul_pos contact.1 approaches
  have missesBase {m : Mirror} {height : ℝ} (line : base m height)
      (rightEnd : max m.startPoint.1 m.endPoint.1≤q*height)
      (hit : ClosedContact finish m t) : False := by
    have level := level_at_closed_point line hit.2.1
    let z := advance finish.origin finish.direction t
    have onLine : (z.1,height)∈m.closedSegment := by
      rw [←level,Prod.eta]
      exact hit.2.1
    have bound := (ObtuseCornerReduction.horizontal_closed line z.1).mp onLine
    change 0<z.1-q*z.2 at strictlyRight
    change z.2=height at level
    rw [level] at strictlyRight
    exact (sub_pos.mp strictlyRight).not_ge (bound.2.trans rightEnd)
  rcases complete i with same | same | same | same
  · subst i
    have onLeft := side_at_closed_point left contact.2.1
    rw [sideValue_advance] at onLeft
    exact (add_pos startP (mul_pos contact.1 sideP)).ne' onLeft
  · subst i
    exact strictlyRight.ne' (side_at_closed_point right contact.2.1)
  · subst i
    exact missesBase near nearEnd contact
  · subst i
    exact missesBase far farEnd contact

/-- The lower mirror supplies the launch height for the two
tilted reflections after its own reflection. -/
theorem escape_of_right_tip_window {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K X α : ℝ}
    (nearPositive : 0<H) (higher : H<K) (tiltOrder : p<q)
    (leftDen : 0<α-p) (rightDen : 0<q-α)
    (positiveGap : 0<gapAtApex X H α)
    (upward : 0<(returnVelocity p α).2)
    (approaches : 0<rightApproach p q α)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(α-p)≤ -gapAtApex X H α ∧
      -gapAtApex X H α≤max (ms P).startPoint.2 (ms P).endPoint.2*(α-p))
    (missTip : gapAtApex X H α<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-α))
    (rightEnds :
      min (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α≤gapAtApex X H α ∧
      gapAtApex X H α≤max (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α)
    (returnBelow : gapAtApex X H α<H*rightApproach p q α)
    (descends : (exitVelocity p q α).2≤0)
    (awayLeft : 0≤sideValue p (exitVelocity p q α)) :
    EscapesWithReflectingTips ms ⟨(X,H),(-α,-1)⟩ :=
  escape_of_right_tip_window_below_near ms P Q C D nearPositive le_rfl higher tiltOrder
    leftDen rightDen positiveGap upward approaches complete left right near far
    leftEnds missTip rightEnds returnBelow descends awayLeft

/-- The right-tip inequalities are a nonempty window exactly
when the ascending return has the smaller approach rate. -/
theorem nonempty_tip_window_iff {h d₀ d₁ : ℝ} (tip : 0<h) :
    (∃ G : ℝ, h*d₁≤G ∧ G<h*d₀) ↔ d₁<d₀ := by
  constructor
  · rintro ⟨G,hit,miss⟩
    exact lt_of_mul_lt_mul_left (hit.trans_lt miss) tip.le
  · intro possible
    exact ⟨h*d₁,le_rfl,mul_lt_mul_of_pos_left possible tip⟩

/-- The approach rate is affine in the launch parameter. -/
theorem right_approach_affine (p q α : ℝ) :
    rightApproach p q α=rightApproach p q 0+
      α*(rightApproach p q 1-rightApproach p q 0) := by
  dsimp [rightApproach,sideValue,returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
  ring

/-- The two signed tests at the right tip become linear inequalities
in the launch parameter for a fixed arrangement and source. -/
theorem right_tip_tests_as_launch_bounds (p q H x y h α : ℝ) :
    let baseline := rightApproach p q 0
    let gain := rightApproach p q 1-baseline
    let G := gapAtApex (x-α*(H-y)) H α
    (h*rightApproach p q α≤G ∧ G<h*(q-α)) ↔
      (α*(2*H-y+h*gain)≤x-h*baseline ∧
        x-h*q<α*(2*H-y-h)) := by
  dsimp [gapAtApex]
  rw [right_approach_affine p q α]
  constructor
  · rintro ⟨hit,miss⟩
    exact ⟨by linarith only [hit],by linarith only [miss]⟩
  · rintro ⟨hit,miss⟩
    exact ⟨by linarith only [hit],by linarith only [miss]⟩

/-- The three-reflection route from the source follows from the
landing band at the lower mirror and the two tests at the right tip. -/
theorem source_escape_of_right_tip_window {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y α : ℝ}
    (nearPositive : 0<H) (below : y<H) (higher : H<K)
    (qPositive : 0<q) (west : 0≤α) (leftMotion : α≤ -p)
    (insideLeft : p*y<x) (insideRight : x<q*y)
    (leftDen : 0<α-p) (rightDen : 0<q-α)
    (positiveGap : 0<gapAtApex (x-α*(H-y)) H α)
    (upward : 0<(returnVelocity p α).2) (approaches : 0<rightApproach p q α)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (nearLand : (x-α*(H-y),H)∈(ms C).closedSegment)
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(α-p)≤ -gapAtApex (x-α*(H-y)) H α ∧
      -gapAtApex (x-α*(H-y)) H α≤max (ms P).startPoint.2 (ms P).endPoint.2*(α-p))
    (missTip : gapAtApex (x-α*(H-y)) H α<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-α))
    (rightEnds :
      min (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α≤gapAtApex (x-α*(H-y)) H α ∧
      gapAtApex (x-α*(H-y)) H α≤max (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α)
    (returnBelow : gapAtApex (x-α*(H-y)) H α<H*rightApproach p q α)
    (descends : (exitVelocity p q α).2≤0) (awayLeft : 0≤sideValue p (exitVelocity p q α)) :
    EscapesWithReflectingTips ms ⟨(x,y),(-α,1)⟩ := by
  let r : Ray := ⟨(x,y),(-α,1)⟩
  let t := H-y
  let X := x-α*t
  have atNear : advance r.origin r.direction t=(X,H) := by
    apply Prod.ext <;> dsimp [r,t,X,advance] <;> ring
  have contact : ClosedContact r (ms C) t := by
    refine ⟨sub_pos.mpr below,atNear.symm ▸ nearLand,?_⟩
    exact sub_ne_zero.mpr (ObtuseHorizontalReentry.base_transverse near (v := (-α,1)) (by norm_num))
  have first : ClosedFirst ms r C t := by
    refine ⟨contact,?_⟩
    intro i s earlier hit
    rcases complete i with same | same | same | same
    · subst i
      have support := side_at_closed_point left hit.2.1
      rw [sideValue_advance] at support
      change x-p*y+s*(-α-p*1)=0 at support
      have move : 0≤ -α-p*1 := by linarith only [leftMotion]
      linarith only [support,insideLeft,mul_nonneg hit.1.le move]
    · subst i
      have support := side_at_closed_point right hit.2.1
      rw [sideValue_advance] at support
      change x-q*y+s*(-α-q*1)=0 at support
      have move : -α-q*1<0 := by linarith only [qPositive,west]
      linarith only [support,insideRight,mul_neg_of_pos_of_neg hit.1 move]
    · subst i
      exact earlier.ne (closed_contact_time_unique hit contact)
    · subst i
      have height := level_at_closed_point far hit.2.1
      change y+s*1=K at height
      dsimp [t] at earlier
      linarith only [height,earlier,higher]
  have bounce : afterHit r (ms C) t=⟨(X,H),(-α,-1)⟩ := by
    change (⟨advance r.origin r.direction t,reflected (ms C) (-α,1)⟩ : Ray)=_
    rw [atNear,reflected_base near]
  have tiltOrder : p<q := by linarith only [qPositive,west,leftMotion]
  obtain ⟨w,z,path,moving,clear⟩ := escape_of_right_tip_window ms P Q C D
    nearPositive higher tiltOrder leftDen rightDen positiveGap upward approaches complete left right near far
    leftEnds missTip rightEnds returnBelow descends awayLeft
  exact ⟨C::w,z,.hit first (bounce.symm ▸ path),moving,clear⟩

/-- A strip of sources and a range of both tilt slopes admit the
three-reflection escape with the fixed westward launch component. -/
theorem variable_tilts_three_reflection_box {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q K x y : ℝ}
    (pRange : p∈Set.Icc (-161/100:ℝ) (-159/100)) (qRange : q∈Set.Icc (209/100:ℝ) (211/100))
    (below : y<1) (higher : 1<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) 1) (far : base (ms D) K)
    (nearLand : (x-(11/20)*(1-y),1)∈(ms C).closedSegment)
    (nearBand : x-(11/20)*(1-y)∈Set.Icc (21/25:ℝ) (17/20))
    (leftLow : min (ms P).startPoint.2 (ms P).endPoint.2≤ -3/20)
    (leftHigh : (-13/100:ℝ)≤max (ms P).startPoint.2 (ms P).endPoint.2)
    (rightTip : (1/5:ℝ)≤min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (rightLow : min (ms Q).startPoint.2 (ms Q).endPoint.2≤101/500)
    (rightHigh : (13/50:ℝ)≤max (ms Q).startPoint.2 (ms Q).endPoint.2) :
    EscapesWithReflectingTips ms ⟨(x,y),(-11/20,1)⟩ := by
  let α : ℝ := 11/20
  let X := x-α*(1-y)
  let G := gapAtApex X 1 α
  let k := AcuteCapRates.kick p (-α) (-1)
  let v := returnVelocity p α
  let E := rightApproach p q α
  let w := exitVelocity p q α
  have pLow : (159/100:ℝ)≤ -p := by linarith only [pRange.2]
  have pHigh : -p≤(161/100:ℝ) := by linarith only [pRange.1]
  have pNonnegative : 0≤ -p := by linarith only [pLow]
  have qPositive : 0<q := by linarith only [qRange.1]
  have pSqLower : (159/100:ℝ)^2≤p*p := by
    have h := (sq_le_sq₀ (by norm_num : (0:ℝ)≤159/100) pNonnegative).mpr pLow
    nlinarith only [h]
  have pSqUpper : p*p≤(161/100:ℝ)^2 := by
    have h := (sq_le_sq₀ pNonnegative (by norm_num : (0:ℝ)≤161/100)).mpr pHigh
    nlinarith only [h]
  have leftDen : 0<α-p := by dsimp [α]; linarith only [pRange.2]
  have rightDen : 0<q-α := by dsimp [α]; linarith only [qRange.1]
  have gLow : (29/100:ℝ)≤G := by dsimp [G,gapAtApex,X,α]; linarith only [nearBand.1]
  have gHigh : G≤(3/10:ℝ) := by dsimp [G,gapAtApex,X,α]; linarith only [nearBand.2]
  have kLo : (119/100:ℝ)≤k := (le_div_iff₀ (AcuteCapRates.denom_pos p)).mpr (by
    dsimp [α]; linarith only [pLow,pSqUpper])
  have kHi : k≤(49/40:ℝ) := (div_le_iff₀ (AcuteCapRates.denom_pos p)).mpr (by
    dsimp [α]; linarith only [pHigh,pSqLower])
  have vx : (16/25:ℝ)≤v.1 ∧ v.1≤(17/25:ℝ) := by
    dsimp [v,returnVelocity,AcuteCapRates.turn,α]
    change 16/25≤ -(11/20)+k ∧ -(11/20)+k≤17/25
    constructor <;> linarith only [kLo,kHi]
  have vy : (89/100:ℝ)≤v.2 ∧ v.2≤(49/50:ℝ) := by
    have lo := mul_le_mul pLow kLo (by norm_num : (0:ℝ)≤119/100) pNonnegative
    have hi := mul_le_mul pHigh kHi (by linarith only [kLo] : 0≤k) (by norm_num : (0:ℝ)≤161/100)
    change 89/100≤ -1-p*k ∧ -1-p*k≤49/50
    constructor <;> linarith only [lo,hi]
  have vUp : 0<v.2 := by linarith only [vy.1]
  have eLo : (59/50:ℝ)≤E := by
    have lower := mul_le_mul qRange.1 vy.1 (by norm_num : (0:ℝ)≤89/100) qPositive.le
    change 59/50≤ -(v.1-q*v.2)
    linarith only [lower,vx.2]
  have eHi : E≤(143/100:ℝ) := by
    have upper := mul_le_mul qRange.2 vy.2 vUp.le (by norm_num : (0:ℝ)≤211/100)
    change -(v.1-q*v.2)≤143/100
    linarith only [upper,vx.1]
  have ePos : 0<E := by linarith only [eLo]
  have leftEnds : min (ms P).startPoint.2 (ms P).endPoint.2*(α-p)≤ -G ∧
      -G≤max (ms P).startPoint.2 (ms P).endPoint.2*(α-p) := by
    have first := mul_le_mul_of_nonneg_right leftLow leftDen.le
    have last := mul_le_mul_of_nonneg_right leftHigh leftDen.le
    dsimp only [α] at first last ⊢
    constructor <;> linarith only [first,last,gLow,gHigh,pRange.1,pRange.2]
  have miss : G<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-α) := by
    have gap := mul_le_mul_of_nonneg_right rightTip rightDen.le
    dsimp only [α] at gap ⊢
    linarith only [gHigh,gap,qRange.1]
  have rightEnds : min (ms Q).startPoint.2 (ms Q).endPoint.2*E≤G ∧
      G≤max (ms Q).startPoint.2 (ms Q).endPoint.2*E := by
    have first := mul_le_mul_of_nonneg_right rightLow ePos.le
    have last := mul_le_mul_of_nonneg_right rightHigh ePos.le
    constructor <;> linarith only [first,last,gLow,gHigh,eLo,eHi]
  have reflectQ : reflected (ms Q) v=w := by
    change reflected (ms Q) (v.1,v.2)=AcuteCapRates.turn q v.1 v.2
    exact AcuteCapRates.reflection right v.1 v.2
  obtain ⟨wX,wY⟩ := reflection_coordinates right v
  rw [reflectQ] at wX wY
  have qsLo := (sq_le_sq₀ (by norm_num : (0:ℝ)≤209/100) qPositive.le).mpr qRange.1
  have qsHi := (sq_le_sq₀ qPositive.le (by norm_num : (0:ℝ)≤211/100)).mpr qRange.2
  have vEast : 0≤v.1 := by linarith only [vx.1]
  have yLo : (-1:ℝ)≤w.2*(1+q*q) := by
    have first := mul_le_mul qRange.1 vx.1 (by norm_num : (0:ℝ)≤16/25) qPositive.le
    have cost := mul_le_mul (show q*q-1≤(211/100:ℝ)^2-1 by nlinarith only [qsHi]) vy.2
      vUp.le (by norm_num)
    linarith only [wY,first,cost]
  have yHi : w.2*(1+q*q)≤0 := by
    have first := mul_le_mul qRange.2 vx.2 vEast (by norm_num : (0:ℝ)≤211/100)
    have cost := mul_le_mul (show (209/100:ℝ)^2-1≤q*q-1 by nlinarith only [qsLo]) vy.1
      (by norm_num : (0:ℝ)≤89/100) (by nlinarith only [qsLo])
    linarith only [wY,first,cost]
  have xLo : (2:ℝ)≤w.1*(1+q*q) := by
    have first := mul_nonneg (show 0≤q*q-1 by nlinarith only [qsLo]) vEast
    have product := mul_le_mul qRange.1 vy.1 (by norm_num : (0:ℝ)≤89/100) qPositive.le
    linarith only [wX,first,product]
  have descends : w.2≤0 := nonpos_of_mul_nonpos_left yHi (AcuteCapRates.denom_pos q)
  have awayLeft : 0≤sideValue p w := by
    apply nonneg_of_mul_nonneg_left _ (AcuteCapRates.denom_pos q)
    have product := mul_le_mul_of_nonpos_left yLo (neg_nonpos.mpr pNonnegative)
    dsimp [sideValue]
    nlinarith only [xLo,product,pHigh]
  rw [show (-11/20:ℝ)= -α by norm_num [α]]
  exact source_escape_of_right_tip_window ms P Q C D (by norm_num) below higher qPositive (by norm_num)
    (by dsimp [α]; linarith only [pRange.2]) insideLeft insideRight leftDen rightDen
    (by linarith only [gLow]) vUp ePos complete left right near far nearLand leftEnds miss rightEnds
    (by change G<1*E; linarith only [gHigh,eLo]) descends awayLeft

#print axioms variable_tilts_three_reflection_box
#print axioms nonempty_tip_window_iff
#print axioms right_approach_affine
#print axioms right_tip_tests_as_launch_bounds
#print axioms source_escape_of_right_tip_window
#print axioms right_approach_formula
#print axioms escape_of_right_tip_window_below_near
#print axioms escape_of_right_tip_window

#print axioms first_left_of_downward_miss_right_tip
#print axioms follows_two_tilts_of_right_tip_window
#print axioms escape_rising_of_right_tip_window

end OMA.S_mo_286155.ObtuseThreeBounceWindow
