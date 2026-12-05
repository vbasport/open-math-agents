import ObtuseLeftFarEscapeWindow

namespace OMA.S_mo_286155.ObtuseAffineEscapeWindow

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseMixedProjection ObtuseNearTipEscapeInterval MirrorEndpointPerturbation
open ObtuseLeftFarEscapeWindow ObtuseThreeBounceWindow

/-- Bounds of an open interval. Inverted or equal bounds describe
an empty interval. -/
structure OpenSlopeWindow where
  lo : ℝ
  hi : ℝ

def OpenSlopeWindow.Contains (w : OpenSlopeWindow) (a : ℝ) : Prop :=
  w.lo<a ∧ a<w.hi

noncomputable def OpenSlopeWindow.clip (w : OpenSlopeWindow) (bias rate : ℝ) : OpenSlopeWindow :=
  if 0<rate then ⟨max w.lo (-bias/rate),w.hi⟩
  else if rate<0 then ⟨w.lo,min w.hi (-bias/rate)⟩
  else if 0<bias then w else ⟨w.lo,w.lo⟩

theorem OpenSlopeWindow.clip_contains (w : OpenSlopeWindow) (bias rate a : ℝ) :
    (w.clip bias rate).Contains a ↔ w.Contains a ∧ 0<bias+rate*a := by
  rcases lt_trichotomy rate 0 with down | flat | up
  · have sign : a< -bias/rate ↔ 0<bias+rate*a := by
      rw [lt_div_iff_of_neg down]
      constructor <;> intro h <;> linarith only [h]
    simp only [clip,if_neg (not_lt_of_ge down.le),if_pos down,Contains,lt_min_iff,sign,and_assoc]
  · subst rate
    by_cases positive : 0<bias
    · simp [clip,positive]
    · simp [clip,positive,Contains]
      exact fun h => h.le
  · have sign : -bias/rate<a ↔ 0<bias+rate*a := by
      rw [div_lt_iff₀ up]
      constructor <;> intro h <;> linarith only [h]
    simp only [clip,if_pos up,Contains,max_lt_iff,sign]
    tauto

/-- Intersect the launch chart with a finite list of strict affine
tests, using their values at zero and one. -/
noncomputable def OpenSlopeWindow.forTests (w : OpenSlopeWindow)
    (tests : List (ℝ → ℝ)) : OpenSlopeWindow :=
  tests.foldl (fun band f => band.clip (f 0) (f 1-f 0)) w

theorem OpenSlopeWindow.forTests_contains (w : OpenSlopeWindow) (tests : List (ℝ → ℝ))
    (affine : ∀ f∈tests, ∀ a, f a=f 0+(f 1-f 0)*a) (a : ℝ) :
    (w.forTests tests).Contains a ↔ w.Contains a ∧ ∀ f∈tests, 0<f a := by
  induction tests generalizing w with
  | nil => simp [forTests]
  | cons f rest ih =>
    have head := affine f (by simp) a
    have tail : ∀ g∈rest, ∀ b, g b=g 0+(g 1-g 0)*b :=
      fun g member b => affine g (List.mem_cons_of_mem _ member) b
    change ((w.clip (f 0) (f 1-f 0)).forTests rest).Contains a ↔
      w.Contains a ∧ ∀ g∈f::rest, 0<g a
    rw [ih _ tail,clip_contains,←head,List.forall_mem_cons]
    tauto

noncomputable def capAimWindow (c : Mirror) (source : Point) (p q H : ℝ) : OpenSlopeWindow :=
  let lo := max (p*H) (min c.startPoint.1 c.endPoint.1)
  let hi := min (q*H) (max c.startPoint.1 c.endPoint.1)
  ⟨(source.1-hi)/(H-source.2),(source.1-lo)/(H-source.2)⟩

theorem cap_aim_window_contains {c : Mirror} {source : Point} {p q H a : ℝ}
    (below : source.2<H) :
    (capAimWindow c source p q H).Contains a ↔
      max (p*H) (min c.startPoint.1 c.endPoint.1)<capCoordinate source H a ∧
      capCoordinate source H a<min (q*H) (max c.startPoint.1 c.endPoint.1) := by
  let lo := max (p*H) (min c.startPoint.1 c.endPoint.1)
  let hi := min (q*H) (max c.startPoint.1 c.endPoint.1)
  let d := H-source.2
  have positive : 0<d := sub_pos.mpr below
  change ((source.1-hi)/d<a ∧ a<(source.1-lo)/d) ↔
    lo<source.1-a*d ∧ source.1-a*d<hi
  rw [div_lt_iff₀ positive,lt_div_iff₀ positive]
  constructor
  · rintro ⟨lower,upper⟩
    exact ⟨by linarith only [upper],by linarith only [lower]⟩
  · rintro ⟨lower,upper⟩
    exact ⟨by linarith only [upper],by linarith only [lower]⟩

noncomputable def leftFarLaunchWindow {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (source : Point) (p q H K : ℝ) : OpenSlopeWindow :=
  (capAimWindow (ms C) source p q H).forTests (leftFarEscapeTests ms P Q C D p q H K source)

theorem left_far_launch_window_contains {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (below : source.2<H) :
    (leftFarLaunchWindow ms P Q C D source p q H K).Contains a ↔
      max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a ∧
      capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1) ∧
      ∀ f∈leftFarEscapeTests ms P Q C D p q H K source, 0<f a := by
  rw [leftFarLaunchWindow,OpenSlopeWindow.forTests_contains _
    _ (fun _ member => left_far_escape_test_affine member),cap_aim_window_contains below,and_assoc]

/-- Nonempty computed bounds give a physical escape interval
without choosing or sampling a launch direction in advance. -/
theorem escape_of_nonempty_left_far_window {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K : ℝ} (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (nonempty : let w := leftFarLaunchWindow ms P Q C D source p q H K; w.lo<w.hi) :
    ∃ a, HoldsNear a (fun α => EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) := by
  let w := leftFarLaunchWindow ms P Q C D source p q H K
  let a := (w.lo+w.hi)/2
  change w.lo<w.hi at nonempty
  have point : w.Contains a := by
    constructor <;> dsimp only [a] <;> linarith only [nonempty]
  obtain ⟨lo,hi,margins⟩ := (left_far_launch_window_contains ms P Q C D below).mp point
  exact ⟨a,open_escape_left_far_from_source ms P Q C D ordered levels complete left right near far
    below sourceLeft sourceRight lo hi margins⟩

/-- The horizontal displacement from a cap aim to its returning
crossing has this factored numerator after one left reflection. -/
theorem left_return_displacement (p H X α : ℝ) :
    let v := returnVelocity p α
    (1+p*p)*(H*v.1+gapAtApex X H α-X*v.2)=
      2*(X-p*H)*(1+p*α) := by
  have kick := AcuteCapRates.kick_eq p (-α) (-1)
  have scaled := congrArg (fun z : ℝ => (H+p*X)*z) kick
  change (H+p*X)*(AcuteCapRates.kick p (-α) (-1)*(1+p*p))=
    (H+p*X)*(2*(p*(-1)-(-α))) at scaled
  dsimp [returnVelocity,gapAtApex,AcuteCapRates.turn]
  nlinarith only [scaled]

/-- A sufficiently westward cap aim has a rising return beyond
the left edge when the aim itself is on that edge. -/
theorem left_edge_return_skips_cap {p H X α : ℝ} (inside : p*H<X) (tilted : 1+p*α<0) :
    0<(returnVelocity p α).2 ∧
      H*(returnVelocity p α).1+gapAtApex X H α<X*(returnVelocity p α).2 := by
  let v := returnVelocity p α
  have denominator : 0<1+p*p := by linarith only [mul_self_nonneg p]
  have vy : (1+p*p)*v.2=p*p-1-2*p*α := by
    have kick := AcuteCapRates.kick_eq p (-α) (-1)
    have scaled := congrArg (fun z : ℝ => p*z) kick
    change p*(AcuteCapRates.kick p (-α) (-1)*(1+p*p))=
      p*(2*(p*(-1)-(-α))) at scaled
    dsimp [v,returnVelocity,AcuteCapRates.turn]
    nlinarith only [scaled]
  have rising : 0<v.2 := by
    by_contra! nonpositive
    have bound := mul_nonpos_of_nonneg_of_nonpos denominator.le nonpositive
    linarith only [vy,bound,tilted,mul_self_nonneg p]
  have displacement : (1+p*p)*(H*v.1+gapAtApex X H α-X*v.2)<0 := by
    rw [left_return_displacement]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr inside)) tilted
  have skip : H*v.1+gapAtApex X H α-X*v.2<0 :=
    neg_of_mul_neg_right displacement denominator.le
  exact ⟨rising,sub_neg.mp skip⟩

/-- If the left edge is inside the wedge and all continuation tests
are strict there, a one-sided interval of interior cap aims escapes. -/
theorem escape_near_left_cap_edge {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K : ℝ} (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (leftEdge : p*H<min (ms C).startPoint.1 (ms C).endPoint.1)
    (rightRoom : min (ms C).startPoint.1 (ms C).endPoint.1<
      min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (strict : let a := (source.1-min (ms C).startPoint.1 (ms C).endPoint.1)/(H-source.2)
      ∀ f∈leftFarEscapeTests ms P Q C D p q H K source, 0<f a) :
    let a := (source.1-min (ms C).startPoint.1 (ms C).endPoint.1)/(H-source.2)
    ∃ ε>0, ∀ α, a-ε<α → α<a →
      EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H) := by
  let lo := min (ms C).startPoint.1 (ms C).endPoint.1
  let hi := min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1)
  let d := H-source.2
  let a := (source.1-lo)/d
  have dPos : 0<d := sub_pos.mpr below
  have atEdge : a*d=source.1-lo := div_mul_cancel₀ _ dPos.ne'
  obtain ⟨η,room,tests⟩ := list_positive_near_of_affine _
    (fun _ member => left_far_escape_test_affine member) strict
  let ε := min η ((hi-lo)/d)
  refine ⟨ε,lt_min room (div_pos (sub_pos.mpr rightRoom) dPos),?_⟩
  intro α lower upper
  change a-ε<α at lower
  change α<a at upper
  have epsLe : ε≤η := min_le_left _ _
  have close : |α-a|<η := by
    rw [abs_of_neg (sub_neg.mpr upper)]
    linarith only [lower,epsLe]
  have loClear : lo<capCoordinate source H α := by
    change lo<source.1-α*d
    linarith only [atEdge,mul_lt_mul_of_pos_right upper dPos]
  have hiClear : capCoordinate source H α<hi := by
    have margin : a-α<(hi-lo)/d := by
      have bound : ε≤(hi-lo)/d := min_le_right _ _
      linarith only [lower,bound]
    have projected := (lt_div_iff₀ dPos).mp margin
    change source.1-α*d<hi
    nlinarith only [atEdge,projected]
  have startLo : max (p*H) lo<capCoordinate source H α := by
    rw [max_eq_right leftEdge.le]
    exact loClear
  obtain ⟨ε',_,escape⟩ := open_escape_left_far_from_source ms P Q C D ordered levels complete
    left right near far below sourceLeft sourceRight startLo hiClear (tests α close)
  exact escape α (by simpa using ‹0<ε'›)

noncomputable def leftFarUpperTipMargin (source : Point) (p H K upper α : ℝ) : ℝ :=
  let G := (initialCapState source H α).gap
  let v := returnVelocity p α
  (-(G+2*K*v.1)-upper*(-(p*v.2+v.1)))

/-- If all the other left-edge margins are strict, a layout without
such an escape must extend its left tilt to the outgoing crossing. -/
theorem left_tip_extent_of_no_left_far_escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K : ℝ} (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (leftEdge : p*H<min (ms C).startPoint.1 (ms C).endPoint.1)
    (rightRoom : min (ms C).startPoint.1 (ms C).endPoint.1<
      min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (exitRate : let a := (source.1-min (ms C).startPoint.1 (ms C).endPoint.1)/(H-source.2)
      let v := returnVelocity p a
      0< -(p*v.2+v.1))
    (other : let a := (source.1-min (ms C).startPoint.1 (ms C).endPoint.1)/(H-source.2)
      let T := max (ms P).startPoint.2 (ms P).endPoint.2
      ∀ f∈leftFarEscapeTests ms P Q C D p q H K source,
        f≠leftFarUpperTipMargin source p H K T → 0<f a)
    (blocked : ∀ α, ¬ EscapesWithReflectingTips ms
      (capAim source (capCoordinate source H α) H)) :
    let a := (source.1-min (ms C).startPoint.1 (ms C).endPoint.1)/(H-source.2)
    let v := returnVelocity p a
    let G := (initialCapState source H a).gap
    (-(G+2*K*v.1)/(-(p*v.2+v.1))≤max (ms P).startPoint.2 (ms P).endPoint.2) := by
  let a := (source.1-min (ms C).startPoint.1 (ms C).endPoint.1)/(H-source.2)
  let T := max (ms P).startPoint.2 (ms P).endPoint.2
  let v := returnVelocity p a
  let G := (initialCapState source H a).gap
  change -(G+2*K*v.1)/(-(p*v.2+v.1))≤T
  by_contra! short
  have rate : 0< -(p*v.2+v.1) := exitRate
  have positive : 0<leftFarUpperTipMargin source p H K T a :=
    sub_pos.mpr ((lt_div_iff₀ rate).mp short)
  have strict : ∀ f∈leftFarEscapeTests ms P Q C D p q H K source, 0<f a := by
    intro f member
    by_cases equal : f=leftFarUpperTipMargin source p H K T
    · rw [equal]
      exact positive
    · exact other f member equal
  obtain ⟨ε,positiveWidth,escape⟩ := escape_near_left_cap_edge ms P Q C D ordered levels complete
    left right near far below sourceLeft sourceRight leftEdge rightRoom strict
  exact blocked (a-ε/2) (escape (a-ε/2) (by linarith only [positiveWidth]) (by linarith only [positiveWidth]))

#print axioms cap_aim_window_contains
#print axioms OpenSlopeWindow.forTests_contains
#print axioms left_far_launch_window_contains
#print axioms escape_of_nonempty_left_far_window
#print axioms left_return_displacement
#print axioms left_edge_return_skips_cap
#print axioms escape_near_left_cap_edge
#print axioms left_tip_extent_of_no_left_far_escape

end OMA.S_mo_286155.ObtuseAffineEscapeWindow
