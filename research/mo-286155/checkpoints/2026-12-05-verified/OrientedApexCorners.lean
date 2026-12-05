import OrientedApexTrace

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic ParametricApexChart ObtuseWedgePhase
open MirrorAffineBounds (Box)
open ObtuseApexChart (Wall)

private def margins (span : NearSpan) (f : Chart) : Wall → Aff × Aff
  | .left =>
    let height := (f.ox.scale f.target.2).sub (f.oy.scale f.target.1)
    let width := (f.ox.sub (f.oy.scale .slope)).sub (.lit (f.rate .left))
    (height,width.sub height)
  | .near =>
    let width := (Aff.lit f.target.2).sub f.oy
    let landing := (f.ox.scale (f.target.2.sub (.lit 1))).add
      (((Aff.lit (.lit 1)).sub f.oy).scale f.target.1)
    (landing.sub (width.scale span.low),(width.scale span.high).sub landing)

private def targetGap (f : Chart) : Wall → Expr
  | .left => f.rate .left
  | .near => (Expr.lit 1).sub f.target.2

private theorem oriented_step_iff_margins {span : NearSpan} {f : Chart} {wall : Wall}
    {p x y : ℝ} :
    OrientedStep span f wall p x y ↔
      (targetGap f wall).eval p<0 ∧
        0<(margins span f wall).1.value p x y ∧ 0<(margins span f wall).2.value p x y := by
  let o := f.origin p x y
  let t := targetValue f.target p
  cases wall with
  | left =>
    change t.1-p*t.2<0 ∧ 0<t.2*o.1-t.1*o.2 ∧
      t.2*o.1-t.1*o.2<(o.1-p*o.2)-(t.1-p*t.2) ↔ _
    simp [margins,targetGap,Chart.rate,Expr.eval_sub,Expr.eval,o,t,Chart.origin,targetValue,sub_pos]
  | near =>
    change 1-t.2<0 ∧
      span.low.eval p*((1-o.2)-(1-t.2))<o.1*(t.2-1)+t.1*(1-o.2) ∧
      o.1*(t.2-1)+t.1*(1-o.2)<span.high.eval p*((1-o.2)-(1-t.2)) ↔ _
    rw [show (1-o.2)-(1-t.2)=t.2-o.2 by ring]
    simp [margins,targetGap,Expr.eval_sub,Expr.eval,o,t,Chart.origin,targetValue,sub_pos,mul_comm]

private theorem oriented_step_of_corners {box : Box} {span : NearSpan} {f : Chart}
    {wall : Wall} {p x y : ℝ} (within : box.contains x y)
    (checked : ∀ z∈box.corners, OrientedStep span f wall p z.1 z.2) :
    OrientedStep span f wall p x y := by
  have southwest := oriented_step_iff_margins.mp
    (checked (box.xmin,box.ymin) (by simp [Box.corners]))
  refine oriented_step_iff_margins.mpr ⟨southwest.1,?_,?_⟩
  · exact Aff.positive_of_corners (fun z present => (oriented_step_iff_margins.mp (checked z present)).2.1) within
  · exact Aff.positive_of_corners (fun z present => (oriented_step_iff_margins.mp (checked z present)).2.2) within

/-- Each oriented guard is affine in the source, so checking the
four corners certifies the entire source rectangle. -/
theorem oriented_trace_of_corners {box : Box} {span : NearSpan} {qmax : ℚ} {p x y : ℝ}
    {pairs : ℕ} {ox oy : Aff} (within : box.contains x y)
    (checked : ∀ z∈box.corners, OrientedTraceSigns span qmax p z.1 z.2 pairs ox oy) :
    OrientedTraceSigns span qmax p x y pairs ox oy := by
  induction pairs generalizing ox oy with
  | zero =>
    exact ⟨Aff.positive_of_corners (fun z present => (checked z present).1) within,
      Aff.positive_of_corners (fun z present => (checked z present).2) within⟩
  | succ n ih =>
    exact ⟨⟨oriented_step_of_corners within (fun z present => (checked z present).1.1),
      oriented_step_of_corners within (fun z present => (checked z present).1.2)⟩,
      ih (fun z present => (checked z present).2)⟩

def cornerOrigin (z : ℚ × ℚ) : PointRange := (.lit z.1,.lit z.2)

/-- Use a separate interval representation for each source corner. -/
def cornerTrace (config : SceneRanges) (qmax : ℚ) (box : Box) (pairs : ℕ) : Bool :=
  let ts := targets config.turn pairs
  box.corners.all (fun z => positive (sub (cornerOrigin z).1 ts.1.1) &&
    orientedTrace config qmax (cornerOrigin z) ts.1 ts.2)

theorem corner_trace_sound {config : SceneRanges} {span : NearSpan} {qmax : ℚ}
    {box : Box} {p x y : ℝ} {pairs : ℕ} {a : Aff}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    (within : box.contains x y) (checked : cornerTrace config qmax box pairs=true) :
    let f : Chart := ⟨Aff.x,Aff.y,aim pairs⟩
    (f.direction p x y).1≠0 ∧ TraceSigns span qmax p x y pairs Aff.x Aff.y a := by
  let f : Chart := ⟨Aff.x,Aff.y,aim pairs⟩
  let g : Aff := Aff.x.sub (.lit f.target.1)
  have target := target_sound matrix pairs
  have perCorner (z : ℚ × ℚ) (present : z∈box.corners) :
      0<g.value p z.1 z.2 ∧ OrientedTraceSigns span qmax p z.1 z.2 pairs Aff.x Aff.y := by
    have tests := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp checked) z present)
    have axis := positive_sound (sub_sound (lit_sound z.1) target.1) tests.1
    have origin : pointBound (cornerOrigin z) (f.origin p z.1 z.2) := by
      simpa [cornerOrigin,f,Chart.origin] using
        (show pointBound (cornerOrigin z) ((z.1:ℝ),(z.2:ℝ)) from ⟨lit_sound z.1,lit_sound z.2⟩)
    exact ⟨by simpa [g,f,targetValue] using axis,
      oriented_trace_signs slope matrix low high origin tests.2⟩
  have axis : 0<g.value p x y := Aff.positive_of_corners
    (fun z present => (perCorner z present).1) within
  refine ⟨?_,trace_signs_of_oriented (oriented_trace_of_corners within
    (fun z present => (perCorner z present).2))⟩
  have neg : (f.direction p x y).1<0 := by
    simp [g,f,Chart.direction,Chart.origin] at axis ⊢
    simpa only [sub_neg] using axis
  exact neg.ne

#print axioms oriented_trace_of_corners
#print axioms corner_trace_sound

end OMA.S_mo_286155.FixedApex
