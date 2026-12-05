import FixedApexArithmetic

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic ParametricApexChart
open ObtuseApexChart (Wall)

structure SceneRanges where
  slope : DyadicRange
  turn : PointRange
  lower : DyadicRange
  upper : DyadicRange

def numerator (p : DyadicRange) (o : PointRange) : Wall → DyadicRange
  | .left => sub o.1 (p.mul o.2)
  | .near => sub o.2 (.lit 1)

def rate (p : DyadicRange) (t : PointRange) : Wall → DyadicRange
  | .left => sub t.1 (p.mul t.2)
  | .near => sub t.2 (.lit 1)

def landingTest (config : SceneRanges) (o t : PointRange) (u : DyadicRange) : Wall → Bool
  | .left =>
    let y := o.2.add (t.2.mul u)
    let d := (DyadicRange.lit 1).add u
    positive y && positive (sub d y)
  | .near =>
    let x := o.1.add (t.1.mul u)
    let d := (DyadicRange.lit 1).add u
    positive (sub x (config.lower.mul d)) && positive (sub (config.upper.mul d) x)

/-- Return the interval for the flight clock if the ordering and both
    landing bounds hold. -/
def step (config : SceneRanges) (o t : PointRange) (old : DyadicRange) (wall : Wall) : Option DyadicRange := do
  let scale ← divide (.lit (-1)) (rate config.slope t wall)
  let u := scale.mul (numerator config.slope o wall)
  if positive (sub u old) && landingTest config o t u wall then some u else none

private theorem rate_sound {p : ℝ} {r : DyadicRange} {t : PointRange} {f : Chart} {wall : Wall}
    (slope : r.holds p) (target : pointBound t (targetValue f.target p)) :
    (rate r t wall).holds ((f.rate wall).eval p) := by
  cases wall
  · simpa [rate,Chart.rate,targetValue,Expr.eval_sub,Expr.eval] using
      sub_sound target.1 (DyadicRange.mul_holds slope target.2)
  · simpa [rate,Chart.rate,targetValue,Expr.eval_sub,Expr.eval] using
      sub_sound target.2 (lit_sound 1)

private theorem landing_sound {config : SceneRanges} {o t : PointRange} {f : Chart}
    {span : NearSpan} {p x y : ℝ} {wall : Wall} {clock : DyadicRange}
    (origin : pointBound o (f.origin p x y)) (target : pointBound t (targetValue f.target p))
    (clockBound : clock.holds ((f.clock wall).value p x y))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    (tested : landingTest config o t clock wall=true) :
    let u := f.clock wall
    let d := denominator u
    match wall with
    | .left => 0<(f.numY u).value p x y ∧ 0<(d.sub (f.numY u)).value p x y
    | .near => 0<((f.numX u).sub (d.scale span.low)).value p x y ∧
                 0<((d.scale span.high).sub (f.numX u)).value p x y := by
  have dBound : ((DyadicRange.lit 1).add clock).holds ((denominator (f.clock wall)).value p x y) := by
    simpa [denominator,Expr.eval] using DyadicRange.add_holds (lit_sound 1) clockBound
  cases wall
  · have yBound : (o.2.add (t.2.mul clock)).holds ((f.numY (f.clock .left)).value p x y) := by
      simpa only [Chart.numY,Aff.value_add,Aff.value_scale,Chart.origin,targetValue] using
        DyadicRange.add_holds origin.2 (DyadicRange.mul_holds target.2 clockBound)
    have signs := (Bool.and_eq_true _ _).mp tested
    exact ⟨positive_sound yBound signs.1, by
      simpa only [Aff.value_sub] using positive_sound (sub_sound dBound yBound) signs.2⟩
  · have xBound : (o.1.add (t.1.mul clock)).holds ((f.numX (f.clock .near)).value p x y) := by
      simpa only [Chart.numX,Aff.value_add,Aff.value_scale,Chart.origin,targetValue] using
        DyadicRange.add_holds origin.1 (DyadicRange.mul_holds target.1 clockBound)
    have signs := (Bool.and_eq_true _ _).mp tested
    exact ⟨by simpa only [Aff.value_sub,Aff.value_scale] using
        positive_sound (sub_sound xBound (DyadicRange.mul_holds low dBound)) signs.1,
      by simpa only [Aff.value_sub,Aff.value_scale] using
        positive_sound (sub_sound (DyadicRange.mul_holds high dBound) xBound) signs.2⟩

theorem step_sound {config : SceneRanges} {o t : PointRange} {f : Chart}
    {span : NearSpan} {p x y : ℝ} {wall : Wall} {old clock : DyadicRange} {a : Aff}
    (slope : config.slope.holds p)
    (origin : pointBound o (f.origin p x y)) (target : pointBound t (targetValue f.target p))
    (previous : old.holds (a.value p x y))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    (found : step config o t old wall=some clock) :
    clock.holds ((f.clock wall).value p x y) ∧ StepSigns span f wall a p x y := by
  cases hs : divide (.lit (-1)) (rate config.slope t wall) with
  | none => simp [step,hs] at found
  | some scale =>
    let u := scale.mul (numerator config.slope o wall)
    have scaleBound := divide_sound (lit_sound (-1)) (rate_sound slope target) hs
    have uBound : u.holds ((f.clock wall).value p x y) := by
      cases wall
      · have num := sub_sound origin.1 (DyadicRange.mul_holds slope origin.2)
        simpa [u,numerator,Chart.clock,Chart.origin,Expr.eval_div,Expr.eval] using
          DyadicRange.mul_holds scaleBound.1 num
      · have num := sub_sound origin.2 (lit_sound 1)
        simpa [u,numerator,Chart.clock,Chart.origin,Expr.eval_div,Expr.eval] using
          DyadicRange.mul_holds scaleBound.1 num
    have decision : (if (positive (sub u old) && landingTest config o t u wall) = true
        then some u else none)=some clock := by
      simpa [step,hs,u] using found
    by_cases good : (positive (sub u old) && landingTest config o t u wall) = true
    · have same : u=clock := Option.some.inj (by simpa only [if_pos good] using decision)
      subst clock
      have signs := (Bool.and_eq_true _ _).mp good
      refine ⟨uBound,⟨scaleBound.2,?_⟩,?_⟩
      · simpa only [Aff.value_sub] using positive_sound (sub_sound uBound previous) signs.1
      · have landing := landing_sound origin target uBound low high signs.2
        cases wall <;> exact landing
    · simp [good] at decision

def finishTest (qmax : ℚ) (matrix o : PointRange) : Bool :=
  let turned := left matrix o
  let wx := (DyadicRange.lit (-1)).mul turned.1
  let wy := (DyadicRange.lit (-qmax)).mul turned.2
  positive (wx.add wy) && positive (sub wx wy)

theorem finish_sound {qmax : ℚ} {c o : PointRange} {f : Chart} {p x y : ℝ}
    (matrix : pointBound c (aCoeff.eval p,bCoeff.eval p))
    (origin : pointBound o (f.origin p x y)) (tested : finishTest qmax c o=true) :
    FinalSigns qmax f p x y := by
  have bounds := left_origin_sound (target := aim 0) matrix origin
  have wx := DyadicRange.mul_holds (lit_sound (-1)) bounds.1
  have wy := DyadicRange.mul_holds (lit_sound (-qmax)) bounds.2
  have signs := (Bool.and_eq_true _ _).mp tested
  exact ⟨by simpa only [Aff.value_add,Aff.value_scale,Expr.eval,Chart.origin] using
    positive_sound (DyadicRange.add_holds wx wy) signs.1,
    by simpa only [Aff.value_sub,Aff.value_scale,Expr.eval,Chart.origin] using
      positive_sound (sub_sound wx wy) signs.2⟩

/-- Each recursive call consumes one stored aim and carries the updated
    origin and flight-clock intervals. -/
def trace (config : SceneRanges) (qmax : ℚ) (o t : PointRange) (old : DyadicRange) :
    List PointRange → Bool
  | [] => finishTest qmax config.turn o
  | next::rest =>
    match step config o t old .left with
    | none => false
    | some a =>
      let afterLeft := left config.turn o
      match step config afterLeft (near next) a .near with
      | none => false
      | some b => trace config qmax (near afterLeft) next b rest

theorem trace_sound {config : SceneRanges} {span : NearSpan} {qmax : ℚ}
    {p x y : ℝ} {o : PointRange} {old : DyadicRange} {a ox oy : Aff}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    {pairs : ℕ} (origin : pointBound o ((⟨ox,oy,aim pairs⟩ : Chart).origin p x y))
    (previous : old.holds (a.value p x y))
    (tested : trace config qmax o (targets config.turn pairs).1 old (targets config.turn pairs).2=true) :
    TraceSigns span qmax p x y pairs ox oy a := by
  induction pairs generalizing o old a ox oy with
  | zero => exact finish_sound matrix origin tested
  | succ n ih =>
    let next := targets config.turn n
    let target := left config.turn (near next.1)
    let afterLeft := left config.turn o
    let f : Chart := ⟨ox,oy,aim (n+1)⟩
    let g := f.bounce .left (reflectTarget .near (aim n))
    let h := g.bounce .near (aim n)
    have meaning : pointBound target (targetValue f.target p) := target_sound matrix (n+1)
    have nearMeaning : pointBound (near next.1) (targetValue g.target p) :=
      near_target_sound (target_sound matrix n)
    have postLeft : pointBound afterLeft (g.origin p x y) := left_origin_sound matrix origin
    change (match step config o target old .left with
      | none => false
      | some c =>
        match step config afterLeft (near next.1) c .near with
        | none => false
        | some d => trace config qmax (near afterLeft) next.1 d next.2)=true at tested
    cases hl : step config o target old .left with
    | none => simp [hl] at tested
    | some clockL =>
      cases hn : step config afterLeft (near next.1) clockL .near with
      | none => simp [hl,hn] at tested
      | some clockN =>
        obtain ⟨timeL,signL⟩ := step_sound slope origin meaning previous low high hl
        obtain ⟨timeN,signN⟩ := step_sound slope postLeft nearMeaning timeL low high hn
        have afterNear : pointBound (near afterLeft) (h.origin p x y) := near_origin_sound postLeft
        have nextTest : trace config qmax (near afterLeft) next.1 clockN next.2=true := by
          simpa only [hl,hn] using tested
        exact ⟨⟨fun _ _ => signL,fun _ _ => signN⟩,ih afterNear timeN nextTest⟩

def traceInitialNear (config : SceneRanges) (qmax : ℚ) (o t : PointRange)
    (old : DyadicRange) (rest : List PointRange) : Bool :=
  match step config o (near t) old .near with
  | none => false
  | some clock => trace config qmax (near o) t clock rest

theorem trace_initial_near_sound {config : SceneRanges} {span : NearSpan} {qmax : ℚ}
    {p x y : ℝ} {o : PointRange} {old : DyadicRange} {a ox oy : Aff} {pairs : ℕ}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    (origin : pointBound o ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).origin p x y))
    (previous : old.holds (a.value p x y))
    (tested : traceInitialNear config qmax o (targets config.turn pairs).1 old
      (targets config.turn pairs).2=true) :
    InitialNearSigns span qmax p x y pairs ox oy a := by
  let next := targets config.turn pairs
  let f : Chart := ⟨ox,oy,reflectTarget .near (aim pairs)⟩
  let g := f.bounce .near (aim pairs)
  have nearMeaning : pointBound (near next.1) (targetValue f.target p) :=
    near_target_sound (target_sound matrix pairs)
  cases found : step config o (near next.1) old .near with
  | none =>
    change (match step config o (near next.1) old .near with
      | none => false
      | some clock => trace config qmax (near o) next.1 clock next.2)=true at tested
    simp [found] at tested
  | some clock =>
    obtain ⟨boundClock,contact⟩ := step_sound slope origin nearMeaning previous low high found
    have postNear : pointBound (near o) (g.origin p x y) := near_origin_sound origin
    have more : trace config qmax (near o) next.1 clock next.2=true := by
      change (match step config o (near next.1) old .near with
        | none => false
        | some clock => trace config qmax (near o) next.1 clock next.2)=true at tested
      simpa only [found] using tested
    exact ⟨fun _ _ => contact,trace_sound slope matrix low high postNear boundClock more⟩

end OMA.S_mo_286155.FixedApex
