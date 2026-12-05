import OrientedApexSteps
import FixedApexTrace

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic ParametricApexChart ObtuseWedgePhase
open ObtuseApexChart (Wall)

def orientedTest (config : SceneRanges) (o t : PointRange) : Wall → Bool
  | .left =>
    let inward := sub (config.slope.mul t.2) t.1
    let width := sub (sub o.1 t.1) (config.slope.mul (sub o.2 t.2))
    let height := sub (t.2.mul o.1) (t.1.mul o.2)
    positive inward && positive height && positive (sub width height)
  | .near =>
    let inward := sub t.2 (.lit 1)
    let width := sub t.2 o.2
    let horizontal := (o.1.mul inward).add (t.1.mul (sub (.lit 1) o.2))
    positive inward && positive (sub horizontal (config.lower.mul width)) &&
      positive (sub (config.upper.mul width) horizontal)

theorem oriented_test_sound {config : SceneRanges} {o t : PointRange} {f : Chart}
    {span : NearSpan} {p x y : ℝ} {wall : Wall}
    (slope : config.slope.holds p)
    (origin : pointBound o (f.origin p x y)) (target : pointBound t (targetValue f.target p))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    (tested : orientedTest config o t wall=true) :
    OrientedStep span f wall p x y := by
  let O := f.origin p x y
  let T := targetValue f.target p
  cases wall with
  | left =>
    obtain ⟨⟨inward,yp⟩,yh⟩ := by
      simpa only [orientedTest,Bool.and_eq_true] using tested
    have one := positive_sound (sub_sound (DyadicRange.mul_holds slope target.2) target.1) inward
    have denom := sub_sound (sub_sound origin.1 target.1)
      (DyadicRange.mul_holds slope (sub_sound origin.2 target.2))
    have num := sub_sound (DyadicRange.mul_holds target.2 origin.1) (DyadicRange.mul_holds target.1 origin.2)
    have two := positive_sound num yp
    have three := positive_sound (sub_sound denom num) yh
    change T.1-p*T.2<0 ∧ 0<T.2*O.1-T.1*O.2 ∧
      T.2*O.1-T.1*O.2<(O.1-p*O.2)-(T.1-p*T.2)
    exact ⟨by linarith only [one],two,by nlinarith only [three]⟩
  | near =>
    obtain ⟨⟨inward,xl⟩,xh⟩ := by
      simpa only [orientedTest,Bool.and_eq_true] using tested
    have rx := sub_sound target.2 (lit_sound 1)
    have denom := sub_sound target.2 origin.2
    have num := DyadicRange.add_holds (DyadicRange.mul_holds origin.1 rx)
      (DyadicRange.mul_holds target.1 (sub_sound (lit_sound 1) origin.2))
    have one := positive_sound rx inward
    have two := positive_sound (sub_sound num (DyadicRange.mul_holds low denom)) xl
    have three := positive_sound (sub_sound (DyadicRange.mul_holds high denom) num) xh
    change 1-T.2<0 ∧
      span.low.eval p*((1-O.2)-(1-T.2))<O.1*(T.2-1)+T.1*(1-O.2) ∧
      O.1*(T.2-1)+T.1*(1-O.2)<span.high.eval p*((1-O.2)-(1-T.2))
    have dEq : (1-O.2)-(1-T.2)=T.2-O.2 := by ring
    rw [dEq]
    norm_num only [Rat.cast_one] at one two three
    exact ⟨by linarith only [one],sub_pos.mp two,sub_pos.mp three⟩

/-- The signs of the target and the actual previous landing establish
    clock order. The numerical check therefore only carries point bounds. -/
def orientedTrace (config : SceneRanges) (qmax : ℚ)
    (o t : PointRange) : List PointRange → Bool
  | [] => finishTest qmax config.turn o
  | next::rest =>
    let afterLeft := left config.turn o
    orientedTest config o t .left &&
      orientedTest config afterLeft (near next) .near &&
      orientedTrace config qmax (near afterLeft) next rest

/-- Landing and departure inequalities without the current ray's clock. -/
def OrientedTraceSigns (span : NearSpan) (qmax : ℚ) (p x y : ℝ) : ℕ → Aff → Aff → Prop
  | 0,ox,oy => FinalSigns qmax ⟨ox,oy,aim 0⟩ p x y
  | n+1,ox,oy =>
    let f : Chart := ⟨ox,oy,aim (n+1)⟩
    let g := f.bounce .left (reflectTarget .near (aim n))
    let h := g.bounce .near (aim n)
    (OrientedStep span f .left p x y ∧ OrientedStep span g .near p x y) ∧
      OrientedTraceSigns span qmax p x y n h.ox h.oy

theorem oriented_trace_signs {config : SceneRanges} {span : NearSpan} {qmax : ℚ}
    {p x y : ℝ} {o : PointRange} {ox oy : Aff}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    {pairs : ℕ} (origin : pointBound o ((⟨ox,oy,aim pairs⟩ : Chart).origin p x y))
    (tested : orientedTrace config qmax o (targets config.turn pairs).1 (targets config.turn pairs).2=true) :
    OrientedTraceSigns span qmax p x y pairs ox oy := by
  induction pairs generalizing o ox oy with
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
    have postNear : pointBound (near afterLeft) (h.origin p x y) := near_origin_sound postLeft
    obtain ⟨⟨leftCheck,nearCheck⟩,more⟩ : (orientedTest config o target .left=true ∧
        orientedTest config afterLeft (near next.1) .near=true) ∧
        orientedTrace config qmax (near afterLeft) next.1 next.2=true := by
      simpa only [targets,orientedTrace,Bool.and_eq_true] using tested
    exact ⟨⟨oriented_test_sound slope origin meaning low high leftCheck,
      oriented_test_sound slope postLeft nearMeaning low high nearCheck⟩,ih postNear more⟩

theorem trace_signs_of_oriented {span : NearSpan} {qmax : ℚ} {p x y : ℝ}
    {pairs : ℕ} {a ox oy : Aff} (checked : OrientedTraceSigns span qmax p x y pairs ox oy) :
    TraceSigns span qmax p x y pairs ox oy a := by
  induction pairs generalizing a ox oy with
  | zero => exact checked
  | succ n ih =>
    obtain ⟨⟨leftRule,nearRule⟩,tail⟩ := checked
    exact ⟨⟨stepRule_of_oriented leftRule,stepRule_of_oriented nearRule⟩,ih tail⟩

theorem oriented_trace_sound {config : SceneRanges} {span : NearSpan} {qmax : ℚ}
    {p x y : ℝ} {o : PointRange} {a ox oy : Aff}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    {pairs : ℕ} (origin : pointBound o ((⟨ox,oy,aim pairs⟩ : Chart).origin p x y))
    (tested : orientedTrace config qmax o (targets config.turn pairs).1 (targets config.turn pairs).2=true) :
    TraceSigns span qmax p x y pairs ox oy a :=
  trace_signs_of_oriented (oriented_trace_signs slope matrix low high origin tested)

def orientedTraceInitialNear (config : SceneRanges) (qmax : ℚ) (o t : PointRange)
    (rest : List PointRange) : Bool :=
  orientedTest config o (near t) .near && orientedTrace config qmax (near o) t rest

theorem oriented_trace_initial_near_sound {config : SceneRanges} {span : NearSpan}
    {qmax : ℚ} {p x y : ℝ} {o : PointRange} {a ox oy : Aff} {pairs : ℕ}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    (origin : pointBound o ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).origin p x y))
    (tested : orientedTraceInitialNear config qmax o (targets config.turn pairs).1
      (targets config.turn pairs).2=true) :
    InitialNearSigns span qmax p x y pairs ox oy a := by
  let f : Chart := ⟨ox,oy,reflectTarget .near (aim pairs)⟩
  let g := f.bounce .near (aim pairs)
  have nearMeaning : pointBound (near (targets config.turn pairs).1) (targetValue f.target p) :=
    near_target_sound (target_sound matrix pairs)
  obtain ⟨first,more⟩ := (Bool.and_eq_true _ _).mp tested
  have postNear : pointBound (near o) (g.origin p x y) := near_origin_sound origin
  exact ⟨stepRule_of_oriented (oriented_test_sound slope origin nearMeaning low high first),
    oriented_trace_sound slope matrix low high postNear more⟩

end OMA.S_mo_286155.FixedApex
