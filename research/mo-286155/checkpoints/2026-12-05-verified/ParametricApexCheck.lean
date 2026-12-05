import ParametricApexChart
import ReflectingApexDrift

namespace OMA.S_mo_286155.ParametricApexChart

open MirrorSlopeArithmetic MirrorInteriorLeg
open MirrorAffineBounds (Box)
open ObtuseApexChart (Wall time time_order)
open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim

structure Configuration (ms : Fin 4 → Mirror) (p q K : ℝ) : Prop where
  layout : Layout ms p q 1 K
  pbound : p≤ -59/10
  qpos : 0<q
  leftSpan : ∀ h∈Set.Icc (0:ℝ) 1, (p*h,h)∈(ms 0).closedSegment
  nearSpan : ∀ c∈Set.Icc (-3/2:ℝ) (-1/2), (c,1)∈(ms 2).closedSegment

/-- A span known to be available on the near mirror. Its bounds
may depend on the left tilt. -/
structure NearSpan where
  low : Expr
  high : Expr

def fixedNearSpan : NearSpan := ⟨.lit (-3/2),.lit (-1/2)⟩

def cornerNearSpan : NearSpan := ⟨(Expr.slope.div (.lit 3)).add (.lit (11/24)),.lit 0⟩

structure SpanConfiguration (ms : Fin 4 → Mirror) (p q K : ℝ) (span : NearSpan) : Prop where
  layout : Layout ms p q 1 K
  pneg : p<0
  qpos : 0<q
  leftSpan : ∀ h∈Set.Icc (0:ℝ) 1, (p*h,h)∈(ms 0).closedSegment
  leftBound : p<span.low.eval p
  rightBound : span.high.eval p<q
  nearSpan : ∀ c∈Set.Icc (span.low.eval p) (span.high.eval p), (c,1)∈(ms 2).closedSegment

theorem Configuration.fixedSpan {ms : Fin 4 → Mirror} {p q K : ℝ} (geo : Configuration ms p q K) :
    SpanConfiguration ms p q K fixedNearSpan := by
  refine ⟨geo.layout,by linarith only [geo.pbound],geo.qpos,geo.leftSpan,?_,?_,?_⟩
  · norm_num [fixedNearSpan,Expr.eval]
    linarith only [geo.pbound]
  · norm_num [fixedNearSpan,Expr.eval]
    linarith only [geo.qpos]
  · simpa [fixedNearSpan,Expr.eval] using geo.nearSpan

def LeftPoint (p : ℝ) (z : Point) : Prop := z.1=p*z.2 ∧ 0<z.2 ∧ z.2<1
def NearPoint (span : NearSpan) (p : ℝ) (z : Point) : Prop :=
  z.2=1 ∧ z.1∈Set.Icc (span.low.eval p) (span.high.eval p)

private theorem left_inside {z : Point} {p q : ℝ} (pNeg : p<0) (qPos : 0<q)
    (h : LeftPoint p z) : InTriangle p q 1 z ∧ sideValue q z<0 := by
  have right : sideValue q z<0 := by
    unfold sideValue
    rw [h.1]
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos pNeg h.2.1).trans (mul_pos qPos h.2.1))
  exact ⟨⟨by simp [sideValue,h.1],right.le,h.2.2.le⟩,right⟩

private theorem near_inside {z : Point} {p q : ℝ} {span : NearSpan}
    (pBound : p<span.low.eval p) (qBound : span.high.eval p<q)
    (h : NearPoint span p z) : InTriangle p q 1 z ∧ 0<sideValue p z ∧ sideValue q z<0 := by
  have left : 0<sideValue p z := by
    unfold sideValue
    rw [h.1,mul_one]
    exact sub_pos.mpr (pBound.trans_le h.2.1)
  have right : sideValue q z<0 := by
    unfold sideValue
    rw [h.1,mul_one]
    exact sub_neg.mpr (h.2.2.trans_lt qBound)
  exact ⟨⟨left.le,right.le,h.1.le⟩,left,right⟩

private theorem arrive (f : Chart) (p x y a b : ℝ) :
    advance (f.atClock p x y a).origin (f.direction p x y) (b-a)=(f.atClock p x y b).origin := by
  apply Prod.ext <;> dsimp [Chart.atClock,advance] <;> ring

def stepTest (span : NearSpan) (s : Range) (positive : Aff → Bool)
    (f : Chart) (wall : Wall) (old : Aff) : Bool :=
  let u := f.clock wall
  let d := denominator u
  (f.rate wall).nonzero s && positive (u.sub old) &&
    (match wall with
    | .left => positive (f.numY u) && positive (d.sub (f.numY u))
    | .near => positive ((f.numX u).sub (d.scale span.low)) &&
               positive ((d.scale span.high).sub (f.numX u)))

def stepCheck (span : NearSpan) (s : Range) (box : Box)
    (f : Chart) (wall : Wall) (old : Aff) : Bool :=
  stepTest span s (fun a => a.positive s box) f wall old

/-- Real inequalities needed to certify a transverse first contact. -/
def StepSigns (span : NearSpan) (f : Chart) (wall : Wall) (old : Aff) (p x y : ℝ) : Prop :=
  let u := f.clock wall
  let d := denominator u
  ((f.rate wall).eval p≠0 ∧ 0<(u.sub old).value p x y) ∧
    (match wall with
    | .left => 0<(f.numY u).value p x y ∧ 0<(d.sub (f.numY u)).value p x y
    | .near => 0<((f.numX u).sub (d.scale span.low)).value p x y ∧
                 0<((d.scale span.high).sub (f.numX u)).value p x y)

/-- The current landing is strictly on the interior side of the
    next mirror support. -/
def BeforeSupport (wall : Wall) (p : ℝ) (z : Point) : Prop :=
  match wall with
  | .left => 0<sideValue p z
  | .near => z.2<1

/-- A step can use the current landing to establish clock order. -/
def StepRule (span : NearSpan) (f : Chart) (wall : Wall) (old : Aff) (p x y : ℝ) : Prop :=
  0≤old.value p x y →
    BeforeSupport wall p (f.ray p x y (old.value p x y)).origin →
    StepSigns span f wall old p x y

private theorem signs_of_stepCheck {span : NearSpan} {s : Range} {box : Box}
    {f : Chart} {wall : Wall} {old : Aff} {p x y : ℝ}
    (probe : stepCheck span s box f wall old=true) (tilt : s.holds p) (within : box.contains x y) :
    StepSigns span f wall old p x y := by
  dsimp only [stepCheck,stepTest] at probe
  simp only [Bool.and_eq_true] at probe
  obtain ⟨⟨rate,ord⟩,position⟩ := probe
  refine ⟨⟨Expr.nonzero_real tilt rate,Aff.positive_real ord tilt within⟩,?_⟩
  cases wall <;>
    exact ⟨Aff.positive_real ((Bool.and_eq_true _ _).mp position).1 tilt within,
      Aff.positive_real ((Bool.and_eq_true _ _).mp position).2 tilt within⟩

private theorem step_of_signs {span : NearSpan} {f : Chart} {wall : Wall} {old : Aff}
    {p x y : ℝ} (probe : StepSigns span f wall old p x y)
    (last : 0≤old.value p x y) :
    let u := f.clock wall
    old.value p x y<u.value p x y ∧
      (match wall with
        | .left => LeftPoint p (f.ray p x y (u.value p x y)).origin ∧
            sideValue p (f.direction p x y)≠0
        | .near => NearPoint span p (f.ray p x y (u.value p x y)).origin ∧ (f.direction p x y).2≠0) := by
  obtain ⟨⟨rate,ord⟩,position⟩ := probe
  let u := f.clock wall
  have ordered : old.value p x y<u.value p x y := by
    simpa only [Aff.value_sub,sub_pos] using ord
  have uPos : 0≤u.value p x y := last.trans ordered.le
  have den : 0<(denominator u).value p x y := by
    simp only [denominator,Aff.value_add,Aff.value_lit,Expr.eval,Rat.cast_one]
    linarith only [uPos]
  have h := candidate_line rate uPos
  have image := homogenize f u uPos
  refine ⟨ordered,?_⟩
  cases wall with
  | left =>
    obtain ⟨yPos,yHigh⟩ := position
    have value : (f.numY u).value p x y<1*(denominator u).value p x y := by
      simpa only [Aff.value_sub,sub_pos,one_mul] using yHigh
    refine ⟨⟨h.1,?_,?_⟩,h.2⟩
    · change 0<(f.ray p x y (u.value p x y)).origin.2
      rw [image]
      exact div_pos yPos den
    · change (f.ray p x y (u.value p x y)).origin.2<1
      rw [image]
      exact (div_lt_iff₀ den).mpr value
  | near =>
    obtain ⟨xLow,xHigh⟩ := position
    have low : span.low.eval p*(denominator u).value p x y≤(f.numX u).value p x y := by
      have less : span.low.eval p*(denominator u).value p x y<(f.numX u).value p x y := by
        simpa only [Aff.value_sub,Aff.value_scale,sub_pos] using xLow
      exact less.le
    have high : (f.numX u).value p x y≤span.high.eval p*(denominator u).value p x y := by
      have less : (f.numX u).value p x y<span.high.eval p*(denominator u).value p x y := by
        simpa only [Aff.value_sub,Aff.value_scale,sub_pos] using xHigh
      exact less.le
    refine ⟨⟨h.1,?_⟩,h.2⟩
    change (f.ray p x y (u.value p x y)).origin.1∈Set.Icc (span.low.eval p) (span.high.eval p)
    rw [image]
    exact ⟨(le_div_iff₀ den).mpr low,(div_le_iff₀ den).mpr high⟩

private theorem open_left {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan} (geo : SpanConfiguration ms p q K span)
    {f : Chart} {x y a b : ℝ} (ordered : a<b)
    (start : InTriangle p q 1 (f.atClock p x y a).origin)
    (leftStrict : 0<sideValue p (f.atClock p x y a).origin)
    (stop : LeftPoint p (f.atClock p x y b).origin)
    (rate : sideValue p (f.direction p x y)≠0) :
    ClosedFirst ms (f.atClock p x y a) 0 (b-a) := by
  let z := (f.atClock p x y b).origin
  change LeftPoint p z at stop
  have land : advance (f.atClock p x y a).origin (f.atClock p x y a).direction (b-a)=z :=
    arrive f p x y a b
  have target : z=(p*z.2,z.2) := Prod.ext stop.1 rfl
  have present : z∈(ms 0).closedSegment := target.symm ▸ geo.leftSpan _ ⟨stop.2.1.le,stop.2.2.le⟩
  have hit : ClosedContact (f.atClock p x y a) (ms 0) (b-a) :=
    ⟨sub_pos.mpr ordered,land.symm ▸ present,transverse_to_tilt geo.layout.left rate⟩
  obtain ⟨inside,qr⟩ := left_inside geo.pneg geo.qpos stop
  exact first_of_leg geo.layout hit start (land.symm ▸ inside)
    (Or.inl leftStrict) (Or.inr (land.symm ▸ qr)) (Or.inr (land.symm ▸ stop.2.2))

private theorem near_first_contact {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan} (geo : SpanConfiguration ms p q K span)
    {f : Chart} {x y a b : ℝ} (ordered : a<b)
    (inside : InTriangle p q 1 (f.atClock p x y a).origin)
    (qr : sideValue q (f.atClock p x y a).origin<0)
    (below : (f.atClock p x y a).origin.2<1)
    (stop : NearPoint span p (f.atClock p x y b).origin)
    (rate : (f.direction p x y).2≠0) :
    ClosedFirst ms (f.atClock p x y a) 2 (b-a) := by
  let z := (f.atClock p x y b).origin
  change NearPoint span p z at stop
  have land : advance (f.atClock p x y a).origin (f.atClock p x y a).direction (b-a)=z :=
    arrive f p x y a b
  have target : z=(z.1,1) := Prod.ext rfl stop.1
  have present : z∈(ms 2).closedSegment := target.symm ▸ geo.nearSpan _ stop.2
  have transverse : (ms 2).sideRate (f.direction p x y)≠0 :=
    sub_ne_zero.mpr ((ObtuseFarClip.horizontal_rate geo.layout.near _).mpr rate)
  have hit : ClosedContact (f.atClock p x y a) (ms 2) (b-a) :=
    ⟨sub_pos.mpr ordered,land.symm ▸ present,transverse⟩
  obtain ⟨tail,pStrict,_⟩ := near_inside geo.leftBound geo.rightBound stop
  exact first_of_leg geo.layout hit inside (land.symm ▸ tail) (Or.inr (land.symm ▸ pStrict))
    (Or.inl qr) (Or.inl below)

private theorem open_near {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan} (geo : SpanConfiguration ms p q K span)
    {f : Chart} {x y a b : ℝ} (ordered : a<b)
    (start : LeftPoint p (f.atClock p x y a).origin) (stop : NearPoint span p (f.atClock p x y b).origin)
    (rate : (f.direction p x y).2≠0) :
    ClosedFirst ms (f.atClock p x y a) 2 (b-a) := by
  obtain ⟨inside,qr⟩ := left_inside geo.pneg geo.qpos start
  exact near_first_contact geo ordered inside qr start.2.2 stop rate

def finalTest (positive : Aff → Bool) (qmax : ℚ) (f : Chart) : Bool :=
  let n := f.bounce .left (aim 0)
  let wx := n.ox.scale (.lit (-1))
  let wy := n.oy.scale (.lit (-qmax))
  positive (wx.add wy) && positive (wx.sub wy)

def finalCheck (s : Range) (box : Box) (qmax : ℚ) (f : Chart) : Bool :=
  finalTest (fun a => a.positive s box) qmax f

/-- The two signs for the cone of rightward directions at the apex. -/
def FinalSigns (qmax : ℚ) (f : Chart) (p x y : ℝ) : Prop :=
  let n := f.bounce .left (aim 0)
  let wx := n.ox.scale (.lit (-1))
  let wy := n.oy.scale (.lit (-qmax))
  0<(wx.add wy).value p x y ∧ 0<(wx.sub wy).value p x y

private theorem signs_of_finalCheck {s : Range} {box : Box} {qmax : ℚ}
    {f : Chart} {p x y : ℝ} (rules : finalCheck s box qmax f=true)
    (tilt : s.holds p) (within : box.contains x y) : FinalSigns qmax f p x y := by
  obtain ⟨both,outside⟩ := (Bool.and_eq_true _ _).mp rules
  exact ⟨Aff.positive_real both tilt within, Aff.positive_real outside tilt within⟩

/-- Certified first contacts ending at the apex with enough rightward speed
    to stay outside the right support after the last reflection. -/
inductive ApexRoute (ms : Fin 4 → Mirror) (p q : ℝ) (span : NearSpan) : Ray → Prop
  | last {r : Ray} {t : ℝ} {w : Point} (first : ClosedFirst ms r 0 t)
      (next : afterHit r (ms 0) t = ⟨(0,0),w⟩) (faster : q*|w.2|<w.1) :
      ApexRoute ms p q span r
  | step {r : Ray} {i : Fin 4} {t : ℝ} (first : ClosedFirst ms r i t)
      (location : (i=0 ∧ LeftPoint p (advance r.origin r.direction t)) ∨
        (i=2 ∧ NearPoint span p (advance r.origin r.direction t)))
      (tail : ApexRoute ms p q span (afterHit r (ms i) t)) :
      ApexRoute ms p q span r

private theorem finish {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan} (geo : SpanConfiguration ms p q K span)
    {qmax : ℚ} {f : Chart} {x y a : ℝ}
    (qUpper : q≤qmax)
    (target : f.target=aim 0)
    (ready : InTriangle p q 1 (f.ray p x y a).origin)
    (pStrict : 0<sideValue p (f.ray p x y a).origin)
    (qStrict : sideValue q (f.ray p x y a).origin<0)
    (nonnegative : 0≤a) (rules : FinalSigns qmax f p x y) :
    ApexRoute ms p q span (f.ray p x y a) := by
  have tv : time a<1 := (div_lt_iff₀ (by linarith : 0<1+a)).mpr (by linarith)
  obtain ⟨both,outside⟩ := rules
  have zeroTarget : targetValue f.target p=(0,0) := by
    simp [target,targetValue,aim,Expr.eval]
  have one : (f.atClock p x y 1).origin=(0,0) := by
    rw [←zeroTarget]
    apply Prod.ext <;> dsimp [Chart.atClock,Chart.direction,targetValue,advance] <;> ring
  have arrives := arrive f p x y (time a) 1
  rw [one] at arrives
  have present : (0,0)∈(ms 0).closedSegment := by
    simpa using geo.leftSpan 0 (by norm_num : (0:ℝ)∈Set.Icc 0 1)
  have transverse : sideValue p (f.direction p x y)≠0 := by
    intro stopped
    have z := sideValue_advance p (f.ray p x y a).origin (f.direction p x y) (1-time a)
    change sideValue p
      (advance (f.atClock p x y (time a)).origin (f.direction p x y) (1-time a)) = _ at z
    rw [arrives,stopped] at z
    apply pStrict.ne'
    simpa [sideValue] using z.symm
  have contact : ClosedContact (f.ray p x y a) (ms 0) (1-time a) :=
    ⟨sub_pos.mpr tv,arrives.symm ▸ present,transverse_to_tilt geo.layout.left transverse⟩
  have first := first_of_leg geo.layout contact ready
    (by rw [show advance (f.ray p x y a).origin (f.ray p x y a).direction (1-time a)=(0,0) from arrives]
        simp [InTriangle,sideValue])
    (Or.inl pStrict) (Or.inl qStrict) (Or.inr (arrives.symm ▸ (by norm_num : (0:ℝ)<1)))
  let w := (f.bounce .left (aim 0)).direction p x y
  have positiveSum : 0<w.1+(qmax:ℝ)*w.2 := by
    have sign := both
    simp [w,Chart.direction,Chart.origin,Chart.bounce,aim,Expr.eval] at sign ⊢
    ring_nf at sign ⊢
    linarith only [sign]
  have gap : 0<w.1-(qmax:ℝ)*w.2 := by
    have sign := outside
    simp [w,Chart.direction,Chart.origin,Chart.bounce,aim,Expr.eval] at sign ⊢
    ring_nf at sign ⊢
    linarith only [sign]
  have speed : |(qmax:ℝ)*w.2|<w.1 :=
    abs_lt.mpr ⟨by linarith only [positiveSum],by linarith only [gap]⟩
  rw [abs_mul,abs_of_nonneg (geo.qpos.le.trans qUpper)] at speed
  have faster : q*|w.2|<w.1 :=
    (mul_le_mul_of_nonneg_right qUpper (abs_nonneg _)).trans_lt speed
  have eq : targetValue (aim 0) p=ObtuseTwoGlue.image (ms Wall.left.index) (targetValue f.target p) := by
    rw [zeroTarget,show targetValue (aim 0) p=(0,0) by simp [targetValue,aim,Expr.eval]]
    change (0,0)=ObtuseTwoGlue.image (ms 0) (0,0)
    exact (ObtuseTwoGlue.image_fixes_closed _ _ present).symm
  have next : afterHit (f.ray p x y a) (ms 0) (1-time a)=(⟨(0,0),w⟩ : Ray) := by
    change (⟨advance (f.atClock p x y (time a)).origin (f.direction p x y) (1-time a),
      reflected (ms 0) (f.direction p x y)⟩ : Ray)=_
    have turn : w=reflected (ms 0) (f.direction p x y) :=
      direction_after f geo.layout .left (aim 0) x y eq
    rw [arrives,←turn]
  exact .last first next faster

def checkTrace (span : NearSpan) (s : Range) (positive : Aff → Bool)
    (qmax : ℚ) : ℕ → Aff → Aff → Aff → Bool
  | 0, ox, oy, _ => finalTest positive qmax ⟨ox,oy,aim 0⟩
  | k+1, ox, oy, old =>
    let f : Chart := ⟨ox,oy,aim (k+1)⟩
    let a := f.clock .left
    let g := f.bounce .left (reflectTarget .near (aim k))
    let b := g.clock .near
    let h := g.bounce .near (aim k)
    stepTest span s positive f .left old && stepTest span s positive g .near a &&
      checkTrace span s positive qmax k h.ox h.oy b

def checkWith (span : NearSpan) (s : Range) (box : Box) (qmax : ℚ)
    (pairs : ℕ) (ox oy old : Aff) : Bool :=
  checkTrace span s (fun a => a.positive s box) qmax pairs ox oy old

/-- The geometric proof consumes these signs regardless of how they were bounded. -/
def TraceSigns (span : NearSpan) (qmax : ℚ) (p x y : ℝ) :
    ℕ → Aff → Aff → Aff → Prop
  | 0, ox, oy, _ => FinalSigns qmax ⟨ox,oy,aim 0⟩ p x y
  | k+1, ox, oy, old =>
    let f : Chart := ⟨ox,oy,aim (k+1)⟩
    let a := f.clock .left
    let g := f.bounce .left (reflectTarget .near (aim k))
    let b := g.clock .near
    let h := g.bounce .near (aim k)
    (StepRule span f .left old p x y ∧ StepRule span g .near a p x y) ∧
      TraceSigns span qmax p x y k h.ox h.oy b

private theorem signs_of_checkWith {span : NearSpan} {s : Range} {box : Box} {qmax : ℚ}
    {k : ℕ} {ox oy old : Aff} {p x y : ℝ}
    (done : checkWith span s box qmax k ox oy old=true) (tilt : s.holds p)
    (within : box.contains x y) : TraceSigns span qmax p x y k ox oy old := by
  induction k generalizing ox oy old with
  | zero => exact signs_of_finalCheck done tilt within
  | succ k ih =>
    obtain ⟨⟨first,second⟩,rest⟩ := by simpa only [checkWith,checkTrace,Bool.and_eq_true] using done
    exact ⟨⟨fun _ _ => signs_of_stepCheck first tilt within,
      fun _ _ => signs_of_stepCheck second tilt within⟩,ih rest⟩

theorem apexRoute_of_traceSigns {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan} (geo : SpanConfiguration ms p q K span)
    {qmax : ℚ} {k : ℕ} {ox oy old : Aff} {x y : ℝ}
    (qUpper : q≤qmax)
    (last : 0≤old.value p x y) (done : TraceSigns span qmax p x y k ox oy old)
    (ready : InTriangle p q 1 ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin)
    (pStrict : 0<sideValue p ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin)
    (qStrict : sideValue q ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin<0) :
    ApexRoute ms p q span ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)) := by
  induction k generalizing ox oy old with
  | zero => exact finish geo qUpper rfl ready pStrict qStrict last done
  | succ k ih =>
    obtain ⟨⟨first,second⟩,rest⟩ := done
    let f : Chart := ⟨ox,oy,aim (k+1)⟩
    let a := f.clock .left
    let g := f.bounce .left (reflectTarget .near (aim k))
    let b := g.clock .near
    let h := g.bounce .near (aim k)
    obtain ⟨ordered,atLeft,leftRate⟩ := step_of_signs (first last pStrict) last
    have aPos : 0≤a.value p x y := last.trans ordered.le
    have firstBounce := open_left geo (time_order last ordered) ready pStrict atLeft leftRate
    have firstAfter := after_contact f geo.layout .left _ x y _ _ (next_left_target geo.layout k) firstBounce.1
    have fixedLeft : LeftPoint p (g.ray p x y (a.value p x y)).origin := by
      change LeftPoint p ((f.bounce .left (reflectTarget .near (aim k))).atClock p x y (time (a.value p x y))).origin
      rw [←firstAfter]
      change LeftPoint p (advance (f.atClock p x y (time (old.value p x y))).origin (f.direction p x y)
        (time (a.value p x y)-time (old.value p x y)))
      rw [arrive f p x y (time (old.value p x y)) (time (a.value p x y))]
      exact atLeft
    obtain ⟨later,atNear,nearRate⟩ := step_of_signs (second aPos fixedLeft.2.2) aPos
    have bPos : 0≤b.value p x y := aPos.trans later.le
    have secondBounce := open_near geo (time_order aPos later) fixedLeft atNear nearRate
    have secondAfter := after_contact g geo.layout .near _ x y _ _ (next_near_target geo.layout k) secondBounce.1
    have fixedNear : NearPoint span p (h.ray p x y (b.value p x y)).origin := by
      change NearPoint span p ((g.bounce .near (aim k)).atClock p x y (time (b.value p x y))).origin
      rw [←secondAfter]
      change NearPoint span p (advance (g.atClock p x y (time (a.value p x y))).origin (g.direction p x y)
        (time (b.value p x y)-time (a.value p x y)))
      rw [arrive g p x y (time (a.value p x y)) (time (b.value p x y))]
      exact atNear
    obtain ⟨ok,pSide,qSide⟩ := near_inside geo.leftBound geo.rightBound fixedNear
    have tail := ih bPos rest ok pSide qSide
    change ApexRoute ms p q span (h.atClock p x y (time (b.value p x y))) at tail
    rw [←secondAfter] at tail
    have nearLanding : NearPoint span p
        (advance (g.ray p x y (a.value p x y)).origin (g.direction p x y)
          (time (b.value p x y)-time (a.value p x y))) := by
      rw [show (g.ray p x y (a.value p x y)).origin =
        (g.atClock p x y (time (a.value p x y))).origin from rfl,arrive]
      exact atNear
    have afterFirst := ApexRoute.step secondBounce (Or.inr ⟨rfl,nearLanding⟩) tail
    change ApexRoute ms p q span (g.atClock p x y (time (a.value p x y))) at afterFirst
    rw [←firstAfter] at afterFirst
    have leftLanding : LeftPoint p
        (advance (f.ray p x y (old.value p x y)).origin (f.direction p x y)
          (time (a.value p x y)-time (old.value p x y))) := by
      rw [show (f.ray p x y (old.value p x y)).origin =
        (f.atClock p x y (time (old.value p x y))).origin from rfl,arrive]
      exact atLeft
    exact .step firstBounce (Or.inl ⟨rfl,leftLanding⟩) afterFirst

theorem apexRoute_of_checkWith {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan} (geo : SpanConfiguration ms p q K span)
    {s : Range} {box : Box} {qmax : ℚ} {k : ℕ} {ox oy old : Aff} {x y : ℝ}
    (tilt : s.holds p) (within : box.contains x y) (qUpper : q≤qmax)
    (last : 0≤old.value p x y) (done : checkWith span s box qmax k ox oy old=true)
    (ready : InTriangle p q 1 ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin)
    (pStrict : 0<sideValue p ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin)
    (qStrict : sideValue q ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin<0) :
    ApexRoute ms p q span ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)) := by
  exact apexRoute_of_traceSigns geo qUpper last (signs_of_checkWith done tilt within)
    ready pStrict qStrict

/-- Start at the near mirror before tracing the alternating route to the apex. -/
def checkTraceInitialNear (span : NearSpan) (s : Range) (positive : Aff → Bool)
    (qmax : ℚ) (pairs : ℕ) (ox oy old : Aff) : Bool :=
  let f : Chart := ⟨ox,oy,reflectTarget .near (aim pairs)⟩
  let a := f.clock .near
  let g := f.bounce .near (aim pairs)
  stepTest span s positive f .near old && checkTrace span s positive qmax pairs g.ox g.oy a

def checkWithInitialNear (span : NearSpan) (s : Range) (box : Box)
    (qmax : ℚ) (pairs : ℕ) (ox oy old : Aff) : Bool :=
  checkTraceInitialNear span s (fun a => a.positive s box) qmax pairs ox oy old

def InitialNearSigns (span : NearSpan) (qmax : ℚ) (p x y : ℝ)
    (pairs : ℕ) (ox oy old : Aff) : Prop :=
  let f : Chart := ⟨ox,oy,reflectTarget .near (aim pairs)⟩
  let a := f.clock .near
  let g := f.bounce .near (aim pairs)
  StepRule span f .near old p x y ∧ TraceSigns span qmax p x y pairs g.ox g.oy a

theorem apexRoute_of_initialNearSigns
    {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan}
    (geo : SpanConfiguration ms p q K span)
    {qmax : ℚ} {pairs : ℕ} {ox oy old : Aff} {x y : ℝ}
    (qUpper : q≤qmax)
    (last : 0≤old.value p x y)
    (done : InitialNearSigns span qmax p x y pairs ox oy old)
    (ready : InTriangle p q 1
      ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).ray p x y (old.value p x y)).origin)
    (qStrict : sideValue q
      ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).ray p x y (old.value p x y)).origin<0)
    (below : ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).ray p x y (old.value p x y)).origin.2<1) :
    ApexRoute ms p q span ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).ray p x y (old.value p x y)) := by
  let f : Chart := ⟨ox,oy,reflectTarget .near (aim pairs)⟩
  let a := f.clock .near
  let g := f.bounce .near (aim pairs)
  obtain ⟨first,rest⟩ := done
  obtain ⟨ordered,atNear,rate⟩ := step_of_signs (first last below) last
  have aPos : 0≤a.value p x y := last.trans ordered.le
  have contact := near_first_contact geo (time_order last ordered) ready qStrict below atNear rate
  have rebound := after_contact f geo.layout .near _ x y _ _ (next_near_target geo.layout pairs)
    contact.1
  have landed :
      NearPoint span p (advance (f.ray p x y (old.value p x y)).origin (f.direction p x y)
        (time (a.value p x y)-time (old.value p x y))) := by
    rw [show (f.ray p x y (old.value p x y)).origin =
      (f.atClock p x y (time (old.value p x y))).origin from rfl,arrive]
    exact atNear
  have fixedNear : NearPoint span p (g.ray p x y (a.value p x y)).origin := by
    change NearPoint span p
      ((f.bounce .near (aim pairs)).atClock p x y (time (a.value p x y))).origin
    rw [←rebound]
    exact landed
  obtain ⟨inside,pSide,qSide⟩ := near_inside geo.leftBound geo.rightBound fixedNear
  have tail := apexRoute_of_traceSigns geo qUpper aPos rest inside pSide qSide
  change ApexRoute ms p q span (g.atClock p x y (time (a.value p x y))) at tail
  rw [←rebound] at tail
  exact .step contact (Or.inr ⟨rfl,landed⟩) tail


theorem apexRoute_of_checkWithInitialNear
    {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan}
    (geo : SpanConfiguration ms p q K span)
    {s : Range} {box : Box} {qmax : ℚ} {pairs : ℕ} {ox oy old : Aff} {x y : ℝ}
    (tilt : s.holds p) (within : box.contains x y) (qUpper : q≤qmax)
    (last : 0≤old.value p x y)
    (done : checkWithInitialNear span s box qmax pairs ox oy old=true)
    (ready : InTriangle p q 1
      ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).ray p x y (old.value p x y)).origin)
    (qStrict : sideValue q
      ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).ray p x y (old.value p x y)).origin<0)
    (below : ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).ray p x y (old.value p x y)).origin.2<1) :
    ApexRoute ms p q span ((⟨ox,oy,reflectTarget .near (aim pairs)⟩ : Chart).ray p x y (old.value p x y)) := by
  obtain ⟨first,rest⟩ := (Bool.and_eq_true _ _).mp done
  exact apexRoute_of_initialNearSigns geo qUpper last
    ⟨fun _ _ => signs_of_stepCheck first tilt within,signs_of_checkWith rest tilt within⟩ ready qStrict below

theorem ApexRoute.escapes {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan} {r : Ray}
    (geo : Layout ms p q 1 K) (pNeg : p<0) (qPos : 0<q)
    (route : ApexRoute ms p q span r) : EscapesWithReflectingTips ms r := by
  induction route with
  | last first next faster =>
    apply ObtuseDirectTipEscape.reflect_and_escape first
    rw [next]
    exact ReflectingApexDrift.escape geo pNeg qPos (by norm_num) (Or.inl rfl) faster
  | step first _ _ ih =>
    exact ObtuseDirectTipEscape.reflect_and_escape first ih

theorem escapes_of_checkWith {ms : Fin 4 → Mirror} {p q K : ℝ} {span : NearSpan} (geo : SpanConfiguration ms p q K span)
    {s : Range} {box : Box} {qmax : ℚ} {k : ℕ} {ox oy old : Aff} {x y : ℝ}
    (tilt : s.holds p) (within : box.contains x y) (qUpper : q≤qmax)
    (last : 0≤old.value p x y) (done : checkWith span s box qmax k ox oy old=true)
    (ready : InTriangle p q 1 ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin)
    (pStrict : 0<sideValue p ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin)
    (qStrict : sideValue q ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin<0) :
    EscapesWithReflectingTips ms ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)) := by
  exact (apexRoute_of_checkWith geo tilt within qUpper last done ready pStrict qStrict).escapes
    geo.layout geo.pneg geo.qpos

def check := checkWith fixedNearSpan

theorem escapes_of_check {ms : Fin 4 → Mirror} {p q K : ℝ} (geo : Configuration ms p q K)
    {s : Range} {box : Box} {qmax : ℚ} {k : ℕ} {ox oy old : Aff} {x y : ℝ}
    (tilt : s.holds p) (within : box.contains x y) (qUpper : q≤qmax)
    (last : 0≤old.value p x y) (done : check s box qmax k ox oy old=true)
    (ready : InTriangle p q 1 ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin)
    (pStrict : 0<sideValue p ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin)
    (qStrict : sideValue q ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)).origin<0) :
    EscapesWithReflectingTips ms ((⟨ox,oy,aim k⟩ : Chart).ray p x y (old.value p x y)) :=
  escapes_of_checkWith geo.fixedSpan tilt within qUpper last done ready pStrict qStrict

#print axioms escapes_of_checkWith
#print axioms escapes_of_check

end OMA.S_mo_286155.ParametricApexChart
