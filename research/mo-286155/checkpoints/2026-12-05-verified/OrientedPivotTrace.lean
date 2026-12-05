import FixedApexPivot

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic ParametricApexChart
open MirrorAffineBounds (Box)

private def reverseTurn (c : PointRange) : PointRange := (c.1,c.2.neg)

def pivotTarget (config : SceneRanges) (n : ℕ) : PointRange :=
  pivotRange config.slope (rotationPowerRange config.turn n) (.lit 0,.lit 0)

private theorem pivot_target_sound {config : SceneRanges} {p : ℝ}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p)) (n : ℕ) :
    pointBound (pivotTarget config n) (targetValue (aim n) p) := by
  rw [aim_pivot]
  exact pivot_range_sound slope (rotation_power_range_sound matrix n)
    ⟨by simpa using lit_sound 0,by simpa using lit_sound 0⟩

private def pivotOrigin (config : SceneRanges) (o : PointRange) (n : ℕ) : PointRange :=
  pivotRange config.slope (rotationPowerRange (reverseTurn config.turn) n) o

private theorem pivot_origin_sound {config : SceneRanges} {p : ℝ} {o : PointRange} {z : Point}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p))
    (origin : pointBound o z) (n : ℕ) :
    pointBound (pivotOrigin config o n)
      (pivot p (rotationPower (aCoeff.eval p,-bCoeff.eval p) n) z) := by
  have rev : pointBound (reverseTurn config.turn) (aCoeff.eval p,-bCoeff.eval p) :=
    ⟨matrix.1,DyadicRange.neg_holds matrix.2⟩
  exact pivot_range_sound slope (rotation_power_range_sound rev n) origin

/-- Recompute the origin and target at each reflection pair from the same
intersection, so earlier coordinate enclosures cannot accumulate translation error. -/
def pivotTrace (config : SceneRanges) (qmax : ℚ) (o : PointRange) : ℕ → ℕ → Bool
  | 0,elapsed => finishTest qmax config.turn (pivotOrigin config o elapsed)
  | n+1,elapsed =>
    let current := pivotOrigin config o elapsed
    orientedTest config current (pivotTarget config (n+1)) .left &&
      orientedTest config (left config.turn current) (near (pivotTarget config n)) .near &&
      pivotTrace config qmax o n (elapsed+1)

theorem pivot_trace_sound {config : SceneRanges} {span : NearSpan} {qmax : ℚ}
    {p x y : ℝ} {o : PointRange} {z : Point} {ox oy : Aff} {pairs elapsed : ℕ}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    (origin : pointBound o z)
    (current : (⟨ox,oy,aim pairs⟩ : Chart).origin p x y =
      pivot p (rotationPower (aCoeff.eval p,-bCoeff.eval p) elapsed) z)
    (checked : pivotTrace config qmax o pairs elapsed = true) :
    OrientedTraceSigns span qmax p x y pairs ox oy := by
  have originBound : pointBound (pivotOrigin config o elapsed)
      ((⟨ox,oy,aim pairs⟩ : Chart).origin p x y) := by
    rw [current]
    exact pivot_origin_sound slope matrix origin elapsed
  induction pairs generalizing elapsed ox oy with
  | zero => exact finish_sound matrix originBound checked
  | succ n ih =>
    let f : Chart := ⟨ox,oy,aim (n+1)⟩
    let g := f.bounce .left (reflectTarget .near (aim n))
    let h := g.bounce .near (aim n)
    obtain ⟨⟨first,second⟩,rest⟩ := by
      simpa only [pivotTrace,Bool.and_eq_true] using checked
    have hCurrent : (⟨h.ox,h.oy,aim n⟩ : Chart).origin p x y =
        pivot p (rotationPower (aCoeff.eval p,-bCoeff.eval p) (elapsed+1)) z := by
      change h.origin p x y = _
      rw [show h.origin p x y = pivot p (aCoeff.eval p,-bCoeff.eval p) (f.origin p x y)
        from origin_pair_pivot f _ _ p x y, show f.origin p x y = _ from current,
        pivot_comp,rotationPower]
    have hBound : pointBound (pivotOrigin config o (elapsed+1))
        ((⟨h.ox,h.oy,aim n⟩ : Chart).origin p x y) := by
      rw [hCurrent]
      exact pivot_origin_sound slope matrix origin _
    exact ⟨⟨oriented_test_sound slope originBound (pivot_target_sound slope matrix (n+1)) low high first,
      oriented_test_sound slope (left_origin_sound matrix originBound)
        (near_target_sound (pivot_target_sound slope matrix n)) low high second⟩,
      ih hCurrent rest hBound⟩

def cornerPivotTrace (config : SceneRanges) (qmax : ℚ) (box : Box) (pairs : ℕ) : Bool :=
  let target := pivotTarget config pairs
  box.corners.all (fun z => positive (sub (cornerOrigin z).1 target.1) &&
    pivotTrace config qmax (cornerOrigin z) pairs 0)

theorem corner_pivot_trace_sound {config : SceneRanges} {span : NearSpan} {qmax : ℚ}
    {box : Box} {p x y : ℝ} {pairs : ℕ} {a : Aff}
    (slope : config.slope.holds p)
    (matrix : pointBound config.turn (aCoeff.eval p,bCoeff.eval p))
    (low : config.lower.holds (span.low.eval p)) (high : config.upper.holds (span.high.eval p))
    (within : box.contains x y) (checked : cornerPivotTrace config qmax box pairs = true) :
    let f : Chart := ⟨Aff.x,Aff.y,aim pairs⟩
    (f.direction p x y).1 ≠ 0 ∧ TraceSigns span qmax p x y pairs Aff.x Aff.y a := by
  let f : Chart := ⟨Aff.x,Aff.y,aim pairs⟩
  let g : Aff := Aff.x.sub (.lit f.target.1)
  have target := pivot_target_sound slope matrix pairs
  have perCorner (z : ℚ × ℚ) (present : z∈box.corners) :
      0<g.value p z.1 z.2 ∧ OrientedTraceSigns span qmax p z.1 z.2 pairs Aff.x Aff.y := by
    have tests := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp checked) z present)
    have axis := positive_sound (sub_sound (lit_sound z.1) target.1) tests.1
    have origin : pointBound (cornerOrigin z) ((z.1:ℝ),(z.2:ℝ)) :=
      ⟨lit_sound z.1,lit_sound z.2⟩
    have start : f.origin p z.1 z.2 =
        pivot p (rotationPower (aCoeff.eval p,-bCoeff.eval p) 0) ((z.1:ℝ),(z.2:ℝ)) := by
      simp [f,Chart.origin,rotationPower,pivot_identity]
    exact ⟨by simpa [g,f,targetValue] using axis,
      pivot_trace_sound slope matrix low high origin start tests.2⟩
  have axis : 0<g.value p x y := Aff.positive_of_corners
    (fun z present => (perCorner z present).1) within
  refine ⟨?_,trace_signs_of_oriented (oriented_trace_of_corners within
    (fun z present => (perCorner z present).2))⟩
  have neg : (f.direction p x y).1<0 := by
    simp [g,f,Chart.direction,Chart.origin] at axis ⊢
    simpa only [sub_neg] using axis
  exact neg.ne

#print axioms pivot_trace_sound
#print axioms corner_pivot_trace_sound

end OMA.S_mo_286155.FixedApex
