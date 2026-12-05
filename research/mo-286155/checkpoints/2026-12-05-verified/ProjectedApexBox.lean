import OrientedApexBox

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic ParametricApexChart ObtuseRotationChecks
open MirrorAffineBounds (Box)
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex
open ObtuseApexChart (Wall)

def projectionScene (box : Box) (p : DyadicRange) (matrix : PointRange) : SceneRanges :=
  ⟨p,matrix,(DyadicRange.lit box.xmax).add (p.mul (.lit (1-box.ymax))),.lit (box.xmin/box.ymax)⟩

def projectionSpan (box : Box) : NearSpan :=
  ⟨(boxSpan box).low,.lit (box.xmin/box.ymax)⟩

/-- An affine bound on the near mirror's left projection. -/
structure LeftProjection where
  offset : ℚ
  tilt : ℚ

def LeftProjection.expr (bound : LeftProjection) : Expr :=
  .add (.lit bound.offset) (.mul .slope (.lit bound.tilt))

def affineProjectionScene (box : Box) (bound : LeftProjection)
    (p : DyadicRange) (matrix : PointRange) : SceneRanges :=
  ⟨p,matrix,(DyadicRange.lit bound.offset).add (p.mul (.lit bound.tilt)),.lit (box.xmin/box.ymax)⟩

def affineProjectionSpan (box : Box) (bound : LeftProjection) : NearSpan :=
  ⟨bound.expr,.lit (box.xmin/box.ymax)⟩

def affineProjectionCheck (box : Box) (bound : LeftProjection) (qmax : ℚ) (input : Range) (pairs : ℕ) (nearFirst : Bool) : Bool :=
  let p := DyadicRange.enclose input
  match coefficients p with
  | none => false
  | some c =>
    let config := affineProjectionScene box bound p c
    let aimList := targets c pairs
    let origin := boxOrigin box
    nonzero (sub aimList.1.1 origin.1) &&
      if nearFirst then orientedTraceInitialNear config qmax origin aimList.1 aimList.2
      else orientedTrace config qmax origin aimList.1 aimList.2

def unboundedLeftProjection (box : Box) : LeftProjection :=
  ⟨box.xmax,1-box.ymax⟩

def projectionBoxCheck (box : Box) (qmax : ℚ) (input : Range) (pairs : ℕ) (nearFirst : Bool) : Bool :=
  affineProjectionCheck box (unboundedLeftProjection box) qmax input pairs nearFirst

theorem box_fan_of_affine_projection_check_of_near_extent {ms : Fin 4 → Mirror} {k q K x y : ℝ} {qmax : ℚ}
    {r : Range} {box : Box} {bound : LeftProjection} {pairs : ℕ} {nearFirst : Bool}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (yPos : 0<y) (belowNear : y<1)
    (left : (-k)*y<x) (right : x<q*y) (qUpper : q≤qmax) (wide : 1≤k*q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tilt : r.holds (-k)) (within : box.contains x y)
    (xmin : 0≤box.xmin)
    (nearLeft : ¬EscapeFan ms (x,y) →
      min (ms 2).startPoint.1 (ms 2).endPoint.1<bound.expr.eval (-k))
    (insideLow : -k<bound.expr.eval (-k))
    (tested : affineProjectionCheck box bound qmax r pairs nearFirst=true) :
    EscapeFan ms (x,y) := by
  cases hc : coefficients (DyadicRange.enclose r) with
  | none => simp [affineProjectionCheck,hc] at tested
  | some c =>
    let config := affineProjectionScene box bound (DyadicRange.enclose r) c
    let aimList := targets c pairs
    let old := Aff.lit (.lit 0)
    let f : Chart := ⟨Aff.x,Aff.y,if nearFirst then reflectTarget .near (aim pairs) else aim pairs⟩
    have recorded : (nonzero (sub aimList.1.1 (boxOrigin box).1) &&
        (if nearFirst then orientedTraceInitialNear config qmax (boxOrigin box) aimList.1 aimList.2
         else orientedTrace config qmax (boxOrigin box) aimList.1 aimList.2))=true := by
      simpa [affineProjectionCheck,hc,config,aimList] using tested
    obtain ⟨axisOk,bounces⟩ := (Bool.and_eq_true _ _).mp recorded
    have interval := DyadicRange.enclose_holds tilt
    have matrix := coefficients_sound interval hc
    have target := target_sound matrix pairs
    have high : (affineProjectionSpan box bound).high.eval (-k)≤x+(1-y)*q := by
      have nonnegative : 0≤x := (show (0:ℝ)≤box.xmin by exact_mod_cast xmin).trans within.1
      have ymaxPos : 0<(box.ymax:ℝ) := yPos.trans_le within.2.2.2
      have ratio : (box.xmin:ℝ)/(box.ymax:ℝ)≤x/y :=
        (div_le_div_iff₀ ymaxPos yPos).mpr
          ((mul_le_mul_of_nonneg_right within.1 yPos.le).trans
            (mul_le_mul_of_nonneg_left within.2.2.2 nonnegative))
      have insideRatio : x/y<q := (div_lt_iff₀ yPos).mpr right
      have identity : x/y=x+(1-y)*(x/y) := by
        field_simp [yPos.ne']
        ring
      have width : x/y≤x+(1-y)*q := by
        rw [identity]
        exact add_le_add_right (mul_le_mul_of_nonneg_left insideRatio.le (sub_nonneg.mpr belowNear.le)) _
      simpa [affineProjectionSpan,Expr.eval,Rat.cast_div] using ratio.trans width
    have loBound : config.lower.holds ((affineProjectionSpan box bound).low.eval (-k)) := by
      have sum := DyadicRange.add_holds (lit_sound bound.offset)
        (DyadicRange.mul_holds interval (lit_sound bound.tilt))
      simpa [config,affineProjectionScene,affineProjectionSpan,LeftProjection.expr,Expr.eval,mul_comm] using sum
    have hiBound : config.upper.holds ((affineProjectionSpan box bound).high.eval (-k)) := lit_sound (box.xmin/box.ymax)
    have source : f.origin (-k) x y=(x,y) := by simp [f,Chart.origin]
    have absSource : pointBound (boxOrigin box) (x,y) :=
      ⟨DyadicRange.enclose_holds ⟨within.1,within.2.1⟩,
        DyadicRange.enclose_holds ⟨within.2.2.1,within.2.2.2⟩⟩
    have absOrigin : pointBound (boxOrigin box) (f.origin (-k) x y) := source.symm ▸ absSource
    have axis : (f.direction (-k) x y).1≠0 := by
      have launch := nonzero_sound (sub_sound target.1 absSource.1) axisOk
      unfold Chart.direction
      rw [source]
      cases nearFirst <;> simpa [targetValue,f,reflectTarget] using launch
    have oldZero : old.value (-k) x y=0 := by norm_num [old,Expr.eval]
    have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
    have den : 0<K-y := sub_pos.mpr (belowNear.trans geo.heights)
    have projection : x+(1-y)*q<x+(1-y)*(q*K-x)/(K-y) := by
      apply add_lt_add_right
      apply (lt_div_iff₀ den).mpr
      calc
        (1-y)*q*(K-y) = (1-y)*(q*(K-y)) := by ring
        _ < (1-y)*(q*K-x) := mul_lt_mul_of_pos_left
          (by linarith only [right]) (sub_pos.mpr belowNear)
    have insideHigh : (affineProjectionSpan box bound).high.eval (-k)<q :=
      high.trans_lt (by nlinarith only [right])
    have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
    have nearExtent (noFan : ¬EscapeFan ms (x,y)) :
        min (ms 2).startPoint.1 (ms 2).endPoint.1<bound.expr.eval (-k) ∧
        (affineProjectionSpan box bound).high.eval (-k)<max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
      have edges := ReflectingCornerEscapeFan.near_far_projection_bounds_of_no_fan geo
        (neg_lt_zero.mpr kPos) qPos obtuse yPos belowNear left right disjoint noFan
      exact ⟨nearLeft noFan,(high.trans_lt projection).trans edges.2⟩
    apply fan_of_chart_route_of_near_extent geo kPos yPos belowNear left right wide
      nearExtent insideLow insideHigh apex disjoint source axis
    intro region inside pStrict qStrict below
    cases nearFirst with
    | false =>
      have trajectory : TraceSigns (affineProjectionSpan box bound) qmax (-k) x y pairs Aff.x Aff.y old :=
        oriented_trace_sound interval matrix loBound hiBound absOrigin
          (by simpa [aimList,config,affineProjectionScene] using bounces)
      exact oldZero ▸ apexRoute_of_traceSigns region qUpper (by rw [oldZero]) trajectory
        (oldZero.symm ▸ inside) (oldZero.symm ▸ pStrict) (oldZero.symm ▸ qStrict)
    | true =>
      have trajectory : InitialNearSigns (affineProjectionSpan box bound) qmax (-k) x y pairs Aff.x Aff.y old :=
        oriented_trace_initial_near_sound interval matrix loBound hiBound absOrigin
          (by simpa [aimList,config,affineProjectionScene] using bounces)
      exact oldZero ▸ apexRoute_of_initialNearSigns region qUpper (by rw [oldZero]) trajectory
        (oldZero.symm ▸ inside) (oldZero.symm ▸ qStrict) (oldZero.symm ▸ below)

theorem box_fan_of_affine_projection_check {ms : Fin 4 → Mirror} {k q K x y : ℝ} {qmax : ℚ}
    {r : Range} {box : Box} {bound : LeftProjection} {pairs : ℕ} {nearFirst : Bool}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (yPos : 0<y) (belowNear : y<1)
    (left : (-k)*y<x) (right : x<q*y) (qUpper : q≤qmax) (wide : 1≤k*q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tilt : r.holds (-k)) (within : box.contains x y)
    (xmin : 0≤box.xmin)
    (low : x+(1-y)*((-k)*K-x)/(K-y)<bound.expr.eval (-k))
    (insideLow : -k<bound.expr.eval (-k))
    (tested : affineProjectionCheck box bound qmax r pairs nearFirst=true) :
    EscapeFan ms (x,y) := by
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
  apply box_fan_of_affine_projection_check_of_near_extent geo kPos yPos belowNear left right
    qUpper wide apex disjoint tilt within xmin _ insideLow tested
  intro noFan
  have edges := ReflectingCornerEscapeFan.near_far_projection_bounds_of_no_fan geo
    (neg_lt_zero.mpr kPos) qPos obtuse yPos belowNear left right disjoint noFan
  exact edges.1.trans low

theorem box_fan_of_projection_check {ms : Fin 4 → Mirror} {k q K x y : ℝ} {qmax : ℚ}
    {r : Range} {box : Box} {pairs : ℕ} {nearFirst : Bool}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (yPos : 0<y) (belowNear : y<1)
    (left : (-k)*y<x) (right : x<q*y) (qUpper : q≤qmax) (wide : 1≤k*q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tilt : r.holds (-k)) (within : box.contains x y)
    (xmin : 0≤box.xmin)
    (tested : projectionBoxCheck box qmax r pairs nearFirst=true) :
    EscapeFan ms (x,y) := by
  have bound : x+(1-y)*(-k)≤(unboundedLeftProjection box).expr.eval (-k) := by
    have t := mul_le_mul_of_nonpos_right
      (sub_le_sub_left within.2.2.2 1) (neg_nonpos.mpr kPos.le)
    simpa only [unboundedLeftProjection,LeftProjection.expr,Expr.eval,Rat.cast_sub,Rat.cast_one,mul_comm]
      using add_le_add within.2.1 t
  have den : 0<K-y := sub_pos.mpr (belowNear.trans geo.heights)
  have projection : x+(1-y)*((-k)*K-x)/(K-y)<x+(1-y)*(-k) := by
    apply add_lt_add_right
    apply (div_lt_iff₀ den).mpr
    calc
      (1-y)*((-k)*K-x) < (1-y)*((-k)*(K-y)) :=
        mul_lt_mul_of_pos_left (by linarith only [left]) (sub_pos.mpr belowNear)
      _ = (1-y)*(-k)*(K-y) := by ring
  exact box_fan_of_affine_projection_check geo kPos yPos belowNear left right qUpper wide
    apex disjoint tilt within xmin (projection.trans_le bound)
    ((show -k<x+(1-y)*(-k) by linarith only [left]).trans_le bound) tested

inductive ProjectionCover (box : Box) (qmax : ℚ) : ℚ → ℚ → Prop
  | strip {lo hi : ℚ} {pairs : ℕ} {nearFirst : Bool}
      (checked : projectionBoxCheck box qmax ⟨-hi,-lo⟩ pairs nearFirst=true) :
      ProjectionCover box qmax lo hi
  | join {lo mid hi : ℚ} : ProjectionCover box qmax lo mid → ProjectionCover box qmax mid hi →
      ProjectionCover box qmax lo hi

theorem ProjectionCover.checked {box : Box} {qmax lo hi : ℚ} {k : ℝ}
    (cover : ProjectionCover box qmax lo hi) (lower : (lo:ℝ)≤k) (upper : k≤hi) :
    ∃ r pairs nearFirst, r.holds (-k) ∧ projectionBoxCheck box qmax r pairs nearFirst=true := by
  induction cover with
  | @strip a b pairs nearFirst proof =>
    refine ⟨⟨-b,-a⟩,pairs,nearFirst,?_,proof⟩
    simpa [Range.holds] using (And.intro (neg_le_neg upper) (neg_le_neg lower))
  | @join a mid b _ _ left right =>
    rcases le_total k (mid:ℝ) with h | h
    · exact left lower h
    · exact right h upper

#print axioms box_fan_of_projection_check

end OMA.S_mo_286155.FixedApex
