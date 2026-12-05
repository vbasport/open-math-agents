import RotationChecks
import ObtuseApexDeparture
import ObtuseAdaptiveApexScaled

namespace OMA.S_mo_286155.ObtuseRotationChecks

open MirrorSlopeArithmetic ParametricApexChart
open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg MirrorEndpointPerturbation MirrorClearPath AdaptiveApex
open ObtuseApexEscapeFan ObtuseNearApexEscape ObtuseDirectTipAim ReflectingCornerEscapeFan
open ObtuseApexDeparture

/-- A route whose certified landings are all interior can be followed
through the apex and used to enter the exterior drift argument. -/
theorem route_contradicts_no_fan {ms : Fin 4 → Mirror} {k q K h v : ℝ}
    {o : Point} {span : NearSpan} {r : Ray} {word : List (Fin 4)}
    (geo : Layout ms (-k) q 1 K)
    (kPos : 0<k) (qPos : 0<q)
    (outside : ∀ i, o∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (axis : h≠0) (noFan : ¬EscapeFan ms o)
    (nearBound : max (ms 2).startPoint.1 (ms 2).endPoint.1<q)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (leftInside : ∀ z, LeftPoint (-k) z → z∈(ms 0).reflectingSegment)
    (nearInside : ∀ z, NearPoint span (-k) z → z∈(ms 2).reflectingSegment)
    (path : ClearPrefix ms ⟨o,(h,v)⟩ word r)
    (route : ApexRoute ms (-k) q span r) : False := by
  induction route generalizing word with
  | last first next faster =>
    rename_i r t w
    have atApex : advance r.origin r.direction t=(0,0) := congrArg Ray.origin next
    have interior : advance r.origin r.direction t∈(ms 0).reflectingSegment := atApex.symm ▸ apex
    have tail := extend_at_interior_contact path first interior
    rw [next] at tail
    have positive : 0<w.1 := (mul_nonneg qPos.le (abs_nonneg _)).trans_lt faster
    have state : ReflectingApexDrift.State (-k) q 1 K w.1 (w.1/q) ⟨(0,0),w⟩ :=
      ⟨le_rfl, by simp [sideValue], by simp [sideValue],
        Or.inr (Or.inr ⟨by simp [sideValue],le_rfl⟩), le_rfl,
        (le_div_iff₀ qPos).mpr (by simpa only [mul_comm] using faster.le)⟩
    exact exterior_prefix_impossible geo kPos qPos (by norm_num) positive
      (div_pos positive qPos) (by apply le_of_eq; field_simp [qPos.ne'])
      (by simpa only [mul_one] using nearBound) outside disjoint noFan axis tail state (by norm_num)
  | step first location _ ih =>
    apply ih
    apply extend_at_interior_contact path first
    rcases location with ⟨rfl,land⟩ | ⟨rfl,land⟩
    · exact leftInside _ land
    · exact nearInside _ land

/-- A verified route can use a span strictly inside the near segment. -/
theorem fan_of_chart_route_of_near_extent {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    {span : NearSpan} {f : Chart}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (yPos : 0<y) (below : y<1)
    (left : (-k)*y<x) (right : x<q*y) (wide : 1≤k*q)
    (nearExtent : ¬EscapeFan ms (x,y) →
      min (ms 2).startPoint.1 (ms 2).endPoint.1<span.low.eval (-k) ∧
      span.high.eval (-k)<max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (lowerInside : -k<span.low.eval (-k)) (upperInside : span.high.eval (-k)<q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (source : f.origin (-k) x y=(x,y)) (axis : (f.direction (-k) x y).1≠0)
    (checked : SpanConfiguration ms (-k) q K span →
      InTriangle (-k) q 1 (f.ray (-k) x y 0).origin →
      0<sideValue (-k) (f.ray (-k) x y 0).origin →
      sideValue q (f.ray (-k) x y 0).origin<0 →
      (f.ray (-k) x y 0).origin.2<1 →
      ApexRoute ms (-k) q span (f.ray (-k) x y 0)) :
    EscapeFan ms (x,y) := by
  by_contra noFan
  have pNeg := neg_lt_zero.mpr kPos
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
  have outside := source_outside_layout geo left right below
  obtain ⟨leftCorner,_,_⟩ := corners_of_no_fan geo pNeg qPos yPos below
    obtuse left right disjoint noFan
  have apexInside : (0,0)∈(ms 0).reflectingSegment := by
    by_contra miss
    exact noFan (axis_fan yPos (open_escape_fan_at_apex_tip geo yPos below left right
      (tip_of_closed_not_interior apex miss) (disjoint 0 1 (by decide))))
  have leftInside (z : Point) (land : LeftPoint (-k) z) : z∈(ms 0).reflectingSegment := by
    rw [show z=((-k)*z.2,z.2) from Prod.ext land.1 rfl]
    exact tilted_reflecting_of_height_bounds geo.left
      ((height_range apex).1.trans_lt land.2.1)
      (land.2.2.trans_le (by simpa only using (height_range leftCorner).2))
  obtain ⟨lowBound,highBound⟩ := nearExtent noFan
  have region : SpanConfiguration ms (-k) q K span := by
    refine ⟨geo,pNeg,qPos,?_,?_,?_,?_⟩
    · intro y hy
      exact ObtuseDirectTipEscape.tilted_closed geo.left
        ((height_range apex).1.trans hy.1) (hy.2.trans (height_range leftCorner).2)
    · exact lowerInside
    · exact upperInside
    · intro c hc
      exact (ObtuseCornerReduction.horizontal_closed geo.near c).mpr
        ⟨lowBound.le.trans hc.1,hc.2.trans highBound.le⟩
  have nearInside (z : Point) (land : NearPoint span (-k) z) :
      z∈(ms 2).reflectingSegment := by
    rw [show z=(z.1,1) from Prod.ext rfl land.1]
    exact horizontal_interior_of_strict_bounds geo.near
      (lowBound.trans_le land.2.1) (land.2.2.trans_lt highBound)
  have nearBound := near_right_extent_of_no_fan geo kPos qPos wide yPos below left right
    disjoint noFan
  let d := f.direction (-k) x y
  have initial : f.ray (-k) x y 0=⟨(x,y),d⟩ := by
    simp [Chart.ray,Chart.atClock,ObtuseApexChart.time,advance,source,d]
  have inside : InTriangle (-k) q 1 (f.ray (-k) x y 0).origin := by
    rw [initial]
    exact ⟨sub_nonneg.mpr left.le,sub_nonpos.mpr right.le,below.le⟩
  have pSide : 0<sideValue (-k) (f.ray (-k) x y 0).origin := by
    rw [initial]
    exact sub_pos.mpr left
  have qSide : sideValue q (f.ray (-k) x y 0).origin<0 := by
    rw [initial]
    exact sub_neg.mpr right
  have route := checked region inside pSide qSide (by rw [initial]; exact below)
  rw [initial] at route
  exact route_contradicts_no_fan (h := d.1) (v := d.2) geo kPos qPos outside disjoint axis noFan
    (by simpa only [mul_one] using nearBound) apexInside leftInside nearInside
    (by rw [Prod.eta]; exact .nil) route

/-- A route can use any interval strictly between the two forced projections and supports. -/
theorem fan_of_chart_route_of_projection_bounds {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    {span : NearSpan} {f : Chart}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (yPos : 0<y) (below : y<1)
    (left : (-k)*y<x) (right : x<q*y) (wide : 1≤k*q)
    (lowerEdge : x+(1-y)*((-k)*K-x)/(K-y)<span.low.eval (-k))
    (upperEdge : span.high.eval (-k)<x+(1-y)*(q*K-x)/(K-y))
    (lowerInside : -k<span.low.eval (-k)) (upperInside : span.high.eval (-k)<q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (source : f.origin (-k) x y=(x,y)) (axis : (f.direction (-k) x y).1≠0)
    (checked : SpanConfiguration ms (-k) q K span →
      InTriangle (-k) q 1 (f.ray (-k) x y 0).origin →
      0<sideValue (-k) (f.ray (-k) x y 0).origin →
      sideValue q (f.ray (-k) x y 0).origin<0 →
      (f.ray (-k) x y 0).origin.2<1 →
      ApexRoute ms (-k) q span (f.ray (-k) x y 0)) :
    EscapeFan ms (x,y) := by
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
  apply fan_of_chart_route_of_near_extent geo kPos yPos below left right wide
    _ lowerInside upperInside apex disjoint source axis checked
  intro noFan
  obtain ⟨low,high⟩ := near_far_projection_bounds_of_no_fan geo (neg_lt_zero.mpr kPos)
    qPos obtuse yPos below left right disjoint noFan
  exact ⟨low.trans lowerEdge,upperEdge.trans high⟩

/-- The checker may choose the initial reflection, provided the unfolded
    chart certifies its first contacts for the available mirror spans. -/
theorem fan_of_chart_route_between_projections {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    {span : NearSpan} {f : Chart}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (yPos : 0<y) (below : y<1)
    (left : (-k)*y<x) (right : x<q*y) (wide : 1≤k*q)
    (lowerEdge : x+(1-y)*(-k)≤span.low.eval (-k)) (upperEdge : span.high.eval (-k)≤x+(1-y)*q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (source : f.origin (-k) x y=(x,y)) (axis : (f.direction (-k) x y).1≠0)
    (checked : SpanConfiguration ms (-k) q K span →
      InTriangle (-k) q 1 (f.ray (-k) x y 0).origin →
      0<sideValue (-k) (f.ray (-k) x y 0).origin →
      sideValue q (f.ray (-k) x y 0).origin<0 →
      (f.ray (-k) x y 0).origin.2<1 →
      ApexRoute ms (-k) q span (f.ray (-k) x y 0)) :
    EscapeFan ms (x,y) := by
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have den : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have loProjection : x+(1-y)*((-k)*K-x)/(K-y)<x+(1-y)*(-k) := by
    have cross : (1-y)*((-k)*K-x)<((1-y)*(-k))*(K-y) := by
      calc
        _ < (1-y)*((-k)*(K-y)) := mul_lt_mul_of_pos_left
          (by nlinarith only [left]) (sub_pos.mpr below)
        _ = _ := by ring
    exact add_lt_add_right ((div_lt_iff₀ den).mpr cross) _
  have hiProjection : x+(1-y)*q<x+(1-y)*(q*K-x)/(K-y) := by
    have cross : ((1-y)*q)*(K-y)<(1-y)*(q*K-x) := by
      calc
        _ = (1-y)*(q*(K-y)) := by ring
        _ < _ := mul_lt_mul_of_pos_left (by nlinarith only [right]) (sub_pos.mpr below)
    exact add_lt_add_right ((lt_div_iff₀ den).mpr cross) _
  exact fan_of_chart_route_of_projection_bounds geo kPos yPos below left right wide
    (loProjection.trans_le lowerEdge) (upperEdge.trans_lt hiProjection)
    ((show -k<x+(1-y)*(-k) by linarith only [left]).trans_le lowerEdge)
    (upperEdge.trans_lt (by nlinarith only [right])) apex disjoint source axis checked

theorem fan_of_chart_route {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    {span : NearSpan} {f : Chart}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (yPos : 0<y) (below : y<1)
    (left : (-k)*y<x) (right : x<q*y) (wide : 1≤k*q)
    (lowerEdge : x+(1-y)*(-k)≤span.low.eval (-k)) (upperEdge : span.high.eval (-k)≤x)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (source : f.origin (-k) x y=(x,y)) (axis : (f.direction (-k) x y).1≠0)
    (checked : SpanConfiguration ms (-k) q K span →
      InTriangle (-k) q 1 (f.ray (-k) x y 0).origin →
      0<sideValue (-k) (f.ray (-k) x y 0).origin →
      sideValue q (f.ray (-k) x y 0).origin<0 →
      (f.ray (-k) x y 0).origin.2<1 →
      ApexRoute ms (-k) q span (f.ray (-k) x y 0)) :
    EscapeFan ms (x,y) := by
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  exact fan_of_chart_route_between_projections geo kPos yPos below left right wide lowerEdge
    (upperEdge.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr below.le) qPos.le)))
    apex disjoint source axis checked

/-- If the checker uses a near span contained between the two forced
corner projections, it certifies an open fan from any source in its box. -/
theorem fan_of_apex_check {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    {range : Range} {pairs : ℕ} {span : NearSpan} {box : MirrorAffineBounds.Box}
    {qmax : ℚ} {ox oy : Aff}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (yPos : 0<y) (below : y<1)
    (left : (-k)*y<x) (right : x<q*y) (qUpper : q≤qmax) (wide : 1≤k*q)
    (lowerEdge : x+(1-y)*(-k)≤span.low.eval (-k)) (upperEdge : span.high.eval (-k)≤x)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tilt : range.holds (-k)) (within : box.contains x y)
    (source : (ox.value (-k) x y,oy.value (-k) x y)=(x,y))
    (nonvertical : (ParametricApexChart.aim pairs).1.eval (-k)-x≠0)
    (checked : checkWith span range box qmax pairs ox oy (Aff.lit (.lit 0))=true) :
    EscapeFan ms (x,y) := by
  let f : Chart := ⟨ox,oy,ParametricApexChart.aim pairs⟩
  let d := f.direction (-k) x y
  have axis : d.1≠0 := by
    change (ParametricApexChart.aim pairs).1.eval (-k)-(ox.value (-k) x y,oy.value (-k) x y).1≠0
    rw [source]
    exact nonvertical
  have fOrigin : f.origin (-k) x y=(x,y) := source
  apply fan_of_chart_route geo kPos yPos below left right wide lowerEdge upperEdge apex disjoint
    fOrigin axis
  intro region inside pSide qSide _
  have startZero : (Aff.lit (.lit 0)).value (-k) x y=0 := by norm_num [Expr.eval]
  exact startZero ▸ apexRoute_of_checkWith region tilt within
      qUpper (by rw [startZero]) checked
      (startZero.symm ▸ inside) (startZero.symm ▸ pSide) (startZero.symm ▸ qSide)

theorem sample_fan_of_passes {ms : Fin 4 → Mirror} {k q K : ℝ} {range : Range} {pairs : ℕ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k)
    (right : (3/50:ℝ)<q*(1/2)) (qUpper : q≤6/5) (wide : 1≤k*q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tilt : range.holds (-k)) (checked : passes range pairs=true) :
    EscapeFan ms (3/50,1/2) := by
  obtain ⟨axisOk,pathOk⟩ := (Bool.and_eq_true _ _).mp checked
  have left : (-k)*(1/2:ℝ)<3/50 := by nlinarith only [kPos]
  have loVal : nearSpan.low.eval (-k)=(3/50:ℝ)-k/2 := by
    norm_num [nearSpan,sourceX,Expr.eval]
    ring
  have axis : (ParametricApexChart.aim pairs).1.eval (-k)-(3/50:ℝ)≠0 := by
    simpa only [launchX,Expr.eval_sub,Expr.eval,sourceX,Rat.cast_div,Rat.cast_ofNat]
      using Expr.nonzero_real tilt axisOk
  exact fan_of_apex_check geo kPos (by norm_num) (by norm_num) left right
    (by norm_num; exact qUpper) wide (by rw [loVal]; ring_nf; exact le_rfl)
    (by norm_num [nearSpan,Expr.eval]) apex disjoint tilt
    (by norm_num [sourceBox,sourceX,sourceY,MirrorAffineBounds.Box.contains])
    (by norm_num [sourceX,sourceY,Expr.eval]) axis pathOk

/-- The open interval can be chosen to escape under either endpoint rule. -/
theorem common_interval_of_cover {ms : Fin 4 → Mirror} {k q K : ℝ} {lo hi : ℚ}
    (geo : Layout ms (-k) q 1 K) (cover : Covers lo hi) (kPos : 0<k)
    (lower : (lo:ℝ)≤k) (upper : k≤hi)
    (right : (3/50:ℝ)<q*(1/2)) (qUpper : q≤6/5) (wide : 1≤k*q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(3/50,1/2),(h,h*v)⟩ ∧ Escapes ms ⟨(3/50,1/2),(h,h*v)⟩) := by
  have left : (-k)*(1/2:ℝ)<3/50 := by nlinarith only [kPos]
  obtain ⟨range,pairs,tilt,checked⟩ := cover.checked lower upper
  exact common_escape_interval_of_fan (source_outside_layout geo left right (by norm_num)) disjoint
    (sample_fan_of_passes geo kPos right qUpper wide apex disjoint tilt checked)

#print axioms sample_fan_of_passes

end OMA.S_mo_286155.ObtuseRotationChecks
