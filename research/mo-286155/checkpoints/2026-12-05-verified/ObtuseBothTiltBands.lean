import OrientedApexBox
import OrientedApexCorners
import ObtuseMixedCapBand

namespace OMA.S_mo_286155.ObtuseBothTiltBands

open MirrorSlopeArithmetic ParametricApexChart FixedApex
open MirrorAffineBounds (Box)
open TrapezoidBase MirrorInteriorLeg MirrorTipConventions ObtuseWedgePhase
open AdaptiveApex (EscapeFan regular_ray_of_escape_fan)
open ObtuseMixedCapBand (escape_or_left_coverage_of_tilts)
open ObtuseDirectTipEscape (tilted_closed)

private def sourceBox : Box := ⟨2743/500,549/100,489/500,491/500⟩
private def wideBox : Box := ⟨53/10,57/10,19/20,99/100⟩
private def tiltBand : Range := ⟨-9003/1000,-179/20⟩

private structure Route where
  pairs : ℕ
  lower : ℚ
  upper : ℚ
  qMax : ℚ
  sources : Box
  separateCorners : Bool

private def risingRoute : Route := ⟨12,-7,-27/10,8,sourceBox,false⟩
private def descendingRoute : Route := ⟨13,-41/5,-47/10,11,sourceBox,false⟩
private def wideRoute : Route := ⟨13,-41/5,-47/10,107/10,wideBox,true⟩

private def nearSpan (route : Route) : NearSpan := ⟨.lit route.lower,.lit route.upper⟩

private def sceneRanges (route : Route) (p : DyadicRange) (matrix : PointRange) : SceneRanges :=
  ⟨p,matrix,.lit route.lower,.lit route.upper⟩

private def check (route : Route) (band : Range) : Bool :=
  let p := DyadicRange.enclose band
  match coefficients p with
  | none => false
  | some matrix =>
    let config := sceneRanges route p matrix
    if route.separateCorners then cornerTrace config route.qMax route.sources route.pairs
    else
      let targetList := targets matrix route.pairs
      let o := boxOrigin route.sources
      nonzero (sub targetList.1.1 o.1) &&
        orientedTrace config route.qMax o targetList.1 targetList.2

private def midpoint (r : Range) : ℚ := (r.lo+r.hi)/2

private def leftHalf (r : Range) : Range := ⟨r.lo,midpoint r⟩
private def rightHalf (r : Range) : Range := ⟨midpoint r,r.hi⟩

private def bisectCheck (f : Range → Bool) : ℕ → Range → Bool
  | 0,r => f r
  | n+1,r => f r ||
      (bisectCheck f n (leftHalf r) && bisectCheck f n (rightHalf r))

private theorem join_checks {f : Range → Bool} {n : ℕ} {r : Range}
    (left : bisectCheck f n (leftHalf r)=true) (right : bisectCheck f n (rightHalf r)=true) :
    bisectCheck f (n+1) r=true := by
  simp [bisectCheck,left,right]

private theorem checked_strip {f : Range → Bool} {p : ℝ} {n : ℕ} {r : Range}
    (inside : r.holds p) (good : bisectCheck f n r=true) :
    ∃ s, s.holds p ∧ f s=true := by
  induction n generalizing r with
  | zero => exact ⟨r,inside,good⟩
  | succ n ih =>
    simp only [bisectCheck,Bool.or_eq_true,Bool.and_eq_true] at good
    rcases good with yes | ⟨left,right⟩
    · exact ⟨r,inside,yes⟩
    rcases le_or_gt p (midpoint r:ℝ) with west | east
    · exact ih (r := leftHalf r) ⟨inside.1,west⟩ left
    · exact ih (r := rightHalf r) ⟨east.le,inside.2⟩ right

section RationalChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem risingLeftLeft :
    bisectCheck (check risingRoute) 6 (leftHalf (leftHalf tiltBand))=true := by decide +kernel

private theorem risingLeftRight :
    bisectCheck (check risingRoute) 6 (rightHalf (leftHalf tiltBand))=true := by decide +kernel

private theorem risingRightLeft :
    bisectCheck (check risingRoute) 6 (leftHalf (rightHalf tiltBand))=true := by decide +kernel

private theorem risingRightRight :
    bisectCheck (check risingRoute) 6 (rightHalf (rightHalf tiltBand))=true := by decide +kernel

private theorem rising_checked : bisectCheck (check risingRoute) 8 tiltBand=true :=
  join_checks (join_checks risingLeftLeft risingLeftRight) (join_checks risingRightLeft risingRightRight)

private theorem descendingLeftLeft :
    bisectCheck (check descendingRoute) 6 (leftHalf (leftHalf tiltBand))=true := by decide +kernel

private theorem descendingLeftRight :
    bisectCheck (check descendingRoute) 6 (rightHalf (leftHalf tiltBand))=true := by decide +kernel

private theorem descendingRightLeft :
    bisectCheck (check descendingRoute) 6 (leftHalf (rightHalf tiltBand))=true := by decide +kernel

private theorem descendingRightRight :
    bisectCheck (check descendingRoute) 6 (rightHalf (rightHalf tiltBand))=true := by decide +kernel

private theorem descending_checked : bisectCheck (check descendingRoute) 8 tiltBand=true :=
  join_checks (join_checks descendingLeftLeft descendingLeftRight)
    (join_checks descendingRightLeft descendingRightRight)

private theorem wideLeftLeftLeft :
    bisectCheck (check wideRoute) 5 (leftHalf (leftHalf (leftHalf tiltBand)))=true := by decide +kernel

private theorem wideLeftLeftRight :
    bisectCheck (check wideRoute) 5 (rightHalf (leftHalf (leftHalf tiltBand)))=true := by decide +kernel

private theorem wideLeftRightLeft :
    bisectCheck (check wideRoute) 5 (leftHalf (rightHalf (leftHalf tiltBand)))=true := by decide +kernel

private theorem wideLeftRightRight :
    bisectCheck (check wideRoute) 5 (rightHalf (rightHalf (leftHalf tiltBand)))=true := by decide +kernel

private theorem wideRightLeftLeft :
    bisectCheck (check wideRoute) 5 (leftHalf (leftHalf (rightHalf tiltBand)))=true := by decide +kernel

private theorem wideRightLeftRight :
    bisectCheck (check wideRoute) 5 (rightHalf (leftHalf (rightHalf tiltBand)))=true := by decide +kernel

private theorem wideRightRightLeft :
    bisectCheck (check wideRoute) 5 (leftHalf (rightHalf (rightHalf tiltBand)))=true := by decide +kernel

private theorem wideRightRightRight :
    bisectCheck (check wideRoute) 5 (rightHalf (rightHalf (rightHalf tiltBand)))=true := by decide +kernel

private theorem wide_checked : bisectCheck (check wideRoute) 8 tiltBand=true :=
  join_checks
    (join_checks (join_checks wideLeftLeftLeft wideLeftLeftRight)
      (join_checks wideLeftRightLeft wideLeftRightRight))
    (join_checks (join_checks wideRightLeftLeft wideRightLeftRight)
      (join_checks wideRightRightLeft wideRightRightRight))

end RationalChecks

private theorem fan_of_checked_strip {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    {route : Route} {band : Range} (geo : Layout ms (-k) q 1 K)
    (kPos : 0<k) (yPos : 0<y) (under : y<1) (west : (-k)*y<x) (east : x<q*y)
    (wide : 1≤k*q) (qBound : q≤(route.qMax:ℝ))
    (loInside : -k<(route.lower:ℝ)) (hiInside : (route.upper:ℝ)<q)
    (lowerProjection : x+(1-y)*((-k)*K-x)/(K-y)<(route.lower:ℝ))
    (upperProjection : (route.upper:ℝ)<x+(1-y)*(q*K-x)/(K-y))
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tilt : band.holds (-k)) (within : route.sources.contains x y) (good : check route band=true) :
    EscapeFan ms (x,y) := by
  cases found : coefficients (DyadicRange.enclose band) with
  | none => simp [check,found] at good
  | some matrix =>
    let p := DyadicRange.enclose band
    let chart : Chart := ⟨Aff.x,Aff.y,aim route.pairs⟩
    let old := Aff.lit (.lit 0)
    let config := sceneRanges route p matrix
    let o := boxOrigin route.sources
    have boundedTilt := DyadicRange.enclose_holds tilt
    have turn := coefficients_sound boundedTilt found
    have source : chart.origin (-k) x y=(x,y) := by simp [chart,Chart.origin]
    have lo : config.lower.holds ((nearSpan route).low.eval (-k)) := by
      simpa [config,sceneRanges,nearSpan,Expr.eval] using lit_sound route.lower
    have hi : config.upper.holds ((nearSpan route).high.eval (-k)) := by
      simpa [config,sceneRanges,nearSpan,Expr.eval] using lit_sound route.upper
    have certificate : (chart.direction (-k) x y).1≠0 ∧
        TraceSigns (nearSpan route) route.qMax (-k) x y route.pairs Aff.x Aff.y old := by
      cases mode : route.separateCorners with
      | true =>
        have tests : cornerTrace config route.qMax route.sources route.pairs=true := by
          simpa [check,found,mode,config,p] using good
        exact corner_trace_sound boundedTilt turn lo hi within tests
      | false =>
        have facts : nonzero (sub (targets matrix route.pairs).1.1 o.1)=true ∧
            orientedTrace config route.qMax o (targets matrix route.pairs).1
              (targets matrix route.pairs).2=true := by
          simpa [check,found,mode,config,p,o,Bool.and_eq_true] using good
        have contained : pointBound o (x,y) :=
          ⟨DyadicRange.enclose_holds ⟨within.1,within.2.1⟩,
            DyadicRange.enclose_holds ⟨within.2.2.1,within.2.2.2⟩⟩
        have actual : pointBound o (chart.origin (-k) x y) := source.symm ▸ contained
        refine ⟨?_,oriented_trace_sound boundedTilt turn lo hi actual facts.2⟩
        unfold Chart.direction
        rw [source]
        exact nonzero_sound (sub_sound (target_sound turn route.pairs).1 contained.1) facts.1
    apply ObtuseRotationChecks.fan_of_chart_route_of_projection_bounds geo kPos yPos under
      west east wide (span := nearSpan route)
      (by simpa [nearSpan,Expr.eval] using lowerProjection)
      (by simpa [nearSpan,Expr.eval] using upperProjection)
      (by simpa [nearSpan,Expr.eval] using loInside)
      (by simpa [nearSpan,Expr.eval] using hiInside)
      apex disjoint source certificate.1
    intro region ready leftSide rightSide _
    have zero : old.value (-k) x y=0 := by norm_num [old,Expr.eval]
    exact zero ▸ apexRoute_of_traceSigns region qBound (by rw [zero]) certificate.2
      (zero.symm ▸ ready) (zero.symm ▸ leftSide) (zero.symm ▸ rightSide)

private theorem escape_from_checked_tilts {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    {route : Route} (geo : Layout ms (-k) q 1 K)
    (tilt : tiltBand.holds (-k)) (within : route.sources.contains x y)
    (sourceBounds : wideBox.contains x y)
    (qLo : (61/10:ℝ)≤q) (rightMargin : q*y≤2*x) (qBound : q≤(route.qMax:ℝ))
    (loInside : -k<(route.lower:ℝ)) (hiInside : (route.upper:ℝ)<0)
    (heightBound : (K-1)*(x+k*y-(k+(route.lower:ℝ)))<(k+(route.lower:ℝ))*(1-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (good : bisectCheck (check route) 8 tiltBand=true) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨xLo,xHi,yLo,yHi⟩ := sourceBounds
  norm_num [wideBox] at xLo xHi yLo yHi
  have kLo : (179/20:ℝ)≤k := by
    have bound := tilt.2
    norm_num [tiltBand] at bound
    linarith only [bound]
  have xNonneg : 0≤x := by linarith only [xLo]
  have yPos : 0<y := by linarith only [yLo]
  have kPos : 0<k := by linarith only [kLo]
  have qPos : 0<q := by linarith only [qLo]
  have under : y<1 := by linarith only [yHi]
  have wide : 1≤k*q := by
    have bound := mul_le_mul_of_nonneg_right (show 1≤k by linarith only [kLo]) qPos.le
    linarith only [bound,qLo]
  have west : (-k)*y<x := by
    linarith only [mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos,xLo]
  have east : x<q*y := by
    have bound := mul_le_mul_of_nonneg_right qLo yPos.le
    linarith only [bound,xHi,yLo]
  have margin : (q*q-1)*y≤2*q*x := by
    have scaled := mul_le_mul_of_nonneg_left rightMargin qPos.le
    nlinarith only [scaled,yPos]
  rcases escape_or_left_coverage_of_tilts geo kPos (by linarith only [qLo])
    xNonneg west east under margin (top := 4/5) (by norm_num)
    (by linarith only [yLo]) disjoint with escape | ⟨leftLow,leftHigh⟩
  · exact escape
  have apex : (0,0)∈(ms 0).closedSegment := by
    simpa using tilted_closed geo.left leftLow (show (0:ℝ)≤_ by linarith only [leftHigh])
  have denom := sub_pos.mpr (under.trans geo.heights)
  have proj (r : ℝ) : x+(1-y)*(r*K-x)/(K-y)=r+(K-1)*(x-r*y)/(K-y) := by
    field_simp [denom.ne']
    ring
  have lower : x+(1-y)*((-k)*K-x)/(K-y)<(route.lower:ℝ) := by
    rw [proj]
    have quotient : (K-1)*(x-(-k)*y)/(K-y)<k+(route.lower:ℝ) := by
      apply (div_lt_iff₀ denom).mpr
      linarith only [heightBound]
    linarith only [quotient]
  have upper : (route.upper:ℝ)<x+(1-y)*(q*K-x)/(K-y) := by
    have farRight := east.trans (mul_lt_mul_of_pos_left (under.trans geo.heights) qPos)
    have shift := div_pos (mul_pos (sub_pos.mpr under) (sub_pos.mpr farRight)) denom
    linarith only [shift,xNonneg,hiInside]
  obtain ⟨strip,inStrip,confirmed⟩ := checked_strip tilt good
  have fan := fan_of_checked_strip geo kPos yPos under west east wide qBound loInside
    (hiInside.trans qPos) lower upper apex disjoint inStrip within confirmed
  obtain ⟨h,s,moving,_,escaping⟩ := regular_ray_of_escape_fan fan
  exact ⟨(h,h*s),fun zero => moving (congrArg Prod.fst zero),escaping⟩

private theorem height_margin {k K x y lower delta factor distance : ℝ}
    (levels : 1<K) (kPos : 0≤k) (under : y≤1) (short : K≤1+delta)
    (factorPos : 0≤factor) (factorBound : x-lower≤factor)
    (distanceBound : distance≤k+lower) (budget : factor*delta<distance*(1-y)) :
    (K-1)*(x+k*y-(k+lower))<(k+lower)*(1-y) := by
  have signed := mul_nonpos_of_nonneg_of_nonpos kPos (sub_nonpos.mpr under)
  have high : x+k*y-(k+lower)≤factor := by nlinarith only [signed,factorBound]
  calc
    (K-1)*(x+k*y-(k+lower)) ≤ (K-1)*factor :=
      mul_le_mul_of_nonneg_left high (sub_nonneg.mpr levels.le)
    _ ≤ factor*delta := by
      rw [mul_comm (K-1)]
      exact mul_le_mul_of_nonneg_left (by linarith only [short]) factorPos
    _ < distance*(1-y) := budget
    _ ≤ (k+lower)*(1-y) := mul_le_mul_of_nonneg_right distanceBound (sub_nonneg.mpr under)

private theorem source_window_in_wide_box {x y : ℝ} (inside : sourceBox.contains x y) :
    wideBox.contains x y := by
  obtain ⟨xLo,xHi,yLo,yHi⟩ := inside
  norm_num [sourceBox] at xLo xHi yLo yHi
  norm_num [wideBox,Box.contains]
  exact ⟨by linarith only [xLo],by linarith only [xHi],by linarith only [yLo],by linarith only [yHi]⟩

private theorem right_margin_in_source_window {q x y : ℝ}
    (inside : sourceBox.contains x y) (qHi : q≤11) :
    q*y≤2*x := by
  obtain ⟨xLo,_,yLo,yHi⟩ := inside
  norm_num [sourceBox] at xLo yLo yHi
  have scale := mul_le_mul_of_nonneg_right qHi (show 0≤y by linarith only [yLo])
  linarith only [scale,yHi,xLo]

/-- Both tilted supports may vary, and the mirrors have arbitrary
spans in the close-height region for the rising apex route. -/
theorem escape_for_both_tilts_at_close_heights {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLo : (179/20:ℝ)≤k) (kHi : k≤9003/1000)
    (qLo : (61/10:ℝ)≤q) (qHi : q≤8) (short : K≤1+1/375)
    (xBounds : x∈Set.Icc (2743/500:ℝ) (549/100))
    (yBounds : y∈Set.Icc (489/500:ℝ) (491/500))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have tilt : tiltBand.holds (-k) := by
    simpa [tiltBand,Range.holds,neg_div] using And.intro (neg_le_neg kHi) (neg_le_neg kLo)
  have inside : sourceBox.contains x y := by
    simpa [sourceBox,Box.contains] using ⟨xBounds.1,xBounds.2,yBounds.1,yBounds.2⟩
  have height : (K-1)*(x+k*y-(k+(risingRoute.lower:ℝ))) <
      (k+(risingRoute.lower:ℝ))*(1-y) := by
    apply height_margin (factor := 13) (distance := 39/20) geo.heights
      (by linarith only [kLo]) (by linarith only [yBounds.2]) short (by norm_num)
    · norm_num [risingRoute]
      linarith only [xBounds.2]
    · norm_num [risingRoute]
      linarith only [kLo]
    · linarith only [yBounds.2]
  exact escape_from_checked_tilts (route := risingRoute) geo tilt inside
    (source_window_in_wide_box inside) qLo (right_margin_in_source_window inside (by linarith only [qHi]))
    (by simpa [risingRoute] using qHi)
    (by norm_num [risingRoute]; linarith only [kLo]) (by norm_num [risingRoute])
    height disjoint rising_checked

/-- A descending apex departure covers a wider range of right tilts
when the horizontal mirrors are closer together. -/
theorem escape_for_wider_right_tilts {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLo : (179/20:ℝ)≤k) (kHi : k≤9003/1000)
    (qLo : (61/10:ℝ)≤q) (qHi : q≤11) (short : K≤1+1/1100)
    (xBounds : x∈Set.Icc (2743/500:ℝ) (549/100))
    (yBounds : y∈Set.Icc (489/500:ℝ) (491/500))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have tilt : tiltBand.holds (-k) := by
    simpa [tiltBand,Range.holds,neg_div] using And.intro (neg_le_neg kHi) (neg_le_neg kLo)
  have inside : sourceBox.contains x y := by
    simpa [sourceBox,Box.contains] using ⟨xBounds.1,xBounds.2,yBounds.1,yBounds.2⟩
  have height : (K-1)*(x+k*y-(k+(descendingRoute.lower:ℝ))) <
      (k+(descendingRoute.lower:ℝ))*(1-y) := by
    apply height_margin (factor := 14) (distance := 3/4) geo.heights
      (by linarith only [kLo]) (by linarith only [yBounds.2]) short (by norm_num)
    · norm_num [descendingRoute]
      linarith only [xBounds.2]
    · norm_num [descendingRoute]
      linarith only [kLo]
    · linarith only [yBounds.2]
  exact escape_from_checked_tilts (route := descendingRoute) geo tilt inside
    (source_window_in_wide_box inside) qLo (right_margin_in_source_window inside qHi)
    (by simpa [descendingRoute] using qHi)
    (by norm_num [descendingRoute,neg_div]; linarith only [kLo])
    (by norm_num [descendingRoute]) height disjoint descending_checked

/-- Corner interpolation certifies the descending route throughout a
larger source rectangle. The height bound adapts to the source. -/
theorem escape_for_both_tilts_in_wide_source_box {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLo : (179/20:ℝ)≤k) (kHi : k≤9003/1000)
    (qLo : (61/10:ℝ)≤q) (qHi : q≤107/10)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (height : (K-1)*(x+k*y-(k-41/5))<(k-41/5)*(1-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have tilt : tiltBand.holds (-k) := by
    simpa [tiltBand,Range.holds,neg_div] using And.intro (neg_le_neg kHi) (neg_le_neg kLo)
  have inside : wideBox.contains x y := by
    simpa [wideBox,Box.contains] using ⟨xBounds.1,xBounds.2,yBounds.1,yBounds.2⟩
  have margin : q*y≤2*x := by
    have scale := mul_le_mul_of_nonneg_right qHi (show 0≤y by linarith only [yBounds.1])
    linarith only [scale,xBounds.1,yBounds.2]
  exact escape_from_checked_tilts (route := wideRoute) geo tilt inside inside qLo margin
    (by simpa [wideRoute] using qHi)
    (by norm_num [wideRoute,neg_div]; linarith only [kLo])
    (by norm_num [wideRoute])
    (by simpa [wideRoute,neg_div,sub_eq_add_neg] using height) disjoint wide_checked

/-- One gap bound works at every point in the larger source rectangle. -/
theorem escape_for_both_tilts_in_wide_source_box_uniform {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLo : (179/20:ℝ)≤k) (kHi : k≤9003/1000)
    (qLo : (61/10:ℝ)≤q) (qHi : q≤107/10) (short : K≤1+1/2000)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_for_both_tilts_in_wide_source_box geo kLo kHi qLo qHi xBounds yBounds _ disjoint
  rw [sub_eq_add_neg k]
  apply height_margin (factor := 14) (distance := 3/4) geo.heights
    (by linarith only [kLo]) (by linarith only [yBounds.2]) short (by norm_num)
  · linarith only [xBounds.2]
  · linarith only [kLo]
  · linarith only [yBounds.2]

#print axioms escape_for_both_tilts_at_close_heights
#print axioms escape_for_wider_right_tilts
#print axioms escape_for_both_tilts_in_wide_source_box_uniform

end OMA.S_mo_286155.ObtuseBothTiltBands
