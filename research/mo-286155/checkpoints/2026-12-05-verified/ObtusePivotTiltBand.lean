import ObtusePivotRange
import OrientedApexBox
import ObtuseMixedCapBand

namespace OMA.S_mo_286155.ObtusePivotTiltBand

open MirrorSlopeArithmetic ParametricApexChart FixedApex
open TrapezoidBase MirrorInteriorLeg MirrorTipConventions ObtuseWedgePhase
open MirrorAffineBounds (Box)
open AdaptiveApex (EscapeFan regular_ray_of_escape_fan)
open ObtuseMixedCapBand (escape_or_left_coverage_of_tilts)
open ObtuseDirectTipEscape (tilted_closed)
open ObtusePivotRange

private def capSpan : NearSpan := ⟨.lit (-33/4),.lit (-16/5)⟩

private theorem route_certificate {p x y : ℝ} {old : Aff}
    (tilt : slopes.holds p) (inside : sources.contains x y) :
    ((⟨Aff.x,Aff.y,aim 13⟩ : Chart).direction p x y).1 ≠ 0 ∧
      TraceSigns capSpan (107/10) p x y 13 Aff.x Aff.y old := by
  obtain ⟨band,within,good⟩ := certified_strip tilt
  let range := DyadicRange.enclose band
  have slope : range.holds p := DyadicRange.enclose_holds within
  cases found : tightCoefficients range with
  | none => simp [ObtusePivotRange.check,range,found] at good
  | some matrix =>
    let config : SceneRanges := ⟨range,matrix,.lit (-33/4),.lit (-16/5)⟩
    have tested : cornerPivotTrace config (107/10) sources 13 = true := by
      simpa [ObtusePivotRange.check,config,range,found] using good
    exact corner_pivot_trace_sound slope (tight_coefficients_sound slope found)
      (by simpa [config,capSpan,Expr.eval] using lit_sound (-33/4))
      (by simpa [config,capSpan,Expr.eval] using lit_sound (-16/5)) inside tested

/-- An escaping ray exists throughout this band, for arbitrary
pairwise disjoint segment extents and reflecting endpoints. -/
theorem escape_in_wider_left_tilt_band {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLo : (179/20:ℝ) ≤ k) (kHi : k ≤ 19/2)
    (qLo : (61/10:ℝ) ≤ q) (qHi : q ≤ 107/10) (short : K ≤ 1+1/2000)
    (xBounds : x ∈ Set.Icc (53/10:ℝ) (57/10)) (yBounds : y ∈ Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v ≠ (0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have tilt : slopes.holds (-k) := by
    simpa [slopes,Range.holds,neg_div] using And.intro (neg_le_neg kHi) (neg_le_neg kLo)
  have inside : sources.contains x y := by
    simpa [sources,Box.contains] using ⟨xBounds.1,xBounds.2,yBounds.1,yBounds.2⟩
  obtain ⟨xLo,xHi⟩ := xBounds
  obtain ⟨yLo,yHi⟩ := yBounds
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
  have rightMargin : q*y≤2*x := by
    have bound := mul_le_mul_of_nonneg_right qHi yPos.le
    linarith only [bound,yHi,xLo]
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
  have height : (K-1)*(x+k*y-(k-33/4))<(k-33/4)*(1-y) := by
    have signed := mul_nonpos_of_nonneg_of_nonpos kPos.le (sub_nonpos.mpr under.le)
    calc
      _ ≤ (K-1)*(279/20) := mul_le_mul_of_nonneg_left
        (by nlinarith only [signed,xHi]) (sub_nonneg.mpr geo.heights.le)
      _ ≤ (1/2000)*(279/20) := mul_le_mul_of_nonneg_right (by linarith only [short]) (by norm_num)
      _ < (7/10)*(1-y) := by linarith only [yHi]
      _ ≤ (k-33/4)*(1-y) := mul_le_mul_of_nonneg_right (by linarith only [kLo]) (sub_nonneg.mpr under.le)
  have lower : x+(1-y)*((-k)*K-x)/(K-y)<(-33/4:ℝ) := by
    have proj : x+(1-y)*((-k)*K-x)/(K-y)= -k+(K-1)*(x+k*y)/(K-y) := by
      field_simp [denom.ne']
      ring
    rw [proj]
    have quotient : (K-1)*(x+k*y)/(K-y)<k-33/4 := by
      apply (div_lt_iff₀ denom).mpr
      nlinarith only [height]
    linarith only [quotient]
  have upper : (-16/5:ℝ)<x+(1-y)*(q*K-x)/(K-y) := by
    have farRight := east.trans (mul_lt_mul_of_pos_left (under.trans geo.heights) qPos)
    have shift := div_pos (mul_pos (sub_pos.mpr under) (sub_pos.mpr farRight)) denom
    linarith only [shift,xNonneg]
  let chart : Chart := ⟨Aff.x,Aff.y,aim 13⟩
  let old := Aff.lit (.lit 0)
  have source : chart.origin (-k) x y=(x,y) := by simp [chart,Chart.origin]
  have cert := route_certificate (old := old) tilt inside
  have fan : EscapeFan ms (x,y) := by
    apply ObtuseRotationChecks.fan_of_chart_route_of_projection_bounds geo kPos yPos under
      west east wide (span := capSpan)
      (by simpa [capSpan,Expr.eval] using lower)
      (by simpa [capSpan,Expr.eval] using upper)
      (by norm_num [capSpan,Expr.eval]; linarith only [kLo])
      (by norm_num [capSpan,Expr.eval]; linarith only [qLo])
      apex disjoint source cert.1
    intro region ready leftSide rightSide _
    have zero : old.value (-k) x y=0 := by norm_num [old,Expr.eval]
    exact zero ▸ apexRoute_of_traceSigns region (by norm_num; exact qHi) (by rw [zero]) cert.2
      (zero.symm ▸ ready) (zero.symm ▸ leftSide) (zero.symm ▸ rightSide)
  obtain ⟨h,s,moving,_,escaping⟩ := regular_ray_of_escape_fan fan
  exact ⟨(h,h*s),fun zero => moving (congrArg Prod.fst zero),escaping⟩

#print axioms escape_in_wider_left_tilt_band

end OMA.S_mo_286155.ObtusePivotTiltBand
