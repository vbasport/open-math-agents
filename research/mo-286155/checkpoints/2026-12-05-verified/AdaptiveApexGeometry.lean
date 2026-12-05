import AdaptiveApexData
import ObtuseApexAllSpans

namespace OMA.S_mo_286155.AdaptiveApex

open MirrorSlopeArithmetic MirrorInteriorLeg ParametricApexChart
open MirrorAffineBounds (Box)
open ObtuseApexChart (time)
open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions

theorem left_interval {m : Mirror} {p : ℝ}
    (apex : (0,0)∈m.closedSegment) (near : (p,1)∈m.closedSegment) :
    ∀ h∈Set.Icc (0:ℝ) 1, (p*h,h)∈m.closedSegment := by
  intro h span
  obtain ⟨a,aLow,aHigh,aPoint⟩ := apex
  obtain ⟨b,bLow,bHigh,bPoint⟩ := near
  have rem := sub_nonneg.mpr span.2
  refine ⟨(1-h)*a+h*b,add_nonneg (mul_nonneg rem aLow) (mul_nonneg span.1 bLow),?_,?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left aHigh rem
    have h₂ := mul_le_mul_of_nonneg_left bHigh span.1
    linarith only [h₁,h₂]
  · let combine (u v : Point) : Point :=
      ((1-h)*u.1+h*v.1,(1-h)*u.2+h*v.2)
    calc
      (p*h,h)=combine (0,0) (p,1) := by simp [combine,mul_comm]
      _=combine (advance m.startPoint m.tangent a) (advance m.startPoint m.tangent b) :=
        congrArg₂ combine aPoint bPoint
      _=advance m.startPoint m.tangent ((1-h)*a+h*b) := by
        apply Prod.ext <;> dsimp [combine,advance] <;> ring

/-- The two far-corner aims guarantee a slope-dependent near span.
The bound uses the top right corner of the source rectangle. -/
theorem near_interval {m : Mirror} {p q K x y : ℝ}
    (line : base m 1) (pNeg : p<0) (qPos : 0<q) (height : 1<K)
    (coverage : K≤2 ∨ x+p*(1-y)≤p/3+11/24)
    (source : sources.contains x y) (left : p*y<x) (right : x<q*y)
    (leftAim : (x+(1-y)*(p*K-x)/(K-y),1)∈m.closedSegment)
    (rightAim : (x+(1-y)*(q*K-x)/(K-y),1)∈m.closedSegment) :
    ∀ c∈Set.Icc (p/3+11/24) (0:ℝ), (c,1)∈m.closedSegment := by
  have b := source
  norm_num [sources,Box.contains] at b
  have yLow : y<1 := b.2.2.2.trans_lt (by norm_num)
  have d : 0<K-y := sub_pos.mpr (yLow.trans height)
  have n : 0<1-y := sub_pos.mpr yLow
  have leftBound : x+(1-y)*(p*K-x)/(K-y)≤p/3+11/24 := by
    rcases coverage with short | enough
    · have formula : x+(1-y)*(p*K-x)/(K-y)=p+((K-1)/(K-y))*(x-p*y) := by
        field_simp [d.ne']
        ring
      rw [formula]
      have ratio : (K-1)/(K-y)≤(5/6:ℝ) :=
        (div_le_iff₀ d).mpr (by linarith only [short,b.2.2.2])
      have px := mul_le_mul_of_nonpos_left b.2.2.2 pNeg.le
      have num : x-p*y≤(11/20:ℝ)-p*(4/5) := by linarith only [px,b.2.1]
      have bound := (mul_le_mul_of_nonneg_right ratio (sub_pos.mpr left).le).trans
        (mul_le_mul_of_nonneg_left num (by norm_num : (0:ℝ)≤5/6))
      linarith only [bound]
    · have bound : p*K-x≤p*(K-y) := by nlinarith only [left]
      have product := mul_le_mul_of_nonneg_left bound n.le
      have compare : (1-y)*(p*K-x)/(K-y)≤p*(1-y) :=
        (div_le_iff₀ d).mpr (by nlinarith only [product])
      linarith only [compare,enough]
  have rightBound : 0≤x+(1-y)*(q*K-x)/(K-y) := by
    have qDiff := mul_lt_mul_of_pos_left (yLow.trans height) qPos
    have contribution : 0≤(1-y)*(q*K-x)/(K-y) :=
      div_nonneg (mul_nonneg n.le (sub_nonneg.mpr (right.trans qDiff).le)) d.le
    linarith only [contribution,b.1]
  have low := ((ObtuseCornerReduction.horizontal_closed line _).mp leftAim).1
  have high := ((ObtuseCornerReduction.horizontal_closed line _).mp rightAim).2
  intro c span
  exact (ObtuseCornerReduction.horizontal_closed line c).mpr
    ⟨low.trans (leftBound.trans span.1),span.2.trans (rightBound.trans high)⟩

private theorem escape_moving {ms : Fin 4 → Mirror} {r : Ray}
    (path : EscapesWithReflectingTips ms r) : r.direction≠(0,0) := by
  obtain ⟨_,_,travel,moving,_⟩ := path
  cases travel with
  | nil => exact moving
  | hit first _ =>
    intro stopped
    have rate := first.1.2.2
    simp [Mirror.sideRate,stopped] at rate

private theorem escape_of_test {ms : Fin 4 → Mirror} {p q K x y : ℝ}
    (geo : SpanConfiguration ms p q K cornerNearSpan) (qUpper : q≤1)
    (source : sources.contains x y) (withinRight : x<q*y)
    {interval : Range} {pairs : ℕ} (tilt : interval.holds p) (checked : tested interval pairs=true) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let f : Chart := ⟨Aff.x,Aff.y,aim pairs⟩
  let r := f.ray p x y ((Aff.lit (.lit 0)).value p x y)
  have z : r.origin=(x,y) := by
    norm_num [r,f,Chart.ray,Chart.atClock,Chart.origin,time,advance,Expr.eval]
  have b := source
  norm_num [sources,Box.contains] at b
  have yPos : 0<y := (by norm_num : (0:ℝ)<13/20).trans_le b.2.2.1
  have pPos : 0<sideValue p (x,y) :=
    sub_pos.mpr ((mul_neg_of_neg_of_pos geo.pneg yPos).trans ((by norm_num : (0:ℝ)<1/5).trans_le b.1))
  have qNeg : sideValue q (x,y)<0 := sub_neg.mpr withinRight
  have triangle : InTriangle p q 1 r.origin := by
    rw [z]
    exact ⟨pPos.le,qNeg.le,b.2.2.2.trans (by norm_num)⟩
  have qLe : q≤((1:ℚ):ℝ) := by exact_mod_cast qUpper
  have last : 0≤(Aff.lit (.lit 0)).value p x y := by simp [Expr.eval]
  have withinLeft : 0<sideValue p r.origin := z.symm ▸ pPos
  have withinRight : sideValue q r.origin<0 := z.symm ▸ qNeg
  have path := escapes_of_checkWith geo tilt source qLe last checked triangle withinLeft withinRight
  refine ⟨r.direction,escape_moving path,?_⟩
  have ray : r=⟨(x,y),r.direction⟩ := by
    change (⟨r.origin,r.direction⟩ : Ray)=_
    rw [z]
  rwa [←ray]

/-- A certified band rules out all choices of segment extents,
including horizontal overhangs and reflecting tips. -/
theorem escape_of_certified_band {ms : Fin 4 → Mirror} {p q K x y : ℝ}
    (geo : Layout ms p q 1 K) (pNeg : p<0) (qPos : 0<q) (qHi : q≤1) (wide : 1+p*q≤0)
    (coverage : K≤2 ∨ x+p*(1-y)≤p/3+11/24)
    (source : sources.contains x y) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    {lo hi : ℚ} {pairs : ℕ} (certified : Band lo hi pairs)
    (pLo : (lo:ℝ)≤p) (pHi : p≤hi) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trap
  have b := source
  norm_num [sources,Box.contains] at b
  have yPos : 0<y := (by norm_num : (0:ℝ)<13/20).trans_le b.2.2.1
  have yBelow : y<1 := b.2.2.2.trans_lt (by norm_num)
  have left : p*y<x := (mul_neg_of_neg_of_pos pNeg yPos).trans
    ((by norm_num : (0:ℝ)<1/5).trans_le b.1)
  obtain ⟨leftCorner,leftAim,rightAim⟩ := ObtuseApexAllSpans.corners_of_trap
    geo pNeg qPos yPos yBelow wide left right trap
  have atLeft : (p,1)∈(ms 0).closedSegment := by simpa using leftCorner
  have span := near_interval geo.near pNeg qPos geo.heights coverage source left right leftAim rightAim
  have configuration : SpanConfiguration ms p q K cornerNearSpan := by
    refine ⟨geo,pNeg,qPos,left_interval apex atLeft,?_,?_,?_⟩
    · norm_num [cornerNearSpan,Expr.eval,Expr.eval_div]
      linarith only [pNeg]
    · simpa [cornerNearSpan,Expr.eval] using qPos
    · simpa [cornerNearSpan,Expr.eval,Expr.eval_div] using span
  obtain ⟨interval,tilt,checked⟩ := certified.use pLo pHi
  exact trap (escape_of_test configuration qHi source right tilt checked)

#print axioms escape_of_certified_band

end OMA.S_mo_286155.AdaptiveApex
