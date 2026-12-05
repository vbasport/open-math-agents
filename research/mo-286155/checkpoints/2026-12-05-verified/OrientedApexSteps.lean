import ParametricApexCheck

namespace OMA.S_mo_286155.ParametricApexChart

open MirrorSlopeArithmetic ObtuseWedgePhase
open ObtuseApexChart (Wall time)
open MirrorInteriorLeg

private noncomputable def interiorGap (p : ℝ) (wall : Wall) (z : Point) : ℝ :=
  match wall with
  | .left => sideValue p z
  | .near => 1-z.2

/-- The target is beyond the next mirror. Clearing the positive
    denominator gives direct inequalities for the landing coordinates. -/
def OrientedStep (span : NearSpan) (f : Chart) (wall : Wall) (p x y : ℝ) : Prop :=
  let o := f.origin p x y
  let t := targetValue f.target p
  let D := interiorGap p wall o-interiorGap p wall t
  interiorGap p wall t<0 ∧
    (match wall with
    | .left =>
      let N := t.2*o.1-t.1*o.2
      0<N ∧ N<D
    | .near =>
      let N := o.1*(t.2-1)+t.1*(1-o.2)
      span.low.eval p*D<N ∧ N<span.high.eval p*D)

theorem stepRule_of_oriented {span : NearSpan} {f : Chart} {wall : Wall}
    {old : Aff} {p x y : ℝ} (checked : OrientedStep span f wall p x y) :
    StepRule span f wall old p x y := by
  intro previous inside
  let o := f.origin p x y
  let t := targetValue f.target p
  let A := interiorGap p wall o
  let B := interiorGap p wall t
  let w := old.value p x y
  let u := f.clock wall
  have bNeg : B<0 := checked.1
  have bPos : 0< -B := neg_pos.mpr bNeg
  have normPos : 0<1+w := by linarith only [previous]
  have linear (s : ℝ) : interiorGap p wall
      (advance o (f.direction p x y) s)=A+s*(B-A) := by
    cases wall <;> dsimp [A,B,o,t,interiorGap,sideValue,advance,Chart.direction,targetValue] <;> ring
  have oldPositive : 0<interiorGap p wall (f.ray p x y w).origin := by
    cases wall
    · exact inside
    · exact sub_pos.mpr inside
  have before : 0<A+w*B := by
    change 0<interiorGap p wall (advance o (f.direction p x y) (time w)) at oldPositive
    rw [linear] at oldPositive
    have h := mul_pos oldPositive normPos
    have eq : (A+time w*(B-A))*(1+w)=A+w*B := by
      dsimp [time]
      field_simp [normPos.ne']; ring
    rwa [eq] at h
  have rateNZ : (f.rate wall).eval p≠0 := by
    cases wall
    · simpa [B,t,interiorGap,sideValue,Chart.rate,targetValue,Expr.eval] using bNeg.ne
    · have nz := neg_ne_zero.mpr bNeg.ne
      simpa [B,t,interiorGap,Chart.rate,targetValue,Expr.eval] using nz
  have clock : u.value p x y=A/(-B) := by
    cases wall with
    | left =>
      have rate : (f.rate .left).eval p=B := by
        simp [B,t,interiorGap,sideValue,Chart.rate,targetValue,Expr.eval]
      simp only [u,Chart.clock,Aff.value_scale,Expr.eval_div,Expr.eval,rate]
      have num : (f.ox.sub (f.oy.scale .slope)).value p x y=A := by
        simp [A,o,Chart.origin,interiorGap,sideValue,Expr.eval]
      rw [num]
      simp only [Rat.cast_neg,Rat.cast_one,div_eq_mul_inv,neg_mul,one_mul]
      ring
    | near =>
      have rate : (f.rate .near).eval p= -B := by
        simp [B,t,interiorGap,Chart.rate,targetValue,Expr.eval]
      simp only [u,Chart.clock,Aff.value_scale,Expr.eval_div,Expr.eval,rate]
      have num : (f.oy.sub (Aff.lit (.lit 1))).value p x y= -A := by
        simp [A,o,Chart.origin,interiorGap,Expr.eval]
      rw [num]
      norm_num only [Rat.cast_neg,Rat.cast_one]
      ring
  have greater : w<u.value p x y := by
    rw [clock]
    exact (lt_div_iff₀ bPos).mpr (by nlinarith only [before])
  have clockMul : u.value p x y*(-B)=A := by rw [clock,div_mul_cancel₀ _ bPos.ne']
  have denMul : (denominator u).value p x y*(-B)=A-B := by
    simp only [denominator,Aff.value_add,Aff.value_lit,Expr.eval,Rat.cast_one,add_mul,one_mul]
    rw [clockMul]
    ring
  have nX : (f.numX u).value p x y*(-B)=o.1*(-B)+t.1*A := by
    change (f.ox.add (u.scale f.target.1)).value p x y*(-B)=_
    simp only [Aff.value_add,Aff.value_scale,add_mul,mul_assoc,clockMul,o,t,Chart.origin,targetValue]
  have nY : (f.numY u).value p x y*(-B)=o.2*(-B)+t.2*A := by
    change (f.oy.add (u.scale f.target.2)).value p x y*(-B)=_
    simp only [Aff.value_add,Aff.value_scale,add_mul,mul_assoc,clockMul,o,t,Chart.origin,targetValue]
  refine ⟨⟨rateNZ,by simpa only [Aff.value_sub,sub_pos] using greater⟩,?_⟩
  cases wall with
  | left =>
    obtain ⟨lo,hi⟩ := checked.2
    have yEq : o.2*(-B)+t.2*A=t.2*o.1-t.1*o.2 := by
      dsimp [B,A,interiorGap,sideValue]
      ring
    rw [yEq] at nY
    have yp : 0<(f.numY u).value p x y :=
      pos_of_mul_pos_left (nY.symm ▸ lo) bPos.le
    have gap : 0<((denominator u).value p x y-(f.numY u).value p x y)*(-B) := by
      rw [sub_mul,denMul,nY]
      exact sub_pos.mpr hi
    exact ⟨yp,by simpa only [Aff.value_sub] using pos_of_mul_pos_left gap bPos.le⟩
  | near =>
    obtain ⟨lo,hi⟩ := checked.2
    have xEq : o.1*(-B)+t.1*A=o.1*(t.2-1)+t.1*(1-o.2) := by
      dsimp [B,A,interiorGap]
      ring
    rw [xEq] at nX
    have loGap : 0<((f.numX u).value p x y-span.low.eval p*(denominator u).value p x y)*(-B) := by
      rw [sub_mul,nX,mul_assoc,denMul]
      exact sub_pos.mpr lo
    have hiGap : 0<(span.high.eval p*(denominator u).value p x y-(f.numX u).value p x y)*(-B) := by
      rw [sub_mul,nX,mul_assoc,denMul]
      exact sub_pos.mpr hi
    exact ⟨by simpa only [Aff.value_sub,Aff.value_scale] using pos_of_mul_pos_left loGap bPos.le,
      by simpa only [Aff.value_sub,Aff.value_scale] using pos_of_mul_pos_left hiGap bPos.le⟩

end OMA.S_mo_286155.ParametricApexChart
