import ParametricApexCheck
import FixedApexIntervals

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic ParametricApexChart
open ObtuseApexChart (Wall)

def positive (r : DyadicRange) : Bool := decide (0<r.lo)
def nonzero (r : DyadicRange) : Bool := decide (0<r.lo ∨ r.hi<0)
def sub (a b : DyadicRange) : DyadicRange := a.add b.neg
def divide (a b : DyadicRange) : Option DyadicRange := (b.inv).map (a.mul)

theorem positive_sound {r : DyadicRange} {x : ℝ} (bound : r.holds x) (test : positive r=true) :
    0<x := by
  have lo : 0<r.lo := of_decide_eq_true test
  exact (val_pos lo).trans_le bound.1

theorem nonzero_sound {r : DyadicRange} {x : ℝ} (bound : r.holds x) (test : nonzero r=true) :
    x≠0 := by
  have signs : 0<r.lo ∨ r.hi<0 := of_decide_eq_true test
  rcases signs with lo | hi
  · exact ne_of_gt ((val_pos lo).trans_le bound.1)
  · exact ne_of_lt (bound.2.trans_lt (val_neg hi))

theorem lit_sound (r : ℚ) : (DyadicRange.lit r).holds r := DyadicRange.lit_holds r

theorem sub_sound {a b : DyadicRange} {x y : ℝ} (hx : a.holds x) (hy : b.holds y) :
    (sub a b).holds (x-y) := by
  simpa only [sub,sub_eq_add_neg] using DyadicRange.add_holds hx (DyadicRange.neg_holds hy)

theorem divide_sound {a b out : DyadicRange} {x y : ℝ}
    (hx : a.holds x) (hy : b.holds y) (found : divide a b=some out) :
    out.holds (x/y) ∧ y≠0 := by
  cases hc : b.inv with
  | none => simp [divide,hc] at found
  | some reciprocal =>
    have same : a.mul reciprocal=out := by simpa [divide,hc] using found
    subst out
    have test : nonzero b=true := by
      by_contra no
      have noSide : ¬(0<b.lo ∨ b.hi<0) := fun h => no (decide_eq_true h)
      simp [DyadicRange.inv,(not_or.mp noSide).1,(not_or.mp noSide).2] at hc
    exact ⟨DyadicRange.mul_holds hx (DyadicRange.inv_holds hy hc),nonzero_sound hy test⟩

abbrev PointRange := DyadicRange × DyadicRange

def pointBound (r : PointRange) (z : Point) : Prop := r.1.holds z.1 ∧ r.2.holds z.2

def left (c r : PointRange) : PointRange :=
  ⟨(c.1.mul r.1).add (c.2.mul r.2),sub (c.2.mul r.1) (c.1.mul r.2)⟩

def near (r : PointRange) : PointRange := ⟨r.1,sub (DyadicRange.lit 2) r.2⟩

def coefficients (p : DyadicRange) : Option PointRange := do
  let sq := p.mul p
  let denom := sq.add (.lit 1)
  let a ← divide (sub sq (.lit 1)) denom
  let b ← divide ((DyadicRange.lit 2).mul p) denom
  return (a,b)

theorem coefficients_sound {p : ℝ} {r : DyadicRange} {c : PointRange}
    (input : r.holds p) (found : coefficients r=some c) :
    pointBound c (aCoeff.eval p,bCoeff.eval p) := by
  have sqBound := DyadicRange.mul_holds input input
  have denomBound := DyadicRange.add_holds sqBound (lit_sound 1)
  cases ha : divide (sub (r.mul r) (.lit 1)) ((r.mul r).add (.lit 1)) with
  | none => simp [coefficients,ha] at found
  | some a =>
    cases hb : divide ((DyadicRange.lit 2).mul r) ((r.mul r).add (.lit 1)) with
    | none => simp [coefficients,ha,hb] at found
    | some b =>
      obtain rfl : (a,b)=c := by simpa [coefficients,ha,hb] using found
      have aBound := (divide_sound (sub_sound sqBound (lit_sound 1)) denomBound ha).1
      have bBound := (divide_sound (DyadicRange.mul_holds (lit_sound 2) input) denomBound hb).1
      exact ⟨by simpa [aCoeff,Expr.eval_sub,Expr.eval_div,Expr.eval] using aBound,
        by simpa [bCoeff,Expr.eval_div,Expr.eval] using bBound⟩

theorem left_sound {c r : PointRange} {a b : ℝ} {z : Point}
    (matrix : pointBound c (a,b)) (point : pointBound r z) :
    pointBound (left c r) (a*z.1+b*z.2,b*z.1-a*z.2) :=
  ⟨DyadicRange.add_holds (DyadicRange.mul_holds matrix.1 point.1) (DyadicRange.mul_holds matrix.2 point.2),
    sub_sound (DyadicRange.mul_holds matrix.2 point.1) (DyadicRange.mul_holds matrix.1 point.2)⟩

theorem near_sound {r : PointRange} {z : Point} (point : pointBound r z) :
    pointBound (near r) (z.1,2-z.2) :=
  ⟨point.1,by simpa [near] using sub_sound (lit_sound 2) point.2⟩

theorem left_target_sound {c r : PointRange} {p : ℝ} {target : Target}
    (matrix : pointBound c (aCoeff.eval p,bCoeff.eval p))
    (point : pointBound r (targetValue target p)) :
    pointBound (left c r) (targetValue (reflectTarget .left target) p) := by
  simpa [targetValue,reflectTarget,Expr.eval_sub,Expr.eval] using left_sound matrix point

theorem near_target_sound {r : PointRange} {p : ℝ} {target : Target}
    (point : pointBound r (targetValue target p)) :
    pointBound (near r) (targetValue (reflectTarget .near target) p) := by
  simpa [targetValue,reflectTarget,Expr.eval_sub,Expr.eval] using near_sound point

theorem left_origin_sound {c r : PointRange} {p x y : ℝ} {f : Chart} {target : Target}
    (matrix : pointBound c (aCoeff.eval p,bCoeff.eval p))
    (point : pointBound r (f.origin p x y)) :
    pointBound (left c r) ((f.bounce .left target).origin p x y) := by
  simpa only [Chart.origin,Chart.bounce,Aff.value_add,Aff.value_scale,Aff.value_sub]
    using left_sound matrix point

theorem near_origin_sound {r : PointRange} {p x y : ℝ} {f : Chart} {target : Target}
    (point : pointBound r (f.origin p x y)) :
    pointBound (near r) ((f.bounce .near target).origin p x y) := by
  simpa [Chart.origin,Chart.bounce,Expr.eval] using near_sound point

/-- The head is the current unfolded aim. The remaining aims are stored
    in the order in which the route will use them. -/
def targets (c : PointRange) : ℕ → PointRange × List PointRange
  | 0 => ((.lit 0,.lit 0),[])
  | n+1 =>
    let tail := targets c n
    (left c (near tail.1), tail.1::tail.2)

theorem target_sound {c : PointRange} {p : ℝ}
    (matrix : pointBound c (aCoeff.eval p,bCoeff.eval p)) (n : ℕ) :
    pointBound (targets c n).1 (targetValue (aim n) p) := by
  induction n with
  | zero => exact ⟨by simpa [targets,aim,targetValue,Expr.eval] using lit_sound 0,
      by simpa [targets,aim,targetValue,Expr.eval] using lit_sound 0⟩
  | succ n ih =>
    exact left_target_sound matrix (near_target_sound ih)

end OMA.S_mo_286155.FixedApex
