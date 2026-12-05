import OrientedApexCorners

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic ParametricApexChart
open ObtuseApexChart (Wall)
open MirrorAffineBounds (Box)
open ObtuseWedgePhase

/-- Enclose the rotation coefficients without dividing two expressions
that both contain the same squared slope. -/
def tightCoefficients (r : DyadicRange) : Option PointRange := do
  let correction ← divide (.lit 2) ((r.mul r).add (.lit 1))
  let reciprocal ← divide (.lit 1) r
  let sine ← divide (.lit 2) (r.add reciprocal)
  return (sub (.lit 1) correction,sine)

theorem tight_coefficients_sound {p : ℝ} {r : DyadicRange} {c : PointRange}
    (input : r.holds p) (found : tightCoefficients r = some c) :
    pointBound c (aCoeff.eval p,bCoeff.eval p) := by
  cases ha : divide (.lit 2) ((r.mul r).add (.lit 1)) with
  | none => simp [tightCoefficients,ha] at found
  | some correction =>
    cases hi : divide (.lit 1) r with
    | none => simp [tightCoefficients,ha,hi] at found
    | some reciprocal =>
      cases hb : divide (.lit 2) (r.add reciprocal) with
      | none => simp [tightCoefficients,ha,hi,hb] at found
      | some sine =>
        obtain rfl : (sub (.lit 1) correction,sine) = c := by
          simpa [tightCoefficients,ha,hi,hb] using found
        have ac := divide_sound (lit_sound 2)
          (DyadicRange.add_holds (DyadicRange.mul_holds input input) (lit_sound 1)) ha
        have ic := divide_sound (lit_sound 1) input hi
        have bc := divide_sound (lit_sound 2) (DyadicRange.add_holds input ic.1) hb
        have den : p*p+1 ≠ 0 := by nlinarith [sq_nonneg p]
        have ae : aCoeff.eval p = 1-2/(p*p+1) := by
          norm_num [aCoeff,Expr.eval]
          field_simp [den]
          ring
        have be : bCoeff.eval p = 2/(p+1/p) := by
          norm_num [bCoeff,Expr.eval]
          have hn : p+1/p ≠ 0 := by simpa using bc.2
          field_simp [den,ic.2,hn]
        rw [ae,be]
        exact ⟨by simpa using sub_sound (lit_sound 1) ac.1, by simpa using bc.1⟩

noncomputable def rotate (c z : Point) : Point :=
  (c.1*z.1-c.2*z.2,c.2*z.1+c.1*z.2)

noncomputable def pivot (p : ℝ) (c z : Point) : Point :=
  let u := rotate c (z.1-p,z.2-1)
  (p+u.1,1+u.2)

theorem pivot_comp (p : ℝ) (c d z : Point) :
    pivot p c (pivot p d z) = pivot p (rotate c d) z := by
  apply Prod.ext <;> simp [pivot,rotate] <;> ring

theorem pivot_identity (p : ℝ) (z : Point) :
    pivot p (1,0) z = z := by
  apply Prod.ext <;> simp [pivot,rotate]

private theorem coeff_at_center (p : ℝ) :
    aCoeff.eval p*p+bCoeff.eval p=p ∧ bCoeff.eval p*p-aCoeff.eval p=1 := by
  have den : p*p+1 ≠ 0 := by nlinarith [sq_nonneg p]
  constructor <;> norm_num [aCoeff,bCoeff,Expr.eval] <;> field_simp [den] <;> ring

theorem origin_pair_pivot (f : Chart) (t u : Target) (p x y : ℝ) :
    ((f.bounce .left t).bounce .near u).origin p x y =
      pivot p (aCoeff.eval p,-bCoeff.eval p) (f.origin p x y) := by
  obtain ⟨h,k⟩ := coeff_at_center p
  apply Prod.ext <;> simp [Chart.bounce,Chart.origin,pivot,rotate,Expr.eval]
  · linarith only [h]
  · linarith only [k]

theorem target_pair_pivot (t : Target) (p : ℝ) :
    targetValue (reflectTarget .left (reflectTarget .near t)) p =
      pivot p (aCoeff.eval p,bCoeff.eval p) (targetValue t p) := by
  obtain ⟨h,k⟩ := coeff_at_center p
  apply Prod.ext <;> simp [targetValue,reflectTarget,pivot,rotate,Expr.eval]
  · linarith only [h]
  · linarith only [k]

def rotateRange (c z : PointRange) : PointRange :=
  (sub (c.1.mul z.1) (c.2.mul z.2),(c.2.mul z.1).add (c.1.mul z.2))

theorem rotate_range_sound {c z : PointRange} {C Z : Point}
    (hc : pointBound c C) (hz : pointBound z Z) :
    pointBound (rotateRange c z) (rotate C Z) :=
  ⟨sub_sound (DyadicRange.mul_holds hc.1 hz.1) (DyadicRange.mul_holds hc.2 hz.2),
    DyadicRange.add_holds (DyadicRange.mul_holds hc.2 hz.1) (DyadicRange.mul_holds hc.1 hz.2)⟩

def pivotRange (p : DyadicRange) (c z : PointRange) : PointRange :=
  let u := rotateRange c (sub z.1 p,sub z.2 (.lit 1))
  (p.add u.1,(DyadicRange.lit 1).add u.2)

theorem pivot_range_sound {r : DyadicRange} {p : ℝ} {c z : PointRange} {C Z : Point}
    (hp : r.holds p) (hc : pointBound c C) (hz : pointBound z Z) :
    pointBound (pivotRange r c z) (pivot p C Z) := by
  have shifted := rotate_range_sound hc (show pointBound (sub z.1 r,sub z.2 (.lit 1)) (Z.1-p,Z.2-1) from
    ⟨sub_sound hz.1 hp,by simpa using sub_sound hz.2 (lit_sound 1)⟩)
  exact ⟨DyadicRange.add_holds hp shifted.1,by simpa [pivotRange,pivot] using DyadicRange.add_holds (lit_sound 1) shifted.2⟩

noncomputable def rotationPower (c : Point) : ℕ → Point
  | 0 => (1,0)
  | n+1 => rotate c (rotationPower c n)

def rotationPowerRange (c : PointRange) : ℕ → PointRange
  | 0 => (.lit 1,.lit 0)
  | n+1 => rotateRange c (rotationPowerRange c n)

theorem rotation_power_range_sound {c : PointRange} {C : Point} (hc : pointBound c C) (n : ℕ) :
    pointBound (rotationPowerRange c n) (rotationPower C n) := by
  induction n with
  | zero =>
    change pointBound (.lit 1,.lit 0) (1,0)
    exact ⟨by simpa using lit_sound 1,by simpa using lit_sound 0⟩
  | succ n ih => exact rotate_range_sound hc ih

theorem aim_pivot (p : ℝ) (n : ℕ) :
    targetValue (aim n) p = pivot p (rotationPower (aCoeff.eval p,bCoeff.eval p) n) (0,0) := by
  induction n with
  | zero => simp [aim,targetValue,Expr.eval,rotationPower,pivot_identity]
  | succ n ih =>
    rw [aim,target_pair_pivot,ih,pivot_comp,rotationPower]

#print axioms tight_coefficients_sound
#print axioms origin_pair_pivot
#print axioms aim_pivot
#print axioms pivot_range_sound

end OMA.S_mo_286155.FixedApex
