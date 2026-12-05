import MirrorAffineBounds

namespace OMA.S_mo_286155.MirrorSlopeArithmetic

structure Range where
  lo : ℚ
  hi : ℚ

def Range.holds (r : Range) (x : ℝ) : Prop := (r.lo:ℝ)≤x ∧ x≤r.hi

def Range.lit (q : ℚ) : Range := ⟨q,q⟩
def Range.add (a b : Range) : Range := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Range.neg (a : Range) : Range := ⟨-a.hi,-a.lo⟩
def Range.mul (a b : Range) : Range :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
    max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def Range.inv (a : Range) : Option Range :=
  if 0<a.lo ∨ a.hi<0 then some ⟨1/a.hi,1/a.lo⟩ else none

theorem Range.add_holds {a b : Range} {x y : ℝ} (xIn : a.holds x) (yIn : b.holds y) :
    (a.add b).holds (x+y) := by
  simpa only [Range.holds,Range.add,Rat.cast_add] using
    And.intro (add_le_add xIn.1 yIn.1) (add_le_add xIn.2 yIn.2)

theorem Range.neg_holds {a : Range} {x : ℝ} (inside : a.holds x) : a.neg.holds (-x) := by
  simpa only [Range.holds,Range.neg,Rat.cast_neg] using
    And.intro (neg_le_neg inside.2) (neg_le_neg inside.1)

private theorem product_bounds {a b c : ℝ} (x : ℝ) (lo : a≤b) (hi : b≤c) :
    min (x*a) (x*c)≤x*b ∧ x*b≤max (x*a) (x*c) := by
  by_cases sign : 0≤x
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo sign),
      (mul_le_mul_of_nonneg_left hi sign).trans (le_max_right _ _)⟩
  · have neg := le_of_not_ge sign
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi neg),
      (mul_le_mul_of_nonpos_left lo neg).trans (le_max_left _ _)⟩

theorem Range.mul_holds {a b : Range} {x y : ℝ} (xIn : a.holds x) (yIn : b.holds y) :
    (a.mul b).holds (x*y) := by
  have lo := product_bounds (a.lo:ℝ) yIn.1 yIn.2
  have hi := product_bounds (a.hi:ℝ) yIn.1 yIn.2
  have mid := product_bounds y xIn.1 xIn.2
  rw [mul_comm y (a.lo:ℝ),mul_comm y x,mul_comm y (a.hi:ℝ)] at mid
  simp only [Range.mul,Range.holds,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  exact ⟨(le_min ((min_le_left _ _).trans lo.1) ((min_le_right _ _).trans hi.1)).trans mid.1,
    mid.2.trans (max_le (lo.2.trans (le_max_left _ _)) (hi.2.trans (le_max_right _ _)))⟩

theorem Range.inv_holds {a b : Range} {x : ℝ} (inside : a.holds x) (out : a.inv=some b) :
    b.holds x⁻¹ := by
  by_cases sign : 0<a.lo ∨ a.hi<0
  · obtain rfl : ⟨1/a.hi,1/a.lo⟩=b := by simpa [Range.inv,sign] using out
    simp only [Range.holds,one_div,Rat.cast_inv]
    rcases sign with pos | neg
    · have ale : 0<(a.lo:ℝ) := by exact_mod_cast pos
      have xPos := ale.trans_le inside.1
      exact ⟨(inv_le_inv₀ (xPos.trans_le inside.2) xPos).mpr inside.2,
        (inv_le_inv₀ xPos ale).mpr inside.1⟩
    · have ahi : (a.hi:ℝ)<0 := by exact_mod_cast neg
      have xNeg := inside.2.trans_lt ahi
      exact ⟨(inv_le_inv_of_neg ahi xNeg).mpr inside.2,
        (inv_le_inv_of_neg xNeg (inside.1.trans_lt xNeg)).mpr inside.1⟩
  · simp [Range.inv,sign] at out

/-- Rational operations in the variable left slope. -/
inductive Expr where
  | lit (c : ℚ)
  | slope
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)

noncomputable def Expr.eval : Expr → ℝ → ℝ
  | .lit q, _ => q
  | .slope, p => p
  | .add a b, p => a.eval p+b.eval p
  | .neg a, p => -(a.eval p)
  | .mul a b, p => a.eval p*b.eval p
  | .inv a, p => (a.eval p)⁻¹

def Expr.sub (a b : Expr) : Expr := a.add b.neg
def Expr.div (a b : Expr) : Expr := a.mul b.inv

@[simp] theorem Expr.eval_sub (a b : Expr) (p : ℝ) :
    (a.sub b).eval p=a.eval p-b.eval p := rfl
@[simp] theorem Expr.eval_div (a b : Expr) (p : ℝ) :
    (a.div b).eval p=a.eval p/b.eval p := rfl

def Expr.bounds (s : Range) : Expr → Option Range
  | .lit q => some (Range.lit q)
  | .slope => some s
  | .add a b => do return (←a.bounds s).add (←b.bounds s)
  | .neg a => do return (←a.bounds s).neg
  | .mul a b => do return (←a.bounds s).mul (←b.bounds s)
  | .inv a => do (←a.bounds s).inv

theorem Expr.bounds_holds {s : Range} {e : Expr} {p : ℝ} {r : Range}
    (input : s.holds p) (checked : e.bounds s=some r) : r.holds (e.eval p) := by
  induction e generalizing r with
  | lit q =>
    have same : Range.lit q=r := by simpa [Expr.bounds] using checked
    subst r
    exact ⟨le_rfl,le_rfl⟩
  | slope =>
    have same : s=r := by simpa [Expr.bounds] using checked
    subst r
    exact input
  | add a b ihA ihB =>
    cases ha : a.bounds s with
    | none => simp [Expr.bounds,ha] at checked
    | some aOut =>
      cases hb : b.bounds s with
      | none => simp [Expr.bounds,ha,hb] at checked
      | some bOut =>
        have same : aOut.add bOut=r := by simpa [Expr.bounds,ha,hb] using checked
        subst r
        exact Range.add_holds (ihA ha) (ihB hb)
  | neg a ih =>
    cases ha : a.bounds s with
    | none => simp [Expr.bounds,ha] at checked
    | some aOut =>
      have same : aOut.neg=r := by simpa [Expr.bounds,ha] using checked
      subst r
      exact Range.neg_holds (ih ha)
  | mul a b ihA ihB =>
    cases ha : a.bounds s with
    | none => simp [Expr.bounds,ha] at checked
    | some aOut =>
      cases hb : b.bounds s with
      | none => simp [Expr.bounds,ha,hb] at checked
      | some bOut =>
        have same : aOut.mul bOut=r := by simpa [Expr.bounds,ha,hb] using checked
        subst r
        exact Range.mul_holds (ihA ha) (ihB hb)
  | inv a ih =>
    cases ha : a.bounds s with
    | none => simp [Expr.bounds,ha] at checked
    | some aOut =>
      exact Range.inv_holds (ih ha) (by simpa [Expr.bounds,ha] using checked)

def Expr.positive (e : Expr) (s : Range) : Bool :=
  (e.bounds s).any (fun r => decide (0<r.lo))

def Expr.nonzero (e : Expr) (s : Range) : Bool :=
  (e.bounds s).any (fun r => decide (0<r.lo ∨ r.hi<0))

theorem Expr.positive_real {s : Range} {e : Expr} {p : ℝ}
    (input : s.holds p) (checked : e.positive s=true) : 0<e.eval p := by
  cases found : e.bounds s with
  | none => simp [Expr.positive,found] at checked
  | some bound =>
    have lo : 0<bound.lo := by simpa [Expr.positive,found] using checked
    have pos : 0<(bound.lo:ℝ) := by exact_mod_cast lo
    exact pos.trans_le (e.bounds_holds input found).1

theorem Expr.nonzero_real {s : Range} {e : Expr} {p : ℝ}
    (input : s.holds p) (checked : e.nonzero s=true) : e.eval p≠0 := by
  cases found : e.bounds s with
  | none => simp [Expr.nonzero,found] at checked
  | some bound =>
    have h : 0<bound.lo ∨ bound.hi<0 := by simpa [Expr.nonzero,found] using checked
    rcases h with pos | neg
    · have lo : 0<(bound.lo:ℝ) := by exact_mod_cast pos
      exact (lo.trans_le (e.bounds_holds input found).1).ne'
    · have hi : (bound.hi:ℝ)<0 := by exact_mod_cast neg
      exact ((e.bounds_holds input found).2.trans_lt hi).ne

#print axioms Expr.positive_real

end OMA.S_mo_286155.MirrorSlopeArithmetic
