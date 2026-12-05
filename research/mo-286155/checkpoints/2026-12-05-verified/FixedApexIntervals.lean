import MirrorSlopeArithmetic

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic

/-- Endpoints are integers in units of 2^-40. All divisions round
    away from the enclosed interval. -/
structure DyadicRange where
  lo : ℤ
  hi : ℤ

def grid : ℤ := 2^40
private theorem grid_pos : 0<grid := by decide
private theorem grid_real_pos : 0<(grid:ℝ) := by exact_mod_cast grid_pos

noncomputable def scaled (n : ℤ) : ℝ := (n:ℝ)/(grid:ℝ)

def DyadicRange.holds (r : DyadicRange) (x : ℝ) : Prop :=
  scaled r.lo ≤ x ∧ x ≤ scaled r.hi

def DyadicRange.lit (a : ℚ) : DyadicRange :=
  ⟨(a.num*grid)/(a.den:ℤ),-((-a.num*grid)/(a.den:ℤ))⟩

def DyadicRange.enclose (r : Range) : DyadicRange :=
  ⟨(DyadicRange.lit r.lo).lo,(DyadicRange.lit r.hi).hi⟩

def DyadicRange.add (r s : DyadicRange) : DyadicRange := ⟨r.lo+s.lo,r.hi+s.hi⟩

def DyadicRange.neg (r : DyadicRange) : DyadicRange := ⟨-r.hi,-r.lo⟩

def DyadicRange.mul (r s : DyadicRange) : DyadicRange :=
  let low := min (min (r.lo*s.lo) (r.lo*s.hi)) (min (r.hi*s.lo) (r.hi*s.hi))
  let high := max (max (r.lo*s.lo) (r.lo*s.hi)) (max (r.hi*s.lo) (r.hi*s.hi))
  ⟨low/grid,-((-high)/grid)⟩

private def reciprocal (r : DyadicRange) : DyadicRange :=
  ⟨(grid*grid)/r.hi,-((-(grid*grid))/r.lo)⟩

def DyadicRange.inv (r : DyadicRange) : Option DyadicRange :=
  if 0<r.lo then some (reciprocal r)
  else if r.hi<0 then some (reciprocal r.neg).neg
  else none

private theorem floor_le (n d : ℤ) (positive : 0<d) :
    ((n/d:ℤ):ℝ) ≤ (n:ℝ)/(d:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast positive)).mpr
  exact_mod_cast Int.ediv_mul_le n positive.ne'

private theorem le_ceil (n d : ℤ) (positive : 0<d) :
    (n:ℝ)/(d:ℝ) ≤ ((-((-n)/d):ℤ):ℝ) := by
  have bound := neg_le_neg (floor_le (-n) d positive)
  rw [Int.cast_neg,neg_div,neg_neg] at bound
  simpa only [Int.cast_neg] using bound

private theorem scaled_add (n m : ℤ) :
    scaled (n+m)=scaled n+scaled m := by simp [scaled,add_div]

private theorem scaled_neg (n : ℤ) : scaled (-n)= -scaled n := by simp [scaled,neg_div]

private theorem scaled_floor (n d : ℤ) (positive : 0<d) :
    scaled (n/d)≤((n:ℝ)/(d:ℝ))/(grid:ℝ) :=
  div_le_div_of_nonneg_right (floor_le n d positive) grid_real_pos.le

private theorem scaled_ceil (n d : ℤ) (positive : 0<d) :
    ((n:ℝ)/(d:ℝ))/(grid:ℝ)≤scaled (-((-n)/d)) :=
  div_le_div_of_nonneg_right (le_ceil n d positive) grid_real_pos.le

theorem DyadicRange.lit_holds (a : ℚ) : (lit a).holds a := by
  have denPos : 0<(a.den:ℤ) := by exact_mod_cast a.den_pos
  have ratio : (a:ℝ)=(a.num:ℝ)/(a.den:ℝ) := by
    exact_mod_cast (Rat.num_div_den a).symm
  have identity : (((a.num*grid:ℤ):ℝ)/(a.den:ℝ))/(grid:ℝ)=(a:ℝ) := by
    rw [ratio,Int.cast_mul]
    field_simp [grid_real_pos.ne',
      (show (0:ℝ)<(a.den:ℝ) by exact_mod_cast a.den_pos).ne']
  refine ⟨?_,?_⟩
  · rw [←identity]
    exact scaled_floor (a.num*grid) a.den denPos
  · rw [←identity]
    simpa only [DyadicRange.lit,neg_mul,Int.cast_natCast] using scaled_ceil (a.num*grid) a.den denPos

theorem DyadicRange.enclose_holds {r : Range} {x : ℝ} (inside : r.holds x) :
    (enclose r).holds x :=
  ⟨(lit_holds r.lo).1.trans inside.1,inside.2.trans (lit_holds r.hi).2⟩

theorem DyadicRange.add_holds {r s : DyadicRange} {x y : ℝ} (hx : r.holds x) (hy : s.holds y) :
    (r.add s).holds (x+y) := by
  exact ⟨by simpa only [add,scaled_add] using add_le_add hx.1 hy.1,
    by simpa only [add,scaled_add] using add_le_add hx.2 hy.2⟩

theorem DyadicRange.neg_holds {r : DyadicRange} {x : ℝ} (hx : r.holds x) :
    r.neg.holds (-x) := by
  exact ⟨by simpa only [neg,scaled_neg] using neg_le_neg hx.2,
    by simpa only [neg,scaled_neg] using neg_le_neg hx.1⟩

private theorem scaled_product (n m : ℤ) :
    scaled n*scaled m=((n*m:ℤ):ℝ)/((grid:ℝ)*(grid:ℝ)) := by
  simp only [scaled,Int.cast_mul,div_mul_div_comm]

private theorem product_lower {low n m : ℤ} (least : low≤n*m) :
    scaled (low/grid)≤scaled n*scaled m := by
  have up : (low:ℝ) ≤ ((n*m:ℤ):ℝ) := by exact_mod_cast least
  rw [scaled_product]
  apply (scaled_floor low grid grid_pos).trans
  simpa only [div_div] using div_le_div_of_nonneg_right up (mul_pos grid_real_pos grid_real_pos).le

private theorem product_upper {high n m : ℤ} (greatest : n*m≤high) :
    scaled n*scaled m≤scaled (-((-high)/grid)) := by
  have up : ((n*m:ℤ):ℝ) ≤ (high:ℝ) := by exact_mod_cast greatest
  rw [scaled_product]
  apply le_trans _ (scaled_ceil high grid grid_pos)
  simpa only [div_div] using div_le_div_of_nonneg_right up (mul_pos grid_real_pos grid_real_pos).le

private def decoded (r : DyadicRange) : Range :=
  ⟨(r.lo:ℚ)/(grid:ℚ),(r.hi:ℚ)/(grid:ℚ)⟩

private theorem decoded_holds {r : DyadicRange} {x : ℝ} :
    (decoded r).holds x ↔ r.holds x := by
  simp only [Range.holds,DyadicRange.holds,decoded,scaled,Rat.cast_div,Rat.cast_intCast]

theorem DyadicRange.mul_holds {r s : DyadicRange} {x y : ℝ} (hx : r.holds x) (hy : s.holds y) :
    (r.mul s).holds (x*y) := by
  have product := Range.mul_holds (decoded_holds.mpr hx) (decoded_holds.mpr hy)
  dsimp only [Range.holds,Range.mul,decoded] at product
  simp only [Rat.cast_min,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast] at product
  refine ⟨?_,?_⟩
  · apply le_trans _ product.1
    apply le_min (le_min (product_lower (by simp)) (product_lower (by simp)))
      (le_min (product_lower (by simp)) (product_lower (by simp)))
  · apply le_trans product.2
    apply max_le (max_le (product_upper (by simp)) (product_upper (by simp)))
      (max_le (product_upper (by simp)) (product_upper (by simp)))

theorem val_pos {i : ℤ} (positive : 0<i) : 0<scaled i :=
  div_pos (by exact_mod_cast positive) grid_real_pos

theorem val_neg {i : ℤ} (negative : i<0) : scaled i<0 :=
  div_neg_of_neg_of_pos (by exact_mod_cast negative) grid_real_pos

private theorem reciprocal_holds {r : DyadicRange} {x : ℝ}
    (inside : r.holds x) (low : 0<r.lo) : (reciprocal r).holds x⁻¹ := by
  have loPos := val_pos low
  have xPos := loPos.trans_le inside.1
  have hiPos := xPos.trans_le inside.2
  have hiInt : 0<r.hi := by
    by_contra! bad
    exact hiPos.not_ge (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast bad) grid_real_pos.le)
  have simplify (i : ℤ) (positive : 0<i) :
      (((grid*grid:ℤ):ℝ)/(i:ℝ))/(grid:ℝ)=(scaled i)⁻¹ := by
    simp only [scaled,Int.cast_mul]
    field_simp [grid_real_pos.ne',(show (0:ℝ)<(i:ℝ) by exact_mod_cast positive).ne']
  refine ⟨?_,?_⟩
  · have outward := scaled_floor (grid*grid) r.hi hiInt
    rw [simplify r.hi hiInt] at outward
    exact outward.trans ((inv_le_inv₀ hiPos xPos).mpr inside.2)
  · have outward := scaled_ceil (grid*grid) r.lo low
    rw [simplify r.lo low] at outward
    exact ((inv_le_inv₀ xPos loPos).mpr inside.1).trans outward

theorem DyadicRange.inv_holds {r out : DyadicRange} {x : ℝ}
    (inside : r.holds x) (found : r.inv=some out) : out.holds x⁻¹ := by
  by_cases positive : 0<r.lo
  · obtain rfl : reciprocal r=out := by simpa [inv,positive] using found
    exact reciprocal_holds inside positive
  by_cases negative : r.hi<0
  · obtain rfl : (reciprocal r.neg).neg=out := by simpa [inv,positive,negative] using found
    have positiveNeg : 0<r.neg.lo := by simp [neg,negative]
    simpa using neg_holds (reciprocal_holds (neg_holds inside) positiveNeg)
  · simp [inv,positive,negative] at found

end OMA.S_mo_286155.FixedApex
