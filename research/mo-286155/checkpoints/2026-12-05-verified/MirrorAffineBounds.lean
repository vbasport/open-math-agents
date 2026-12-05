import MirrorProjectionBounds

namespace OMA.S_mo_286155.MirrorAffineBounds

/-- Coefficients of an affine function of two real coordinates. -/
structure Affine where
  constant : ℚ
  xCoeff : ℚ
  yCoeff : ℚ

def Affine.lit (a : ℚ) : Affine := ⟨a,0,0⟩
def Affine.x : Affine := ⟨0,1,0⟩
def Affine.y : Affine := ⟨0,0,1⟩
def Affine.add (a b : Affine) : Affine :=
  ⟨a.constant+b.constant,a.xCoeff+b.xCoeff,a.yCoeff+b.yCoeff⟩
def Affine.scale (r : ℚ) (a : Affine) : Affine :=
  ⟨r*a.constant,r*a.xCoeff,r*a.yCoeff⟩
def Affine.sub (a b : Affine) : Affine := a.add (b.scale (-1))

def Affine.eval (a : Affine) (x y : ℚ) : ℚ :=
  a.constant+a.xCoeff*x+a.yCoeff*y

noncomputable def Affine.value (a : Affine) (x y : ℝ) : ℝ :=
  a.constant+(a.xCoeff:ℝ)*x+(a.yCoeff:ℝ)*y

@[simp] theorem Affine.value_lit (a : ℚ) (x y : ℝ) : (lit a).value x y=a := by simp [lit,value]
@[simp] theorem Affine.value_x (x y : ℝ) : Affine.x.value x y=x := by simp [Affine.x,value]
@[simp] theorem Affine.value_y (x y : ℝ) : Affine.y.value x y=y := by simp [Affine.y,value]

@[simp] theorem Affine.value_add (a b : Affine) (x y : ℝ) :
    (a.add b).value x y=a.value x y+b.value x y := by
  simp only [add,value,Rat.cast_add]
  ring

@[simp] theorem Affine.value_scale (r : ℚ) (a : Affine) (x y : ℝ) :
    (a.scale r).value x y=r*a.value x y := by
  simp only [scale,value,Rat.cast_mul]
  ring

@[simp] theorem Affine.value_sub (a b : Affine) (x y : ℝ) :
    (a.sub b).value x y=a.value x y-b.value x y := by
  simp [sub,sub_eq_add_neg]

theorem Affine.cast_eval (a : Affine) (x y : ℚ) :
    (a.eval x y:ℝ)=a.value x y := by simp [eval,value]

structure Box where
  xmin : ℚ
  xmax : ℚ
  ymin : ℚ
  ymax : ℚ

def Box.corners (b : Box) : List (ℚ × ℚ) :=
  [(b.xmin,b.ymin),(b.xmin,b.ymax),(b.xmax,b.ymin),(b.xmax,b.ymax)]

def Box.contains (b : Box) (x y : ℝ) : Prop :=
  (b.xmin:ℝ)≤x ∧ x≤b.xmax ∧ (b.ymin:ℝ)≤y ∧ y≤b.ymax

theorem corner_le (b : Box) (a : Affine) {x y : ℝ} (point : b.contains x y) :
    ∃ z∈b.corners, a.value z.1 z.2≤a.value x y := by
  rcases point with ⟨xlo,xhi,ylo,yhi⟩
  by_cases xc : 0≤(a.xCoeff:ℝ)
  · by_cases yc : 0≤(a.yCoeff:ℝ)
    · refine ⟨(b.xmin,b.ymin),by simp [Box.corners],?_⟩
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left xlo xc) _)
        (mul_le_mul_of_nonneg_left ylo yc)
    · refine ⟨(b.xmin,b.ymax),by simp [Box.corners],?_⟩
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left xlo xc) _)
        (mul_le_mul_of_nonpos_left yhi (le_of_not_ge yc))
  · by_cases yc : 0≤(a.yCoeff:ℝ)
    · refine ⟨(b.xmax,b.ymin),by simp [Box.corners],?_⟩
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonpos_left xhi (le_of_not_ge xc)) _)
        (mul_le_mul_of_nonneg_left ylo yc)
    · refine ⟨(b.xmax,b.ymax),by simp [Box.corners],?_⟩
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonpos_left xhi (le_of_not_ge xc)) _)
        (mul_le_mul_of_nonpos_left yhi (le_of_not_ge yc))

def Box.positive (b : Box) (a : Affine) : Bool :=
  b.corners.all (fun (x,y) => decide (0<a.eval x y))

def Box.nonnegative (b : Box) (a : Affine) : Bool :=
  b.corners.all (fun (x,y) => decide (0≤a.eval x y))

theorem Box.positive_real {b : Box} {a : Affine} (checked : b.positive a=true)
    {x y : ℝ} (point : b.contains x y) : 0<a.value x y := by
  obtain ⟨z,mem,le⟩ := corner_le b a point
  have positive : 0<a.eval z.1 z.2 :=
    of_decide_eq_true ((List.all_eq_true.mp checked) z mem)
  have castPos : 0<(a.eval z.1 z.2:ℝ) := by exact_mod_cast positive
  rw [a.cast_eval] at castPos
  exact castPos.trans_le le

theorem Box.nonnegative_real {b : Box} {a : Affine} (checked : b.nonnegative a=true)
    {x y : ℝ} (point : b.contains x y) : 0≤a.value x y := by
  obtain ⟨z,mem,le⟩ := corner_le b a point
  have nonnegative : 0≤a.eval z.1 z.2 :=
    of_decide_eq_true ((List.all_eq_true.mp checked) z mem)
  have castNonneg : 0≤(a.eval z.1 z.2:ℝ) := by exact_mod_cast nonnegative
  rw [a.cast_eval] at castNonneg
  exact castNonneg.trans le

#print axioms Box.positive_real

end OMA.S_mo_286155.MirrorAffineBounds
