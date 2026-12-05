import MirrorSlopeArithmetic

namespace OMA.S_mo_286155.MirrorSlopeArithmetic

open MirrorAffineBounds (Box)

/-- Affine in source position, with rational functions of the tilt
as coefficients. -/
structure Aff where
  c : Expr
  a : Expr
  b : Expr

def Aff.lit (e : Expr) : Aff := ⟨e,.lit 0,.lit 0⟩
def Aff.x : Aff := ⟨.lit 0,.lit 1,.lit 0⟩
def Aff.y : Aff := ⟨.lit 0,.lit 0,.lit 1⟩
def Aff.add (a b : Aff) : Aff := ⟨a.c.add b.c,a.a.add b.a,a.b.add b.b⟩
def Aff.scale (a : Aff) (b : Expr) : Aff := ⟨b.mul a.c,b.mul a.a,b.mul a.b⟩
def Aff.sub (a b : Aff) : Aff := a.add (b.scale (.lit (-1)))

noncomputable def Aff.value (a : Aff) (p x y : ℝ) : ℝ :=
  a.c.eval p+a.a.eval p*x+a.b.eval p*y

def Aff.atCorner (a : Aff) (x y : ℚ) : Expr :=
  (a.c.add (a.a.mul (.lit x))).add (a.b.mul (.lit y))

@[simp] theorem Aff.value_lit (e : Expr) (p x y : ℝ) : (Aff.lit e).value p x y=e.eval p := by
  simp [Aff.lit,Aff.value,Expr.eval]

@[simp] theorem Aff.value_x (p x y : ℝ) : Aff.x.value p x y=x := by
  simp [Aff.x,Aff.value,Expr.eval]

@[simp] theorem Aff.value_y (p x y : ℝ) : Aff.y.value p x y=y := by
  simp [Aff.y,Aff.value,Expr.eval]

@[simp] theorem Aff.value_add (a b : Aff) (p x y : ℝ) :
    (a.add b).value p x y=a.value p x y+b.value p x y := by
  simp only [Aff.value,Aff.add,Expr.eval]
  ring

@[simp] theorem Aff.value_scale (a : Aff) (b : Expr) (p x y : ℝ) :
    (a.scale b).value p x y=b.eval p*a.value p x y := by
  simp only [Aff.value,Aff.scale,Expr.eval]
  ring

@[simp] theorem Aff.value_sub (a b : Aff) (p x y : ℝ) :
    (a.sub b).value p x y=a.value p x y-b.value p x y := by
  simp [Aff.sub,Expr.eval,sub_eq_add_neg]

def Aff.positive (a : Aff) (s : Range) (box : Box) : Bool :=
  box.corners.all (fun (x,y) => (a.atCorner x y).positive s)

theorem Aff.positive_of_corners {a : Aff} {box : Box} {p x y : ℝ}
    (checked : ∀ z∈box.corners, 0<a.value p z.1 z.2)
    (point : box.contains x y) : 0<a.value p x y := by
  rcases point with ⟨xl,xu,yl,yu⟩
  let xEnd := if 0≤a.a.eval p then box.xmin else box.xmax
  let yEnd := if 0≤a.b.eval p then box.ymin else box.ymax
  have mem : (xEnd,yEnd)∈box.corners := by
    dsimp [xEnd,yEnd]
    split <;> split <;> simp [Box.corners]
  have corner := checked (xEnd,yEnd) mem
  have xc : a.a.eval p*(xEnd:ℝ)≤a.a.eval p*x := by
    dsimp [xEnd]
    split
    · exact mul_le_mul_of_nonneg_left xl (by assumption)
    · rename_i neg
      exact mul_le_mul_of_nonpos_left xu (le_of_not_ge neg)
  have yc : a.b.eval p*(yEnd:ℝ)≤a.b.eval p*y := by
    dsimp [yEnd]
    split
    · exact mul_le_mul_of_nonneg_left yl (by assumption)
    · rename_i neg
      exact mul_le_mul_of_nonpos_left yu (le_of_not_ge neg)
  change 0<a.c.eval p+a.a.eval p*(xEnd:ℝ)+a.b.eval p*(yEnd:ℝ) at corner
  change 0<a.c.eval p+a.a.eval p*x+a.b.eval p*y
  linarith only [corner,xc,yc]

theorem Aff.positive_real {a : Aff} {s : Range} {box : Box}
    (checked : a.positive s box=true) {p x y : ℝ} (tilt : s.holds p)
    (point : box.contains x y) : 0<a.value p x y := by
  apply Aff.positive_of_corners _ point
  intro z member
  exact Expr.positive_real tilt ((List.all_eq_true.mp checked) z member)

end OMA.S_mo_286155.MirrorSlopeArithmetic
