import VerifiedReflectingExpandedHeight

namespace OMA.S_mo_286155.ReflectingPolynomialCertificate

open TrapezoidBase ObtuseWedgePhase ObtuseLowerGapMap MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseReflectingFanCapReturn
open ReflectingBranchCertificate ObtuseReflectingNearReturn ObtuseBelowTipMargin MirrorFrame

structure Linear where
  c0 : ℚ
  c1 : ℚ
  deriving DecidableEq

def Linear.const (a : ℚ) : Linear := ⟨a,0⟩
def Linear.add (a b : Linear) : Linear := ⟨a.c0+b.c0,a.c1+b.c1⟩
def Linear.scale (a : Linear) (c : ℚ) : Linear := ⟨c*a.c0,c*a.c1⟩
def Linear.sub (a b : Linear) : Linear := a.add (b.scale (-1))
def Linear.at (a : Linear) (u : ℝ) : ℝ := (a.c0:ℝ)+(a.c1:ℝ)*u

structure Quadratic where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  deriving DecidableEq

def Linear.quad (a : Linear) : Quadratic := ⟨a.c0,a.c1,0⟩
def Linear.mul (a b : Linear) : Quadratic :=
  ⟨a.c0*b.c0,a.c0*b.c1+a.c1*b.c0,a.c1*b.c1⟩
def Quadratic.add (a b : Quadratic) : Quadratic := ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2⟩
def Quadratic.scale (a : Quadratic) (c : ℚ) : Quadratic := ⟨c*a.c0,c*a.c1,c*a.c2⟩
def Quadratic.sub (a b : Quadratic) : Quadratic := a.add (b.scale (-1))
def Quadratic.at (a : Quadratic) (u : ℝ) : ℝ := (a.c0:ℝ)+(a.c1:ℝ)*u+(a.c2:ℝ)*u^2

structure Cubic where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ

def Linear.cubic (a : Linear) : Cubic := ⟨a.c0,a.c1,0,0⟩
def Quadratic.mulLinear (a : Quadratic) (b : Linear) : Cubic :=
  ⟨a.c0*b.c0,a.c0*b.c1+a.c1*b.c0,a.c1*b.c1+a.c2*b.c0,a.c2*b.c1⟩
def Cubic.sub (a b : Cubic) : Cubic := ⟨a.c0-b.c0,a.c1-b.c1,a.c2-b.c2,a.c3-b.c3⟩
def Cubic.at (a : Cubic) (u : ℝ) : ℝ :=
  (a.c0:ℝ)+(a.c1:ℝ)*u+(a.c2:ℝ)*u^2+(a.c3:ℝ)*u^3

@[simp] private theorem linear_const (a : ℚ) (u : ℝ) : (Linear.const a).at u=(a:ℝ) := by
  simp [Linear.const,Linear.at]

@[simp] private theorem linear_add (a b : Linear) (u : ℝ) :
    (a.add b).at u=a.at u+b.at u := by simp [Linear.at,Linear.add]; ring

@[simp] private theorem linear_scale (a : Linear) (c : ℚ) (u : ℝ) :
    (a.scale c).at u=(c:ℝ)*a.at u := by simp [Linear.at,Linear.scale]; ring

@[simp] private theorem linear_sub (a b : Linear) (u : ℝ) :
    (a.sub b).at u=a.at u-b.at u := by simp [Linear.sub]; ring

@[simp] private theorem linear_quad (a : Linear) (u : ℝ) :
    a.quad.at u=a.at u := by simp [Linear.quad,Quadratic.at,Linear.at]

@[simp] private theorem linear_mul (a b : Linear) (u : ℝ) :
    (a.mul b).at u=a.at u*b.at u := by simp [Linear.mul,Quadratic.at,Linear.at]; ring

@[simp] private theorem quad_add (a b : Quadratic) (u : ℝ) :
    (a.add b).at u=a.at u+b.at u := by simp [Quadratic.add,Quadratic.at]; ring

@[simp] private theorem quad_scale (a : Quadratic) (c : ℚ) (u : ℝ) :
    (a.scale c).at u=(c:ℝ)*a.at u := by simp [Quadratic.scale,Quadratic.at]; ring

@[simp] private theorem quad_sub (a b : Quadratic) (u : ℝ) :
    (a.sub b).at u=a.at u-b.at u := by simp [Quadratic.sub]; ring

@[simp] private theorem linear_cubic (a : Linear) (u : ℝ) :
    a.cubic.at u=a.at u := by simp [Linear.cubic,Cubic.at,Linear.at]

@[simp] private theorem quad_mul_linear (a : Quadratic) (b : Linear) (u : ℝ) :
    (a.mulLinear b).at u=a.at u*b.at u := by simp [Quadratic.mulLinear,Cubic.at,Quadratic.at,Linear.at]; ring

@[simp] private theorem cubic_sub (a b : Cubic) (u : ℝ) :
    (a.sub b).at u=a.at u-b.at u := by simp [Cubic.sub,Cubic.at]; ring

def Cubic.nonneg (a : Cubic) : Bool :=
  decide (0≤a.c0 ∧ 0≤a.c0+a.c1/3 ∧ 0≤a.c0+2*a.c1/3+a.c2/3 ∧
    0≤a.c0+a.c1+a.c2+a.c3)

def Cubic.pos (a : Cubic) : Bool :=
  decide (0≤a.c0 ∧ 0≤a.c0+a.c1/3 ∧ 0≤a.c0+2*a.c1/3+a.c2/3 ∧
    0<a.c0+a.c1+a.c2+a.c3)

private theorem bernstein (a : Cubic) (u : ℝ) :
    a.at u=(a.c0:ℝ)*(1-u)^3 + 3*((a.c0:ℝ)+a.c1/3)*u*(1-u)^2 +
      3*((a.c0:ℝ)+2*a.c1/3+a.c2/3)*u^2*(1-u) + ((a.c0:ℝ)+a.c1+a.c2+a.c3)*u^3 := by
  dsimp [Cubic.at]
  ring

private theorem bernstein_head (a : Cubic) (u : ℝ) (lo : 0≤u) (hi : u≤1)
    (b0 : 0≤a.c0) (b1 : 0≤a.c0+a.c1/3) (b2 : 0≤a.c0+2*a.c1/3+a.c2/3) :
    0≤(a.c0:ℝ)*(1-u)^3 + 3*((a.c0:ℝ)+a.c1/3)*u*(1-u)^2 +
      3*((a.c0:ℝ)+2*a.c1/3+a.c2/3)*u^2*(1-u) := by
  have rest : 0≤1-u := sub_nonneg.mpr hi
  have z0 : 0≤(a.c0:ℝ) := by exact_mod_cast b0
  have z1 : 0≤(a.c0:ℝ)+a.c1/3 := by exact_mod_cast b1
  have z2 : 0≤(a.c0:ℝ)+2*a.c1/3+a.c2/3 := by exact_mod_cast b2
  exact add_nonneg (add_nonneg (mul_nonneg z0 (pow_nonneg rest 3))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) z1) lo) (pow_nonneg rest 2)))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) z2) (pow_nonneg lo 2)) rest)

private theorem nonneg_at {a : Cubic} {u : ℝ} (lo : 0<u) (hi : u≤1)
    (checked : a.nonneg=true) : 0≤a.at u := by
  obtain ⟨b0,b1,b2,b3⟩ := of_decide_eq_true checked
  have last : 0≤(a.c0:ℝ)+a.c1+a.c2+a.c3 := by exact_mod_cast b3
  rw [bernstein]
  exact add_nonneg (bernstein_head a u lo.le hi b0 b1 b2) (mul_nonneg last (pow_nonneg lo.le 3))

private theorem pos_at {a : Cubic} {u : ℝ} (lo : 0<u) (hi : u≤1)
    (checked : a.pos=true) : 0<a.at u := by
  obtain ⟨b0,b1,b2,b3⟩ := of_decide_eq_true checked
  have last : 0<(a.c0:ℝ)+a.c1+a.c2+a.c3 := by exact_mod_cast b3
  rw [bernstein]
  exact add_pos_of_nonneg_of_pos (bernstein_head a u lo.le hi b0 b1 b2)
    (mul_pos last (pow_pos lo 3))

structure Quotient where
  numerator : Quadratic
  denominator : Linear

def Quotient.ofLinear (a : Linear) : Quotient := ⟨a.quad,.const 1⟩
def Quotient.scale (a : Quotient) (c : ℚ) : Quotient := ⟨a.numerator.scale c,a.denominator⟩
noncomputable def Quotient.at (a : Quotient) (u : ℝ) : ℝ := a.numerator.at u / a.denominator.at u
def Quotient.compare (a b : Quotient) : Cubic :=
  (a.numerator.mulLinear b.denominator).sub (b.numerator.mulLinear a.denominator)

def Quotient.normalize (a : Quadratic) (b : Linear) : Option Quotient :=
  if b.cubic.pos then some ⟨a,b⟩ else
  if (b.scale (-1)).cubic.pos then some ⟨a.scale (-1),b.scale (-1)⟩ else none

@[simp] private theorem quotient_linear (a : Linear) (u : ℝ) :
    (Quotient.ofLinear a).at u=a.at u := by simp [Quotient.ofLinear,Quotient.at]

@[simp] private theorem quotient_scale (a : Quotient) (c : ℚ) (u : ℝ) :
    (a.scale c).at u=(c:ℝ)*a.at u := by simp [Quotient.scale,Quotient.at,mul_div_assoc]

private theorem normalized_at {a : Quadratic} {b : Linear} {q : Quotient} {u : ℝ}
    (lo : 0<u) (hi : u≤1) (eq : Quotient.normalize a b=some q) :
    0<q.denominator.at u ∧ q.at u=a.at u/b.at u ∧ b.at u≠0 := by
  unfold Quotient.normalize at eq
  split at eq
  · rename_i pos
    obtain rfl := Option.some.inj eq
    have den := pos_at lo hi pos
    rw [linear_cubic] at den
    exact ⟨den,rfl,den.ne'⟩
  · split at eq
    · rename_i pos
      obtain rfl := Option.some.inj eq
      have den : 0<(b.scale (-1)).at u := by simpa using pos_at lo hi pos
      have neg : b.at u<0 := by simp at den; exact den
      refine ⟨den,?_,neg.ne⟩
      simp [Quotient.at,neg_div_neg_eq]
    · cases eq

private theorem compare_at {a b : Quotient} {u : ℝ}
    (aDen : 0<a.denominator.at u) (bDen : 0<b.denominator.at u) :
    (a.compare b).at u=(a.at u-b.at u)*(a.denominator.at u*b.denominator.at u) := by
  simp only [Quotient.compare,cubic_sub,quad_mul_linear,Quotient.at]
  field_simp [aDen.ne',bDen.ne']

private theorem comparison_nonneg {a b : Quotient} {u : ℝ} (lo : 0<u) (hi : u≤1)
    (aDen : 0<a.denominator.at u) (bDen : 0<b.denominator.at u)
    (checked : (a.compare b).nonneg=true) : b.at u≤a.at u := by
  have result := nonneg_at lo hi checked
  rw [compare_at aDen bDen] at result
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left result (mul_pos aDen bDen))

private theorem comparison_pos {a b : Quotient} {u : ℝ} (lo : 0<u) (hi : u≤1)
    (aDen : 0<a.denominator.at u) (bDen : 0<b.denominator.at u)
    (checked : (a.compare b).pos=true) : b.at u<a.at u := by
  have result := pos_at lo hi checked
  rw [compare_at aDen bDen] at result
  exact sub_pos.mp (pos_of_mul_pos_left result (mul_pos aDen bDen).le)

abbrev PolynomialDirection := Linear × Linear
abbrev PolynomialPoint := Quotient × Quotient

noncomputable def directionAt (v : PolynomialDirection) (u : ℝ) : Point := (v.1.at u,v.2.at u)

noncomputable def positionAt (z : PolynomialPoint) (u : ℝ) : Point := (z.1.at u,z.2.at u)

def PositiveDenominators (z : PolynomialPoint) (u : ℝ) : Prop :=
  0<z.1.denominator.at u ∧ 0<z.2.denominator.at u

noncomputable def angular (z v : Point) : ℝ := -moment z v

private theorem angular_advance (o v : Point) (t : ℝ) :
    angular (advance o v t) v=angular o v := by simp only [angular,moment_on_flight]

structure PolynomialRay where
  origin : PolynomialPoint
  direction : PolynomialDirection
  invariant : Quadratic

noncomputable def PolynomialRay.real (r : PolynomialRay) (u : ℝ) : Ray :=
  ⟨positionAt r.origin u,directionAt r.direction u⟩

def PolynomialRay.valid (r : PolynomialRay) (u : ℝ) : Prop :=
  PositiveDenominators r.origin u ∧ r.invariant.at u=angular (r.real u).origin (r.real u).direction

inductive Axis
  | east | west | up | down

def Axis.point (a : Axis) (z : PolynomialPoint) : Quotient :=
  match a with
  | .east => z.1
  | .west => z.1.scale (-1)
  | .up => z.2
  | .down => z.2.scale (-1)

def Axis.real (a : Axis) (z : Point) : ℝ :=
  match a with
  | .east => z.1
  | .west => -z.1
  | .up => z.2
  | .down => -z.2

def Axis.choose (v : PolynomialDirection) : Option Axis :=
  if v.1.cubic.pos then some .east else
  if (v.1.scale (-1)).cubic.pos then some .west else
  if v.2.cubic.pos then some .up else
  if (v.2.scale (-1)).cubic.pos then some .down else none

private theorem axis_at (a : Axis) (z : PolynomialPoint) (u : ℝ) :
    (a.point z).at u=a.real (positionAt z u) := by
  cases a <;> simp [Axis.point,Axis.real,positionAt]

private theorem axis_den {a : Axis} {z : PolynomialPoint} {u : ℝ} (den : PositiveDenominators z u) :
    0<(a.point z).denominator.at u := by
  cases a <;> first | exact den.1 | exact den.2

private theorem axis_pos {v : PolynomialDirection} {a : Axis} {u : ℝ} (lo : 0<u) (hi : u≤1)
    (chosen : Axis.choose v=some a) : 0<a.real (directionAt v u) := by
  unfold Axis.choose at chosen
  split at chosen
  · rename_i xPos
    obtain rfl := Option.some.inj chosen
    simpa [Axis.real,directionAt] using pos_at lo hi xPos
  · split at chosen
    · rename_i xNeg
      obtain rfl := Option.some.inj chosen
      simpa [Axis.real,directionAt] using pos_at lo hi xNeg
    · split at chosen
      · rename_i yPos
        obtain rfl := Option.some.inj chosen
        simpa [Axis.real,directionAt] using pos_at lo hi yPos
      · split at chosen
        · rename_i yNeg
          obtain rfl := Option.some.inj chosen
          simpa [Axis.real,directionAt] using pos_at lo hi yNeg
        · cases chosen

private theorem axis_advance (a : Axis) (o v : Point) (t : ℝ) :
    a.real (advance o v t)=a.real o+t*a.real v := by
  cases a <;> simp [Axis.real,advance] <;> ring

private theorem eq_of_axis_angular {a : Axis} {v z w : Point} (moving : 0<a.real v)
    (coordinate : a.real z=a.real w) (line : angular z v=angular w v) : z=w := by
  have solveX (nz : v.1≠0) (same : z.1=w.1) : z=w := by
    apply Prod.ext same
    apply mul_right_cancel₀ nz
    dsimp [angular,moment] at line
    rw [same] at line
    linarith only [line]
  have solveY (nz : v.2≠0) (same : z.2=w.2) : z=w := by
    refine Prod.ext (mul_right_cancel₀ nz ?_) same
    dsimp [angular,moment] at line
    rw [same] at line
    linarith only [line]
  cases a with
  | east => exact solveX moving.ne' coordinate
  | west => exact solveX (neg_pos.mp moving).ne (neg_inj.mp coordinate)
  | up => exact solveY moving.ne' coordinate
  | down => exact solveY (neg_pos.mp moving).ne (neg_inj.mp coordinate)

inductive Support
  | tilt (slope : ℚ)
  | flat (height : Linear)

def Support.rate (f : Support) (v : PolynomialDirection) : Linear :=
  match f with
  | .tilt k => v.1.sub (v.2.scale k)
  | .flat _ => v.2

noncomputable def Support.rateReal (f : Support) (v : Point) : ℝ :=
  match f with
  | .tilt k => sideValue (k:ℝ) v
  | .flat _ => v.2

def Support.coord (f : Support) (z : PolynomialPoint) : Quotient :=
  match f with
  | .tilt _ => z.2
  | .flat _ => z.1

def Support.coordReal (f : Support) (z : Point) : ℝ :=
  match f with
  | .tilt _ => z.2
  | .flat _ => z.1

noncomputable def Support.signedReal (f : Support) (u : ℝ) (z : Point) : ℝ :=
  match f with
  | .tilt k => sideValue (k:ℝ) z
  | .flat h => z.2-h.at u

def Support.fits (f : Support) (u : ℝ) (m : Mirror) : Prop :=
  match f with
  | .tilt k => side m (k:ℝ) 0
  | .flat h => base m (h.at u)

def Support.turn (f : Support) (v : PolynomialDirection) : PolynomialDirection :=
  match f with
  | .tilt k =>
    let kick := ((v.2.scale k).sub v.1).scale (2/(1+k*k))
    (v.1.add kick,v.2.sub (kick.scale k))
  | .flat _ => (v.1,v.2.scale (-1))

def Support.bounce (f : Support) (r : PolynomialRay) (z : PolynomialPoint) : PolynomialRay :=
  let m := match f with
    | .tilt _ => r.invariant.scale (-1)
    | .flat h => (r.invariant.add ((h.mul r.direction.1).scale 2)).scale (-1)
  ⟨z,f.turn r.direction,m⟩

def Support.intersection (f : Support) (r : PolynomialRay) : Option (Option PolynomialPoint) :=
  let rate := f.rate r.direction
  if rate=Linear.const 0 then some none else
  match f with
  | .tilt k => (Quotient.normalize (r.invariant.scale (-1)) rate).map (fun y => some (y.scale k,y))
  | .flat h => (Quotient.normalize ((h.mul r.direction.1).add r.invariant) rate).map
      (fun x => some (x,Quotient.ofLinear h))

private theorem rate_at (f : Support) (v : PolynomialDirection) (u : ℝ) :
    (f.rate v).at u=f.rateReal (directionAt v u) := by
  cases f <;> simp [Support.rate,Support.rateReal,directionAt,sideValue]

private theorem coord_at (f : Support) (z : PolynomialPoint) (u : ℝ) :
    (f.coord z).at u=f.coordReal (positionAt z u) := by
  cases f <;> rfl

private theorem on_support {f : Support} {u : ℝ} {m : Mirror} {z : Point}
    (line : f.fits u m) (member : z∈m.closedSegment) : f.signedReal u z=0 := by
  cases f with
  | tilt k => exact side_at_closed_point line member
  | flat h => exact sub_eq_zero.mpr (level_at_closed_point line member)

private theorem transverse_iff {f : Support} {u : ℝ} {m : Mirror} {v : Point}
    (line : f.fits u m) : m.sideRate v≠0 ↔ f.rateReal v≠0 := by
  constructor
  · intro mRate zero
    apply mRate
    cases f with
    | tilt k =>
      have eq : m.tangent.1=(k:ℝ)*m.tangent.2 := by
        have support : side m (k:ℝ) 0 := line
        dsimp [Mirror.tangent]
        rw [support.1,support.2]
        ring
      have form : m.sideRate v=m.tangent.2*sideValue (k:ℝ) v := by
        dsimp only [Mirror.sideRate,sideValue]
        rw [eq]
        ring
      rw [form,show sideValue (k:ℝ) v=0 from zero,mul_zero]
    | flat h =>
      have support : base m (h.at u) := line
      have flat : m.tangent.2=0 := by simp [Mirror.tangent,support.1,support.2]
      dsimp only [Mirror.sideRate]
      rw [flat,show v.2=0 from zero]
      ring
  · intro rate
    cases f with
    | tilt k => exact transverse_to_tilt line rate
    | flat h => exact transverse_to_horizontal line rate

private theorem turn_at {f : Support} {u : ℝ} {m : Mirror}
    (line : f.fits u m) (v : PolynomialDirection) :
    directionAt (f.turn v) u=reflected m (directionAt v u) := by
  cases f with
  | tilt k =>
    have support : side m (k:ℝ) 0 := line
    rw [show reflected m (directionAt v u)=AcuteCapRates.turn (k:ℝ) (v.1.at u) (v.2.at u) from
      AcuteCapRates.reflection support _ _]
    apply Prod.ext <;> simp only [Support.turn,directionAt,AcuteCapRates.turn,AcuteCapRates.kick,
      linear_add,linear_sub,linear_scale,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one,
      Rat.cast_mul] <;> ring
  | flat h =>
    rw [show reflected m (directionAt v u)=(v.1.at u,-v.2.at u) from reflected_base line _ _]
    apply Prod.ext <;> simp [Support.turn,directionAt]

private theorem angular_on_support {f : Support} {u : ℝ} {m : Mirror} {z v : Point}
    (line : f.fits u m) (onLine : f.signedReal u z=0) :
    angular z (reflected m v)=
      match f with
      | .tilt _ => -angular z v
      | .flat h => -angular z v-2*h.at u*v.1 := by
  cases f with
  | tilt k =>
    dsimp only [angular]
    rw [moment_after_turn line onLine]
  | flat h =>
    have flat : base m (h.at u) := line
    have eq : z.2=h.at u := sub_eq_zero.mp onLine
    rw [show reflected m v=(v.1,-v.2) from reflected_base flat _ _]
    dsimp only [angular,moment]
    rw [eq]
    ring

private theorem bounce_at {f : Support} {u t : ℝ} {m : Mirror} {r : PolynomialRay} {z : PolynomialPoint}
    (line : f.fits u m) (valid : r.valid u) (den : PositiveDenominators z u)
    (hit : ClosedContact (r.real u) m t)
    (coordinate : positionAt z u=advance (r.real u).origin (r.real u).direction t) :
    (f.bounce r z).real u=afterHit (r.real u) m t ∧ (f.bounce r z).valid u := by
  have onLine : f.signedReal u (positionAt z u)=0 := by
    rw [coordinate]
    exact on_support line hit.2.1
  have oldMoment : angular (positionAt z u) (r.real u).direction=r.invariant.at u := by
    rw [coordinate,angular_advance]
    exact valid.2.symm
  have state : (f.bounce r z).real u=afterHit (r.real u) m t := by
    change (⟨positionAt z u,directionAt (f.turn r.direction) u⟩ : Ray)=_
    rw [coordinate,turn_at line]
    rfl
  refine ⟨state,den,?_⟩
  change (f.bounce r z).invariant.at u=angular (positionAt z u) (directionAt (f.turn r.direction) u)
  change angular (positionAt z u) (directionAt r.direction u)=_ at oldMoment
  rw [turn_at line,angular_on_support line onLine,oldMoment]
  cases f with
  | tilt _ => simp [Support.bounce]
  | flat _ =>
    simp [Support.bounce,directionAt]
    ring

private theorem intersection_at {f : Support} {r : PolynomialRay} {u : ℝ}
    {result : Option PolynomialPoint} (lo : 0<u) (hi : u≤1)
    (computed : f.intersection r=some result) :
    match result with
    | none => f.rateReal (r.real u).direction=0
    | some z => PositiveDenominators z u ∧ f.signedReal u (positionAt z u)=0 ∧
        angular (positionAt z u) (r.real u).direction=r.invariant.at u ∧
        f.rateReal (r.real u).direction≠0 := by
  dsimp only [Support.intersection] at computed
  split at computed
  · rename_i eq
    obtain rfl := (Option.some.inj computed).symm
    change f.rateReal (directionAt r.direction u)=0
    rw [← rate_at,eq,linear_const]
    norm_num
  · cases f with
    | tilt k =>
      cases e : Quotient.normalize (r.invariant.scale (-1)) ((Support.tilt k).rate r.direction) with
      | none => simp [e] at computed
      | some y =>
        simp only [e,Option.map_some,Option.some.injEq] at computed
        subst result
        obtain ⟨den,value,nz⟩ := normalized_at lo hi e
        change _ ∧ _ ∧ _ ∧ (Support.tilt k).rateReal (directionAt r.direction u)≠0
        refine ⟨⟨den,den⟩,?_,?_,by rwa [← rate_at]⟩
        · simp [Support.signedReal,positionAt,sideValue]
        · change angular ((y.scale k).at u,y.at u) (directionAt r.direction u)=_
          simp only [Support.rate,linear_sub,linear_scale,quad_scale,
            Rat.cast_neg,Rat.cast_one,neg_one_mul] at value nz
          have product := (eq_div_iff nz).mp value
          simp only [angular,moment,quotient_scale,directionAt]
          nlinarith only [product]
    | flat h =>
      cases e : Quotient.normalize ((h.mul r.direction.1).add r.invariant) ((Support.flat h).rate r.direction) with
      | none => simp [e] at computed
      | some x =>
        simp only [e,Option.map_some,Option.some.injEq] at computed
        subst result
        obtain ⟨den,value,nz⟩ := normalized_at lo hi e
        change _ ∧ _ ∧ _ ∧ (Support.flat h).rateReal (directionAt r.direction u)≠0
        refine ⟨⟨den,by norm_num [Quotient.ofLinear]⟩,?_,?_,by rwa [← rate_at]⟩
        · simp [Support.signedReal,positionAt]
        · change angular (x.at u,(Quotient.ofLinear h).at u) (directionAt r.direction u)=_
          simp only [Support.rate] at value nz
          have product := (eq_div_iff nz).mp value
          simp only [quad_add,linear_mul] at product
          simp only [angular,moment,quotient_linear,directionAt]
          nlinarith only [product]

private theorem reaches_of_axis {a : Axis} {o v z : Point} (moving : 0<a.real v)
    (ahead : a.real o<a.real z) (line : angular z v=angular o v) :
    ∃ t : ℝ, 0<t ∧ z=advance o v t := by
  let t := (a.real z-a.real o)/a.real v
  refine ⟨t,div_pos (sub_pos.mpr ahead) moving,eq_of_axis_angular moving ?_ ?_⟩
  · rw [axis_advance]
    dsimp [t]
    field_simp [moving.ne']
    ring
  · rwa [angular_advance]

private theorem eq_of_support_angular {f : Support} {u : ℝ} {v z w : Point}
    (moving : f.rateReal v≠0) (hz : f.signedReal u z=0) (hw : f.signedReal u w=0)
    (eq : angular z v=angular w v) : z=w := by
  cases f with
  | tilt k =>
    change z.1-(k:ℝ)*z.2=0 at hz
    change w.1-(k:ℝ)*w.2=0 at hw
    have zx := sub_eq_zero.mp hz
    have wx := sub_eq_zero.mp hw
    change v.1-(k:ℝ)*v.2≠0 at moving
    have y : z.2=w.2 := by
      apply mul_right_cancel₀ moving
      simp only [angular,moment,zx,wx] at eq
      nlinarith only [eq]
    exact Prod.ext (zx.trans (y ▸ wx.symm)) y
  | flat h =>
    have zy : z.2=h.at u := sub_eq_zero.mp hz
    have wy : w.2=h.at u := sub_eq_zero.mp hw
    change v.2≠0 at moving
    refine Prod.ext (mul_right_cancel₀ moving ?_) (zy.trans wy.symm)
    simp only [angular,moment,zy,wy] at eq
    linarith only [eq]

structure Bounds where
  lower : Option Linear
  upper : Option Linear

def Bounds.allows (b : Bounds) (z : Quotient) : Bool :=
  b.lower.all (fun lo => !((Quotient.ofLinear lo).compare z).pos) &&
  b.upper.all (fun hi => !(z.compare (Quotient.ofLinear hi)).pos)

def Bounds.holds (b : Bounds) (u x : ℝ) : Prop :=
  (∀ lo, b.lower=some lo → lo.at u≤x) ∧ (∀ hi, b.upper=some hi → x≤hi.at u)

private theorem linear_den (a : Linear) (u : ℝ) :
    0<(Quotient.ofLinear a).denominator.at u := by
  change 0<(Linear.const 1).at u
  simp

private theorem allows_of_holds {b : Bounds} {z : Quotient} {u : ℝ}
    (lo : 0<u) (hi : u≤1) (den : 0<z.denominator.at u) (bound : b.holds u (z.at u)) :
    b.allows z=true := by
  rw [Bounds.allows,Bool.and_eq_true]
  constructor
  · cases e : b.lower with
    | none => rfl
    | some lower =>
      change (!((Quotient.ofLinear lower).compare z).pos)=true
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro check
      have impossible := comparison_pos lo hi (linear_den lower u) den check
      exact (bound.1 lower e).not_gt (by simpa using impossible)
  · cases e : b.upper with
    | none => rfl
    | some upper =>
      change (!(z.compare (Quotient.ofLinear upper)).pos)=true
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro check
      have impossible := comparison_pos lo hi den (linear_den upper u) check
      exact (bound.2 upper e).not_gt (by simpa using impossible)

structure ContactRange where
  face : Support
  possible : Bounds
  required : Option (Linear × Linear)

structure ContactRange.Fits (c : ContactRange) (u : ℝ) (m : Mirror) : Prop where
  line : c.face.fits u m
  limits : ∀ z∈m.closedSegment, c.possible.holds u (c.face.coordReal z)
  coverage : ∀ {lo hi}, c.required=some (lo,hi) → ∀ z, c.face.signedReal u z=0 →
    lo.at u≤c.face.coordReal z → c.face.coordReal z≤hi.at u → z∈m.closedSegment

structure Candidate where
  position : PolynomialPoint
  mandatory : Bool

def ContactRange.candidate (c : ContactRange) (r : PolynomialRay) (a : Axis) :
    Option (Option Candidate) :=
  match c.face.intersection r with
  | none => none
  | some none => some none
  | some (some z) =>
    if ((a.point r.origin).compare (a.point z)).nonneg || !c.possible.allows (c.face.coord z)
    then some none
    else some (some ⟨z,((a.point z).compare (a.point r.origin)).pos &&
      c.required.any (fun (lo,hi) =>
        ((c.face.coord z).compare (Quotient.ofLinear lo)).nonneg &&
        ((Quotient.ofLinear hi).compare (c.face.coord z)).nonneg)⟩)

private theorem coord_den {f : Support} {z : PolynomialPoint} {u : ℝ}
    (den : PositiveDenominators z u) : 0<(f.coord z).denominator.at u := by
  cases f <;> first | exact den.1 | exact den.2

private theorem candidate_of_hit {c : ContactRange} {m : Mirror} {r : PolynomialRay}
    {a : Axis} {u t : ℝ} {result : Option Candidate} (lo : 0<u) (hi : u≤1)
    (valid : r.valid u) (chosen : Axis.choose r.direction=some a)
    (fits : c.Fits u m) (computed : c.candidate r a=some result)
    (hit : ClosedContact (r.real u) m t) :
    ∃ h, result=some h ∧ PositiveDenominators h.position u ∧
        positionAt h.position u=advance (r.real u).origin (r.real u).direction t := by
  have castMoving := axis_pos lo hi chosen
  unfold ContactRange.candidate at computed
  cases e : c.face.intersection r with
  | none => simp [e] at computed
  | some p =>
    have info := intersection_at lo hi e
    cases p with
    | none => exact False.elim (((transverse_iff fits.line).mp hit.2.2) info)
    | some z =>
      obtain ⟨den,onLine,momentEq,moving⟩ := info
      let w := advance (r.real u).origin (r.real u).direction t
      have coordinate : positionAt z u=w := by
        refine eq_of_support_angular moving onLine (on_support fits.line hit.2.1) ?_
        rw [momentEq,show angular w (r.real u).direction=r.invariant.at u from
          (angular_advance _ _ _).trans valid.2.symm]
      have ahead : (a.point r.origin).at u<(a.point z).at u := by
        rw [axis_at,axis_at,coordinate,show a.real w=_ from axis_advance _ _ _ _]
        exact lt_add_of_pos_right _ (mul_pos hit.1 castMoving)
      have forward : ((a.point r.origin).compare (a.point z)).nonneg=false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact ahead.not_ge (comparison_nonneg lo hi (axis_den valid.1) (axis_den den) h)
      have allows : c.possible.allows (c.face.coord z)=true := by
        refine allows_of_holds lo hi (coord_den den) ?_
        rw [coord_at,coordinate]
        exact fits.limits w hit.2.1
      simp [e,forward,allows] at computed
      subst result
      exact ⟨_,rfl,den,coordinate⟩

private theorem hit_of_mandatory {c : ContactRange} {m : Mirror} {r : PolynomialRay}
    {a : Axis} {u : ℝ} {h : Candidate} (lo : 0<u) (hi : u≤1)
    (valid : r.valid u) (chosen : Axis.choose r.direction=some a)
    (fits : c.Fits u m) (computed : c.candidate r a=some (some h)) (mandatory : h.mandatory=true) :
    ∃ t, ClosedContact (r.real u) m t ∧ PositiveDenominators h.position u ∧
      positionAt h.position u=advance (r.real u).origin (r.real u).direction t := by
  unfold ContactRange.candidate at computed
  cases e : c.face.intersection r with
  | none => simp [e] at computed
  | some p =>
    cases p with
    | none => simp [e] at computed
    | some z =>
      simp only [e] at computed
      split at computed
      · simp at computed
      · simp only [Option.some.injEq] at computed
        subst h
        obtain ⟨den,onLine,momentEq,transverse⟩ := intersection_at lo hi e
        change (_ && _)=true at mandatory
        simp only [Bool.and_eq_true] at mandatory
        obtain ⟨ahead,inside⟩ := mandatory
        have strict := comparison_pos lo hi (axis_den den) (axis_den valid.1) ahead
        rw [axis_at,axis_at] at strict
        obtain ⟨t,tPos,coordinate⟩ := reaches_of_axis (axis_pos lo hi chosen) strict
          (momentEq.trans valid.2)
        refine ⟨t,⟨tPos,?_,(transverse_iff fits.line).mpr transverse⟩,den,coordinate⟩
        change advance (positionAt r.origin u) (directionAt r.direction u) t ∈ m.closedSegment
        rw [← coordinate]
        cases eRange : c.required with
        | none => simp [eRange] at inside
        | some bounds =>
          obtain ⟨lower,upper⟩ := bounds
          simp only [eRange,Option.any_some,Bool.and_eq_true] at inside
          refine fits.coverage eRange _ onLine ?_ ?_
          · have low := comparison_nonneg lo hi (coord_den den) (linear_den lower u) inside.1
            simpa only [coord_at,quotient_linear] using low
          · have high := comparison_nonneg lo hi (linear_den upper u) (coord_den den) inside.2
            simpa only [coord_at,quotient_linear] using high

def earlierMandatory {n : ℕ} (ranges : Fin n → ContactRange) (r : PolynomialRay) (a : Axis)
    (z : PolynomialPoint) : Bool :=
  (List.finRange n).any fun j =>
    match (ranges j).candidate r a with
    | some (some h) => h.mandatory && ((a.point z).compare (a.point h.position)).pos
    | _ => false

def checkWith {n : ℕ} (ranges : Fin n → ContactRange) (r : PolynomialRay)
    (next : PolynomialRay → Bool) : Bool :=
  match Axis.choose r.direction with
  | none => false
  | some a =>
    (List.finRange n).all fun j =>
      match (ranges j).candidate r a with
      | none => false
      | some none => true
      | some (some h) =>
        earlierMandatory ranges r a h.position || next ((ranges j).face.bounce r h.position)

def check {n : ℕ} (ranges : Fin n → ContactRange) : ℕ → PolynomialRay → Bool
  | 0,r => checkWith ranges r (fun _ => false)
  | d+1,r => checkWith ranges r (check ranges d)

private theorem earliest_unblocked {n m : ℕ} {ranges : Fin m → ContactRange} {ms : Fin n → Mirror}
    {index : Fin m → Fin n} {r : PolynomialRay} {a : Axis} {j : Fin m} {u t : ℝ}
    {z : PolynomialPoint}
    (lo : 0<u) (hi : u≤1) (fits : ∀ i, (ranges i).Fits u (ms (index i)))
    (valid : r.valid u) (chosen : Axis.choose r.direction=some a)
    (first : ClosedFirst ms (r.real u) (index j) t) (den : PositiveDenominators z u)
    (position : positionAt z u=advance (r.real u).origin (r.real u).direction t) :
    earlierMandatory ranges r a z=false := by
  apply Bool.eq_false_iff.mpr
  intro blocked
  obtain ⟨k,_,witness⟩ := List.any_eq_true.mp blocked
  cases e : (ranges k).candidate r a with
  | none => simp [e] at witness
  | some result =>
    cases result with
    | none => simp [e] at witness
    | some h =>
      simp only [e,Bool.and_eq_true] at witness
      obtain ⟨s,hit,hDen,coordinate⟩ := hit_of_mandatory lo hi valid chosen (fits k) e witness.1
      have earlier := comparison_pos lo hi (axis_den den) (axis_den hDen) witness.2
      rw [axis_at,axis_at,position,coordinate,axis_advance,axis_advance] at earlier
      exact first.2 (index k) s (lt_of_mul_lt_mul_right (lt_of_add_lt_add_left earlier)
        (axis_pos lo hi chosen).le) hit

private theorem valid_axis_nonzero {a : Axis} {v : Point} (h : 0<a.real v) : v≠(0,0) := by
  rintro rfl
  cases a <;> norm_num [Axis.real] at h

private theorem checkWith_sound {n m : ℕ} {ranges : Fin m → ContactRange} {ms : Fin n → Mirror}
    {index : Fin m → Fin n} {r : PolynomialRay} {u : ℝ} {next : PolynomialRay → Bool}
    (lo : 0<u) (hi : u≤1) (covers : Function.Surjective index)
    (fits : ∀ i, (ranges i).Fits u (ms (index i)))
    (valid : r.valid u) (checked : checkWith ranges r next=true)
    (tail : ∀ rr, rr.valid u → next rr=true → EscapesWithReflectingTips ms (rr.real u)) :
    EscapesWithReflectingTips ms (r.real u) := by
  unfold checkWith at checked
  cases chosen : Axis.choose r.direction with
  | none => simp [chosen] at checked
  | some a =>
    simp only [chosen] at checked
    refine escape_if_every_first_continuation_escapes (valid_axis_nonzero (axis_pos lo hi chosen)) ?_
    intro i t first
    obtain ⟨j,rfl⟩ := covers i
    have branch := List.all_eq_true.mp checked j (List.mem_finRange j)
    cases e : (ranges j).candidate r a with
    | none => simp [e] at branch
    | some result =>
      obtain ⟨h,rfl,den,position⟩ := candidate_of_hit lo hi valid chosen (fits j) e first.1
      have unblocked := earliest_unblocked lo hi fits valid chosen first den position
      simp only [e,unblocked,Bool.false_or] at branch
      obtain ⟨state,good⟩ := bounce_at (fits j).line valid den first.1 position
      rw [← state]
      exact tail _ good branch

/-- Passing the rational polynomial test certifies escape at every real parameter in `(0,1]`
for every collection of closed segment mirrors consistent with the declared contact ranges. -/
theorem check_sound {n m : ℕ} {ranges : Fin m → ContactRange} {ms : Fin n → Mirror}
    {index : Fin m → Fin n} {r : PolynomialRay} {u : ℝ} {budget : ℕ}
    (lo : 0<u) (hi : u≤1) (covers : Function.Surjective index)
    (fits : ∀ i, (ranges i).Fits u (ms (index i)))
    (valid : r.valid u) (checked : check ranges budget r=true) :
    EscapesWithReflectingTips ms (r.real u) := by
  induction budget generalizing r with
  | zero =>
    exact checkWith_sound lo hi covers fits valid checked (fun _ _ impossible => by contradiction)
  | succ d ih =>
    exact checkWith_sound lo hi covers fits valid checked (fun _ good branch => ih good branch)

/-- A passing trace check certifies a nonzero launch direction. -/
theorem moving_of_check {m : ℕ} {ranges : Fin m → ContactRange} {r : PolynomialRay}
    {budget : ℕ} {u : ℝ} (lo : 0<u) (hi : u≤1)
    (checked : check ranges budget r=true) : (r.real u).direction≠(0,0) := by
  cases a : Axis.choose r.direction with
  | none =>
    cases budget <;> simp [check,checkWith,a] at checked
  | some axis => exact valid_axis_nonzero (axis_pos lo hi a)

end OMA.S_mo_286155.ReflectingPolynomialCertificate

namespace OMA.S_mo_286155.ReflectingPolynomialCertificate.SourceBox

open TrapezoidBase ObtuseWedgePhase ObtuseLowerGapMap MirrorEndpointEvents MirrorTipConventions
open ReflectingBranchCertificate MirrorFrame

/-- Coordinates in a unit source rectangle, together with reciprocal far height. -/
structure Parameter where
  u : ℝ
  x : ℝ
  y : ℝ
  uPos : 0<u
  uLe : u≤1
  xBounds : x∈Set.Icc (0:ℝ) 1
  yBounds : y∈Set.Icc (0:ℝ) 1

inductive Corner
  | sw | nw | se | ne

abbrev Corners (α : Type) := Corner → α

def all (f : Corners Bool) : Bool := (f .sw && f .nw) && (f .se && f .ne)

private theorem all_get {f : Corners Bool} (h : all f=true) (i : Corner) : f i=true := by
  simp only [all,Bool.and_eq_true] at h
  cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1
  · exact h.2.2

noncomputable def mix (v a b : ℝ) : ℝ := (1-v)*a+v*b
noncomputable def blend (p : Parameter) (f : Corners ℝ) : ℝ :=
  mix p.x (mix p.y (f .sw) (f .nw)) (mix p.y (f .se) (f .ne))

noncomputable def lin (p : Parameter) (f : Corners Linear) : ℝ := blend p (fun i => (f i).at p.u)
noncomputable def quad (p : Parameter) (f : Corners Quadratic) : ℝ := blend p (fun i => (f i).at p.u)

private theorem mix_nonneg {w a b : ℝ} (hw : w∈Set.Icc (0:ℝ) 1)
    (ha : 0≤a) (hb : 0≤b) : 0≤mix w a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) ha) (mul_nonneg hw.1 hb)

private theorem mix_pos {w a b : ℝ} (hw : w∈Set.Icc (0:ℝ) 1) (ha : 0<a) (hb : 0<b) :
    0<mix w a b := by
  rcases hw.1.eq_or_lt with h | h
  · simp [mix,← h,ha]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw.2) ha.le) (mul_pos h hb)

private theorem blend_nonneg (p : Parameter) {f : Corners ℝ} (h : ∀ i, 0≤f i) : 0≤blend p f :=
  mix_nonneg p.xBounds (mix_nonneg p.yBounds (h .sw) (h .nw))
    (mix_nonneg p.yBounds (h .se) (h .ne))

private theorem blend_pos (p : Parameter) {f : Corners ℝ} (h : ∀ i, 0<f i) : 0<blend p f :=
  mix_pos p.xBounds (mix_pos p.yBounds (h .sw) (h .nw))
    (mix_pos p.yBounds (h .se) (h .ne))

@[simp] private theorem blend_const (p : Parameter) (a : ℝ) : blend p (fun _ => a)=a := by
  simp only [blend,mix]
  ring

@[simp] private theorem blend_add (p : Parameter) (f g : Corners ℝ) :
    blend p (fun i => f i+g i)=blend p f+blend p g := by simp only [blend,mix]; ring

@[simp] private theorem blend_sub (p : Parameter) (f g : Corners ℝ) :
    blend p (fun i => f i-g i)=blend p f-blend p g := by simp only [blend,mix]; ring

@[simp] private theorem blend_mul (p : Parameter) (f : Corners ℝ) (c : ℝ) :
    blend p (fun i => c*f i)=c*blend p f := by simp only [blend,mix]; ring

@[simp] private theorem lin_const (p : Parameter) (c : ℚ) :
    lin p (fun _ => .const c)=(c:ℝ) := by simp [lin]

@[simp] private theorem lin_sub (p : Parameter) (f g : Corners Linear) :
    lin p (fun i => (f i).sub (g i))=lin p f-lin p g := by simp [lin]

@[simp] private theorem lin_add (p : Parameter) (f g : Corners Linear) :
    lin p (fun i => (f i).add (g i))=lin p f+lin p g := by simp [lin]

@[simp] private theorem lin_scale (p : Parameter) (f : Corners Linear) (c : ℚ) :
    lin p (fun i => (f i).scale c)=(c:ℝ)*lin p f := by simp [lin]

@[simp] private theorem quad_sub (p : Parameter) (f g : Corners Quadratic) :
    quad p (fun i => (f i).sub (g i))=quad p f-quad p g := by
  simp [quad]

@[simp] private theorem quad_add (p : Parameter) (f g : Corners Quadratic) :
    quad p (fun i => (f i).add (g i))=quad p f+quad p g := by simp [quad]

@[simp] private theorem quad_scale (p : Parameter) (f : Corners Quadratic) (c : ℚ) :
    quad p (fun i => (f i).scale c)=(c:ℝ)*quad p f := by simp [quad]

@[simp] private theorem quad_mul (p : Parameter) (h : Linear) (f : Corners Linear) :
    quad p (fun i => h.mul (f i))=h.at p.u*lin p f := by simp [lin,quad]

@[simp] private theorem quad_of_lin (p : Parameter) (f : Corners Linear) :
    quad p (fun i => (f i).quad)=lin p f := by simp [quad,lin]

def quadToCubic (q : Quadratic) : Cubic := ⟨q.c0,q.c1,q.c2,0⟩

@[simp] private theorem quadToCubic_at (q : Quadratic) (u : ℝ) :
    (quadToCubic q).at u=q.at u := by simp [quadToCubic,Quadratic.at,Cubic.at]

private theorem lin_nonneg (p : Parameter) {f : Corners Linear}
    (h : all (fun i => (f i).cubic.nonneg)=true) : 0≤lin p f :=
  blend_nonneg p (fun i => by simpa using nonneg_at p.uPos p.uLe (all_get h i))

private theorem lin_pos (p : Parameter) {f : Corners Linear}
    (h : all (fun i => (f i).cubic.pos)=true) : 0<lin p f :=
  blend_pos p (fun i => by simpa using pos_at p.uPos p.uLe (all_get h i))

private theorem quad_nonneg (p : Parameter) {f : Corners Quadratic}
    (h : all (fun i => (quadToCubic (f i)).nonneg)=true) : 0≤quad p f :=
  blend_nonneg p (fun i => by simpa using nonneg_at p.uPos p.uLe (all_get h i))

private theorem quad_pos (p : Parameter) {f : Corners Quadratic}
    (h : all (fun i => (quadToCubic (f i)).pos)=true) : 0<quad p f :=
  blend_pos p (fun i => by simpa using pos_at p.uPos p.uLe (all_get h i))

/-- Both coordinates of a contact share a positive denominator. -/
structure Homogeneous where
  x : Quadratic
  y : Quadratic
  den : Linear

structure Sample where
  origin : Homogeneous
  direction : PolynomialDirection
  invariant : Quadratic

abbrev BoxPoint := Corners Homogeneous
abbrev BoxRay := Corners Sample

noncomputable def pointAt (p : Parameter) (z : BoxPoint) : Point :=
  (quad p (fun i => (z i).x)/lin p (fun i => (z i).den),
   quad p (fun i => (z i).y)/lin p (fun i => (z i).den))

noncomputable def rayAt (p : Parameter) (r : BoxRay) : Ray :=
  ⟨pointAt p (fun i => (r i).origin),
    (lin p (fun i => (r i).direction.1),lin p (fun i => (r i).direction.2))⟩

def valid (p : Parameter) (r : BoxRay) : Prop :=
  0<lin p (fun i => (r i).origin.den) ∧
    quad p (fun i => (r i).invariant)=angular (rayAt p r).origin (rayAt p r).direction

def rate (f : Support) (r : Sample) : Linear := f.rate r.direction

private theorem rate_interp (p : Parameter) (f : Support) (r : BoxRay) :
    lin p (fun i => rate f (r i))=f.rateReal (rayAt p r).direction := by
  cases f <;> simp [rate,Support.rate,Support.rateReal,rayAt,sideValue]

def signed (f : Support) (z : Homogeneous) : Quadratic :=
  match f with
  | .tilt k => z.x.sub (z.y.scale k)
  | .flat h => z.y.sub (h.mul z.den)

private theorem signed_interp (p : Parameter) (f : Support) (z : BoxPoint)
    (h : 0<lin p (fun i => (z i).den)) :
    quad p (fun i => signed f (z i))=
      f.signedReal p.u (pointAt p z)*lin p (fun i => (z i).den) := by
  cases f <;> simp [signed,Support.signedReal,pointAt,sideValue] <;> field_simp [h.ne']

def contactCoord (f : Support) (z : Homogeneous) : Quadratic :=
  match f with
  | .tilt _ => z.y
  | .flat _ => z.x

private theorem contact_coord_interp (p : Parameter) (f : Support) (z : BoxPoint) :
    f.coordReal (pointAt p z)=quad p (fun i => contactCoord f (z i))/lin p (fun i => (z i).den) := by
  cases f <;> rfl

/-- `s` chooses the sign of the support rate across the box. -/
def intersection (f : Support) (s : ℚ) (r : Sample) : Homogeneous :=
  let d := (rate f r).scale s
  match f with
  | .tilt k =>
    let y := r.invariant.scale (-s)
    ⟨y.scale k,y,d⟩
  | .flat h =>
    ⟨((h.mul r.direction.1).add r.invariant).scale s,h.mul d,d⟩

private theorem intersection_den (p : Parameter) (f : Support) (s : ℚ) (r : BoxRay) :
    lin p (fun i => (intersection f s (r i)).den)=(s:ℝ)*f.rateReal (rayAt p r).direction := by
  have e : (fun i => (intersection f s (r i)).den)=(fun i => (rate f (r i)).scale s) :=
    funext (fun i => by cases f <;> rfl)
  rw [e,lin_scale,rate_interp]

private theorem intersection_geometry (p : Parameter) (f : Support) (s : ℚ) (r : BoxRay)
    (den : 0<lin p (fun i => (intersection f s (r i)).den)) :
    f.signedReal p.u (pointAt p (fun i => intersection f s (r i)))=0 ∧
    angular (pointAt p (fun i => intersection f s (r i))) (rayAt p r).direction=
      quad p (fun i => (r i).invariant) := by
  rw [intersection_den] at den
  have sNZ : (s:ℝ)≠0 := left_ne_zero_of_mul den.ne'
  have rNZ := right_ne_zero_of_mul den.ne'
  cases f with
  | tilt k =>
    simp only [pointAt,intersection,Support.signedReal,sideValue,quad_scale,lin_scale,
      Support.rateReal,rate_interp,Rat.cast_neg,rayAt,angular,moment]
    dsimp [Support.rateReal,rayAt,sideValue] at rNZ
    constructor <;> field_simp [sNZ,rNZ] <;> ring
  | flat h =>
    simp only [pointAt,intersection,Support.signedReal,quad_scale,quad_add,quad_mul,lin_scale,
      Support.rateReal,rate_interp,rayAt,angular,moment]
    change lin p (fun i => (r i).direction.2)≠0 at rNZ
    constructor <;> field_simp [sNZ,rNZ] <;> ring

def bounce (f : Support) (r : Sample) (z : Homogeneous) : Sample :=
  let m := match f with
    | .tilt _ => r.invariant.scale (-1)
    | .flat h => (r.invariant.add ((h.mul r.direction.1).scale 2)).scale (-1)
  ⟨z,f.turn r.direction,m⟩

private theorem turn_interp (p : Parameter) {f : Support} {m : Mirror}
    (line : f.fits p.u m) (r : BoxRay) (z : BoxPoint) :
    (rayAt p (fun i => bounce f (r i) (z i))).direction=reflected m (rayAt p r).direction := by
  cases f with
  | tilt k =>
    have support : side m (k:ℝ) 0 := line
    rw [show reflected m (rayAt p r).direction=AcuteCapRates.turn (k:ℝ)
      (lin p (fun i => (r i).direction.1)) (lin p (fun i => (r i).direction.2)) from
        AcuteCapRates.reflection support _ _]
    apply Prod.ext <;> simp only [rayAt,bounce,Support.turn,AcuteCapRates.turn,AcuteCapRates.kick,
      lin_add,lin_sub,lin_scale,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one,Rat.cast_mul] <;> ring
  | flat h =>
    change base m (h.at p.u) at line
    rw [show reflected m (rayAt p r).direction=(lin p (fun i => (r i).direction.1),
      -lin p (fun i => (r i).direction.2)) from reflected_base line _ _]
    simp [rayAt,bounce,Support.turn]

private theorem bounce_interp (p : Parameter) {f : Support} {m : Mirror} {r : BoxRay} {z : BoxPoint}
    {t : ℝ} (line : f.fits p.u m) (validRay : valid p r)
    (den : 0<lin p (fun i => (z i).den)) (hit : ClosedContact (rayAt p r) m t)
    (point : pointAt p z=advance (rayAt p r).origin (rayAt p r).direction t) :
    rayAt p (fun i => bounce f (r i) (z i))=afterHit (rayAt p r) m t ∧
      valid p (fun i => bounce f (r i) (z i)) := by
  have onLine : f.signedReal p.u (pointAt p z)=0 := by
    rw [point]
    exact on_support line hit.2.1
  have momentEq : angular (pointAt p z) (rayAt p r).direction=quad p (fun i => (r i).invariant) := by
    rw [point,angular_advance]
    exact validRay.2.symm
  have turn := turn_interp p line r z
  constructor
  · change (⟨pointAt p z,(rayAt p (fun i => bounce f (r i) (z i))).direction⟩ : Ray)=_
    rw [point,turn]
    rfl
  · refine ⟨den,?_⟩
    change quad p (fun i => (bounce f (r i) (z i)).invariant)=
      angular (pointAt p z) (rayAt p (fun i => bounce f (r i) (z i))).direction
    rw [turn,angular_on_support line onLine,momentEq]
    cases f with
    | tilt _ => simp [bounce]
    | flat _ =>
      simp [bounce,rayAt]
      ring

def zeroRate (f : Support) (r : BoxRay) : Bool :=
  all (fun i => decide (rate f (r i)=Linear.const 0))

def signRate (f : Support) (s : ℚ) (r : BoxRay) : Bool :=
  all (fun i => ((rate f (r i)).scale s).cubic.pos)

def behind (f : Support) (s : ℚ) (r : BoxRay) : Bool :=
  all (fun i => ((rate f (r i)).scale s).cubic.nonneg) &&
  all (fun i => (quadToCubic ((signed f (r i).origin).scale s)).nonneg)

def outside (c : ContactRange) (z : BoxPoint) : Bool :=
  c.possible.lower.any (fun lo =>
    all (fun i => (quadToCubic ((lo.mul (z i).den).sub (contactCoord c.face (z i)))).pos)) ||
  c.possible.upper.any (fun hi =>
    all (fun i => (quadToCubic ((contactCoord c.face (z i)).sub (hi.mul (z i).den))).pos))

def boundedCandidate (c : ContactRange) (z : BoxPoint) : Option (Option BoxPoint) :=
  if outside c z then some none else some (some z)

def candidate (c : ContactRange) (r : BoxRay) : Option (Option BoxPoint) :=
  if zeroRate c.face r || behind c.face 1 r || behind c.face (-1) r then some none
  else if signRate c.face 1 r then boundedCandidate c (fun i => intersection c.face 1 (r i))
  else if signRate c.face (-1) r then boundedCandidate c (fun i => intersection c.face (-1) (r i))
  else none

private theorem signed_advance (f : Support) (u : ℝ) (o v : Point) (t : ℝ) :
    f.signedReal u (advance o v t)=f.signedReal u o+t*f.rateReal v := by
  cases f <;> simp [Support.signedReal,Support.rateReal,sideValue,advance] <;> ring

private theorem front_of_contact (p : Parameter) {r : BoxRay} {m : Mirror} {f : Support} {t : ℝ}
    (validRay : valid p r) (line : f.fits p.u m) (hit : ClosedContact (rayAt p r) m t) :
    (zeroRate f r || behind f 1 r || behind f (-1) r)=false := by
  have transverse := (transverse_iff line).mp hit.2.2
  have crossing := on_support line hit.2.1
  rw [signed_advance] at crossing
  have impossible {s : ℚ} (nz : (s:ℝ)≠0) (blocked : behind f s r=true) : False := by
    unfold behind at blocked
    rw [Bool.and_eq_true] at blocked
    have sign := lin_nonneg p blocked.1
    rw [lin_scale,rate_interp] at sign
    have side := quad_nonneg p blocked.2
    rw [quad_scale,signed_interp p f _ validRay.1] at side
    have atOrigin : 0≤(s:ℝ)*f.signedReal p.u (rayAt p r).origin := by
      apply nonneg_of_mul_nonneg_left _ validRay.1
      rw [mul_assoc]
      exact side
    have toward : 0<(s:ℝ)*f.rateReal (rayAt p r).direction :=
      lt_of_le_of_ne sign (mul_ne_zero nz transverse).symm
    have contradiction : 0<(s:ℝ)*(f.signedReal p.u (rayAt p r).origin+
        t*f.rateReal (rayAt p r).direction) := by
      rw [mul_add,← mul_assoc,mul_comm (s:ℝ) t,mul_assoc]
      exact add_pos_of_nonneg_of_pos atOrigin (mul_pos hit.1 toward)
    rw [crossing,mul_zero] at contradiction
    exact (lt_irrefl 0) contradiction
  apply Bool.eq_false_iff.mpr
  intro blocked
  simp only [Bool.or_eq_true] at blocked
  rcases blocked with (zero | positive) | negative
  · apply transverse
    rw [← rate_interp]
    have eq : (fun i => rate f (r i))=(fun _ => Linear.const 0) :=
      funext (fun i => of_decide_eq_true (all_get zero i))
    rw [eq,lin_const]
    norm_num
  · exact impossible (by norm_num) positive
  · exact impossible (by norm_num) negative

private theorem inside_of_contact (p : Parameter) {c : ContactRange} {z : BoxPoint}
    (den : 0<lin p (fun i => (z i).den)) (bounds : c.possible.holds p.u (c.face.coordReal (pointAt p z))) :
    outside c z=false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [outside,Bool.or_eq_true] at bad
  rcases bad with low | high
  · cases e : c.possible.lower with
    | none => simp [e] at low
    | some lo =>
      simp only [e,Option.any_some] at low
      have h := quad_pos p low
      rw [quad_sub,quad_mul] at h
      have above := bounds.1 lo e
      rw [contact_coord_interp] at above
      have lhs := (le_div_iff₀ den).mp above
      linarith only [lhs,h]
  · cases e : c.possible.upper with
    | none => simp [e] at high
    | some hi =>
      simp only [e,Option.any_some] at high
      have h := quad_pos p high
      rw [quad_sub,quad_mul] at h
      have below := bounds.2 hi e
      rw [contact_coord_interp] at below
      have rhs := (div_le_iff₀ den).mp below
      linarith only [rhs,h]

private theorem intersection_at_hit (p : Parameter) {c : ContactRange} {r : BoxRay}
    {m : Mirror} {t : ℝ} {s : ℚ} (fits : c.Fits p.u m) (validRay : valid p r)
    (checked : signRate c.face s r=true) (hit : ClosedContact (rayAt p r) m t) :
    let z : BoxPoint := fun i => intersection c.face s (r i)
    0<lin p (fun i => (z i).den) ∧
      pointAt p z=advance (rayAt p r).origin (rayAt p r).direction t ∧ outside c z=false := by
  let z : BoxPoint := fun i => intersection c.face s (r i)
  have den : 0<lin p (fun i => (z i).den) := by
    change 0<lin p (fun i => (intersection c.face s (r i)).den)
    rw [intersection_den]
    have h := lin_pos p checked
    rwa [lin_scale,rate_interp] at h
  obtain ⟨support,momentEq⟩ := intersection_geometry p c.face s r den
  have coordinate : pointAt p z=advance (rayAt p r).origin (rayAt p r).direction t := by
    refine eq_of_support_angular ((transverse_iff fits.line).mp hit.2.2) support
      (on_support fits.line hit.2.1) ?_
    rw [momentEq,angular_advance]
    exact validRay.2
  refine ⟨den,coordinate,inside_of_contact p den ?_⟩
  rw [coordinate]
  exact fits.limits _ hit.2.1

private theorem candidate_of_contact (p : Parameter) {c : ContactRange} {r : BoxRay}
    {m : Mirror} {t : ℝ} {result : Option BoxPoint} (fits : c.Fits p.u m) (validRay : valid p r)
    (resolved : candidate c r=some result) (hit : ClosedContact (rayAt p r) m t) :
    ∃ z, result=some z ∧ 0<lin p (fun i => (z i).den) ∧
      pointAt p z=advance (rayAt p r).origin (rayAt p r).direction t := by
  have front := front_of_contact p validRay fits.line hit
  unfold candidate at resolved
  simp only [front,Bool.false_eq_true,if_false] at resolved
  split at resolved
  · rename_i sign
    obtain ⟨den,coordinate,inside⟩ := intersection_at_hit p fits validRay sign hit
    simp [boundedCandidate,inside] at resolved
    exact ⟨_,resolved.symm,den,coordinate⟩
  · split at resolved
    · rename_i sign
      obtain ⟨den,coordinate,inside⟩ := intersection_at_hit p fits validRay sign hit
      simp [boundedCandidate,inside] at resolved
      exact ⟨_,resolved.symm,den,coordinate⟩
    · simp at resolved

def moves (r : BoxRay) : Bool :=
  all (fun i => (r i).direction.1.cubic.pos) ||
  all (fun i => ((r i).direction.1.scale (-1)).cubic.pos) ||
  all (fun i => (r i).direction.2.cubic.pos) ||
  all (fun i => ((r i).direction.2.scale (-1)).cubic.pos)

theorem moves_at (p : Parameter) {r : BoxRay} (moving : moves r=true) :
    (rayAt p r).direction≠(0,0) := by
  simp only [moves,Bool.or_eq_true] at moving
  intro zero
  have dx := congrArg Prod.fst zero
  have dy := congrArg Prod.snd zero
  change lin p (fun i => (r i).direction.1)=0 at dx
  change lin p (fun i => (r i).direction.2)=0 at dy
  rcases moving with ((east | west) | north) | south
  · exact (lin_pos p east).ne' dx
  · have h := lin_pos p west
    simp [dx] at h
  · exact (lin_pos p north).ne' dy
  · have h := lin_pos p south
    simp [dy] at h

/-- A required contact can exclude a later candidate throughout the whole box. -/
def inRequiredSpan (c : ContactRange) (z : BoxPoint) : Bool :=
  c.required.any (fun (a,b) =>
    all (fun i => (quadToCubic ((contactCoord c.face (z i)).sub (a.mul (z i).den))).nonneg) &&
    all (fun i => (quadToCubic ((b.mul (z i).den).sub (contactCoord c.face (z i)))).nonneg))

def requiredContact (c : ContactRange) (r : BoxRay) (s : ℚ) : Bool :=
  signRate c.face s r &&
    all (fun i => (quadToCubic ((signed c.face (r i).origin).scale (-s))).pos) &&
    inRequiredSpan c (fun i => intersection c.face s (r i))

def blocks (c : ContactRange) (r : BoxRay) (z : BoxPoint) (s : ℚ) : Bool :=
  all (fun i => (quadToCubic ((signed c.face (z i)).scale s)).pos) && requiredContact c r s

/-- An unresolved crossing cannot occur first if a required contact is
on the same side of that support as the ray's origin. -/
def staysOnSide (f : Support) (r : BoxRay) (z : BoxPoint) (s : ℚ) : Bool :=
  all (fun i => (quadToCubic ((signed f (r i).origin).scale s)).nonneg) &&
    all (fun i => (quadToCubic ((signed f (z i)).scale s)).pos)

def blocksUnresolved (f : Support) (c : ContactRange) (r : BoxRay) (s side : ℚ) : Bool :=
  requiredContact c r s && staysOnSide f r (fun i => intersection c.face s (r i)) side

private theorem required_span_bounds (p : Parameter) {c : ContactRange} {z : BoxPoint}
    {a b : Linear} (den : 0<lin p (fun i => (z i).den))
    (tag : c.required=some (a,b)) (inside : inRequiredSpan c z=true) :
    a.at p.u≤c.face.coordReal (pointAt p z) ∧ c.face.coordReal (pointAt p z)≤b.at p.u := by
  simp only [inRequiredSpan,tag,Option.any_some,Bool.and_eq_true] at inside
  constructor
  · have ordered := quad_nonneg p inside.1
    rw [quad_sub,quad_mul] at ordered
    rw [contact_coord_interp]
    exact (le_div_iff₀ den).mpr (sub_nonneg.mp ordered)
  · have ordered := quad_nonneg p inside.2
    rw [quad_sub,quad_mul] at ordered
    rw [contact_coord_interp]
    exact (div_le_iff₀ den).mpr (sub_nonneg.mp ordered)

private theorem contact_in_required_span (p : Parameter) {c : ContactRange} {m : Mirror}
    {z : BoxPoint} (fits : c.Fits p.u m) (den : 0<lin p (fun i => (z i).den))
    (onLine : c.face.signedReal p.u (pointAt p z)=0)
    (inside : inRequiredSpan c z=true) : pointAt p z∈m.closedSegment := by
  cases e : c.required with
  | none => simp [inRequiredSpan,e] at inside
  | some span =>
    obtain ⟨a,b⟩ := span
    obtain ⟨low,high⟩ := required_span_bounds p den e inside
    exact fits.coverage e _ onLine low high

private theorem required_contact (p : Parameter) {c : ContactRange} {m : Mirror}
    {r : BoxRay} {s : ℚ} (fits : c.Fits p.u m) (validRay : valid p r)
    (checked : requiredContact c r s=true) :
    let z : BoxPoint := fun i => intersection c.face s (r i)
    0<lin p (fun i => (z i).den) ∧
    0<(s:ℝ)*c.face.rateReal (rayAt p r).direction ∧
    ∃ t, ClosedContact (rayAt p r) m t ∧
      pointAt p z=advance (rayAt p r).origin (rayAt p r).direction t := by
  simp only [requiredContact,Bool.and_eq_true] at checked
  obtain ⟨⟨rateOK,originOK⟩,spanOK⟩ := checked
  have toward := lin_pos p rateOK
  rw [lin_scale,rate_interp] at toward
  have transverse : c.face.rateReal (rayAt p r).direction≠0 := right_ne_zero_of_mul toward.ne'
  have start := quad_pos p originOK
  rw [quad_scale,signed_interp p c.face _ validRay.1] at start
  have startPos : 0< -(s:ℝ)*c.face.signedReal p.u (rayAt p r).origin := by
    apply (mul_pos_iff_of_pos_right validRay.1).mp
    rw [Rat.cast_neg] at start
    change 0< -(s:ℝ)*(c.face.signedReal p.u (rayAt p r).origin *
      lin p (fun i => (r i).origin.den)) at start
    simpa only [mul_assoc] using start
  let t' := (-(s:ℝ)*c.face.signedReal p.u (rayAt p r).origin)/
    ((s:ℝ)*c.face.rateReal (rayAt p r).direction)
  have t'Pos : 0<t' := div_pos startPos toward
  have cancel := div_mul_cancel₀ (-(s:ℝ)*c.face.signedReal p.u (rayAt p r).origin) toward.ne'
  change t'*((s:ℝ)*c.face.rateReal (rayAt p r).direction)=_ at cancel
  have signedZero :
      c.face.signedReal p.u (advance (rayAt p r).origin (rayAt p r).direction t')=0 := by
    rw [signed_advance]
    apply (mul_right_inj' (left_ne_zero_of_mul toward.ne')).mp
    rw [mul_zero,mul_add,show (s:ℝ)*(t'*c.face.rateReal (rayAt p r).direction)=
      t'*((s:ℝ)*c.face.rateReal (rayAt p r).direction) by ring,cancel]
    ring
  let w : BoxPoint := fun i => intersection c.face s (r i)
  have wDen : 0<lin p (fun i => (w i).den) := by
    change 0<lin p (fun i => (intersection c.face s (r i)).den)
    rwa [intersection_den]
  obtain ⟨onLine,momentEq⟩ := intersection_geometry p c.face s r wDen
  have atContact : pointAt p w=advance (rayAt p r).origin (rayAt p r).direction t' := by
    apply eq_of_support_angular transverse onLine signedZero
    rw [momentEq,angular_advance]
    exact validRay.2
  have member := contact_in_required_span p fits wDen onLine spanOK
  rw [atContact] at member
  exact ⟨wDen,toward,t',⟨t'Pos,member,(transverse_iff fits.line).mpr transverse⟩,atContact⟩

def requiredBounce (f : Support) (s : ℚ) (r : BoxRay) : BoxRay :=
  fun i => bounce f (r i) (intersection f s (r i))

/-- A required hit supplies its coordinate bounds and the interpolated
reflected ray. The caller can establish first-contact order geometrically. -/
theorem required_bounce_sound (p : Parameter) {c : ContactRange} {m : Mirror}
    {r : BoxRay} {s : ℚ} {lo hi : Linear} (fit : c.Fits p.u m)
    (good : valid p r) (span : c.required=some (lo,hi)) (checked : requiredContact c r s=true) :
    let a := rayAt p r
    let b := requiredBounce c.face s r
    ∃ t, ClosedContact a m t ∧
      lo.at p.u≤c.face.coordReal (advance a.origin a.direction t) ∧
      c.face.coordReal (advance a.origin a.direction t)≤hi.at p.u ∧
      rayAt p b=afterHit a m t ∧ valid p b := by
  obtain ⟨den,_,t,hit,point⟩ := required_contact p fit good checked
  have inSpan : inRequiredSpan c (fun i => intersection c.face s (r i))=true := by
    simpa only [requiredContact,Bool.and_eq_true] using ((Bool.and_eq_true _ _).mp checked).2
  obtain ⟨loBound,hiBound⟩ := required_span_bounds p den span inSpan
  rw [point] at loBound hiBound
  exact ⟨t,hit,loBound,hiBound,bounce_interp p fit.line good den hit point⟩

private theorem earlier_contact (p : Parameter) {c : ContactRange} {m : Mirror}
    {r : BoxRay} {z : BoxPoint} {s : ℚ} {t : ℝ}
    (fits : c.Fits p.u m) (validRay : valid p r) (den : 0<lin p (fun i => (z i).den))
    (point : pointAt p z=advance (rayAt p r).origin (rayAt p r).direction t)
    (checked : blocks c r z s=true) :
    ∃ t', ClosedContact (rayAt p r) m t' ∧ t'<t := by
  simp only [blocks,Bool.and_eq_true] at checked
  obtain ⟨laterOK,mandatory⟩ := checked
  obtain ⟨_,toward,t',hit,_⟩ := required_contact p fits validRay mandatory
  have later := quad_pos p laterOK
  rw [quad_scale,signed_interp p c.face _ den,point,signed_advance] at later
  have laterPos : 0<(s:ℝ)*(c.face.signedReal p.u (rayAt p r).origin+
      t*c.face.rateReal (rayAt p r).direction) := by
    apply (mul_pos_iff_of_pos_right den).mp
    simpa only [mul_assoc] using later
  have earlier := on_support fits.line hit.2.1
  rw [signed_advance] at earlier
  have difference : 0<(t-t')*((s:ℝ)*c.face.rateReal (rayAt p r).direction) := by
    nlinarith only [laterPos,congrArg (fun a : ℝ => (s:ℝ)*a) earlier]
  exact ⟨t',hit,sub_pos.mp (pos_of_mul_pos_left difference toward.le)⟩

private theorem unresolved_not_first (p : Parameter) {c d : ContactRange} {m blocker : Mirror}
    {r : BoxRay} {s side : ℚ} {t : ℝ}
    (fits : c.Fits p.u m) (blockerFits : d.Fits p.u blocker) (validRay : valid p r)
    (hit : ClosedContact (rayAt p r) m t) (checked : blocksUnresolved c.face d r s side=true) :
    ∃ t', ClosedContact (rayAt p r) blocker t' ∧ t'<t := by
  simp only [blocksUnresolved,staysOnSide,Bool.and_eq_true] at checked
  obtain ⟨mandatory,startOK,atBlockerOK⟩ := checked
  obtain ⟨den,_,t',contact,point⟩ := required_contact p blockerFits validRay mandatory
  have start := quad_nonneg p startOK
  rw [quad_scale,signed_interp p c.face _ validRay.1] at start
  have startNonneg : 0≤(side:ℝ)*c.face.signedReal p.u (rayAt p r).origin := by
    apply nonneg_of_mul_nonneg_left _ validRay.1
    change 0≤(side:ℝ)*(c.face.signedReal p.u (rayAt p r).origin *
      lin p (fun i => (r i).origin.den)) at start
    simpa only [mul_assoc] using start
  have atBlocker := quad_pos p atBlockerOK
  rw [quad_scale,signed_interp p c.face _ den,point,signed_advance] at atBlocker
  have atBlockerPos : 0<(side:ℝ)*(c.face.signedReal p.u (rayAt p r).origin+
      t'*c.face.rateReal (rayAt p r).direction) := by
    apply (mul_pos_iff_of_pos_right den).mp
    simpa only [mul_assoc] using atBlocker
  have atHit := on_support fits.line hit.2.1
  rw [signed_advance] at atHit
  have scaledHit := congrArg (fun a : ℝ => (side:ℝ)*a) atHit
  have rateNonpos : (side:ℝ)*c.face.rateReal (rayAt p r).direction≤0 := by
    by_contra! positive
    nlinarith only [scaledHit,startNonneg,mul_pos hit.1 positive]
  refine ⟨t',contact,?_⟩
  by_contra! late
  have monotone := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr late) rateNonpos
  nlinarith only [atBlockerPos,scaledHit,monotone]

def checkWith {m : ℕ} (ranges : Fin m → ContactRange) (r : BoxRay) (next : BoxRay → Bool) : Bool :=
  moves r &&
  (List.finRange m).all fun i =>
    match candidate (ranges i) r with
    | none =>
      (List.finRange m).any (fun j =>
        ([1,-1] : List ℚ).any (fun s => ([1,-1] : List ℚ).any
          (blocksUnresolved (ranges i).face (ranges j) r s)))
    | some none => true
    | some (some z) =>
      (List.finRange m).any (fun j => blocks (ranges j) r z 1 || blocks (ranges j) r z (-1)) ||
        next (fun j => bounce (ranges i).face (r j) (z j))

def check {m : ℕ} (ranges : Fin m → ContactRange) : ℕ → BoxRay → Bool
  | 0,r => checkWith ranges r (fun _ => false)
  | n+1,r => checkWith ranges r (check ranges n)

private theorem checkWith_sound (p : Parameter) {n m : ℕ} {ranges : Fin m → ContactRange}
    {ms : Fin n → Mirror} {index : Fin m → Fin n} {r : BoxRay} {next : BoxRay → Bool}
    (covers : Function.Surjective index) (fits : ∀ i, (ranges i).Fits p.u (ms (index i)))
    (validRay : valid p r) (checked : checkWith ranges r next=true)
    (tail : ∀ rr, valid p rr → next rr=true → EscapesWithReflectingTips ms (rayAt p rr)) :
    EscapesWithReflectingTips ms (rayAt p r) := by
  simp only [checkWith,Bool.and_eq_true] at checked
  refine escape_if_every_first_continuation_escapes (moves_at p checked.1) ?_
  intro j t first
  obtain ⟨i,rfl⟩ := covers j
  have branch := List.all_eq_true.mp checked.2 i (List.mem_finRange i)
  cases e : candidate (ranges i) r with
  | none =>
    simp only [e] at branch
    obtain ⟨j,_,blocked⟩ := List.any_eq_true.mp branch
    obtain ⟨s,_,blocked⟩ := List.any_eq_true.mp blocked
    obtain ⟨side,_,blocked⟩ := List.any_eq_true.mp blocked
    obtain ⟨w,contact,earlier⟩ := unresolved_not_first p (fits i) (fits j) validRay first.1 blocked
    exact False.elim (first.2 (index j) w earlier contact)
  | some result =>
    obtain ⟨z,rfl,den,point⟩ := candidate_of_contact p (fits i) validRay e first.1
    simp only [e,Bool.or_eq_true] at branch
    rcases branch with blocked | proceeds
    · obtain ⟨k,_,decision⟩ := List.any_eq_true.mp blocked
      have beatFirst {s : ℚ} (h : blocks (ranges k) r z s=true) : False := by
        obtain ⟨w,contact,earlier⟩ := earlier_contact p (fits k) validRay den point h
        exact first.2 (index k) w earlier contact
      simp only [Bool.or_eq_true] at decision
      exact False.elim (decision.elim beatFirst beatFirst)
    · obtain ⟨state,good⟩ := bounce_interp p (fits i).line validRay den first.1 point
      rw [←state]
      exact tail _ good proceeds

/-- Checking the corners certifies escape across the continuous source box.
Mandatory hits remove branches that cannot be first anywhere in the box. -/
theorem check_sound (p : Parameter) {n m : ℕ} {ranges : Fin m → ContactRange}
    {ms : Fin n → Mirror} {index : Fin m → Fin n} {r : BoxRay} {budget : ℕ}
    (covers : Function.Surjective index) (fits : ∀ i, (ranges i).Fits p.u (ms (index i)))
    (validRay : valid p r) (checked : check ranges budget r=true) :
    EscapesWithReflectingTips ms (rayAt p r) := by
  induction budget generalizing r with
  | zero => exact checkWith_sound p covers fits validRay checked (fun _ _ bad => by contradiction)
  | succ _ ih => exact checkWith_sound p covers fits validRay checked (fun _ good next => ih good next)

/-- Check every possible first reflection, or stop at a certified escape state. -/
def checkTo {m : ℕ} (ranges : Fin m → ContactRange) (terminal : BoxRay → Bool) : ℕ → BoxRay → Bool
  | 0,r => terminal r || check ranges 0 r
  | n+1,r => terminal r || checkWith ranges r (checkTo ranges terminal n)

/-- The candidate tests rule out all forward contacts with this mirror. -/
def clearsMirror (c : ContactRange) (r : BoxRay) : Bool :=
  match candidate c r with
  | some none => true
  | _ => false

theorem clears_mirror_sound (p : Parameter) {c : ContactRange} {m : Mirror} {r : BoxRay}
    (fit : c.Fits p.u m) (good : valid p r) (checked : clearsMirror c r=true) :
    ∀ t, ¬ClosedContact (rayAt p r) m t := by
  intro t hit
  have noCandidate : candidate c r=some none := by
    cases result : candidate c r with
    | none => simp [clearsMirror,result] at checked
    | some option =>
      cases option with
      | none => rfl
      | some z => simp [clearsMirror,result] at checked
  obtain ⟨_,impossible,_,_⟩ := candidate_of_contact p fit good noCandidate hit
  contradiction

theorem checkTo_sound (p : Parameter) {n m : ℕ} {ranges : Fin m → ContactRange}
    {ms : Fin n → Mirror} {index : Fin m → Fin n} {r : BoxRay} {budget : ℕ}
    (covers : Function.Surjective index) (fits : ∀ i, (ranges i).Fits p.u (ms (index i)))
    {terminal : BoxRay → Bool}
    (terminal_sound : ∀ rr, valid p rr → terminal rr=true → EscapesWithReflectingTips ms (rayAt p rr))
    (good : valid p r) (checked : checkTo ranges terminal budget r=true) :
    EscapesWithReflectingTips ms (rayAt p r) := by
  induction budget generalizing r with
  | zero =>
    exact ((Bool.or_eq_true _ _).mp checked).elim (terminal_sound r good)
      (check_sound p covers fits good)
  | succ _ ih =>
    exact ((Bool.or_eq_true _ _).mp checked).elim (terminal_sound r good)
      (fun next => checkWith_sound p covers fits good next (fun _ validRay nextChecked => ih validRay nextChecked))

#print axioms checkTo_sound

/-- A launch is on the forward side of both tilts and travels upward
faster to the right than the right support. -/
def eastwardDeparture (left right : ℚ) (r : BoxRay) : Bool :=
  all (fun i => (quadToCubic (signed (.tilt left) (r i).origin)).nonneg) &&
    all (fun i => (quadToCubic (signed (.tilt right) (r i).origin)).nonneg) &&
    all (fun i => (r i).direction.2.cubic.pos) &&
    all (fun i => (rate (.tilt right) (r i)).cubic.pos)

theorem eastward_departure_sound (p : Parameter) {left right : ℚ} {r : BoxRay}
    (good : valid p r) (checked : eastwardDeparture left right r=true) :
    0≤sideValue (left:ℝ) (rayAt p r).origin ∧
      0≤sideValue (right:ℝ) (rayAt p r).origin ∧
      0<(rayAt p r).direction.2 ∧
      (right:ℝ)*(rayAt p r).direction.2<(rayAt p r).direction.1 := by
  simp only [eastwardDeparture,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨west,east⟩,up⟩,fast⟩ := checked
  have sideNonneg (k : ℚ)
      (h : all (fun i => (quadToCubic (signed (.tilt k) (r i).origin)).nonneg)=true) :
      0≤sideValue (k:ℝ) (rayAt p r).origin := by
    have nonneg := quad_nonneg p h
    rw [signed_interp p (.tilt k) _ good.1] at nonneg
    exact nonneg_of_mul_nonneg_left nonneg good.1
  have outward := lin_pos p fast
  rw [rate_interp p (.tilt right) r] at outward
  exact ⟨sideNonneg left west,sideNonneg right east,lin_pos p up,sub_pos.mp outward⟩

private def apexRange (left : ℚ) (span : Option (Linear × Linear)) : ContactRange :=
  ⟨.tilt left,⟨none,none⟩,span⟩

private def apexContact (left : ℚ) (r : BoxRay) : BoxPoint :=
  fun i => intersection (.tilt left) (-1) (r i)

/-- A descending ray meets the left mirror at the apex. The caller
supplies the checks to make on its reflected ray. -/
def apexApproach (left right : ℚ) (ceiling : Linear) (span : Option (Linear × Linear))
    (after : BoxRay → Bool) (r : BoxRay) : Bool :=
  requiredContact (apexRange left span) r (-1) &&
    all (fun i => decide ((apexContact left r i).y.c0=0 ∧
      (apexContact left r i).y.c1=0 ∧ (apexContact left r i).y.c2=0)) &&
    all (fun i => (quadToCubic ((signed (.tilt right) (r i).origin).scale (-1))).pos) &&
    all (fun i => (quadToCubic ((signed (.flat ceiling) (r i).origin).scale (-1))).nonneg) &&
    all (fun i => ((r i).direction.2.scale (-1)).cubic.pos) &&
    after (fun i => bounce (.tilt left) (r i) (apexContact left r i))

theorem apex_approach_sound (p : Parameter) {left right : ℚ} {ceiling : Linear}
    {m : Mirror} {span : Option (Linear × Linear)} {r : BoxRay} {after : BoxRay → Bool}
    (fit : ((⟨.tilt left,⟨none,none⟩,span⟩ : ContactRange)).Fits p.u m)
    (good : valid p r) (checked : apexApproach left right ceiling span after r=true) :
    let a := rayAt p r
    ∃ t, ClosedContact a m t ∧ advance a.origin a.direction t=(0,0) ∧
      sideValue (right:ℝ) a.origin<0 ∧ a.origin.2≤ceiling.at p.u ∧ a.direction.2<0 ∧
      ∃ b, valid p b ∧ after b=true ∧ rayAt p b=afterHit a m t := by
  simp only [apexApproach,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨req,zero⟩,west⟩,low⟩,down⟩,afterChecked⟩ := checked
  obtain ⟨den,_,t,contact,point⟩ := required_contact p fit good req
  change 0<lin p (fun i => (apexContact left r i).den) at den
  change pointAt p (apexContact left r)=advance (rayAt p r).origin (rayAt p r).direction t at point
  let a := rayAt p r
  have heightZero : (advance a.origin a.direction t).2=0 := by
    rw [←point]
    change quad p (fun i => (apexContact left r i).y)/
      lin p (fun i => (apexContact left r i).den)=0
    have zeroAt (i : Corner) : (apexContact left r i).y.at p.u=0 := by
      obtain ⟨c0,c1,c2⟩ := of_decide_eq_true (all_get zero i)
      simp [Quadratic.at,c0,c1,c2]
    simp [quad,zeroAt]
  have endpoint : advance a.origin a.direction t=(0,0) := by
    have leftLine := on_support fit.line contact.2.1
    change sideValue (left:ℝ) (advance a.origin a.direction t)=0 at leftLine
    have x : (advance a.origin a.direction t).1=(left:ℝ)*(advance a.origin a.direction t).2 :=
      sub_eq_zero.mp leftLine
    rw [heightZero,mul_zero] at x
    exact Prod.ext x heightZero
  have rightStart : sideValue (right:ℝ) a.origin<0 := by
    have sign := quad_pos p west
    rw [quad_scale,signed_interp p (.tilt right) _ good.1] at sign
    change 0<((-1:ℚ):ℝ)*(sideValue (right:ℝ) a.origin*
      lin p (fun i => (r i).origin.den)) at sign
    rw [Rat.cast_neg,Rat.cast_one,neg_one_mul,←neg_mul] at sign
    exact neg_pos.mp ((mul_pos_iff_of_pos_right good.1).mp sign)
  have below : a.origin.2≤ceiling.at p.u := by
    have sign := quad_nonneg p low
    rw [quad_scale,signed_interp p (.flat ceiling) _ good.1] at sign
    change 0≤((-1:ℚ):ℝ)*((a.origin.2-ceiling.at p.u)*
      lin p (fun i => (r i).origin.den)) at sign
    rw [Rat.cast_neg,Rat.cast_one,neg_one_mul,←neg_mul,neg_sub] at sign
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left sign good.1)
  have falls : a.direction.2<0 := by
    have sign := lin_pos p down
    rw [lin_scale] at sign
    change 0<((-1:ℚ):ℝ)*a.direction.2 at sign
    rw [Rat.cast_neg,Rat.cast_one,neg_one_mul] at sign
    exact neg_pos.mp sign
  have ⟨reflectedRay,validBounce⟩ := bounce_interp p fit.line good den contact point
  exact ⟨t,contact,endpoint,rightStart,below,falls,_,validBounce,afterChecked,reflectedRay⟩

/-- The ray meets the left mirror at the apex and departs to the right. -/
def apexDeparture (left right lower : ℚ) (span : Option (Linear × Linear)) (r : BoxRay) : Bool :=
  apexApproach left right (.const lower) span (eastwardDeparture left right) r

theorem apex_departure_sound (p : Parameter) {left right lower : ℚ}
    {m : Mirror} {span : Option (Linear × Linear)} {r : BoxRay}
    (fit : ((⟨.tilt left,⟨none,none⟩,span⟩ : ContactRange)).Fits p.u m)
    (good : valid p r) (checked : apexDeparture left right lower span r=true) :
    let a := rayAt p r
    ∃ t, ClosedContact a m t ∧ advance a.origin a.direction t=(0,0) ∧
      sideValue (right:ℝ) a.origin<0 ∧ a.origin.2≤(lower:ℝ) ∧ a.direction.2<0 ∧
      let b := afterHit a m t
      0≤sideValue (left:ℝ) b.origin ∧ 0≤sideValue (right:ℝ) b.origin ∧
        0<b.direction.2 ∧ (right:ℝ)*b.direction.2<b.direction.1 := by
  obtain ⟨t,hit,apex,west,low,down,b,validBounce,east,ray⟩ :=
    apex_approach_sound p fit good checked
  have outward := eastward_departure_sound p validBounce east
  rw [ray] at outward
  exact ⟨t,hit,apex,west,by simpa using low,down,outward⟩

/-- A descending velocity moves to the right and away from the left tilt. -/
def southeastVelocity (left : ℚ) (r : BoxRay) : Bool :=
  all (fun i => ((r i).direction.2.scale (-1)).cubic.pos) &&
    all (fun i => (r i).direction.1.cubic.pos) &&
    all (fun i => (rate (.tilt left) (r i)).cubic.pos)

theorem southeast_velocity_sound (p : Parameter) {left : ℚ} {r : BoxRay}
    (checked : southeastVelocity left r=true) :
    (rayAt p r).direction.2<0 ∧ 0<(rayAt p r).direction.1 ∧
      0<sideValue (left:ℝ) (rayAt p r).direction := by
  simp only [southeastVelocity,Bool.and_eq_true] at checked
  obtain ⟨⟨falls,east⟩,away⟩ := checked
  have down := lin_pos p falls
  rw [lin_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul] at down
  have diverges := lin_pos p away
  rw [rate_interp p (.tilt left) r] at diverges
  exact ⟨neg_pos.mp down,lin_pos p east,diverges⟩

/-- The ray reaches the right far corner from inside the tilted supports. -/
def rightCornerAim (p q : ℚ) (far : Linear) (r : BoxRay) : Bool :=
  all (fun i => (quadToCubic ((far.mul (r i).origin.den).sub (r i).origin.y)).pos) &&
  all (fun i => (quadToCubic ((r i).origin.x.sub ((r i).origin.y.scale p))).nonneg) &&
  all (fun i => (r i).direction.2.cubic.pos) &&
  all (fun i => decide ((r i).invariant =
    far.mul (((r i).direction.2.scale q).sub (r i).direction.1)))

theorem right_corner_aim_sound (params : Parameter) {p q : ℚ} {far : Linear} {r : BoxRay}
    (validRay : valid params r) (certified : rightCornerAim p q far r=true) :
    let a := rayAt params r
    0≤sideValue (p:ℝ) a.origin ∧
      0<a.direction.2 ∧
      ∃ t>0, advance a.origin a.direction t=((q:ℝ)*far.at params.u,far.at params.u) := by
  simp only [rightCornerAim,Bool.and_eq_true] at certified
  obtain ⟨⟨⟨low,left⟩,rise⟩,aim⟩ := certified
  let a := rayAt params r
  have lowEnough := quad_pos params low
  have startsLeft := quad_nonneg params left
  have rising := lin_pos params rise
  have positive := validRay.1
  simp only [quad_sub,quad_mul,quad_scale] at lowEnough startsLeft
  have yLow : a.origin.2<far.at params.u := by
    apply (div_lt_iff₀ positive).mpr
    exact sub_pos.mp lowEnough
  have leftSide : 0≤sideValue (p:ℝ) a.origin := by
    apply sub_nonneg.mpr
    change (p:ℝ)*(quad params (fun i => (r i).origin.y)/lin params (fun i => (r i).origin.den)) ≤
      quad params (fun i => (r i).origin.x)/lin params (fun i => (r i).origin.den)
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (sub_nonneg.mp startsLeft) positive.le
  have equal : quad params (fun i => (r i).invariant) =
      quad params (fun i => far.mul (((r i).direction.2.scale q).sub (r i).direction.1)) := by
    congr 1
    funext i
    exact of_decide_eq_true (all_get aim i)
  simp only [quad_mul,lin_scale,lin_sub] at equal
  rw [validRay.2] at equal
  have aiming : a.origin.1*a.direction.2-a.origin.2*a.direction.1 =
      far.at params.u*((q:ℝ)*a.direction.2-a.direction.1) := by
    have angular_eq : angular a.origin a.direction =
        far.at params.u*((q:ℝ)*a.direction.2-a.direction.1) := equal
    dsimp [angular,moment] at angular_eq
    linarith only [angular_eq]
  have up : 0<a.direction.2 := rising
  let t := (far.at params.u-a.origin.2)/a.direction.2
  refine ⟨leftSide,up,t,div_pos (sub_pos.mpr yLow) up,?_⟩
  apply Prod.ext
  · change a.origin.1+t*a.direction.1=(q:ℝ)*far.at params.u
    apply mul_right_cancel₀ up.ne'
    dsimp [t]
    field_simp [up.ne']
    linarith only [aiming]
  · change a.origin.2+t*a.direction.2=far.at params.u
    dsimp [t]
    rw [div_mul_cancel₀ _ up.ne']
    ring


/-- The ray aims at the far corner with positive right-support rate. -/
def rightCornerArrival (p q : ℚ) (far : Linear) (r : BoxRay) : Bool :=
  rightCornerAim p q far r &&
    all (fun i => ((r i).direction.1.sub ((r i).direction.2.scale q)).cubic.pos)

theorem right_corner_arrival_sound (params : Parameter) {p q : ℚ} {far : Linear} {r : BoxRay}
    (validRay : valid params r) (certified : rightCornerArrival p q far r=true) :
    let a := rayAt params r
    0≤sideValue (p:ℝ) a.origin ∧
      0<a.direction.2 ∧ 0<sideValue (q:ℝ) a.direction ∧
      ∃ t>0, advance a.origin a.direction t=((q:ℝ)*far.at params.u,far.at params.u) := by
  obtain ⟨aim,outward⟩ := (Bool.and_eq_true _ _).mp certified
  obtain ⟨left,up,arrive⟩ := right_corner_aim_sound params validRay aim
  have diverges := lin_pos params outward
  simp only [lin_scale,lin_sub] at diverges
  exact ⟨left,up,diverges,arrive⟩

#print axioms right_corner_arrival_sound

/-- Accept a corner approach with safe departure rates after either
contact, regardless of its right-support rate. -/
def rightCornerArrivalWithRates (p q : ℚ) (far : Linear) (r : BoxRay) : Bool :=
  rightCornerAim p q far r &&
    all (fun i => ((r i).direction.1.add ((r i).direction.2.scale p)).cubic.pos) &&
    all (fun i => ((Support.tilt q).turn (r i).direction).2.cubic.pos) &&
    all (fun i =>
      let v := (Support.tilt q).turn (r i).direction
      (v.1.sub (v.2.scale p)).cubic.pos)

theorem right_corner_arrival_with_rates_sound (params : Parameter) {p q : ℚ}
    {far : Linear} {r : BoxRay} {m : Mirror} (line : side m (q:ℝ) 0)
    (validRay : valid params r) (certified : rightCornerArrivalWithRates p q far r=true) :
    let a := rayAt params r
    0≤sideValue (p:ℝ) a.origin ∧ 0<a.direction.2 ∧
      0<sideValue (p:ℝ) (a.direction.1,-a.direction.2) ∧
      0<(reflected m a.direction).2 ∧ 0<sideValue (p:ℝ) (reflected m a.direction) ∧
      ∃ t>0, advance a.origin a.direction t=((q:ℝ)*far.at params.u,far.at params.u) := by
  simp only [rightCornerArrivalWithRates,Bool.and_eq_true] at certified
  obtain ⟨⟨⟨aim,farLeft⟩,tiltUp⟩,tiltLeft⟩ := certified
  obtain ⟨left,up,arrive⟩ := right_corner_aim_sound params validRay aim
  have farRate := lin_pos params farLeft
  simp only [lin_add,lin_scale] at farRate
  have upAfter := lin_pos params tiltUp
  have leftAfter := lin_pos params tiltLeft
  simp only [lin_sub,lin_scale] at leftAfter
  have turn := turn_interp params (f := .tilt q) line r (fun i => (r i).origin)
  change (lin params (fun i => ((Support.tilt q).turn (r i).direction).1),
    lin params (fun i => ((Support.tilt q).turn (r i).direction).2))=
    reflected m (rayAt params r).direction at turn
  refine ⟨left,up,?_,?_,?_,arrive⟩
  · change 0<lin params (fun i => (r i).direction.1)-(p:ℝ)*(-lin params (fun i => (r i).direction.2))
    linarith only [farRate]
  · rw [←turn]
    exact upAfter
  · rw [←turn]
    exact leftAfter

#print axioms right_corner_arrival_with_rates_sound

/-- A certified corner arrival whose final leg starts above the near mirror. -/
def upperRightArrival (p q near : ℚ) (far : Linear) (r : BoxRay) : Bool :=
  all (fun i => (quadToCubic ((r i).origin.y.sub (((r i).origin.den.scale near).quad))).nonneg) &&
    rightCornerArrival p q far r

theorem upper_right_arrival_sound (params : Parameter) {p q near : ℚ} {far : Linear} {r : BoxRay}
    (validRay : valid params r) (certified : upperRightArrival p q near far r=true) :
    let a := rayAt params r
    (near:ℝ)≤a.origin.2 ∧ 0≤sideValue (p:ℝ) a.origin ∧
      0<a.direction.2 ∧ 0<sideValue (q:ℝ) a.direction ∧
      ∃ t>0, advance a.origin a.direction t=((q:ℝ)*far.at params.u,far.at params.u) := by
  obtain ⟨high,aim⟩ := (Bool.and_eq_true _ _).mp certified
  have highEnough := quad_nonneg params high
  simp only [quad_sub,quad_of_lin,lin_scale] at highEnough
  exact ⟨(le_div_iff₀ validRay.1).mpr (sub_nonneg.mp highEnough),
    right_corner_arrival_sound params validRay aim⟩

private def projectionNumerator (level : Linear) (sample : Sample) : Quadratic :=
  sample.invariant.add (level.mul sample.direction.1)

/-- For a rising ray, the horizontal crossing falls outside the possible
segment extent at every point in the parameter box. -/
def missesHorizontal (level : Linear) (bounds : Bounds) (r : BoxRay) : Bool :=
  bounds.lower.any (fun lo =>
    all (fun i => (quadToCubic ((lo.mul (r i).direction.2).sub (projectionNumerator level (r i)))).pos)) ||
  bounds.upper.any (fun hi =>
    all (fun i => (quadToCubic ((projectionNumerator level (r i)).sub (hi.mul (r i).direction.2))).pos))

theorem misses_horizontal_sound (params : Parameter) {m : Mirror} {r : BoxRay}
    {bounds : Bounds} {level : Linear} {t : ℝ}
    (fits : (⟨.flat level,bounds,none⟩ : ContactRange).Fits params.u m)
    (good : valid params r) (rising : 0<(rayAt params r).direction.2)
    (miss : missesHorizontal level bounds r=true) : ¬ClosedContact (rayAt params r) m t := by
  intro hit
  let a := rayAt params r
  let z := advance a.origin a.direction t
  have lev : z.2=level.at params.u := ObtuseDirectTipAim.level_at_closed_point fits.line hit.2.1
  have tDy : t*a.direction.2=level.at params.u-a.origin.2 := by
    change a.origin.2+t*a.direction.2=level.at params.u at lev
    linarith only [lev]
  have eq : z.1*a.direction.2=quad params (fun i => projectionNumerator level (r i)) := by
    simp only [projectionNumerator,quad_add,quad_mul,good.2]
    change (a.origin.1+t*a.direction.1)*a.direction.2 =
      angular a.origin a.direction+level.at params.u*a.direction.1
    calc
      _ = a.origin.1*a.direction.2+(t*a.direction.2)*a.direction.1 := by ring
      _ = _ := by rw [tDy]; simp [angular,moment]; ring
  have allowed : bounds.holds params.u z.1 := fits.limits z hit.2.1
  rcases (Bool.or_eq_true _ _).mp miss with low | high
  · cases limit : bounds.lower with
    | none => simp [limit,Option.any] at low
    | some lo =>
      have h := quad_pos params (show all (fun i =>
        (quadToCubic ((lo.mul (r i).direction.2).sub (projectionNumerator level (r i)))).pos)=true by
          simpa [limit,Option.any] using low)
      simp only [quad_sub,quad_mul,←eq] at h
      have goodOrder := mul_le_mul_of_nonneg_right (allowed.1 lo limit) rising.le
      exact (not_lt_of_ge goodOrder) (sub_pos.mp h)
  · cases limit : bounds.upper with
    | none => simp [limit,Option.any] at high
    | some hi =>
      have h := quad_pos params (show all (fun i =>
        (quadToCubic ((projectionNumerator level (r i)).sub (hi.mul (r i).direction.2))).pos)=true by
          simpa [limit,Option.any] using high)
      simp only [quad_sub,quad_mul,←eq] at h
      have goodOrder := mul_le_mul_of_nonneg_right (allowed.2 hi limit) rising.le
      exact (not_lt_of_ge goodOrder) (sub_pos.mp h)

#print axioms upper_right_arrival_sound
#print axioms misses_horizontal_sound

private def crossingPastInterpolatedUpper (level lo hi : Linear) (below above : Sample) : Bool :=
  let n0 := projectionNumerator level below
  let n1 := projectionNumerator level above
  let v0 := below.direction.2
  let v1 := above.direction.2
  let left := n0.sub (lo.mul v0)
  let right := n1.sub (hi.mul v1)
  let middle := ((n0.add n1).sub ((lo.mul v1).add (hi.mul v0))).scale (1/2)
  (quadToCubic left).pos && (quadToCubic middle).pos && (quadToCubic right).pos

private theorem crossingPastInterpolatedUpper_pos (p : Parameter)
    {level lo hi : Linear} {below above : Sample}
    (check : crossingPastInterpolatedUpper level lo hi below above=true) :
    0<mix p.y ((projectionNumerator level below).at p.u) ((projectionNumerator level above).at p.u) -
      mix p.y (lo.at p.u) (hi.at p.u) * mix p.y (below.direction.2.at p.u) (above.direction.2.at p.u) := by
  simp only [crossingPastInterpolatedUpper,Bool.and_eq_true] at check
  obtain ⟨⟨left,middle⟩,right⟩ := check
  have leftPos := pos_at p.uPos p.uLe left
  have midPos := pos_at p.uPos p.uLe middle
  have rightPos := pos_at p.uPos p.uLe right
  simp only [quadToCubic_at,ReflectingPolynomialCertificate.quad_sub,
    ReflectingPolynomialCertificate.quad_add,ReflectingPolynomialCertificate.quad_scale,
    ReflectingPolynomialCertificate.linear_mul,Rat.cast_div,Rat.cast_one] at leftPos midPos rightPos
  have identity (c a b d e v w : ℝ) :
      mix c a b-mix c d e*mix c v w =
        mix c (mix c (a-d*v) ((a+b-(d*w+e*v))/2))
          (mix c ((a+b-(d*w+e*v))/2) (b-e*w)) := by
    simp only [mix]
    ring
  rw [identity]
  exact mix_pos p.yBounds (mix_pos p.yBounds leftPos (by linarith only [midPos]))
    (mix_pos p.yBounds (by linarith only [midPos]) rightPos)

/-- Certify that the horizontal crossing lies to the right of an upper
endpoint bound that varies affinely with the source height coordinate. -/
def missesHorizontalPastInterpolatedUpper (level lo hi : Linear) (r : BoxRay) : Bool :=
  crossingPastInterpolatedUpper level lo hi (r .sw) (r .nw) &&
    crossingPastInterpolatedUpper level lo hi (r .se) (r .ne)

theorem misses_horizontal_past_interpolated_upper_sound (p : Parameter)
    {m : Mirror} {level lo hi : Linear} {r : BoxRay} {t : ℝ}
    (support : base m (level.at p.u))
    (bound : ∀ z∈m.closedSegment, z.1≤mix p.y (lo.at p.u) (hi.at p.u))
    (good : valid p r) (rising : 0<(rayAt p r).direction.2)
    (miss : missesHorizontalPastInterpolatedUpper level lo hi r=true) :
    ¬ClosedContact (rayAt p r) m t := by
  intro hit
  obtain ⟨west,east⟩ := (Bool.and_eq_true _ _).mp miss
  have goodWest := crossingPastInterpolatedUpper_pos p west
  have goodEast := crossingPastInterpolatedUpper_pos p east
  have gap := mix_pos p.xBounds goodWest goodEast
  have crossing : 0<quad p (fun i => projectionNumerator level (r i)) -
      mix p.y (lo.at p.u) (hi.at p.u)*(rayAt p r).direction.2 := by
    change 0<blend p (fun i => (projectionNumerator level (r i)).at p.u) -
      mix p.y (lo.at p.u) (hi.at p.u)*blend p (fun i => (r i).direction.2.at p.u)
    convert gap using 1
    simp only [blend,mix]
    ring
  let a := rayAt p r
  let z := advance a.origin a.direction t
  have lev : z.2=level.at p.u := ObtuseDirectTipAim.level_at_closed_point support hit.2.1
  have tDy : t*a.direction.2=level.at p.u-a.origin.2 := by
    change a.origin.2+t*a.direction.2=level.at p.u at lev
    linarith only [lev]
  have eq : z.1*a.direction.2=quad p (fun i => projectionNumerator level (r i)) := by
    simp only [projectionNumerator,quad_add,quad_mul,good.2]
    change (a.origin.1+t*a.direction.1)*a.direction.2 =
      angular a.origin a.direction+level.at p.u*a.direction.1
    calc
      _ = a.origin.1*a.direction.2+(t*a.direction.2)*a.direction.1 := by ring
      _ = _ := by rw [tDy]; simp [angular,moment]; ring
  have order := mul_le_mul_of_nonneg_right (bound _ hit.2.1) rising.le
  rw [eq] at order
  exact (not_lt_of_ge order) (sub_pos.mp crossing)

#print axioms misses_horizontal_past_interpolated_upper_sound

theorem moving_of_check (p : Parameter) {m : ℕ} {ranges : Fin m → ContactRange}
    {r : BoxRay} {budget : ℕ} (checked : check ranges budget r=true) :
    (rayAt p r).direction≠(0,0) := by
  have motion : moves r=true := by
    cases budget <;> simp only [check,checkWith,Bool.and_eq_true] at checked <;> exact checked.1
  exact moves_at p motion

/-- Check the continuation after an independently established first contact. -/
def checkAfterFirst {m : ℕ} (ranges : Fin m → ContactRange) (i : Fin m)
    (budget : ℕ) (r : BoxRay) : Bool :=
  match candidate (ranges i) r with
  | some (some z) => check ranges budget (fun j => bounce (ranges i).face (r j) (z j))
  | _ => false

theorem check_after_first_sound (p : Parameter) {n m : ℕ} {ranges : Fin m → ContactRange}
    {ms : Fin n → Mirror} {index : Fin m → Fin n} {r : BoxRay} {budget : ℕ} {i : Fin m} {t : ℝ}
    (covers : Function.Surjective index) (fits : ∀ i, (ranges i).Fits p.u (ms (index i)))
    (validRay : valid p r) (first : ClosedFirst ms (rayAt p r) (index i) t)
    (checked : checkAfterFirst ranges i budget r=true) :
    EscapesWithReflectingTips ms (rayAt p r) := by
  cases e : candidate (ranges i) r with
  | none => simp [checkAfterFirst,e] at checked
  | some result =>
    obtain ⟨z,rfl,den,point⟩ := candidate_of_contact p (fits i) validRay e first.1
    obtain ⟨state,good⟩ := bounce_interp p (fits i).line validRay den first.1 point
    have tail := check_sound p covers fits good (by simpa only [checkAfterFirst,e] using checked)
    exact ObtuseDirectTipEscape.reflect_and_escape first (state ▸ tail)

end OMA.S_mo_286155.ReflectingPolynomialCertificate.SourceBox
