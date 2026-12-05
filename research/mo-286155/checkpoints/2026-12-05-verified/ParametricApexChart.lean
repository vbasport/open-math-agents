import MirrorSlopeAffine
import ObtuseApexChart

namespace OMA.S_mo_286155.ParametricApexChart

open MirrorSlopeArithmetic MirrorInteriorLeg MirrorProjectionBounds
open ObtuseApexChart (Wall time time_order)
open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions

abbrev Target := Expr × Expr

def aCoeff : Expr :=
  let sq := Expr.slope.mul Expr.slope
  (sq.sub (.lit 1)).div (sq.add (.lit 1))

def bCoeff : Expr :=
  let sq := Expr.slope.mul Expr.slope
  ((Expr.lit 2).mul .slope).div (sq.add (.lit 1))

def reflectTarget (wall : Wall) (t : Target) : Target :=
  match wall with
  | .left => ((aCoeff.mul t.1).add (bCoeff.mul t.2),
      (bCoeff.mul t.1).sub (aCoeff.mul t.2))
  | .near => (t.1,(Expr.lit 2).sub t.2)

def aim : ℕ → Target
  | 0 => (.lit 0,.lit 0)
  | n+1 => reflectTarget .left (reflectTarget .near (aim n))

noncomputable def targetValue (t : Target) (p : ℝ) : Point := (t.1.eval p,t.2.eval p)

structure Chart where
  ox : Aff
  oy : Aff
  target : Target

def Chart.bounce (f : Chart) (wall : Wall) (t : Target) : Chart :=
  match wall with
  | .left => ⟨(f.ox.scale aCoeff).add (f.oy.scale bCoeff),
                (f.ox.scale bCoeff).sub (f.oy.scale aCoeff),t⟩
  | .near => ⟨f.ox,(Aff.lit (.lit 2)).sub f.oy,t⟩


def Chart.rate (f : Chart) (wall : Wall) : Expr :=
  match wall with
  | .left => f.target.1.sub (Expr.slope.mul f.target.2)
  | .near => f.target.2.sub (.lit 1)

def Chart.clock (f : Chart) (wall : Wall) : Aff :=
  let n := match wall with
    | .left => f.ox.sub (f.oy.scale .slope)
    | .near => f.oy.sub (Aff.lit (.lit 1))
  n.scale ((Expr.lit (-1)).div (f.rate wall))

def Chart.numX (f : Chart) (u : Aff) : Aff := f.ox.add (u.scale f.target.1)
def Chart.numY (f : Chart) (u : Aff) : Aff := f.oy.add (u.scale f.target.2)
def denominator (u : Aff) : Aff := (Aff.lit (.lit 1)).add u

noncomputable def Chart.origin (f : Chart) (p x y : ℝ) : Point :=
  (f.ox.value p x y,f.oy.value p x y)

noncomputable def Chart.direction (f : Chart) (p x y : ℝ) : Point :=
  (f.target.1.eval p-(f.origin p x y).1,f.target.2.eval p-(f.origin p x y).2)

noncomputable def Chart.atClock (f : Chart) (p x y t : ℝ) : Ray :=
  ⟨advance (f.origin p x y) (f.direction p x y) t,f.direction p x y⟩

noncomputable def Chart.ray (f : Chart) (p x y u : ℝ) : Ray := f.atClock p x y (time u)

theorem homogenize (f : Chart) (u : Aff) {p x y : ℝ} (pos : 0≤u.value p x y) :
    (f.ray p x y (u.value p x y)).origin =
      ((f.numX u).value p x y/(denominator u).value p x y,
       (f.numY u).value p x y/(denominator u).value p x y) := by
  have nz : 1+u.value p x y≠0 := by linarith
  apply Prod.ext <;>
    simp [Chart.ray,Chart.atClock,Chart.origin,Chart.direction,time,advance,
      Chart.numX,Chart.numY,denominator,Expr.eval] <;> field_simp [nz] <;> ring

theorem candidate_line {f : Chart} {wall : Wall} {p x y : ℝ}
    (moves : (f.rate wall).eval p≠0) (pos : 0≤(f.clock wall).value p x y) :
    let z := (f.ray p x y ((f.clock wall).value p x y)).origin
    match wall with
    | .left => z.1=p*z.2 ∧ sideValue p (f.direction p x y)≠0
    | .near => z.2=1 ∧ (f.direction p x y).2≠0 := by
  let u := (f.clock wall).value p x y
  have nz : 1+u≠0 := by linarith
  have point := homogenize f (f.clock wall) pos
  have xpos : (f.numX (f.clock wall)).value p x y=f.ox.value p x y+f.target.1.eval p*u := by
    simp [Chart.numX,u]
  have ypos : (f.numY (f.clock wall)).value p x y=f.oy.value p x y+f.target.2.eval p*u := by
    simp [Chart.numY,u]
  rw [xpos,ypos,show (denominator (f.clock wall)).value p x y=1+u by simp [denominator,u,Expr.eval]] at point
  cases wall with
  | left =>
    have d : f.target.1.eval p-p*f.target.2.eval p≠0 := by simpa [Chart.rate,Expr.eval] using moves
    have eq : u*(f.target.1.eval p-p*f.target.2.eval p)= -(f.ox.value p x y-p*f.oy.value p x y) := by
      dsimp only [u,Chart.clock,Chart.rate]
      simp only [Aff.value_scale,Aff.value_sub,Expr.eval_div,Expr.eval_sub,Expr.eval]
      push_cast
      field_simp [d] <;> ring
    dsimp only
    rw [point]
    constructor
    · field_simp [nz]
      nlinarith only [eq]
    · intro stopped
      dsimp [sideValue,Chart.direction,Chart.origin] at stopped
      have zero : (f.target.1.eval p-p*f.target.2.eval p)*(1+u)=0 := by
        nlinarith only [eq,stopped]
      exact (mul_ne_zero d nz) zero
  | near =>
    have d : f.target.2.eval p-1≠0 := by simpa [Chart.rate,Expr.eval] using moves
    have eq : u*(f.target.2.eval p-1)=1-f.oy.value p x y := by
      dsimp only [u,Chart.clock,Chart.rate]
      simp only [Aff.value_scale,Aff.value_sub,Aff.value_lit,Expr.eval_div,Expr.eval_sub,Expr.eval]
      push_cast
      field_simp [d] <;> ring
    dsimp only
    rw [point]
    constructor
    · field_simp [nz]
      linarith only [eq]
    · intro stopped
      dsimp [Chart.direction,Chart.origin] at stopped
      have zero : (f.target.2.eval p-1)*(1+u)=0 := by nlinarith only [eq,stopped]
      exact (mul_ne_zero d nz) zero

private theorem left_image {m : Mirror} {p : ℝ} (line : side m p 0) (z : Point) :
    ObtuseTwoGlue.image m z=
      (aCoeff.eval p*z.1+bCoeff.eval p*z.2,bCoeff.eval p*z.1-aCoeff.eval p*z.2) := by
  rw [ObtuseTipProjectionPair.image_eq_reflected_of_support line]
  obtain ⟨h,v⟩ := ObtuseDirectTipEscape.reflection_coordinates line z
  have den : 1+p*p≠0 := (AcuteCapRates.denom_pos p).ne'
  apply Prod.ext <;> dsimp only [Prod.fst,Prod.snd]
  · norm_num [aCoeff,bCoeff,Expr.eval]
    field_simp [den]
    nlinarith only [h]
  · norm_num [aCoeff,bCoeff,Expr.eval]
    field_simp [den]
    nlinarith only [v]

private theorem near_image {m : Mirror} (line : base m 1) (z : Point) :
    ObtuseTwoGlue.image m z=(z.1,2-z.2) := by
  unfold ObtuseTwoGlue.image RaySegmentTest.toward
  rw [TrapezoidBase.reflected_base line]
  apply Prod.ext <;> dsimp [advance]
  · ring
  · rw [line.1]
    ring

theorem reflectTarget_real {ms : Fin 4 → Mirror} {p q K : ℝ}
    (geo : Layout ms p q 1 K) (wall : Wall) (t : Target) :
    targetValue (reflectTarget wall t) p=ObtuseTwoGlue.image (ms wall.index) (targetValue t p) := by
  cases wall
  · rw [show Wall.left.index=0 from rfl,left_image geo.left]
    rfl
  · rw [show Wall.near.index=2 from rfl,near_image geo.near]
    norm_num [targetValue,reflectTarget,Expr.eval]

theorem origin_after (f : Chart) {ms : Fin 4 → Mirror} {p q K : ℝ}
    (geo : Layout ms p q 1 K) (wall : Wall) (t : Target) (x y : ℝ) :
    (f.bounce wall t).origin p x y=ObtuseTwoGlue.image (ms wall.index) (f.origin p x y) := by
  cases wall
  · rw [show Wall.left.index=0 from rfl,left_image geo.left]
    simp [Chart.origin,Chart.bounce]
  · rw [show Wall.near.index=2 from rfl,near_image geo.near]
    norm_num [Chart.origin,Chart.bounce,Expr.eval]

private theorem image_twice (m : Mirror) (z : Point) :
    ObtuseTwoGlue.image m (ObtuseTwoGlue.image m z)=z := by
  have src : ObtuseTwoGlue.image m m.startPoint=m.startPoint :=
    ObtuseTwoGlue.image_fixes_closed m _ ⟨0,le_rfl,zero_le_one,by simp [advance]⟩
  unfold ObtuseTwoGlue.image at ⊢
  change ObtuseTwoGlue.image m (advance m.startPoint
      (reflected m (RaySegmentTest.toward m.startPoint z)) 1)=z
  rw [ObtuseTwoGlue.image_advance,src,MirrorWordUnfold.mirror_involution]
  apply Prod.ext <;> dsimp [advance,RaySegmentTest.toward] <;> ring

theorem next_left_target {ms : Fin 4 → Mirror} {p q K : ℝ}
    (geo : Layout ms p q 1 K) (n : ℕ) :
    targetValue (reflectTarget .near (aim n)) p=
      ObtuseTwoGlue.image (ms 0) (targetValue (aim (n+1)) p) := by
  change targetValue (reflectTarget .near (aim n)) p=
    ObtuseTwoGlue.image (ms Wall.left.index)
      (targetValue (reflectTarget .left (reflectTarget .near (aim n))) p)
  rw [reflectTarget_real geo .left,image_twice]

theorem next_near_target {ms : Fin 4 → Mirror} {p q K : ℝ}
    (geo : Layout ms p q 1 K) (n : ℕ) :
    targetValue (aim n) p=ObtuseTwoGlue.image (ms 2) (targetValue (reflectTarget .near (aim n)) p) := by
  change _=ObtuseTwoGlue.image (ms Wall.near.index) _
  rw [reflectTarget_real geo .near,image_twice]

theorem direction_after (f : Chart) {ms : Fin 4 → Mirror} {p q K : ℝ}
    (geo : Layout ms p q 1 K) (wall : Wall) (t : Target) (x y : ℝ)
    (target : targetValue t p=ObtuseTwoGlue.image (ms wall.index) (targetValue f.target p)) :
    (f.bounce wall t).direction p x y=reflected (ms wall.index) (f.direction p x y) := by
  have origin := origin_after f geo wall t x y
  have reaches : advance (f.origin p x y) (f.direction p x y) 1=targetValue f.target p := by
    apply Prod.ext <;> dsimp [advance,Chart.direction,targetValue] <;> ring
  have mapped := ObtuseTwoGlue.image_advance (ms wall.index) (f.origin p x y) (f.direction p x y) 1
  rw [reaches,←origin,←target] at mapped
  apply Prod.ext
  · have horizontal := congrArg Prod.fst mapped
    cases wall <;> dsimp [Chart.direction,Chart.bounce,targetValue,advance] at * <;> linarith only [horizontal]
  · have vertical := congrArg Prod.snd mapped
    cases wall <;> dsimp [Chart.direction,Chart.bounce,targetValue,advance] at * <;> linarith only [vertical]

theorem after_contact (f : Chart) {ms : Fin 4 → Mirror} {p q K : ℝ}
    (geo : Layout ms p q 1 K) (wall : Wall) (t : Target) (x y a b : ℝ)
    (target : targetValue t p=ObtuseTwoGlue.image (ms wall.index) (targetValue f.target p))
    (hit : ClosedContact (f.atClock p x y a) (ms wall.index) (b-a)) :
    afterHit (f.atClock p x y a) (ms wall.index) (b-a)=(f.bounce wall t).atClock p x y b := by
  have origin := virtual_origin_after_contact (o := f.origin p x y) (T := a) rfl hit
  have dir := direction_after f geo wall t x y target
  have op := origin_after f geo wall t x y
  have actualDir : (afterHit (f.atClock p x y a) (ms wall.index) (b-a)).direction =
      (f.bounce wall t).direction p x y := dir.symm
  have actualOrigin : (afterHit (f.atClock p x y a) (ms wall.index) (b-a)).origin =
      ((f.bounce wall t).atClock p x y b).origin := by
    dsimp only at origin
    rw [←op,actualDir,show a+(b-a)=b by ring] at origin
    exact origin
  have eq : ∀ r s : Ray, r.origin=s.origin → r.direction=s.direction → r=s := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h₁ h₂
    simpa only [Ray.mk.injEq] using And.intro h₁ h₂
  exact eq _ _ actualOrigin actualDir

#print axioms after_contact

end OMA.S_mo_286155.ParametricApexChart
