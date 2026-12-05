import MirrorAffineBounds
import MirrorInteriorLeg

namespace OMA.S_mo_286155.ObtuseApexChart

open MirrorAffineBounds MirrorInteriorLeg MirrorProjectionBounds
open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions

inductive Wall where
  | left
  | near
  deriving DecidableEq

def Wall.index : Wall → Fin 4
  | .left => 0
  | .near => 2

structure Chart where
  ox : Affine
  oy : Affine
  tx : ℚ
  ty : ℚ

def leftX (x y : Affine) : Affine := (x.scale (35/37)).add (y.scale (-12/37))
def leftY (x y : Affine) : Affine := (x.scale (-12/37)).add (y.scale (-35/37))

def Chart.bounce (f : Chart) : Wall → Chart
  | .left => ⟨leftX f.ox f.oy,leftY f.ox f.oy,(35*f.tx-12*f.ty)/37,(-12*f.tx-35*f.ty)/37⟩
  | .near => ⟨f.ox,(Affine.lit 2).sub f.oy,f.tx,2-f.ty⟩

def Chart.rate (f : Chart) : Wall → ℚ
  | .left => f.tx+6*f.ty
  | .near => f.ty-1

def Chart.clock (f : Chart) (wall : Wall) : Affine :=
  let n := match wall with
    | .left => f.ox.add (f.oy.scale 6)
    | .near => f.oy.sub (Affine.lit 1)
  n.scale (-1/f.rate wall)

def Chart.numX (f : Chart) (u : Affine) : Affine := f.ox.add (u.scale f.tx)
def Chart.numY (f : Chart) (u : Affine) : Affine := f.oy.add (u.scale f.ty)
def denominator (u : Affine) : Affine := (Affine.lit 1).add u

noncomputable def Chart.origin (f : Chart) (x y : ℝ) : Point := (f.ox.value x y,f.oy.value x y)
noncomputable def Chart.target (f : Chart) : Point := (f.tx,f.ty)
noncomputable def Chart.direction (f : Chart) (x y : ℝ) : Point :=
  (f.target.1-(f.origin x y).1,f.target.2-(f.origin x y).2)

noncomputable def time (u : ℝ) := u/(1+u)

noncomputable def Chart.atClock (f : Chart) (x y t : ℝ) : Ray :=
  ⟨advance (f.origin x y) (f.direction x y) t,f.direction x y⟩

noncomputable def Chart.ray (f : Chart) (x y u : ℝ) : Ray := f.atClock x y (time u)

theorem time_order {a b : ℝ} (ha : 0≤a) (hb : a<b) : time a<time b := by
  unfold time
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [hb,mul_comm a b]

theorem homogenize (f : Chart) (u : Affine) {x y : ℝ} (pos : 0≤u.value x y) :
    (f.ray x y (u.value x y)).origin =
      ((f.numX u).value x y/(denominator u).value x y,
       (f.numY u).value x y/(denominator u).value x y) := by
  have nz : 1+u.value x y≠0 := by linarith
  apply Prod.ext <;>
    simp [Chart.ray,Chart.atClock,Chart.origin,Chart.target,Chart.direction,time,advance,Chart.numX,Chart.numY,denominator] <;>
    field_simp [nz] <;> ring

theorem candidate_line {f : Chart} {wall : Wall} {x y : ℝ} (existsLine : f.rate wall≠0)
    (pos : 0≤(f.clock wall).value x y) :
    let z := (f.ray x y ((f.clock wall).value x y)).origin
    match wall with
    | .left => z.1=(-6)*z.2 ∧ sideValue (-6) (f.direction x y)≠0
    | .near => z.2=1 ∧ (f.direction x y).2≠0 := by
  let u := (f.clock wall).value x y
  have nz : 1+u≠0 := by linarith
  have point := homogenize f (f.clock wall) pos
  have xpos : (f.numX (f.clock wall)).value x y=f.ox.value x y+(f.tx:ℝ)*u := by simp [Chart.numX,u]
  have ypos : (f.numY (f.clock wall)).value x y=f.oy.value x y+(f.ty:ℝ)*u := by simp [Chart.numY,u]
  rw [xpos,ypos,show (denominator (f.clock wall)).value x y=1+u by simp [denominator,u]] at point
  cases wall with
  | left =>
    have d : (f.tx:ℝ)+6*(f.ty:ℝ)≠0 := by exact_mod_cast existsLine
    have eq : u*((f.tx:ℝ)+6*(f.ty:ℝ))= -(f.ox.value x y+6*f.oy.value x y) := by
      dsimp only [u,Chart.clock,Chart.rate]
      simp only [Affine.value_scale,Affine.value_add,Rat.cast_div,Rat.cast_neg,Rat.cast_one,
        Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
      field_simp [d] <;> ring
    dsimp only
    rw [point]
    constructor
    · field_simp [nz]
      nlinarith only [eq]
    · intro stopped
      dsimp [sideValue,Chart.direction,Chart.target,Chart.origin] at stopped
      have zero : ((f.tx:ℝ)+6*(f.ty:ℝ))*(1+u)=0 := by nlinarith only [eq,stopped]
      exact (mul_ne_zero d nz) zero
  | near =>
    have d : (f.ty:ℝ)-1≠0 := by exact_mod_cast existsLine
    have eq : u*((f.ty:ℝ)-1)=1-f.oy.value x y := by
      dsimp only [u,Chart.clock,Chart.rate]
      simp only [Affine.value_scale,Affine.value_sub,Affine.value_lit,Rat.cast_div,Rat.cast_neg,
        Rat.cast_one,Rat.cast_sub]
      field_simp [d] <;> ring
    dsimp only
    rw [point]
    constructor
    · field_simp [nz]
      linarith only [eq]
    · intro stopped
      dsimp [Chart.direction,Chart.target,Chart.origin] at stopped
      have zero : ((f.ty:ℝ)-1)*(1+u)=0 := by nlinarith only [eq,stopped]
      exact (mul_ne_zero d nz) zero

private theorem chart_geometry (f : Chart) {ms : Fin 4 → Mirror} {q K : ℝ}
    (geo : Layout ms (-6) q 1 K) (wall : Wall) (x y : ℝ) :
    (f.bounce wall).origin x y=ObtuseTwoGlue.image (ms wall.index) (f.origin x y) ∧
    (f.bounce wall).target=ObtuseTwoGlue.image (ms wall.index) f.target := by
  cases wall with
  | left =>
    have imageFormula (z : Point) : ObtuseTwoGlue.image (ms 0) z=
        ((35*z.1-12*z.2)/37,(-12*z.1-35*z.2)/37) := by
      rw [ObtuseTipProjectionPair.image_eq_reflected_of_support geo.left]
      obtain ⟨h,v⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.left z
      apply Prod.ext <;> dsimp only
      · linarith only [h]
      · linarith only [v]
    constructor
    · rw [show Wall.left.index=0 from rfl,imageFormula]
      apply Prod.ext <;> norm_num [Chart.bounce,Chart.origin,leftX,leftY] <;> ring
    · rw [show Wall.left.index=0 from rfl,imageFormula]
      apply Prod.ext <;> norm_num [Chart.bounce,Chart.target] <;> ring
  | near =>
    have imageFormula (z : Point) : ObtuseTwoGlue.image (ms 2) z=(z.1,2-z.2) := by
      unfold ObtuseTwoGlue.image RaySegmentTest.toward
      rw [TrapezoidBase.reflected_base geo.near]
      apply Prod.ext <;> dsimp [advance]
      · ring
      · rw [geo.near.1]
        ring
    constructor
    · simp [Wall.index,Chart.origin,Chart.bounce,imageFormula]
    · simp [Wall.index,Chart.target,Chart.bounce,imageFormula]

theorem direction_after (f : Chart) {ms : Fin 4 → Mirror} {q K : ℝ}
    (geo : Layout ms (-6) q 1 K) (wall : Wall) (x y : ℝ) :
    (f.bounce wall).direction x y=reflected (ms wall.index) (f.direction x y) := by
  obtain ⟨old,aim⟩ := chart_geometry f geo wall x y
  have reaches : advance (f.origin x y) (f.direction x y) 1=f.target := by
    apply Prod.ext <;> dsimp [advance,Chart.direction] <;> ring
  have mapped := ObtuseTwoGlue.image_advance (ms wall.index) (f.origin x y) (f.direction x y) 1
  rw [reaches,←old,←aim] at mapped
  apply Prod.ext
  · have horizontal := congrArg Prod.fst mapped
    dsimp [Chart.direction,advance] at *
    linarith only [horizontal]
  · have vertical := congrArg Prod.snd mapped
    dsimp [Chart.direction,advance] at *
    linarith only [vertical]

theorem after_contact (f : Chart) {ms : Fin 4 → Mirror} {q K : ℝ}
    (geo : Layout ms (-6) q 1 K) (wall : Wall) (x y a b : ℝ)
    (hit : ClosedContact (f.atClock x y a) (ms wall.index) (b-a)) :
    afterHit (f.atClock x y a) (ms wall.index) (b-a)=(f.bounce wall).atClock x y b := by
  have origin := virtual_origin_after_contact
    (o := f.origin x y) (T := a) rfl hit
  have dir := direction_after f geo wall x y
  have op := (chart_geometry f geo wall x y).1
  have actualDir : (afterHit (f.atClock x y a) (ms wall.index) (b-a)).direction =
      (f.bounce wall).direction x y := dir.symm
  have actualOrigin : (afterHit (f.atClock x y a) (ms wall.index) (b-a)).origin =
      ((f.bounce wall).atClock x y b).origin := by
    dsimp only at origin
    rw [←op,actualDir,show a+(b-a)=b by ring] at origin
    exact origin
  have eq : ∀ r s : Ray, r.origin=s.origin → r.direction=s.direction → r=s := by
    rintro ⟨rOrigin,rDir⟩ ⟨sOrigin,sDir⟩ h₁ h₂
    simpa only [Ray.mk.injEq] using And.intro h₁ h₂
  exact eq _ _ actualOrigin actualDir

#print axioms after_contact

end OMA.S_mo_286155.ObtuseApexChart
