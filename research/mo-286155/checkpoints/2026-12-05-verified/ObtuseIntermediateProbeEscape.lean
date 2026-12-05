import ObtuseHorizontalProbe

namespace OMA.S_mo_286155.ObtuseIntermediateProbeEscape

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions
open AdaptiveApex ReflectingCornerEscapeFan ObtuseApexEscapeFan ObtuseApexDeparture ObtuseHorizontalProbe
open ObtuseDirectTipAim ObtuseDirectTipEscape
open ReflectingPolynomialCertificate
open ReflectingPolynomialCertificate.SourceBox (BoxRay Corner Parameter lin mix pointAt quad rayAt valid)

structure EndpointConstraints where
  leftCeiling : Option ℚ := none
  rightCeiling : Option ℚ := none
  farFloor : Option ℚ := none
  farCeiling : Option ℚ := none
  rightLowerCover : Option ℚ := none
  rightUpperCover : Option ℚ := none
  leftUpperCover : Option ℚ := none
  farLowerCover : Option ℚ := none
  farUpperCover : Option ℚ := none

structure EndpointConstraints.Fits (c : EndpointConstraints) (ms : Fin 4 → Mirror) (K : ℝ)
    : Prop where
  leftCeiling : ∀ a, c.leftCeiling=some a → max (ms 0).startPoint.2 (ms 0).endPoint.2≤(a:ℝ)*K
  rightCeiling : ∀ a, c.rightCeiling=some a → max (ms 1).startPoint.2 (ms 1).endPoint.2≤(a:ℝ)*K
  farFloor : ∀ a, c.farFloor=some a → (a:ℝ)*K≤min (ms 3).startPoint.1 (ms 3).endPoint.1
  farCeiling : ∀ a, c.farCeiling=some a → max (ms 3).startPoint.1 (ms 3).endPoint.1≤(a:ℝ)*K
  rightLowerCover : ∀ a, c.rightLowerCover=some a → min (ms 1).startPoint.2 (ms 1).endPoint.2≤(a:ℝ)
  rightUpperCover : ∀ a, c.rightUpperCover=some a → (a:ℝ)*K≤max (ms 1).startPoint.2 (ms 1).endPoint.2

  leftUpperCover : ∀ a, c.leftUpperCover=some a → (a:ℝ)*K≤max (ms 0).startPoint.2 (ms 0).endPoint.2
  farLowerCover : ∀ a, c.farLowerCover=some a → min (ms 3).startPoint.1 (ms 3).endPoint.1≤(a:ℝ)*K
  farUpperCover : ∀ a, c.farUpperCover=some a → (a:ℝ)*K≤max (ms 3).startPoint.1 (ms 3).endPoint.1

private theorem empty_endpoint_constraints_fit {ms : Fin 4 → Mirror} {K : ℝ} :
    ({} : EndpointConstraints).Fits ms K := by
  constructor <;> simp

private theorem right_lower_cover_bound {c : EndpointConstraints} {ms : Fin 4 → Mirror} {K u : ℝ}
    {lower : Linear} (fits : c.Fits ms K)
    (original : min (ms 1).startPoint.2 (ms 1).endPoint.2≤lower.at u) :
    min (ms 1).startPoint.2 (ms 1).endPoint.2≤
      ((c.rightLowerCover.map Linear.const).getD lower).at u := by
  cases eq : c.rightLowerCover with
  | none => simpa [eq] using original
  | some a => simpa [eq] using fits.rightLowerCover a eq

private theorem upper_cover_bound {cover : Option ℚ} {K u endPoint : ℝ}
    {height upper : Linear} (fits : ∀ a, cover=some a → (a:ℝ)*K≤endPoint) (heightEq : height.at u=K)
    (original : upper.at u≤endPoint) :
    ((cover.map height.scale).getD upper).at u≤endPoint := by
  cases eq : cover with
  | none => simpa [eq] using original
  | some a => simpa [eq,heightEq] using fits a eq

private theorem lower_cover_bound {cover : Option ℚ} {K u endPoint : ℝ}
    {height lower : Linear} (fits : ∀ a, cover=some a → endPoint≤(a:ℝ)*K) (heightEq : height.at u=K)
    (original : endPoint≤lower.at u) :
    endPoint≤((cover.map height.scale).getD lower).at u := by
  cases eq : cover with
  | none => simpa [eq] using original
  | some a => simpa [eq,heightEq] using fits a eq

structure ProbeBox where
  height : Linear
  ratioLower : ℚ
  ratioUpper : ℚ
  sourceLower : ℚ
  sourceUpper : ℚ
  nearFloor : ℚ
  rightFloor : ℚ
  aim : Option (Linear × Linear)
  endpoints : EndpointConstraints

private def ProbeBox.sourceY (b : ProbeBox) (i : Corner) : ℚ :=
  match i with | .sw | .se => b.sourceLower | _ => b.sourceUpper

private def ProbeBox.sourceRatio (b : ProbeBox) (i : Corner) : ℚ :=
  match i with | .sw | .nw => b.ratioLower | _ => b.ratioUpper

def ProbeBox.launch (b : ProbeBox) (tx ty : Linear) : BoxRay := fun i =>
  let x := Linear.const (b.sourceRatio i * b.sourceY i)
  let y := Linear.const (b.sourceY i)
  ⟨⟨x.quad,y.quad,.const 1⟩,(tx.sub x,ty.sub y),(ty.mul x).sub (tx.mul y)⟩

private structure BoundsData where
  leftUpper : Linear
  rightFloor : ℚ
  rightLower : Linear
  rightUpper : Linear
  nearFloor : ℚ
  nearCeiling : ℚ
  nearCovered : ℚ
  farLower : Linear
  farUpper : Linear
  endpoints : EndpointConstraints

private def BoundsData.ranges (b : BoundsData) (height : Linear) (i : Fin 4) :
    ReflectingPolynomialCertificate.ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-(3/5)),⟨none,b.endpoints.leftCeiling.map height.scale⟩,some (.const 0,b.leftUpper)⟩
  | 1 => ⟨.tilt (17/10),⟨some (.const b.rightFloor),b.endpoints.rightCeiling.map height.scale⟩,
      some (b.rightLower,b.rightUpper)⟩
  | 2 => ⟨.flat (.const 1),⟨some (.const b.nearFloor),some (.const b.nearCeiling)⟩,
      some (.const (3/10),.const b.nearCovered)⟩
  | _ => ⟨.flat height,⟨b.endpoints.farFloor.map height.scale,b.endpoints.farCeiling.map height.scale⟩,
      some (b.farLower,b.farUpper)⟩

private def fifthHeight (y : ℚ) : ℚ := 1-(151321/138605)*(1-y)
private def leftHeight (y : ℚ) : ℚ := (53917345/60515079)*fifthHeight y
private def nearLanding (y : ℚ) : ℚ := (17/10)*y+(189/340)*(1-y)
private def firstNearBranchFar (height : Linear) (y : ℚ) : Linear :=
  (height.scale (513380148/858960325)).add
    (.const ((-(3/5)-513380148/858960325)*leftHeight y))

private def nearBranchReturn (height : Linear) (y : ℚ) : Linear :=
  ((height.scale (513380148/858960325)).add (firstNearBranchFar height y)).scale
    (1/(17/10+513380148/858960325))

private def secondNearBranchFar (height : Linear) (y : ℚ) : Linear :=
  ((nearBranchReturn height y).scale (17/10+1288768/2226345)).sub
    (height.scale (1288768/2226345))

private def ProbeBox.nearBranchRightLower (b : ProbeBox) : Linear :=
  ((b.height.scale (1288768/2226345)).sub (secondNearBranchFar b.height b.sourceUpper)).scale
    (44617775/41120027/(1288768/2226345+3/5))

private def ProbeBox.nearBranch (b : ProbeBox) : BoundsData :=
  ⟨(b.endpoints.leftUpperCover.map b.height.scale).getD (.const 1),b.rightFloor,
    (b.endpoints.rightLowerCover.map Linear.const).getD b.nearBranchRightLower,
    (b.endpoints.rightUpperCover.map b.height.scale).getD (nearBranchReturn b.height b.sourceUpper),
    b.nearFloor,17/10,nearLanding b.sourceLower,
    (b.endpoints.farLowerCover.map b.height.scale).getD (firstNearBranchFar b.height b.sourceLower),
    (b.endpoints.farUpperCover.map b.height.scale).getD (secondNearBranchFar b.height b.sourceUpper),
    b.endpoints⟩

private def ProbeBox.thirdFarLower (b : ProbeBox) : Linear :=
  (b.height.scale (17/10-151321/128520-159758/128520)).add
    (.const ((151321/128520)*b.sourceUpper+159758/128520))

private def ProbeBox.farBranchLeftUpper (b : ProbeBox) : Linear :=
  ((b.height.scale (79879/128520)).sub b.thirdFarLower).scale (1/(79879/128520+3/5))

private def ProbeBox.farBranch (b : ProbeBox) : BoundsData :=
  ⟨(b.endpoints.leftUpperCover.map b.height.scale).getD b.farBranchLeftUpper,b.rightFloor,
    (b.endpoints.rightLowerCover.map Linear.const).getD (.const b.sourceUpper),
    (b.endpoints.rightUpperCover.map b.height.scale).getD
      ((b.height.scale (378/767)).add (.const ((389/767)*b.sourceLower))),
    1/25,nearLanding b.sourceUpper,(286/175)*(1144/1167),
    (b.endpoints.farLowerCover.map b.height.scale).getD b.thirdFarLower,
    (b.endpoints.farUpperCover.map b.height.scale).getD
      ((b.height.scale (189/340)).add (.const ((389/340)*b.sourceLower))),
    b.endpoints⟩

private def ProbeBox.nearRay (b : ProbeBox) : BoxRay :=
  let (tx,ty) := b.aim.getD (b.height.scale (-(778300/151321)),b.height.scale (-(181542/151321)))
  b.launch tx ty

private def ProbeBox.farRay (b : ProbeBox) : BoxRay :=
  let (tx,ty) := b.aim.getD (b.height.scale (1176473093/294319345),b.height.scale (65461603/58863869))
  b.launch tx ty

def ProbeBox.checkNear (b : ProbeBox) (depth : ℕ) : Bool :=
  SourceBox.check (b.nearBranch.ranges b.height) depth b.nearRay

def ProbeBox.checkFar (b : ProbeBox) (depth : ℕ) : Bool :=
  SourceBox.check (b.farBranch.ranges b.height) depth b.farRay

def ProbeBox.NearCertified (b : ProbeBox) : Prop := b.checkNear 11=true

def ProbeBox.FarCertified (b : ProbeBox) : Prop := b.checkFar 11=true

theorem launch_valid (p : Parameter) (b : ProbeBox) (tx ty : Linear) :
    valid p (b.launch tx ty) := by
  refine ⟨by simp [ProbeBox.launch],?_⟩
  simp [ProbeBox.launch,rayAt,pointAt,angular,ObtuseLowerGapMap.moment,lin]
  ring

theorem launch_origin (p : Parameter) (b : ProbeBox) (tx ty : Linear) :
    (rayAt p (b.launch tx ty)).origin =
      (mix p.x b.ratioLower b.ratioUpper*mix p.y b.sourceLower b.sourceUpper,
        mix p.y b.sourceLower b.sourceUpper) := by
  apply Prod.ext <;>
    simp [rayAt,ProbeBox.launch,pointAt,lin,quad,SourceBox.blend,mix,ProbeBox.sourceRatio,ProbeBox.sourceY,
      Linear.at,Linear.const,Quadratic.at,Linear.quad,Rat.cast_mul] <;> ring

theorem mix_parameter {l h v : ℝ} (width : l<h) (lo : l≤v) (hi : v≤h) :
    ∃ a∈Set.Icc (0:ℝ) 1, mix a l h=v := by
  let a := (v-l)/(h-l)
  have pos : 0<h-l := sub_pos.mpr width
  refine ⟨a,⟨div_nonneg (sub_nonneg.mpr lo) pos.le,(div_le_one pos).mpr (by linarith only [hi])⟩,?_⟩
  have calcA : a*(h-l)=v-l := div_mul_cancel₀ _ pos.ne'
  dsimp [mix]
  linarith only [calcA]

private theorem config_fits {ms : Fin 4 → Mirror} {K u : ℝ} {height : Linear} {b : BoundsData}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (hEq : height.at u=K)
    (limits : b.endpoints.Fits ms K)
    (apex : (0,0)∈(ms 0).closedSegment)
    (leftHi : b.leftUpper.at u≤max (ms 0).startPoint.2 (ms 0).endPoint.2)
    (rightLo : (b.rightFloor:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (rightA : min (ms 1).startPoint.2 (ms 1).endPoint.2≤b.rightLower.at u)
    (rightB : b.rightUpper.at u≤max (ms 1).startPoint.2 (ms 1).endPoint.2)
    (nearLo : (b.nearFloor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤(b.nearCeiling:ℝ))
    (nearA : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (nearB : (b.nearCovered:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (farA : min (ms 3).startPoint.1 (ms 3).endPoint.1≤b.farLower.at u)
    (farB : b.farUpper.at u≤max (ms 3).startPoint.1 (ms 3).endPoint.1) :
    ∀ i, (b.ranges height i).Fits u (ms i) := by
  intro i
  rcases index_values i with rfl | rfl | rfl | rfl
  · refine ⟨by simpa [BoundsData.ranges,Support.fits,Rat.cast_neg,Rat.cast_div] using geo.left,?_,?_⟩
    · intro z hit
      refine ⟨by simp [BoundsData.ranges],?_⟩
      intro hi eq
      change b.endpoints.leftCeiling.map height.scale=some hi at eq
      obtain ⟨cap,atCap,rfl⟩ := Option.map_eq_some_iff.mp eq
      simpa [BoundsData.ranges,Support.coordReal,hEq] using
        (height_range hit).2.trans (limits.leftCeiling cap atCap)
    · intro l h eq z onSupport lower upper
      change some (.const 0,b.leftUpper)=some (l,h) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
      have zLo : 0≤z.2 := by simpa [BoundsData.ranges,Support.coordReal,Linear.const,Linear.at] using lower
      have zHi : z.2≤b.leftUpper.at u := by
        simpa [BoundsData.ranges,Support.coordReal] using upper
      have line : z.1=(-(3/5):ℝ)*z.2 := sub_eq_zero.mp (by
        simpa [BoundsData.ranges,Support.signedReal,sideValue,Rat.cast_neg,Rat.cast_div] using onSupport)
      have member := tilted_closed geo.left ((height_range apex).1.trans zLo)
        (zHi.trans leftHi)
      rwa [←line] at member
  · refine ⟨by simpa [BoundsData.ranges,Support.fits,Rat.cast_div] using geo.right,?_,?_⟩
    · intro z hit
      refine ⟨?_,?_⟩
      · intro lo eq
        change some (.const b.rightFloor)=some lo at eq
        obtain rfl := Option.some.inj eq
        simpa [BoundsData.ranges,Support.coordReal] using rightLo.trans (height_range hit).1
      · intro hi eq
        change b.endpoints.rightCeiling.map height.scale=some hi at eq
        obtain ⟨cap,atCap,rfl⟩ := Option.map_eq_some_iff.mp eq
        simpa [BoundsData.ranges,Support.coordReal,hEq] using
          (height_range hit).2.trans (limits.rightCeiling cap atCap)
    · intro l h eq z onSupport lower upper
      change some (b.rightLower,b.rightUpper)=some (l,h) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
      have zLo : b.rightLower.at u≤z.2 := by simpa [BoundsData.ranges,Support.coordReal] using lower
      have zHi : z.2≤b.rightUpper.at u := by simpa [BoundsData.ranges,Support.coordReal] using upper
      have line : z.1=(17/10:ℝ)*z.2 := sub_eq_zero.mp (by
        simpa [BoundsData.ranges,Support.signedReal,sideValue,Rat.cast_div] using onSupport)
      have member := tilted_closed geo.right (rightA.trans zLo) (zHi.trans rightB)
      rwa [←line] at member
  · refine ⟨by simpa [BoundsData.ranges,Support.fits,Linear.const,Linear.at] using geo.near,?_,?_⟩
    · intro z hit
      have level := level_at_closed_point geo.near hit
      have present : (z.1,1)∈(ms 2).closedSegment := by rw [←level]; exact hit
      obtain ⟨lo,hi⟩ := (ObtuseCornerReduction.horizontal_closed geo.near _).mp present
      simpa [BoundsData.ranges,Bounds.holds,Support.coordReal,Linear.const,Linear.at] using
        And.intro (nearLo.trans lo) (hi.trans nearHi)
    · intro l h eq z sign lower upper
      change some (.const (3/10),.const b.nearCovered)=some (l,h) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
      have level : z.2=1 := sub_eq_zero.mp (by
        simpa [BoundsData.ranges,Support.signedReal,Linear.const,Linear.at] using sign)
      have zLo : (3/10:ℝ)≤z.1 := by
        simpa [BoundsData.ranges,Support.coordReal,Linear.const,Linear.at,Rat.cast_div] using lower
      have zHi : z.1≤(b.nearCovered:ℝ) := by
        simpa [BoundsData.ranges,Support.coordReal,Linear.const,Linear.at] using upper
      have good := (ObtuseCornerReduction.horizontal_closed geo.near z.1).mpr
        ⟨nearA.trans zLo,zHi.trans nearB⟩
      rwa [←level] at good
  · refine ⟨by simpa [BoundsData.ranges,Support.fits,hEq] using geo.far,?_,?_⟩
    · intro z hit
      have level := level_at_closed_point geo.far hit
      have onFar : (z.1,K)∈(ms 3).closedSegment := by rw [←level]; exact hit
      obtain ⟨lo,hi⟩ := (ObtuseCornerReduction.horizontal_closed geo.far _).mp onFar
      refine ⟨?_,?_⟩
      · intro l eq
        change b.endpoints.farFloor.map height.scale=some l at eq
        obtain ⟨floor,atFloor,rfl⟩ := Option.map_eq_some_iff.mp eq
        simpa [BoundsData.ranges,Support.coordReal,hEq] using
          (limits.farFloor floor atFloor).trans lo
      · intro h eq
        change b.endpoints.farCeiling.map height.scale=some h at eq
        obtain ⟨cap,atCap,rfl⟩ := Option.map_eq_some_iff.mp eq
        simpa [BoundsData.ranges,Support.coordReal,hEq] using hi.trans (limits.farCeiling cap atCap)
    · intro l h eq z sign lower upper
      change some (b.farLower,b.farUpper)=some (l,h) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
      have level : z.2=K := sub_eq_zero.mp (by
        simpa [BoundsData.ranges,Support.signedReal,hEq] using sign)
      have zLo : b.farLower.at u≤z.1 := by simpa [BoundsData.ranges,Support.coordReal] using lower
      have zHi : z.1≤b.farUpper.at u := by simpa [BoundsData.ranges,Support.coordReal] using upper
      have good := (ObtuseCornerReduction.horizontal_closed geo.far z.1).mpr
        ⟨farA.trans zLo,zHi.trans farB⟩
      rwa [←level] at good

private theorem escape_of_certificate {ms : Fin 4 → Mirror} {p : Parameter}
    {x y : ℝ} {box : ProbeBox} {b : BoundsData} {tx ty : Linear} {budget : ℕ}
    (xEq : mix p.x box.ratioLower box.ratioUpper=x/y)
    (yEq : mix p.y box.sourceLower box.sourceUpper=y)
    (yPos : 0<y) (fits : ∀ i, (b.ranges box.height i).Fits p.u (ms i))
    (checked : SourceBox.check (b.ranges box.height) budget (box.launch tx ty)=true) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let r := rayAt p (box.launch tx ty)
  have moving := SourceBox.moving_of_check p checked
  have escape : EscapesWithReflectingTips ms r :=
    SourceBox.check_sound p (index := id) Function.surjective_id fits (launch_valid p box tx ty) checked
  have origin : r.origin=(x,y) := by
    change (rayAt p (box.launch tx ty)).origin=_
    rw [launch_origin, xEq, yEq, div_mul_cancel₀ _ yPos.ne']
  refine ⟨r.direction,moving,?_⟩
  rw [←origin]
  exact escape

theorem intermediate_box_escapes_at_depth
    {ms : Fin 4 → Mirror} {K x y : ℝ} {b : ProbeBox} {nearDepth farDepth : ℕ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (three : 3≤K) (kHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (xLow : ((286/175)*(1144/1167):ℝ)≤x)
    (heightLo : (b.height.c0:ℝ)<K) (heightHi : K≤(b.height.c0:ℝ)+(b.height.c1:ℝ))
    (heightWidth : 0<(b.height.c1:ℝ))
    (yLo : (b.sourceLower:ℝ)≤y) (yHi : y≤(b.sourceUpper:ℝ))
    (yWidth : (b.sourceLower:ℝ)<(b.sourceUpper:ℝ))
    (ratioLo : (b.ratioLower:ℝ)≤x/y) (ratioHi : x/y≤(b.ratioUpper:ℝ))
    (ratioWidth : (b.ratioLower:ℝ)<(b.ratioUpper:ℝ))
    (floorLo : (1/25:ℝ)≤(b.nearFloor:ℝ))
    (nearLo : (b.nearFloor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearA : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (rightFloorBound : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2 →
      (b.rightFloor:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (limits : b.endpoints.Fits ms K)
    (nearChecked : (eastLanding y 1,1)∈(ms 2).closedSegment → b.checkNear nearDepth=true)
    (farChecked : (eastLanding y 1,1)∉(ms 2).closedSegment → b.checkFar farDepth=true) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have yPos : 0<y := by linarith only [yLow]
  let u := (K-(b.height.c0:ℝ))/(b.height.c1:ℝ)
  have uPos : 0<u := div_pos (sub_pos.mpr heightLo) heightWidth
  have uHi : u≤1 := (div_le_one heightWidth).mpr (by linarith only [heightHi])
  have hEq : b.height.at u=K := by
    have mulU : u*(b.height.c1:ℝ)=K-(b.height.c0:ℝ) := div_mul_cancel₀ _ heightWidth.ne'
    dsimp [Linear.at]
    linarith only [mulU]
  obtain ⟨a,ha,ax⟩ := mix_parameter ratioWidth ratioLo ratioHi
  obtain ⟨c,hc,cy⟩ := mix_parameter yWidth yLo yHi
  let p : Parameter := ⟨u,a,c,uPos,uHi,ha,hc⟩
  by_contra trapped
  have noFan := no_fan_of_no_escape trapped
  have rightLo := ObtuseNearApexEscape.right_tip_above_apex_of_no_fan geo
    (by norm_num) (by norm_num) yPos below left right apex (disjoint 0 1 (by decide)) noFan
  obtain ⟨leftCorner,_,projection⟩ := corners_of_no_fan geo (by norm_num) (by norm_num)
    yPos below (by norm_num) left right disjoint noFan
  have nearHi := ObtuseApexDeparture.near_right_extent_of_no_fan geo
    (by norm_num) (by norm_num) (by norm_num) yPos below left right disjoint noFan
  simp only [mul_one] at nearHi
  have coverX : x≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    have reaches := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp projection).2
    refine (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr below.le) ?_) ?_)).trans reaches
    · linarith only [right,below,geo.heights]
    · linarith only [below,geo.heights]
  by_cases near : (eastLanding y 1,1)∈(ms 2).closedSegment
  · have lowRight := east_near_probe_forces_lower_right_contact geo three kHi yLow below left right
      apex (by simpa using leftCorner) rightLo.le (by linarith only [floorLo,nearLo]) nearA nearHi.le
      near disjoint trapped
    obtain ⟨farFirst,farSecond,rightReturn⟩ := east_near_probe_forces_two_far_landings
      geo three yLow below left right apex (by linarith only [floorLo,nearLo]) nearA nearHi.le near disjoint trapped
    have nearEnd := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp near).2
    have farStart := ((ObtuseCornerReduction.horizontal_closed geo.far _).mp farFirst).1
    have farEnd := ((ObtuseCornerReduction.horizontal_closed geo.far _).mp farSecond).2
    have rightStart := (height_range lowRight).1
    have returnEnd := (height_range rightReturn).2
    have leftHi := (height_range leftCorner).2
    have fits : ∀ i, (b.nearBranch.ranges b.height i).Fits u (ms i) := by
      refine config_fits geo hEq limits apex ?_ (rightFloorBound rightLo.le) ?_ ?_ ?_ ?_ nearA ?_ ?_ ?_
      · apply upper_cover_bound limits.leftUpperCover hEq
        simpa using leftHi
      · apply right_lower_cover_bound limits
        apply rightStart.trans
        simp [ProbeBox.nearBranchRightLower,secondNearBranchFar,nearBranchReturn,
          firstNearBranchFar,leftHeight,fifthHeight,hEq,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div]
        norm_num [eastNearBranchLowerRightHeight,eastNearBranchLowerLeftHeight,eastNearBranchSecondFarX,
          eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight]
        linarith only [yHi]
      · apply upper_cover_bound limits.rightUpperCover hEq
        apply le_trans _ returnEnd
        simp [nearBranchReturn,firstNearBranchFar,leftHeight,fifthHeight,hEq,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div]
        norm_num [eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,
          eastThirdRightHeight]
        linarith only [yHi]
      · simpa [ProbeBox.nearBranch,Rat.cast_div] using nearLo
      · simpa [ProbeBox.nearBranch,Rat.cast_div] using nearHi.le
      · apply le_trans _ nearEnd
        norm_num [ProbeBox.nearBranch,nearLanding,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,eastLanding]
        linarith only [yLo]
      · apply lower_cover_bound limits.farLowerCover hEq
        apply farStart.trans
        simp [firstNearBranchFar,leftHeight,fifthHeight,hEq,Rat.cast_mul,Rat.cast_sub,Rat.cast_div]
        norm_num [eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight]
        linarith only [yLo]
      · apply upper_cover_bound limits.farUpperCover hEq
        apply le_trans _ farEnd
        simp [secondNearBranchFar,nearBranchReturn,firstNearBranchFar,leftHeight,
          fifthHeight,hEq,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div]
        norm_num [eastNearBranchSecondFarX,eastNearBranchFarReturnHeight,eastNearBranchFarX,
          eastNearBranchLeftHeight,eastThirdRightHeight]
        linarith only [yHi]
    exact trapped (escape_of_certificate (p := p) ax cy yPos fits (nearChecked near))
  · have above : y≤eastFarReturnHeight y K := by
      norm_num [eastFarReturnHeight]
      linarith only [three,below]
    have split := intermediate_horizontal_probe_split geo three yLow below left right nearA nearHi.le trapped
    obtain ⟨nearUpper,rightSpan,_⟩ := split.resolve_left (fun h => near h.1)
    have rightA := (height_range (rightSpan y ⟨le_rfl,above⟩)).1
    have rightB := (height_range (rightSpan (eastFarReturnHeight y K) ⟨above,le_rfl⟩)).2
    have farFirst := (east_probe_forces_a_cap_landing geo yPos below left right trapped).resolve_left near
    have farThird := east_far_probe_forces_third_far_landing geo three kHi yLow below left right nearA
      ((by linarith only [xLow] : (8/5:ℝ)≤x).trans coverX) nearHi.le near trapped
    have farStart := ((ObtuseCornerReduction.horizontal_closed geo.far _).mp farThird).1
    have farEnd := ((ObtuseCornerReduction.horizontal_closed geo.far _).mp farFirst).2
    have leftHit := east_far_probe_forces_higher_left_contact geo three kHi yLow below left right
      (by linarith only [floorLo,nearLo]) nearA
      ((by linarith only [xLow] : (8/5:ℝ)≤x).trans coverX) nearHi.le rightLo.le near trapped
    have leftHi := (height_range leftHit).2
    have fits : ∀ i, (b.farBranch.ranges b.height i).Fits u (ms i) := by
      refine config_fits geo hEq limits apex ?_ (rightFloorBound rightLo.le) ?_ ?_ ?_ ?_ nearA ?_ ?_ ?_
      · apply upper_cover_bound limits.leftUpperCover hEq
        apply le_trans _ leftHi
        simp [ProbeBox.farBranchLeftUpper,ProbeBox.thirdFarLower,hEq,
          Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div]
        norm_num [eastFarBranchLeftHeight,eastThirdFarX,eastFarBranchNearX,eastSecondFarX]
        linarith only [yHi]
      · apply right_lower_cover_bound limits
        apply rightA.trans
        norm_num [ProbeBox.farBranch,Linear.at,Linear.const,Rat.cast_div]
        exact yHi
      · apply upper_cover_bound limits.rightUpperCover hEq
        apply le_trans _ rightB
        simp [hEq,Rat.cast_mul,Rat.cast_div,eastFarReturnHeight]
        linarith only [yLo]
      · simpa [ProbeBox.farBranch,Rat.cast_div] using floorLo.trans nearLo
      · apply nearUpper.le.trans
        norm_num [ProbeBox.farBranch,nearLanding,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,eastLanding]
        linarith only [yHi]
      · apply le_trans _ coverX
        norm_num [ProbeBox.farBranch,Rat.cast_div]
        linarith only [xLow]
      · apply lower_cover_bound limits.farLowerCover hEq
        apply farStart.trans
        simp [ProbeBox.thirdFarLower,hEq,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,eastThirdFarX,eastFarBranchNearX,eastSecondFarX]
        linarith only [yHi]
      · apply upper_cover_bound limits.farUpperCover hEq
        apply le_trans _ farEnd
        simp [hEq,Rat.cast_mul,Rat.cast_div,eastLanding]
        linarith only [yLo]
    exact trapped (escape_of_certificate (p := p) ax cy yPos fits (farChecked near))

theorem intermediate_box_escapes_with_certificate
    {ms : Fin 4 → Mirror} {K x y : ℝ} {b : ProbeBox}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (three : 3≤K) (kHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (xLow : ((286/175)*(1144/1167):ℝ)≤x)
    (heightLo : (b.height.c0:ℝ)<K) (heightHi : K≤(b.height.c0:ℝ)+(b.height.c1:ℝ))
    (heightWidth : 0<(b.height.c1:ℝ))
    (yLo : (b.sourceLower:ℝ)≤y) (yHi : y≤(b.sourceUpper:ℝ))
    (yWidth : (b.sourceLower:ℝ)<(b.sourceUpper:ℝ))
    (ratioLo : (b.ratioLower:ℝ)≤x/y) (ratioHi : x/y≤(b.ratioUpper:ℝ))
    (ratioWidth : (b.ratioLower:ℝ)<(b.ratioUpper:ℝ))
    (floorLo : (1/25:ℝ)≤(b.nearFloor:ℝ))
    (nearLo : (b.nearFloor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearA : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (rightFloorBound : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2 →
      (b.rightFloor:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (limits : b.endpoints.Fits ms K)
    (nearChecked : (eastLanding y 1,1)∈(ms 2).closedSegment → b.NearCertified)
    (farChecked : (eastLanding y 1,1)∉(ms 2).closedSegment → b.FarCertified) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact intermediate_box_escapes_at_depth geo three kHi yLow below left right xLow
    heightLo heightHi heightWidth yLo yHi yWidth ratioLo ratioHi ratioWidth floorLo nearLo nearA
    apex disjoint rightFloorBound limits nearChecked farChecked

private def wideNearBox : ProbeBox :=
  ⟨⟨19/5,2/5⟩,286/175,17/10,989/1000,991/1000,1/5,0,none,{}⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wide_near_certificate : wideNearBox.NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

/-- When the horizontal probe reaches the near mirror after its first reflection,
escape holds across the entire upper source range at these heights. -/
theorem intermediate_near_probe_band_escapes
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (19/5:ℝ)<K) (heightHi : K≤21/5)
    (yLo : (989/1000:ℝ)≤y) (yHi : y≤991/1000)
    (left : (286/175)*y≤x) (right : x<(17/10)*y)
    (nearLo : (1/5:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have yPos : 0<y := by linarith only [yLo]
  have bottom : (-(3/5))*y<x := by linarith only [left,yPos]
  have below : y<1 := by linarith only [yHi]
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · have xLow : ((286/175)*(989/1000):ℝ)≤x :=
      (mul_le_mul_of_nonneg_left yLo (by norm_num)).trans left
    have ratioLo := (le_div_iff₀ yPos).mpr left
    have ratioHi := (div_le_iff₀ yPos).mpr right.le
    refine intermediate_box_escapes_with_certificate (x := x) (y := y) (b := wideNearBox) geo
      (by linarith only [heightLo]) (by linarith only [heightHi]) (by linarith only [yLo])
      below bottom right (by linarith only [xLow]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ nearHi
      apex disjoint (fun h => by simpa [wideNearBox] using h) empty_endpoint_constraints_fit (fun _ => wide_near_certificate) (fun miss => (miss near).elim)
    all_goals norm_num [wideNearBox,Rat.cast_div]
    all_goals first | assumption | exact le_min_iff.mp nearLo
  · exact ObtuseUnfoldedApexReturn.original_slopes_escape_without_left_apex_all_spacings
      geo yPos below bottom right apex disjoint

#print axioms intermediate_near_probe_band_escapes

private def centralSourceBox (low high south north floor : ℚ) : ProbeBox :=
  ⟨⟨low,high-low⟩,42/25,169/100,south,north,floor,0,none,{}⟩

private theorem central_box_escapes
    {ms : Fin 4 → Mirror} {K x y : ℝ} {low high south north floor : ℚ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (low:ℝ)<K) (heightHi : K≤(high:ℝ))
    (heightMin : (3:ℝ)≤(low:ℝ)) (heightMax : (high:ℝ)≤28/5)
    (yLo : (south:ℝ)≤y) (yHi : y≤(north:ℝ))
    (yMin : (39/40:ℝ)≤(south:ℝ)) (yMax : (north:ℝ)<1)
    (yWidth : (south:ℝ)<(north:ℝ))
    (ratioLo : (42/25:ℝ)≤x/y) (ratioHi : x/y≤169/100)
    (floorLo : (1/25:ℝ)≤(floor:ℝ))
    (nearLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearChecked : (eastLanding y 1,1)∈(ms 2).closedSegment →
      (centralSourceBox low high south north floor).NearCertified)
    (farChecked : (eastLanding y 1,1)∉(ms 2).closedSegment →
      (centralSourceBox low high south north floor).FarCertified) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have yLow := yMin.trans yLo
  have yPos : 0<y := by linarith only [yLow]
  have below := yHi.trans_lt yMax
  have lower := (le_div_iff₀ yPos).mp ratioLo
  have upper := (div_le_iff₀ yPos).mp ratioHi
  have left : (-(3/5))*y<x := by linarith only [lower,yPos]
  have right : x<(17/10)*y := by linarith only [upper,yPos]
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · have xLow : (42/25:ℝ)*(39/40)≤x :=
      (mul_le_mul_of_nonneg_left yLow (by norm_num)).trans lower
    refine intermediate_box_escapes_with_certificate
      (x := x) (y := y) (b := centralSourceBox low high south north floor) geo
      (heightMin.trans heightLo.le) (heightHi.trans heightMax) yLow below left right
      (by linarith only [xLow]) heightLo ?_ ?_ yLo yHi yWidth ?_ ?_ ?_ floorLo nearLo nearHi
      apex disjoint (fun h => by simpa [centralSourceBox] using h) empty_endpoint_constraints_fit nearChecked farChecked
    · simpa [centralSourceBox,Rat.cast_sub] using heightHi
    · change (0:ℝ)<((high-low:ℚ):ℝ)
      rw [Rat.cast_sub]
      exact sub_pos.mpr (heightLo.trans_le heightHi)
    · simpa [centralSourceBox,Rat.cast_div] using ratioLo
    · simpa [centralSourceBox,Rat.cast_div] using ratioHi
    · norm_num [centralSourceBox,Rat.cast_div]
  · exact ObtuseUnfoldedApexReturn.original_slopes_escape_without_left_apex_all_spacings
      geo yPos below left right apex disjoint

private def entireFarBox : ProbeBox := centralSourceBox (123/40) (28/5) (987/1000) (993/1000) (1/25)
private def tallNearBox : ProbeBox := centralSourceBox (15/4) (28/5) (987/1000) (993/1000) (1/5)
private def tallLongNearBox : ProbeBox := centralSourceBox (43/10) (28/5) (987/1000) (993/1000) (19/100)
private def tallerLongNearBox : ProbeBox := centralSourceBox (26/5) (28/5) (987/1000) (993/1000) (9/50)
private def lowerSourceBox : ProbeBox := centralSourceBox (19/5) (28/5) (123/125) (987/1000) (1/5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entire_far_certificate : entireFarBox.FarCertified := by
  unfold ProbeBox.FarCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tall_near_certificate : tallNearBox.NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tall_long_near_certificate : tallLongNearBox.NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem taller_long_near_certificate : tallerLongNearBox.NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lower_source_near_certificate : lowerSourceBox.NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lower_source_far_certificate : lowerSourceBox.FarCertified := by
  unfold ProbeBox.FarCertified
  decide +kernel

/-- In the central source band, the far branch admits escape throughout the
intermediate height interval. The near branch requires one of the listed
bounds on height and the near mirror's left endpoint. -/
theorem intermediate_probe_central_sources_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (123/40:ℝ)<K) (heightHi : K≤28/5)
    (yLo : (987/1000:ℝ)≤y) (yHi : y≤993/1000)
    (ratioLo : (42/25:ℝ)≤x/y) (ratioHi : x/y≤169/100)
    (nearLo : (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (nearRange : (eastLanding y 1,1)∈(ms 2).closedSegment →
      ((15/4:ℝ)<K ∧ (1/5:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1) ∨
      ((43/10:ℝ)<K ∧ (19/100:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1) ∨
      ((26/5:ℝ)<K ∧ (9/50:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases near : (eastLanding y 1,1)∈(ms 2).closedSegment
  · rcases nearRange near with ⟨tall,nearMin⟩ | ⟨tall,nearMin⟩ | ⟨tall,nearMin⟩
    · refine central_box_escapes (x := x) (y := y) (low := 15/4) (high := 28/5)
        (south := 987/1000) (north := 993/1000) (floor := 1/5) geo
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ratioLo ratioHi ?_ ?_ nearHi disjoint
        (fun _ => tall_near_certificate) (fun miss => (miss near).elim)
      all_goals norm_num [Rat.cast_div]
      all_goals first | assumption | exact le_min_iff.mp nearMin
    · refine central_box_escapes (x := x) (y := y) (low := 43/10) (high := 28/5)
        (south := 987/1000) (north := 993/1000) (floor := 19/100) geo
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ratioLo ratioHi ?_ ?_ nearHi disjoint
        (fun _ => tall_long_near_certificate) (fun miss => (miss near).elim)
      all_goals norm_num [Rat.cast_div]
      all_goals first | assumption | exact le_min_iff.mp nearMin
    · refine central_box_escapes (x := x) (y := y) (low := 26/5) (high := 28/5)
        (south := 987/1000) (north := 993/1000) (floor := 9/50) geo
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ratioLo ratioHi ?_ ?_ nearHi disjoint
        (fun _ => taller_long_near_certificate) (fun miss => (miss near).elim)
      all_goals norm_num [Rat.cast_div]
      all_goals first | assumption | exact le_min_iff.mp nearMin
  · refine central_box_escapes (x := x) (y := y) (low := 123/40) (high := 28/5)
      (south := 987/1000) (north := 993/1000) (floor := 1/25) geo
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ratioLo ratioHi ?_ ?_ nearHi disjoint
      (fun hit => (near hit).elim) (fun _ => entire_far_certificate)
    all_goals norm_num [Rat.cast_div]
    all_goals first | assumption | exact le_min_iff.mp nearLo

/-- Both reflection branches also admit escape for sources immediately
below the central band when the near mirror starts at or beyond one fifth. -/
theorem intermediate_probe_lower_sources_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (19/5:ℝ)<K) (heightHi : K≤28/5)
    (yLo : (123/125:ℝ)≤y) (yHi : y≤987/1000)
    (ratioLo : (42/25:ℝ)≤x/y) (ratioHi : x/y≤169/100)
    (nearLo : (1/5:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  refine central_box_escapes (x := x) (y := y) (low := 19/5) (high := 28/5)
    (south := 123/125) (north := 987/1000) (floor := 1/5) geo
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ratioLo ratioHi ?_ ?_ nearHi disjoint
    (fun _ => lower_source_near_certificate) (fun _ => lower_source_far_certificate)
  all_goals norm_num [Rat.cast_div]
  all_goals first | assumption | exact le_min_iff.mp nearLo

#print axioms intermediate_probe_central_sources_escape
#print axioms intermediate_probe_lower_sources_escape

/-- The far branch escapes in the intermediate band even for near mirrors
that start as far left as one twenty-fifth of the near height. -/
theorem intermediate_far_probe_band_escapes
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (19/5:ℝ)<K) (heightHi : K≤21/5)
    (yLo : (987/1000:ℝ)≤y) (yHi : y≤993/1000)
    (ratioLo : (42/25:ℝ)≤x/y) (ratioHi : x/y≤169/100)
    (nearLo : (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact intermediate_probe_central_sources_escape geo
    (by linarith only [heightLo]) (by linarith only [heightHi]) yLo yHi
    ratioLo ratioHi nearLo nearHi (fun near => (nearMiss near).elim) disjoint

/-- Both horizontal-probe cases admit escape in the expanded intermediate box. -/
theorem intermediate_probe_wider_band_escapes
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (19/5:ℝ)<K) (heightHi : K≤21/5)
    (yLo : (987/1000:ℝ)≤y) (yHi : y≤993/1000)
    (ratioLo : (42/25:ℝ)≤x/y) (ratioHi : x/y≤169/100)
    (nearLo : (1/5:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact intermediate_probe_central_sources_escape geo
    (by linarith only [heightLo]) (by linarith only [heightHi]) yLo yHi
    ratioLo ratioHi (by linarith only [nearLo]) nearHi
    (fun _ => Or.inl ⟨by linarith only [heightLo],nearLo⟩) disjoint

#print axioms intermediate_far_probe_band_escapes
#print axioms intermediate_probe_wider_band_escapes

/-- An escaping direction exists in this intermediate box at the original tilt angles.
The horizontal probe determines which of two certified directions to use. -/
theorem intermediate_probe_box_escapes_of_left_apex
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (39/10:ℝ)<K) (heightHi : K≤41/10)
    (yLo : (989/1000:ℝ)≤y) (yHi : y≤991/1000)
    (ratioLo : (42/25:ℝ)≤x/y) (ratioHi : x/y≤169/100)
    (nearLo : (1/5:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearA : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (_apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact intermediate_probe_wider_band_escapes geo
    (by linarith only [heightLo]) (by linarith only [heightHi])
    (by linarith only [yLo]) (by linarith only [yHi]) ratioLo ratioHi nearLo nearA disjoint

/-- The intermediate escape box also covers layouts whose left tilt omits the apex. -/
theorem intermediate_probe_box_escapes
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (39/10:ℝ)<K) (heightHi : K≤41/10)
    (yLo : (989/1000:ℝ)≤y) (yHi : y≤991/1000)
    (ratioLo : (42/25:ℝ)≤x/y) (ratioHi : x/y≤169/100)
    (nearLo : (1/5:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact intermediate_probe_wider_band_escapes geo
    (by linarith only [heightLo]) (by linarith only [heightHi])
    (by linarith only [yLo]) (by linarith only [yHi]) ratioLo ratioHi nearLo nearHi disjoint

#print axioms intermediate_probe_box_escapes_of_left_apex
#print axioms intermediate_probe_box_escapes

private def rightCornerBox (low west south north floor : ℚ) : ProbeBox :=
  ⟨⟨low,28/5-low⟩,west,17/10,south,north,floor,0,none,{}⟩

private theorem right_corner_box_escapes {ms : Fin 4 → Mirror} {K x y : ℝ} {low west south north floor : ℚ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightMin : (3:ℝ)≤(low:ℝ)) (heightLo : (low:ℝ)<K) (heightHi : K≤28/5)
    (yLo : (south:ℝ)≤y) (yHi : y≤(north:ℝ))
    (sourceLo : (39/40:ℝ)≤(south:ℝ)) (sourceHi : (north:ℝ)<1)
    (sourceWidth : (south:ℝ)<(north:ℝ))
    (westLo : (83/50:ℝ)≤(west:ℝ)) (ratioLo : (west:ℝ)≤x/y)
    (right : x<(17/10)*y)
    (floorLo : (1/25:ℝ)≤(floor:ℝ))
    (nearLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearChecked : (eastLanding y 1,1)∈(ms 2).closedSegment →
      (rightCornerBox low west south north floor).NearCertified)
    (farChecked : (eastLanding y 1,1)∉(ms 2).closedSegment →
      (rightCornerBox low west south north floor).FarCertified) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have yLow := sourceLo.trans yLo
  have yPos : 0<y := by linarith only [yLow]
  have below := yHi.trans_lt sourceHi
  have ratioHi := (div_lt_iff₀ yPos).mpr right
  have lower := (le_div_iff₀ yPos).mp (westLo.trans ratioLo)
  have xLow : (83/50:ℝ)*(39/40)≤x :=
    (mul_le_mul_of_nonneg_left yLow (by norm_num)).trans lower
  have left : (-(3/5))*y<x := by linarith only [lower,yPos]
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · refine intermediate_box_escapes_with_certificate
      (x := x) (y := y) (b := rightCornerBox low west south north floor) geo
      (heightMin.trans heightLo.le) heightHi yLow below left right (by linarith only [xLow])
      heightLo ?_ ?_ yLo yHi sourceWidth ratioLo ?_ ?_ floorLo nearLo nearHi apex disjoint
      (fun h => by simpa [rightCornerBox] using h) empty_endpoint_constraints_fit nearChecked farChecked
    · simpa [rightCornerBox,Rat.cast_sub,Rat.cast_div] using heightHi
    · change (0:ℝ)<((28/5-low:ℚ):ℝ)
      rw [Rat.cast_sub]
      simpa [Rat.cast_div] using sub_pos.mpr (heightLo.trans_le heightHi)
    · simpa [rightCornerBox,Rat.cast_div] using ratioHi.le
    · simpa [rightCornerBox,Rat.cast_div] using ratioLo.trans_lt ratioHi
  · exact ObtuseUnfoldedApexReturn.original_slopes_escape_without_left_apex_all_spacings
      geo yPos below left right apex disjoint

private def farSourceBox (west south north : ℚ) : ProbeBox :=
  rightCornerBox (123/40) west south north (1/25)

private theorem far_source_box_escapes {ms : Fin 4 → Mirror} {K x y : ℝ} {west south north : ℚ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (123/40:ℝ)<K) (heightHi : K≤28/5)
    (yLo : (south:ℝ)≤y) (yHi : y≤(north:ℝ))
    (sourceLo : (39/40:ℝ)≤(south:ℝ)) (sourceHi : (north:ℝ)<1)
    (sourceWidth : (south:ℝ)<(north:ℝ))
    (westLo : (83/50:ℝ)≤(west:ℝ)) (ratioLo : (west:ℝ)≤x/y)
    (right : x<(17/10)*y)
    (nearLo : (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (checked : (farSourceBox west south north).FarCertified) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  refine right_corner_box_escapes (x := x) (y := y) (low := 123/40) (west := west)
    (south := south) (north := north) (floor := 1/25) geo ?_ ?_ heightHi
    yLo yHi sourceLo sourceHi sourceWidth westLo ratioLo right ?_ ?_ nearHi disjoint
    (fun near => (nearMiss near).elim) (fun _ => checked)
  all_goals norm_num [Rat.cast_div]
  all_goals first | assumption | exact le_min_iff.mp nearLo

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem far_source_box_lowest :
    (farSourceBox (83/50) (1144/1167) (197/200)).FarCertified := by
  unfold ProbeBox.FarCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem far_source_box_lower_middle :
    (farSourceBox (167/100) (197/200) (989/1000)).FarCertified := by
  unfold ProbeBox.FarCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem far_source_box_middle :
    (farSourceBox (167/100) (989/1000) (991/1000)).FarCertified := by
  unfold ProbeBox.FarCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem far_source_box_upper_middle :
    (farSourceBox (42/25) (991/1000) (993/1000)).FarCertified := by
  unfold ProbeBox.FarCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem far_source_box_upper :
    (farSourceBox (169/100) (993/1000) (199/200)).FarCertified := by
  unfold ProbeBox.FarCertified
  decide +kernel

/-- At all intermediate heights, the far branch admits escape throughout
the lower part of the upper corner, up to a source height of 0.989. -/
theorem intermediate_far_probe_escapes_in_lower_corner
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (123/40:ℝ)<K) (heightHi : K≤28/5)
    (yHi : y≤989/1000) (beyond : (286/175)*(2-y)<x) (right : x<(17/10)*y)
    (nearLo : (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have yLo : (1144/1167:ℝ)<y := by linarith only [beyond,right]
  have yPos : 0<y := by linarith only [yLo]
  by_cases low : y≤197/200
  · have ratioLo : (83/50:ℝ)≤x/y := by
      apply (le_div_iff₀ yPos).mpr
      linarith only [beyond,low]
    refine far_source_box_escapes (x := x) (y := y) (west := 83/50)
      (south := 1144/1167) (north := 197/200)
      geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right nearLo nearHi nearMiss disjoint far_source_box_lowest
    all_goals norm_num [Rat.cast_div]
    all_goals first | assumption | exact yLo.le
  · have ratioLo : (167/100:ℝ)≤x/y := by
      apply (le_div_iff₀ yPos).mpr
      linarith only [beyond,yHi]
    refine far_source_box_escapes (x := x) (y := y) (west := 167/100)
      (south := 197/200) (north := 989/1000)
      geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right nearLo nearHi nearMiss disjoint
      far_source_box_lower_middle
    all_goals norm_num [Rat.cast_div]
    all_goals first | assumption | exact le_of_not_ge low

/-- In the upper part of the corner, three source bands close the
far branch adjacent to the right support. -/
theorem intermediate_far_probe_escapes_in_upper_corner
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (123/40:ℝ)<K) (heightHi : K≤28/5)
    (source :
      ((989/1000:ℝ)≤y ∧ y≤991/1000 ∧ (167/100:ℝ)≤x/y) ∨
      ((991/1000:ℝ)≤y ∧ y≤993/1000 ∧ (42/25:ℝ)≤x/y) ∨
      ((993/1000:ℝ)≤y ∧ y≤199/200 ∧ (169/100:ℝ)≤x/y))
    (right : x<(17/10)*y)
    (nearLo : (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  rcases source with ⟨yLo,yHi,ratioLo⟩ | ⟨yLo,yHi,ratioLo⟩ | ⟨yLo,yHi,ratioLo⟩
  · refine far_source_box_escapes (x := x) (y := y) (west := 167/100)
      (south := 989/1000) (north := 991/1000)
      geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right nearLo nearHi nearMiss disjoint far_source_box_middle
    all_goals norm_num [Rat.cast_div]
    all_goals assumption
  · refine far_source_box_escapes (x := x) (y := y) (west := 42/25)
      (south := 991/1000) (north := 993/1000)
      geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right nearLo nearHi nearMiss disjoint far_source_box_upper_middle
    all_goals norm_num [Rat.cast_div]
    all_goals assumption
  · refine far_source_box_escapes (x := x) (y := y) (west := 169/100)
      (south := 993/1000) (north := 199/200)
      geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right nearLo nearHi nearMiss disjoint far_source_box_upper
    all_goals norm_num [Rat.cast_div]
    all_goals assumption

#print axioms intermediate_far_probe_escapes_in_lower_corner
#print axioms intermediate_far_probe_escapes_in_upper_corner

private def nearSourceBox (west south north floor : ℚ) : ProbeBox :=
  rightCornerBox (15/4) west south north floor

private theorem near_source_box_escapes
    {ms : Fin 4 → Mirror} {K x y : ℝ} {west south north floor : ℚ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (15/4:ℝ)<K) (heightHi : K≤28/5)
    (yLo : (south:ℝ)≤y) (yHi : y≤(north:ℝ))
    (sourceLo : (39/40:ℝ)≤(south:ℝ)) (sourceHi : (north:ℝ)<1)
    (sourceWidth : (south:ℝ)<(north:ℝ))
    (westLo : (83/50:ℝ)≤(west:ℝ)) (ratioLo : (west:ℝ)≤x/y)
    (right : x<(17/10)*y)
    (floorLo : (1/25:ℝ)≤(floor:ℝ))
    (nearLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (checked : (nearSourceBox west south north floor).NearCertified) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  refine right_corner_box_escapes (x := x) (y := y) (low := 15/4) (west := west)
    (south := south) (north := north) (floor := floor) geo ?_ ?_ heightHi
    yLo yHi sourceLo sourceHi sourceWidth westLo ratioLo right floorLo nearLo nearHi disjoint
    (fun _ => checked) (fun miss => (miss near).elim)
  all_goals norm_num [Rat.cast_div]
  all_goals assumption

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem near_source_box_lowest :
    (nearSourceBox (83/50) (1144/1167) (197/200) (21/100)).NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem near_source_box_lower_middle :
    (nearSourceBox (167/100) (197/200) (989/1000) (21/100)).NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem near_source_box_middle :
    (nearSourceBox (167/100) (989/1000) (991/1000) (21/100)).NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem near_source_box_upper_middle :
    (nearSourceBox (42/25) (991/1000) (993/1000) (1/5)).NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem near_source_box_upper :
    (nearSourceBox (169/100) (993/1000) (199/200) (1/5)).NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

/-- At height ratios above 3.75 and at most 5.6, both probe branches
admit escape for the part of the upper corner at source heights up to 0.989
when the near mirror starts between 0.21 and 0.30. -/
theorem intermediate_probe_escapes_in_lower_corner
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (15/4:ℝ)<K) (heightHi : K≤28/5)
    (yHi : y≤989/1000) (beyond : (286/175)*(2-y)<x) (right : x<(17/10)*y)
    (nearLo : (21/100:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases near : (eastLanding y 1,1)∈(ms 2).closedSegment
  · have yLo : (1144/1167:ℝ)<y := by linarith only [beyond,right]
    have yPos : 0<y := by linarith only [yLo]
    by_cases low : y≤197/200
    · have ratioLo : (83/50:ℝ)≤x/y := by
        apply (le_div_iff₀ yPos).mpr
        linarith only [beyond,low]
      refine near_source_box_escapes (x := x) (y := y) (west := 83/50)
        (south := 1144/1167) (north := 197/200) (floor := 21/100)
        geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right ?_ ?_ nearHi near disjoint near_source_box_lowest
      all_goals norm_num [Rat.cast_div]
      all_goals first | assumption | exact yLo.le | exact le_min_iff.mp nearLo
    · have ratioLo : (167/100:ℝ)≤x/y := by
        apply (le_div_iff₀ yPos).mpr
        linarith only [beyond,yHi]
      refine near_source_box_escapes (x := x) (y := y) (west := 167/100)
        (south := 197/200) (north := 989/1000) (floor := 21/100)
        geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right ?_ ?_ nearHi near disjoint
        near_source_box_lower_middle
      all_goals norm_num [Rat.cast_div]
      all_goals first | assumption | exact le_of_not_ge low | exact le_min_iff.mp nearLo
  · exact intermediate_far_probe_escapes_in_lower_corner geo (by linarith only [heightLo]) heightHi
      yHi beyond right (by linarith only [nearLo]) nearHi near disjoint

/-- Both probe branches admit escape in the three upper source bands
next to the right support at height ratios above 3.75 and at most 5.6. -/
theorem intermediate_probe_escapes_in_upper_corner
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (15/4:ℝ)<K) (heightHi : K≤28/5)
    (source :
      ((989/1000:ℝ)≤y ∧ y≤991/1000 ∧ (167/100:ℝ)≤x/y ∧
        (21/100:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1) ∨
      ((991/1000:ℝ)≤y ∧ y≤993/1000 ∧ (42/25:ℝ)≤x/y ∧
        (1/5:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1) ∨
      ((993/1000:ℝ)≤y ∧ y≤199/200 ∧ (169/100:ℝ)≤x/y ∧
        (1/5:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1))
    (right : x<(17/10)*y)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases near : (eastLanding y 1,1)∈(ms 2).closedSegment
  · rcases source with ⟨yLo,yHi,ratioLo,nearLo⟩ | ⟨yLo,yHi,ratioLo,nearLo⟩ | ⟨yLo,yHi,ratioLo,nearLo⟩
    · refine near_source_box_escapes (x := x) (y := y) (west := 167/100)
        (south := 989/1000) (north := 991/1000) (floor := 21/100)
        geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right ?_ ?_ nearHi near disjoint near_source_box_middle
      all_goals norm_num [Rat.cast_div]
      all_goals first | assumption | exact le_min_iff.mp nearLo
    · refine near_source_box_escapes (x := x) (y := y) (west := 42/25)
        (south := 991/1000) (north := 993/1000) (floor := 1/5)
        geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right ?_ ?_ nearHi near disjoint near_source_box_upper_middle
      all_goals norm_num [Rat.cast_div]
      all_goals first | assumption | exact le_min_iff.mp nearLo
    · refine near_source_box_escapes (x := x) (y := y) (west := 169/100)
        (south := 993/1000) (north := 199/200) (floor := 1/5)
        geo heightLo heightHi ?_ ?_ ?_ ?_ ?_ ?_ ?_ right ?_ ?_ nearHi near disjoint near_source_box_upper
      all_goals norm_num [Rat.cast_div]
      all_goals first | assumption | exact le_min_iff.mp nearLo
  · refine intermediate_far_probe_escapes_in_upper_corner geo
      (by linarith only [heightLo]) heightHi ?_ right ?_ nearHi near disjoint
    · exact source.imp (fun ⟨lo,hi,r,_⟩ => ⟨lo,hi,r⟩)
        (Or.imp (fun ⟨lo,hi,r,_⟩ => ⟨lo,hi,r⟩) (fun ⟨lo,hi,r,_⟩ => ⟨lo,hi,r⟩))
    · rcases source with ⟨_,_,_,nearLo⟩ | ⟨_,_,_,nearLo⟩ | ⟨_,_,_,nearLo⟩ <;>
        linarith only [nearLo]

#print axioms intermediate_probe_escapes_in_lower_corner
#print axioms intermediate_probe_escapes_in_upper_corner

/-- At the original tilts, every interior source of height at most 0.989
has an escaping ray if the near mirror starts at or beyond 0.21.
The near height is one, and the far height is greater than 3.75. -/
theorem original_slopes_escape_for_lower_sources_with_near_endpoint
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : (15/4:ℝ)<K) (yPos : 0<y) (yHi : y≤989/1000)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (nearLo : (21/100:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have below : y<1 := by linarith only [yHi]
  by_cases tall : (28/5:ℝ)<K
  · exact ObtuseUnfoldedApexReturn.original_slopes_escape_outside_intermediate_heights
      geo (.inr tall) yPos below left right disjoint
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · by_cases nearHi : (3/10:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1
    · exact ObtuseUnfoldedApexReturn.original_slopes_escape_with_left_apex_at_wide_spacing
        geo (by linarith only [height]) yPos below left right apex (.inr (.inl nearHi)) disjoint
    · by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
      · exact ObtuseUnfoldedApexReturn.escape_for_slope_band geo (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) yPos below left right cutoff apex disjoint
      · have beyond := lt_of_not_ge cutoff
        norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
        exact intermediate_probe_escapes_in_lower_corner geo height (le_of_not_gt tall)
          yHi beyond right nearLo (le_of_not_ge nearHi) disjoint
  · exact ObtuseUnfoldedApexReturn.original_slopes_escape_without_left_apex_all_spacings
      geo yPos below left right apex disjoint

#print axioms original_slopes_escape_for_lower_sources_with_near_endpoint

def cornerEndpointBox (low rightFloor : ℚ) (limits : EndpointConstraints) (tx ty : ℚ) : ProbeBox :=
  ⟨⟨low,28/5-low⟩,286/175,17/10,1144/1167,1,1/25,rightFloor,
    some (.const tx,.const ty),limits⟩

private def fullCornerEndpointBox := cornerEndpointBox (123/40)

theorem corner_endpoint_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} {low rightFloor tx ty : ℚ} {limits : EndpointConstraints} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightMin : (3:ℝ)≤(low:ℝ)) (heightLo : (low:ℝ)<K) (heightHi : K≤28/5)
    (below : y<1) (beyond : (286/175)*(2-y)<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (nearLo : (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (rightMin : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2 →
      (rightFloor:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (fits : limits.Fits ms K)
    (nearChecked : (cornerEndpointBox low rightFloor limits tx ty).NearCertified)
    (farChecked : (cornerEndpointBox low rightFloor limits tx ty).FarCertified)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have yLo : (1144/1167:ℝ)<y := by linarith only [beyond,right]
  have yPos : 0<y := by linarith only [yLo]
  have left : (-(3/5))*y<x := by linarith only [yPos,beyond,below]
  have ratioLo : (286/175:ℝ)≤x/y := (le_div_iff₀ yPos).mpr (by linarith only [beyond,below])
  have ratioHi : x/y≤(17/10:ℝ) := (div_le_iff₀ yPos).mpr right.le
  refine intermediate_box_escapes_with_certificate (x := x) (y := y) (b := cornerEndpointBox low rightFloor limits tx ty) geo
    (heightMin.trans heightLo.le) heightHi (by linarith only [yLo]) below left right
    (by linarith only [beyond,below]) heightLo ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ nearHi apex disjoint
    rightMin fits (fun _ => nearChecked) (fun _ => farChecked)
  · simpa [cornerEndpointBox,Rat.cast_sub,Rat.cast_div] using heightHi
  · change (0:ℝ)<((28/5-low:ℚ):ℝ)
    rw [Rat.cast_sub]
    simpa [Rat.cast_div] using sub_pos.mpr (heightLo.trans_le heightHi)
  all_goals norm_num [cornerEndpointBox,Rat.cast_div]
  all_goals first | assumption | exact yLo.le | exact below.le |
    exact le_min_iff.mp nearLo

private theorem full_corner_endpoint_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} {rightFloor tx ty : ℚ} {limits : EndpointConstraints} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (123/40:ℝ)<K) (heightHi : K≤28/5)
    (below : y<1) (beyond : (286/175)*(2-y)<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (nearLo : (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (rightMin : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2 →
      (rightFloor:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (fits : limits.Fits ms K)
    (nearChecked : (fullCornerEndpointBox rightFloor limits tx ty).NearCertified)
    (farChecked : (fullCornerEndpointBox rightFloor limits tx ty).FarCertified)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  refine corner_endpoint_escape (low := 123/40) geo ?_ ?_ heightHi below beyond right apex
    nearLo nearHi rightMin fits nearChecked farChecked disjoint
  all_goals norm_num [Rat.cast_div]
  all_goals assumption

theorem original_slopes_escape_by_corner
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (cornerEscape : (123/40:ℝ)<K → K≤28/5 → (286/175)*(2-y)<x →
      (0,0)∈(ms 0).closedSegment →
      (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1 →
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10 →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases outside : K≤123/40 ∨ 28/5<K
  · exact ObtuseUnfoldedApexReturn.original_slopes_escape_outside_intermediate_heights
      geo outside yPos below left right disjoint
  have height := not_or.mp outside
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · by_cases nearExtreme : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(1/25:ℝ) ∨
        (3/10:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1
    · exact ObtuseUnfoldedApexReturn.original_slopes_escape_with_left_apex_at_wide_spacing geo
        (by have low := lt_of_not_ge height.1; linarith only [low]) yPos below left right apex
        (nearExtreme.imp id Or.inl) disjoint
    · have nearRange := not_or.mp nearExtreme
      by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
      · exact ObtuseUnfoldedApexReturn.escape_for_slope_band geo (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) yPos below left right cutoff apex disjoint
      · have beyond := lt_of_not_ge cutoff
        norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
        exact cornerEscape (lt_of_not_ge height.1) (le_of_not_gt height.2) beyond apex
          (le_of_not_ge nearRange.1) (le_of_not_ge nearRange.2)
  · exact ObtuseUnfoldedApexReturn.original_slopes_escape_without_left_apex_all_spacings
      geo yPos below left right apex disjoint

private def highRightEndpointBox : ProbeBox :=
  fullCornerEndpointBox (31/200) {} (-(48407/100)) (-(12519/100))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem high_right_endpoint_near_certificate : highRightEndpointBox.NearCertified := by
  unfold ProbeBox.NearCertified
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem high_right_endpoint_far_certificate : highRightEndpointBox.FarCertified := by
  unfold ProbeBox.FarCertified
  decide +kernel

/-- For the original tilt slopes, a right mirror starting at or above
31/200 of the near height guarantees escape for every interior source
and every far height. -/
theorem original_slopes_escape_when_right_endpoint_high
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (rightMin : (31/200:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply original_slopes_escape_by_corner geo yPos below left right disjoint
  intro heightLo heightHi beyond apex nearLo nearHi
  exact full_corner_endpoint_escape geo heightLo heightHi below beyond right apex nearLo nearHi
    (fun _ => by simpa [Rat.cast_div] using rightMin) empty_endpoint_constraints_fit high_right_endpoint_near_certificate
    high_right_endpoint_far_certificate disjoint

/-- At the original tilt slopes, the observed right endpoint of any
trapping layout lies strictly between the apex and 31/200 of the
near height. -/
theorem original_slopes_trap_requires_low_right_endpoint
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    0<min (ms 1).startPoint.2 (ms 1).endPoint.2 ∧
      min (ms 1).startPoint.2 (ms 1).endPoint.2<(31/200:ℝ) := by
  have apex : (0,0)∈(ms 0).closedSegment := by
    by_contra missing
    exact trapped (ObtuseUnfoldedApexReturn.original_slopes_escape_without_left_apex_all_spacings
      geo yPos below left right missing disjoint)
  refine ⟨ObtuseNearApexEscape.right_tip_above_apex_of_no_fan geo
    (by norm_num) (by norm_num) yPos below left right apex (disjoint 0 1 (by decide))
    (no_fan_of_no_escape trapped),?_⟩
  by_contra! high
  exact trapped (original_slopes_escape_when_right_endpoint_high geo yPos below left right high disjoint)

#print axioms original_slopes_escape_when_right_endpoint_high
#print axioms original_slopes_trap_requires_low_right_endpoint

private def commonEndpointBox (limits : EndpointConstraints) : ProbeBox :=
  fullCornerEndpointBox 0 limits (-(49726/100)) (-(5226/100))

private def shortRightConstraints : EndpointConstraints :=
  {rightCeiling := some (4/5), rightLowerCover := some (31/200)}

private def longRightConstraints : EndpointConstraints :=
  {rightLowerCover := some (31/200), rightUpperCover := some (4/5)}

private def shortLeftConstraints : EndpointConstraints :=
  {longRightConstraints with leftCeiling := some (13/20)}

private def narrowFarLeftConstraints : EndpointConstraints :=
  {longRightConstraints with farFloor := some (-(1/5))}

private def narrowFarRightConstraints : EndpointConstraints :=
  {longRightConstraints with farCeiling := some (5/4)}

def ProbeBox.BothCertified (b : ProbeBox) : Prop :=
  b.NearCertified ∧ b.FarCertified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_right_certificate : (commonEndpointBox shortRightConstraints).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_left_certificate : (commonEndpointBox shortLeftConstraints).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem narrow_far_left_certificate : (commonEndpointBox narrowFarLeftConstraints).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem narrow_far_right_certificate : (commonEndpointBox narrowFarRightConstraints).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

private theorem escape_with_common_endpoint_certificate
    {ms : Fin 4 → Mirror} {K x y : ℝ} {limits : EndpointConstraints}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (fits : limits.Fits ms K) (checked : (commonEndpointBox limits).BothCertified) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply original_slopes_escape_by_corner geo yPos below left right disjoint
  intro heightLo heightHi beyond apex nearLo nearHi
  refine full_corner_endpoint_escape (rightFloor := 0) (limits := limits)
    (tx := -(49726/100)) (ty := -(5226/100))
    geo heightLo heightHi below beyond right apex nearLo nearHi ?_ fits checked.1 checked.2 disjoint
  intro low
  simpa using low

/-- At the original tilts, a trapping layout reaches strictly above
four fifths of the far height on the right support. -/
theorem original_slopes_trap_requires_high_right_top
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (4/5:ℝ)*K<max (ms 1).startPoint.2 (ms 1).endPoint.2 := by
  have lower := (original_slopes_trap_requires_low_right_endpoint geo yPos below left right disjoint trapped).2
  by_contra! cap
  apply trapped
  refine escape_with_common_endpoint_certificate geo yPos below left right disjoint ?_ short_right_certificate
  refine ⟨by simp [shortRightConstraints],?_,by simp [shortRightConstraints],by simp [shortRightConstraints],?_,
    by simp [shortRightConstraints],by simp [shortRightConstraints],by simp [shortRightConstraints],
    by simp [shortRightConstraints]⟩
  · intro a eq
    have same : (4/5:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap
  · intro a eq
    have same : (31/200:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using lower.le

/-- The right segment of any trapping layout at the original tilts
contains the full interval from 31/200 of the near height to
four fifths of the far height. -/
theorem original_slopes_trap_covers_right_span
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ∀ h∈Set.Icc (31/200:ℝ) ((4/5:ℝ)*K), ((17/10)*h,h)∈(ms 1).closedSegment := by
  have lower := (original_slopes_trap_requires_low_right_endpoint geo yPos below left right disjoint trapped).2
  have upper := original_slopes_trap_requires_high_right_top geo yPos below left right disjoint trapped
  intro h room
  exact tilted_closed geo.right (lower.le.trans room.1) (room.2.trans upper.le)

/-- At the original tilts, every trapping layout extends its left
mirror above 13/20 of the far height. Its far mirror crosses both
horizontal coordinates -K/5 and 5K/4. -/
theorem original_slopes_trap_requires_wide_mirrors
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (13/20:ℝ)*K<max (ms 0).startPoint.2 (ms 0).endPoint.2 ∧
    min (ms 3).startPoint.1 (ms 3).endPoint.1<(-(1/5):ℝ)*K ∧
    (5/4:ℝ)*K<max (ms 3).startPoint.1 (ms 3).endPoint.1 := by
  have lower := (original_slopes_trap_requires_low_right_endpoint geo yPos below left right disjoint trapped).2
  have upper := original_slopes_trap_requires_high_right_top geo yPos below left right disjoint trapped
  have lowerCover : ∀ a : ℚ, some (31/200:ℚ)=some a →
      min (ms 1).startPoint.2 (ms 1).endPoint.2≤(a:ℝ) := by
    intro a eq
    obtain rfl := Option.some.inj eq
    simpa [Rat.cast_div] using lower.le
  have upperCover : ∀ a : ℚ, some (4/5:ℚ)=some a →
      (a:ℝ)*K≤max (ms 1).startPoint.2 (ms 1).endPoint.2 := by
    intro a eq
    obtain rfl := Option.some.inj eq
    simpa [Rat.cast_div] using upper.le
  refine ⟨?_,?_,?_⟩
  · by_contra! cap
    apply trapped
    refine escape_with_common_endpoint_certificate geo yPos below left right disjoint ?_ short_left_certificate
    refine ⟨?_,by simp [shortLeftConstraints,longRightConstraints],
      by simp [shortLeftConstraints,longRightConstraints],by simp [shortLeftConstraints,longRightConstraints],
      lowerCover,upperCover,by simp [shortLeftConstraints,longRightConstraints],
      by simp [shortLeftConstraints,longRightConstraints],by simp [shortLeftConstraints,longRightConstraints]⟩
    intro a eq
    have same : (13/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap
  · by_contra! cut
    apply trapped
    refine escape_with_common_endpoint_certificate geo yPos below left right disjoint ?_ narrow_far_left_certificate
    refine ⟨by simp [narrowFarLeftConstraints,longRightConstraints],
      by simp [narrowFarLeftConstraints,longRightConstraints],?_,
      by simp [narrowFarLeftConstraints,longRightConstraints],lowerCover,upperCover,by simp [narrowFarLeftConstraints,longRightConstraints],
      by simp [narrowFarLeftConstraints,longRightConstraints],by simp [narrowFarLeftConstraints,longRightConstraints]⟩
    intro a eq
    have same : (-(1/5):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using cut
  · by_contra! cap
    apply trapped
    refine escape_with_common_endpoint_certificate geo yPos below left right disjoint ?_ narrow_far_right_certificate
    refine ⟨by simp [narrowFarRightConstraints,longRightConstraints],
      by simp [narrowFarRightConstraints,longRightConstraints],
      by simp [narrowFarRightConstraints,longRightConstraints],?_,lowerCover,upperCover,by simp [narrowFarRightConstraints,longRightConstraints],
      by simp [narrowFarRightConstraints,longRightConstraints],by simp [narrowFarRightConstraints,longRightConstraints]⟩
    intro a eq
    have same : (5/4:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap

#print axioms original_slopes_trap_requires_high_right_top
#print axioms original_slopes_trap_covers_right_span
#print axioms original_slopes_trap_requires_wide_mirrors

end OMA.S_mo_286155.ObtuseIntermediateProbeEscape
