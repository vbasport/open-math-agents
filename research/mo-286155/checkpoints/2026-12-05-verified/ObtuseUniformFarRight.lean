import ObtuseUniformFarLeft
import ObtuseUpperRightCrossing

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg MirrorClearPath MirrorEndpointPerturbation AdaptiveApex
open ObtuseDirectTipAim ObtuseApexEscapeFan ObtuseNearApexEscape ReflectingCornerEscapeFan
open ObtuseFarGapReturn

private theorem reflect_downward_ratio {m : Mirror} {k B s : ℝ} (line : side m (-k) 0)
    (v : Point) (coordinates : v=(s*B,-B)) :
    let w := reflected m v
    w.1*(1+k*k)=((k*k-1)*s+2*k)*B ∧
      w.2*(1+k*k)=((k*k-1)-2*k*s)*B := by
  rw [coordinates]
  obtain ⟨x,y⟩ := ObtuseDirectTipEscape.reflection_coordinates line (s*B,-B)
  constructor <;> dsimp only at * <;> nlinarith only [x,y]

private theorem outward_rates {k ρ : ℝ}
    (kLower : 8/5≤k) (kUpper : k≤33/20) (ρLow : 3*k/7<ρ) (ρHigh : ρ<(13/25)*k) :
    let U := 2*k-(k*k-1)*ρ
    let V := k*k-1+2*k*ρ
    0<V ∧ 3/8<U/V ∧ U/V<4/7 := by
  let U := 2*k-(k*k-1)*ρ
  let V := k*k-1+2*k*ρ
  have kPos : 0<k := by linarith only [kLower]
  have ρPos : 0<ρ := (by positivity : (0:ℝ)<3*k/7).trans ρLow
  have sqLo : (8/5:ℝ)*(8/5)≤k*k := mul_le_mul kLower kLower (by norm_num) kPos.le
  have sqHi : k*k≤(33/20:ℝ)*(33/20) := mul_le_mul kUpper kUpper kPos.le (by norm_num)
  have square : 0≤k*k-1 := by linarith only [sqLo]
  have VPos : 0<V := by dsimp [V]; nlinarith only [square,mul_pos kPos ρPos]
  refine ⟨VPos,(lt_div_iff₀ VPos).mpr ?_,(div_lt_iff₀ VPos).mpr ?_⟩
  · have cubic := mul_le_mul_of_nonneg_right sqHi kPos.le
    have bound := mul_le_mul_of_nonneg_left ρHigh.le
      (show 0≤8*(k*k-1)+6*k by linarith only [square,kPos])
    have poly : 0<(504/25)*k-(153/25)*k*k-(104/25)*k*k*k+3 :=
      by nlinarith only [kLower,sqHi,cubic]
    dsimp [U,V]
    nlinarith only [bound,poly]
  · have cubic := mul_le_mul_of_nonneg_right sqLo kPos.le
    have bound := mul_le_mul_of_nonneg_left ρLow.le
      (show 0≤7*(k*k-1)+8*k by linarith only [square,kPos])
    have poly : 0<3*k*k*k+(52/7)*k*k-17*k-4 :=
      by nlinarith only [kLower,sqLo,cubic]
    dsimp [U,V]
    nlinarith only [bound,poly]

private theorem right_rate_bounds {k q s : ℝ} (kLower : 8/5≤k) (kUpper : k≤33/20)
    (qLower : 7/8≤q) (qUpper : q≤1) (sLower : 3/8<s) (sUpper : s<4/7) :
    let U := (k*k-1)*s+2*k
    let V := (k*k-1)-2*k*s
    3≤U-q*V ∧ U-q*V≤5 := by
  let U := (k*k-1)*s+2*k
  let V := (k*k-1)-2*k*s
  have kPos : 0<k := by linarith only [kLower]
  have qPos : 0<q := by linarith only [qLower]
  have sPos : 0<s := by linarith only [sLower]
  have sqLo : (39/25:ℝ)≤k*k-1 := by
    have bound := mul_le_mul kLower kLower (by norm_num) kPos.le
    linarith only [bound]
  have sqHi : k*k-1≤(689/400:ℝ) := by
    have bound := mul_le_mul kUpper kUpper kPos.le (by norm_num)
    linarith only [bound]
  have sqNonnegative : 0≤k*k-1 := (by norm_num : (0:ℝ)≤39/25).trans sqLo
  have kqLo := mul_le_mul kLower qLower (by norm_num) kPos.le
  have kqHi := mul_le_mul kUpper qUpper qPos.le (by norm_num)
  have coefLo : (109/25:ℝ)≤k*k-1+2*k*q := by linarith only [sqLo,kqLo]
  have coefHi : k*k-1+2*k*q≤(2009/400:ℝ) := by linarith only [sqHi,kqHi]
  have slopeLo := mul_le_mul coefLo sLower.le (by norm_num) ((by norm_num : (0:ℝ)≤109/25).trans coefLo)
  have slopeHi := mul_le_mul coefHi sUpper.le sPos.le (by norm_num)
  have squareLo := mul_le_mul qLower sqLo (by norm_num) qPos.le
  have squareHi := mul_le_mul qUpper sqHi sqNonnegative (by norm_num)
  change 3≤U-q*V ∧ U-q*V≤5
  dsimp [U,V]
  constructor <;> nlinarith only [slopeLo,slopeHi,squareLo,squareHi,kLower,kUpper]

private theorem intermediate_return_bound {k s K Z : ℝ} (kLower : 8/5≤k) (kUpper : k≤33/20)
    (sLower : 3/8<s) (sUpper : s<4/7) (kFar : 0<K)
    (zLow : (3/5)*K<Z) (zHigh : Z≤(3/4)*K) :
    let B := (k+s)*Z-2*s*K
    (4/25)*K<B ∧ B≤(123/160)*K := by
  have kPos : 0<k := by linarith only [kLower]
  have sPos : 0<s := by linarith only [sLower]
  have zPos : 0<Z := (by positivity : (0:ℝ)<(3/5)*K).trans zLow
  have westLo := mul_le_mul kLower zLow.le (by positivity) kPos.le
  have westHi := mul_le_mul kUpper zHigh zPos.le (by norm_num)
  have eastHi := mul_lt_mul_of_pos_left (show 2*K-Z<(7/5)*K by linarith only [zLow]) sPos
  have eastHi' := mul_le_mul_of_nonneg_right sUpper.le (show 0≤(7/5)*K by positivity)
  have eastLo := mul_le_mul sLower.le (show (5/4)*K≤2*K-Z by linarith only [zHigh]) (by positivity) sPos.le
  dsimp only
  constructor <;> nlinarith only [westLo,westHi,eastHi,eastHi',eastLo]

/-- The same upper-left aim forces a sixth interior reflection in a
nontrivial interval of both support slopes and source coordinates. -/
theorem right_extension_in_upper_midheight_of_no_fan
    {ms : Fin 4 → Mirror} {k q K x y : ℝ} (geo : Layout ms (-k) q 1 K)
    (kLower : 8/5≤k) (kUpper : k≤33/20) (qLower : 7/8≤q) (qUpper : q≤1)
    (wide : 1≤k*q) (farHigh : 20≤K)
    (xLower : 9/20≤x) (xUpper : x≤3/5) (yLower : 11/20≤y) (yUpper : y≤3/5)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    K/10<max (ms 1).startPoint.2 (ms 1).endPoint.2 ∧
      ∃ final, ClearPrefix ms ⟨(x,y),((-k)*(99/100)-x,99/100-y)⟩ [0,3,0,3,0,1] final := by
  let c : ℝ := 99/100
  let firstVelocity := reflected (ms 0) ((-k)*c-x,c-y)
  let ρ := -firstVelocity.1/firstVelocity.2
  let incoming : Ray := ⟨((-k)*c+(K-c)*(firstVelocity.1/firstVelocity.2),K),
    (firstVelocity.1,-firstVelocity.2)⟩
  have kPos : 0<k := by linarith only [kLower]
  have qPos : 0<q := by linarith only [qLower]
  have kFar : 0<K := by linarith only [farHigh]
  have yPos : 0<y := by linarith only [yLower]
  have yBelow : y<1 := by linarith only [yUpper]
  have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
  have lower : 59/40≤k := by linarith only [kLower]
  have upper : k≤7/4 := by linarith only [kUpper]
  have axis : (-k)*c-x≠0 := by
    have sign := mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) (by norm_num [c] : 0<c)
    exact ne_of_lt (by linarith only [sign,xLower])
  have outside := source_outside_layout geo left right yBelow
  obtain ⟨up,ρLow,ρHigh⟩ : 0<firstVelocity.2 ∧ 3*k/7<ρ ∧ ρ<(13/25)*k :=
    left_shot_slope geo.left lower upper xLower xUpper yLower yUpper (by norm_num [c]) (by norm_num [c])
  have ρPos : 0<ρ := (by positivity : (0:ℝ)<3*k/7).trans ρLow
  have ratio : firstVelocity.1/firstVelocity.2= -ρ := by simp [ρ,neg_div]
  have velocityX : firstVelocity.1= -ρ*firstVelocity.2 := (div_eq_iff up.ne').mp ratio
  obtain ⟨_,_,t,contact,zLow,path⟩ := far_left_route_in_upper_midheight_of_no_fan (c := c)
    geo lower upper qUpper wide (by linarith only [farHigh]) xLower xUpper yLower yUpper
    (by norm_num [c]) (by norm_num [c]) left right apex disjoint noFan
  let Z := (advance incoming.origin incoming.direction t).2
  have onLeft := side_at_closed_point geo.left (MirrorSeparation.reflecting_closed contact)
  change (-k)*c+(K-c)*(firstVelocity.1/firstVelocity.2)+t*firstVelocity.1-(-k)*Z=0 at onLeft
  rw [ratio,velocityX] at onLeft
  have zFormula : Z=K-t*firstVelocity.2 := by dsimp [Z,incoming,advance]; ring
  have balance : (k+ρ)*Z=2*ρ*K+(k-ρ)*c := by
    nlinarith only [onLeft,congrArg (fun z : ℝ => ρ*z) zFormula]
  change (3/5)*K<Z at zLow
  have zHigh : Z≤(3/4)*K := by
    apply le_of_mul_le_mul_right _ (add_pos kPos ρPos)
    have scale := mul_lt_mul_of_pos_right ρHigh kFar
    have cHigh : c≤K/20 := by norm_num [c]; linarith only [farHigh]
    have cap := mul_le_mul_of_nonneg_left cHigh kPos.le
    rw [mul_comm Z,balance]
    have weighted := mul_le_mul_of_nonneg_left scale.le (by norm_num : (0:ℝ)≤5/4)
    have nonnegative := mul_nonneg ρPos.le (by norm_num [c] : 0≤c)
    calc
      _ = (3/4)*K*ρ+((5/4)*(ρ*K)+k*c-ρ*c) := by ring
      _ ≤ (3/4)*K*ρ+((5/4)*((13/25*k)*K)+k*(K/20)) :=
        add_le_add_right ((sub_le_self _ nonnegative).trans (add_le_add weighted cap)) _
      _ = (3/4)*K*(k+ρ)-(1/20)*k*K := by ring
      _ ≤ _ := sub_le_self _ (by positivity)
  let D := 1+k*k
  let P := 2*k-(k*k-1)*ρ
  let Q := k*k-1+2*k*ρ
  let s := P/Q
  obtain ⟨qPositive,sLow,sHigh⟩ : 0<Q ∧ 3/8<s ∧ s<4/7 :=
    outward_rates kLower kUpper ρLow ρHigh
  let b := afterHit incoming (ms 0) t
  have atZ : b.origin.2=Z := rfl
  have leftB : sideValue (-k) b.origin=0 :=
    side_at_closed_point geo.left (MirrorSeparation.reflecting_closed contact)
  have bWest : b.origin.1=(-k)*Z := sub_eq_zero.mp leftB
  have highB : 1<b.origin.2 := by rw [atZ]; linarith only [zLow,farHigh]
  have xy := reflect_downward_ratio geo.left incoming.direction
    (show incoming.direction=(-ρ*firstVelocity.2,-firstVelocity.2) from Prod.ext velocityX rfl)
  have bRateX : b.direction.1*D=P*firstVelocity.2 := by
    change (reflected (ms 0) incoming.direction).1*(1+k*k)=P*firstVelocity.2
    simpa [P,sub_eq_add_neg,add_comm] using xy.1
  have bRateY : b.direction.2*D=Q*firstVelocity.2 := by
    change (reflected (ms 0) incoming.direction).2*(1+k*k)=Q*firstVelocity.2
    simpa [Q,sub_eq_add_neg] using xy.2
  have denPos : 0<D := AcuteCapRates.denom_pos k
  have bUp : 0<b.direction.2 :=
    pos_of_mul_pos_left (bRateY.symm ▸ mul_pos qPositive up) denPos.le
  have bEast : b.direction.1=s*b.direction.2 := by
    apply mul_right_cancel₀ denPos.ne'
    rw [bRateX,mul_assoc,bRateY]
    dsimp [s]
    rw [←mul_assoc,div_mul_cancel₀ _ qPositive.ne']
  have sPos : 0<s := by linarith only [sLow]
  have bInside : sideValue q b.origin<0 := by
    change b.origin.1-q*b.origin.2<0
    rw [bWest,atZ]
    have h := mul_lt_mul_of_pos_right (show (-k)<q by linarith only [kPos,qPos])
      (by linarith only [zLow,farHigh] : 0<Z)
    linarith only [h]
  have nextFar := far_contact_after_clear_upward_leg_of_no_fan (r := b) geo axis outside disjoint path
    noFan leftB.ge bInside bUp
    (by
      change 0<b.direction.1-(-k)*b.direction.2
      rw [bEast]
      nlinarith only [mul_pos (add_pos sPos kPos) bUp])
    (by
      change b.direction.1-q*b.direction.2≤0
      rw [bEast]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (by linarith only [sHigh,qLower]) bUp.le))
    (by
      intro u hit
      have h := level_at_closed_point geo.near hit.2.1
      change b.origin.2+u*b.direction.2=1 at h
      linarith only [h,highB,mul_pos hit.1 bUp])
  have atFar : b.origin.1+(K-b.origin.2)*(b.direction.1/b.direction.2)=s*K-(k+s)*Z := by
    rw [bWest,atZ,bEast,mul_div_cancel_right₀ _ bUp.ne']
    ring
  dsimp only at nextFar
  rw [atFar] at nextFar
  obtain ⟨_,inLeft,inRight,farPath⟩ := nextFar
  let d : Ray := ⟨(s*K-(k+s)*Z,K),(b.direction.1,-b.direction.2)⟩
  let B := (k+s)*Z-2*s*K
  obtain ⟨bLow,bHigh⟩ : (4/25)*K<B ∧ B≤(123/160)*K :=
    intermediate_return_bound kLower kUpper sLow sHigh kFar zLow zHigh
  have dropsLeft : d.origin.1+(K-1)*(d.direction.1/(-d.direction.2))<(-k)*1 := by
    dsimp [d]
    rw [neg_neg,bEast,mul_div_cancel_right₀ _ bUp.ne']
    have margin : k-s<(4/25)*K := by linarith only [kUpper,sLow,farHigh]
    dsimp [B] at bLow
    nlinarith only [margin,bLow]
  obtain ⟨u,_,wAbove,wInterior,leftPath⟩ := upper_left_landing_of_far_return_of_no_fan (r := d) geo
    (neg_lt_zero.mpr kPos) qPos obtuse yPos yBelow left right apex disjoint noFan axis farPath rfl
    inLeft inRight (neg_lt_zero.mpr bUp) dropsLeft
  let W := (advance d.origin d.direction u).2
  have atW : W=K-u*b.direction.2 := by dsimp [W,d,advance]; ring
  have leftPoint := side_at_closed_point geo.left (MirrorSeparation.reflecting_closed wInterior)
  have wEquation : (k-s)*W=B := by
    change s*K-(k+s)*Z+u*b.direction.1-(-k)*W=0 at leftPoint
    rw [bEast] at leftPoint
    dsimp [B]
    nlinarith only [leftPoint,congrArg (fun x : ℝ => s*x) atW]
  let e := afterHit d (ms 0) u
  let X := (k*k-1)*s+2*k
  let Y := (k*k-1)-2*k*s
  let R := X-q*Y
  have reflected := reflect_downward_ratio geo.left d.direction
    (show d.direction=(s*b.direction.2,-b.direction.2) from Prod.ext bEast rfl)
  have eRateX : e.direction.1*D=X*b.direction.2 := reflected.1
  have eRateY : e.direction.2*D=Y*b.direction.2 := reflected.2
  obtain ⟨rLow,rHigh⟩ : 3≤R ∧ R≤5 := right_rate_bounds kLower kUpper qLower qUpper sLow sHigh
  have rPos : 0<R := by linarith only [rLow]
  have leftIdentity : X+k*Y=D*(k-s) := by dsimp [X,Y,D]; ring
  have kMinusS : 0<k-s := by linarith only [sHigh,kLower]
  have eLeft : 0<sideValue (-k) e.direction := by
    have weighted : 0<(sideValue (-k) e.direction)*D := by
      unfold sideValue
      calc
        _ = e.direction.1*D+k*(e.direction.2*D) := by ring
        _ = (X+k*Y)*b.direction.2 := by rw [eRateX,eRateY]; ring
        _ > 0 := by rw [leftIdentity]; exact mul_pos (mul_pos denPos kMinusS) bUp
    exact pos_of_mul_pos_left weighted denPos.le
  have eRight : 0<sideValue q e.direction := by
    have weighted : (sideValue q e.direction)*D=R*b.direction.2 := by
      unfold sideValue
      calc
        _ = e.direction.1*D-q*(e.direction.2*D) := by ring
        _ = _ := by rw [eRateX,eRateY]; dsimp [R]; ring
    exact pos_of_mul_pos_left (weighted.symm ▸ mul_pos rPos bUp) denPos.le
  have wBelow : W<K := by
    apply lt_of_mul_lt_mul_left _ kMinusS.le
    rw [wEquation]
    exact bHigh.trans_lt (mul_lt_mul_of_pos_right (by linarith only [kLower,sHigh]) kFar)
  let T := (k+q)*W/(sideValue q e.direction)
  have time : T*sideValue q e.direction=(k+q)*W := div_mul_cancel₀ _ eRight.ne'
  have originY : e.origin.2=W := rfl
  have onLine : sideValue q (advance e.origin e.direction T)=0 := by
    rw [sideValue_advance,time]
    change e.origin.1-q*W+(k+q)*W=0
    change e.origin.1-(-k)*W=0 at leftPoint
    linarith only [leftPoint]
  let G := (advance e.origin e.direction T).2
  have heightFormula : G*R=D*B := by
    have rEquation : (sideValue q e.direction)*D=R*b.direction.2 := by
      change (e.direction.1-q*e.direction.2)*D=R*b.direction.2
      calc
        _ = e.direction.1*D-q*(e.direction.2*D) := by ring
        _ = _ := by rw [eRateX,eRateY]; dsimp [R]; ring
    have scaledTime : T*R*b.direction.2=(k+q)*W*D := by
      calc
        _ = T*((sideValue q e.direction)*D) := by rw [rEquation]; ring
        _ = _ := by rw [←mul_assoc,time]
    change (W+T*e.direction.2)*R=D*B
    apply mul_right_cancel₀ bUp.ne'
    calc
      _ = W*(R*b.direction.2)+e.direction.2*(T*R*b.direction.2) := by ring
      _ = (W*R + Y*(k+q)*W)*b.direction.2 := by
        rw [scaledTime]
        calc
          _ = W*(R*b.direction.2)+(e.direction.2*D)*((k+q)*W) := by ring
          _ = _ := by rw [eRateY]; ring
      _ = (D*((k-s)*W))*b.direction.2 := by
        have eq : R+Y*(k+q)=D*(k-s) := by dsimp [R]; linarith only [leftIdentity]
        calc
          _ = ((R+Y*(k+q))*W)*b.direction.2 := by ring
          _ = _ := by rw [eq]; ring
      _ = _ := by rw [wEquation]
  have denLo : (89/25:ℝ)≤D := by
    have sq := mul_le_mul kLower kLower (by norm_num) kPos.le
    dsimp [D]
    linarith only [sq]
  have denHi : D≤(1489/400:ℝ) := by
    have sq := mul_le_mul kUpper kUpper kPos.le (by norm_num)
    dsimp [D]
    linarith only [sq]
  have BPos : 0<B := (by positivity : (0:ℝ)<(4/25)*K).trans bLow
  have productLo := mul_le_mul denLo bLow.le (by positivity : 0≤(4/25)*K) denPos.le
  have productHi := mul_le_mul denHi bHigh BPos.le (by norm_num)
  have gHigh : G<K := by
    apply lt_of_mul_lt_mul_right _ rPos.le
    rw [heightFormula]
    have limit := mul_le_mul_of_nonneg_right rLow kFar.le
    nlinarith only [productHi,limit,kFar]
  have gLow : K/10<G := by
    apply lt_of_mul_lt_mul_right _ rPos.le
    rw [heightFormula]
    have limit := mul_le_mul_of_nonneg_left rHigh (by positivity : 0≤K/10)
    nlinarith only [productLo,limit,kFar]
  obtain ⟨interior,final⟩ := right_crossing_between_levels_of_no_fan (word := [0,3,0,3])
    geo kPos qPos wide yPos yBelow left right disjoint noFan axis leftPath
    wAbove wBelow eLeft eRight onLine ⟨by linarith only [gLow,farHigh],gHigh⟩
  exact ⟨gLow.trans_le (height_range (MirrorSeparation.reflecting_closed interior)).2,_,final⟩

#print axioms right_extension_in_upper_midheight_of_no_fan


/-- For this band of left slopes, a short right mirror gives open
escape everywhere in the midheight band when the far mirror is
at least twenty times as high as the near mirror. -/
theorem escape_in_midheight_band_of_short_right
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kLower : 8/5≤k) (kUpper : k≤33/20) (qUpper : q≤1)
    (wide : 1≤k*q) (farHigh : 20*H≤K)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (short : max (ms 1).startPoint.2 (ms 1).endPoint.2≤K/10) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have kPos : 0<k := by linarith only [kLower]
  by_cases shallow : q≤7/8
  · exact escape_in_midheight_band_of_height_or_right_slope geo heightPos kPos qUpper wide
      yBounds (Or.inr shallow) left right apex disjoint
  by_cases covered : y≤11*H/20 ∨ x≤9*H/20
  · exact escape_in_extended_midheight_band geo heightPos kPos qUpper wide yBounds
      (covered.imp id Or.inl) left right apex disjoint
  push Not at covered
  obtain ⟨yMin,xMin⟩ := covered
  have yPos : 0<y := by linarith only [heightPos,yBounds.1]
  have below : y<H := by linarith only [heightPos,yBounds.2]
  have yHigh : y/H≤(3/5:ℝ) := (div_le_iff₀ heightPos).mpr (by linarith only [yBounds.2])
  have xHigh : x/H≤(3/5:ℝ) := by
    have xLessY : x<y :=
      right.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right qUpper yPos.le)
    exact (div_le_div_of_nonneg_right xLessY.le heightPos.le).trans yHigh
  have xLow : (9/20:ℝ)≤x/H := (le_div_iff₀ heightPos).mpr (by linarith only [xMin])
  have yLow : (11/20:ℝ)≤y/H := (le_div_iff₀ heightPos).mpr (by linarith only [yMin])
  let F := normalizationFrame H heightPos
  have shortStart : (F.point (ms 1).startPoint).2≤(K/H)/10 := by
    rw [show F.point (ms 1).startPoint=
      (((ms 1).startPoint.1/H),((ms 1).startPoint.2/H)) from normalized_point H heightPos _]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((le_max_left _ _).trans short) heightPos.le
  have shortEnd : (F.point (ms 1).endPoint).2≤(K/H)/10 := by
    rw [show F.point (ms 1).endPoint=
      (((ms 1).endPoint.1/H),((ms 1).endPoint.2/H)) from normalized_point H heightPos _]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((le_max_right _ _).trans short) heightPos.le
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  apply open_fan_scaled_of_normalized_scene geo heightPos left right apex disjoint
  dsimp only
  intro mapped l r corner separate
  by_contra noFan
  have extension := (right_extension_in_upper_midheight_of_no_fan mapped kLower kUpper
    (le_of_not_ge shallow) qUpper wide ((le_div_iff₀ heightPos).mpr farHigh)
    xLow xHigh yLow yHigh l r corner separate noFan).1
  exact extension.not_ge (max_le shortStart shortEnd)

#print axioms escape_in_midheight_band_of_short_right

end OMA.S_mo_286155.FixedApex
