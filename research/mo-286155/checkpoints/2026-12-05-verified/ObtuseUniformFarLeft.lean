import ObtuseFarRightReturn
import ProjectedApexBox
import ObtuseShallowerMidheight

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg MirrorClearPath MirrorEndpointPerturbation AdaptiveApex
open ObtuseDirectTipAim ObtuseApexEscapeFan ObtuseNearApexEscape ReflectingCornerEscapeFan
open ObtuseFarGapReturn MirrorSlopeArithmetic
open MirrorAffineBounds (Box)

private def sourceBox : Box := ⟨9/20,3/5,11/20,3/5⟩
private def nearBoundary : LeftProjection := ⟨-7/5,0⟩

set_option maxHeartbeats 0 in
private theorem left_strip :
    affineProjectionCheck sourceBox nearBoundary 1 ⟨-(13721/8192),-(12083/8192)⟩ 1 false=true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem right_strip :
    affineProjectionCheck sourceBox nearBoundary 1 ⟨-(7/4),-(13721/8192)⟩ 1 false=true := by
  decide +kernel

private theorem left_gap_of_no_fan {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLower : 59/40≤k) (kUpper : k≤7/4)
    (qUpper : q≤1) (wide : 1≤k*q)
    (within : sourceBox.contains x y) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) : (-7/5:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
  by_contra! reaches
  have lo : 0<k := (by norm_num : (0:ℝ)<59/40).trans_le kLower
  have yPos : 0<y := (by norm_num [sourceBox] : 0<(sourceBox.ymin:ℝ)).trans_le within.2.2.1
  have below : y<1 := within.2.2.2.trans_lt (by norm_num [sourceBox])
  have lowEdge : ¬EscapeFan ms (x,y) →
      min (ms 2).startPoint.1 (ms 2).endPoint.1<nearBoundary.expr.eval (-k) := by
    intro _
    simpa [nearBoundary,LeftProjection.expr,Expr.eval] using reaches
  have inside : -k<nearBoundary.expr.eval (-k) := by
    norm_num [nearBoundary,LeftProjection.expr,Expr.eval]
    linarith only [kLower]
  have fan (r : Range) (tilt : r.holds (-k))
      (check : affineProjectionCheck sourceBox nearBoundary 1 r 1 false=true) : EscapeFan ms (x,y) :=
    box_fan_of_affine_projection_check_of_near_extent geo lo yPos below left right
      (by simpa using qUpper) wide apex disjoint tilt within (by norm_num [sourceBox]) lowEdge inside check
  by_cases lower : k≤(13721/8192:ℝ)
  · apply noFan (fan _ ?_ left_strip)
    constructor <;> push_cast <;> linarith only [lower,kLower]
  · apply noFan (fan _ ?_ right_strip)
    constructor <;> push_cast <;> linarith only [lt_of_not_ge lower,kUpper]

theorem left_shot_slope {m : Mirror} {k x y c : ℝ} (line : side m (-k) 0)
    (kLower : 59/40≤k) (kUpper : k≤7/4) (xLower : 9/20≤x) (xUpper : x≤3/5)
    (yLower : 11/20≤y) (yUpper : y≤3/5) (aimLow : 99/100≤c) (aimHigh : c≤1) :
    let w := reflected m ((-k)*c-x,c-y)
    0<w.2 ∧ 3*k/7 < -w.1/w.2 ∧ -w.1/w.2<(13/25)*k := by
  let A := k*c+x
  let B := c-y
  let den := 1+k*k
  let U := (k*k-1)*A+2*k*B
  let V := 2*k*A-(k*k-1)*B
  let w := reflected m ((-k)*c-x,c-y)
  change 0<w.2 ∧ 3*k/7 < -w.1/w.2 ∧ -w.1/w.2<(13/25)*k
  have kPos : 0<k := by linarith only [kLower]
  have bLower : c-3/5≤B := by dsimp [B]; linarith only [yUpper]
  have bPos : 0<B := by linarith only [aimLow,bLower]
  have aLarge : k*B<A := by
    dsimp [A,B]
    nlinarith only [xLower,mul_pos kPos (show 0<y by linarith only [yLower])]
  have positiveDen : 0<den := AcuteCapRates.denom_pos k
  obtain ⟨hor,ver⟩ := ObtuseDirectTipEscape.reflection_coordinates line ((-k)*c-x,c-y)
  change w.1*(1+(-k)*(-k))=((-k)*(-k)-1)*((-k)*c-x)+2*(-k)*(c-y) at hor
  change w.2*(1+(-k)*(-k))=2*(-k)*((-k)*c-x)+(1-(-k)*(-k))*(c-y) at ver
  have horizontal : w.1*den= -U := by dsimp [den,U,A,B]; nlinarith only [hor]
  have vertical : w.2*den=V := by dsimp [den,V,A,B]; nlinarith only [ver]
  have vPos : 0<V := by
    dsimp [V]
    nlinarith only [mul_lt_mul_of_pos_left aLarge (show 0<2*k by positivity),
      mul_pos positiveDen bPos]
  have up : 0<w.2 := pos_of_mul_pos_left (vertical.symm ▸ vPos) positiveDen.le
  have kSqUpper : k*k≤(7/4:ℝ)*(7/4) :=
    mul_le_mul kUpper kUpper kPos.le (by norm_num)
  have square : (59/40:ℝ)*(59/40)≤k*k :=
    mul_le_mul kLower kLower (by norm_num) kPos.le
  have weightedSquare := mul_le_mul_of_nonneg_right square kPos.le
  have aUpper : A≤k*c+3/5 := by dsimp [A]; linarith only [xUpper]
  have termA := mul_le_mul_of_nonpos_left aUpper
    (show k*k-7≤0 by linarith only [kSqUpper])
  have termB := mul_le_mul_of_nonneg_left bLower
    (show 0≤k*(11+3*(k*k)) by positivity)
  have polynomial : 0<(54/25)*k*k*k+(3/5)*k*k-(66/25)*k-21/5 :=
    by nlinarith only [weightedSquare,square,kLower]
  have lower : 0<7*U-3*k*V := by
    have equality : 7*U-3*k*V=(k*k-7)*A+k*(11+3*(k*k))*B := by dsimp [U,V]; ring
    rw [equality]
    have gain := mul_nonneg (show 0≤4*k*(1+k*k) by positivity) (sub_nonneg.mpr aimLow)
    nlinarith only [termA,termB,polynomial,gain]
  have upper : 0<13*k*V-25*U := by
    have equality : 13*k*V-25*U=(k*k+25)*A-k*(37+13*(k*k))*B := by dsimp [U,V]; ring
    rw [equality]
    have aLower : k*c+9/20≤A := by dsimp [A]; linarith only [xLower]
    have bUpper : B≤c-11/20 := by dsimp [B]; linarith only [yLower]
    have leftTerm := mul_le_mul_of_nonneg_left aLower (by positivity : 0≤k*k+25)
    have rightTerm := mul_le_mul_of_nonneg_left bUpper (by positivity : 0≤k*(37+13*(k*k)))
    have cubic := mul_le_mul_of_nonneg_right kSqUpper kPos.le
    have penalty := mul_nonneg (by positivity : 0≤12*k*(1+k*k)) (sub_nonneg.mpr aimHigh)
    have bound : 0< -(97/20)*k*k*k+(9/20)*k*k+(167/20)*k+45/4 := by
      nlinarith only [cubic,square,kUpper]
    nlinarith only [leftTerm,rightTerm,penalty,bound]
  have productLower : 0<((-w.1)*7-(3*k)*w.2)*den := by
    have equality : ((-w.1)*7-(3*k)*w.2)*den=7*U-3*k*V := by
      calc
        _ = -7*(w.1*den)-3*k*(w.2*den) := by ring
        _ = _ := by rw [horizontal,vertical]; ring
    rw [equality]
    exact lower
  have productUpper : 0<(13*k*w.2+25*w.1)*den := by
    have equality : (13*k*w.2+25*w.1)*den=13*k*V-25*U := by
      calc
        _ = 13*k*(w.2*den)+25*(w.1*den) := by ring
        _ = _ := by rw [vertical,horizontal]; ring
    rw [equality]
    exact upper
  refine ⟨up,(lt_div_iff₀ up).mpr ?_,(div_lt_iff₀ up).mpr ?_⟩
  · have sign := pos_of_mul_pos_left productLower positiveDen.le
    linarith only [sign]
  · have sign := pos_of_mul_pos_left productUpper positiveDen.le
    linarith only [sign]

/-- Every aim near the left near-corner in this parameter band has
the same three interior reflections in a layout without an escape
interval. Both forced landing locations obey uniform height bounds. -/
theorem far_left_route_in_upper_midheight_of_no_fan {ms : Fin 4 → Mirror} {k q K x y c : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLower : 59/40≤k) (kUpper : k≤7/4)
    (qUpper : q≤1) (wide : 1≤k*q) (farHigh : 5≤K)
    (xLower : 9/20≤x) (xUpper : x≤3/5) (yLower : 11/20≤y) (yUpper : y≤3/5)
    (aimLow : 99/100≤c) (aimBelow : c<1)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let start : Ray := ⟨(x,y),((-k)*c-x,c-y)⟩
    let w := reflected (ms 0) start.direction
    let farPoint : Point := ((-k)*c+(K-c)*(w.1/w.2),K)
    let a : Ray := ⟨farPoint,(w.1,-w.2)⟩
    farPoint∈(ms 3).reflectingSegment ∧ farPoint.1< -(3/7)*k*K ∧
      ∃ t, advance a.origin a.direction t∈(ms 0).reflectingSegment ∧
        (3/5)*K<(advance a.origin a.direction t).2 ∧
        ClearPrefix ms start [0,3,0] (afterHit a (ms 0) t) := by
  let w := reflected (ms 0) ((-k)*c-x,c-y)
  let ρ := -w.1/w.2
  have kPos : 0<k := by linarith only [kLower]
  have cPos : 0<c := (by norm_num : (0:ℝ)<99/100).trans_le aimLow
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have yPos : 0<y := by linarith only [yLower]
  have below : y<1 := by linarith only [yUpper]
  have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
  have within : sourceBox.contains x y := by
    simpa [sourceBox,Box.contains] using And.intro xLower (And.intro xUpper (And.intro yLower yUpper))
  have gap := left_gap_of_no_fan geo kLower kUpper qUpper wide within left right apex disjoint noFan
  obtain ⟨up,slopeLow,strongHigh⟩ : 0<w.2 ∧ 3*k/7<ρ ∧ ρ<(13/25)*k :=
    left_shot_slope geo.left kLower kUpper xLower xUpper yLower yUpper aimLow aimBelow.le
  have slopeHigh : ρ<k := by linarith only [strongHigh,kPos]
  have ρPos : 0<ρ := (by positivity : (0:ℝ)<3*k/7).trans slopeLow
  have slope : w.1/w.2= -ρ := by simp [ρ,neg_div]
  have horizontal : w.1= -ρ*w.2 := (div_eq_iff up.ne').mp slope
  have steering : (-k)*w.2<w.1 ∧ w.1≤q*w.2 := by
    rw [horizontal]
    exact ⟨mul_lt_mul_of_pos_right (neg_lt_neg slopeHigh) up,
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ρPos) up).le.trans (mul_pos qPos up).le⟩
  have clearsNear : (-k)*c+(1-c)*(w.1/w.2)<min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    rw [slope]
    apply lt_of_lt_of_le _ gap
    have size := (mul_le_mul_of_nonneg_right kLower cPos.le).trans' 
      (mul_le_mul_of_nonneg_left aimLow (show (0:ℝ)≤59/40 by norm_num))
    nlinarith only [size,mul_nonneg (sub_nonneg.mpr aimBelow.le) ρPos.le]
  have axis : (-k)*c-x≠0 :=
    sub_ne_zero.mpr ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) cPos).trans
      (by linarith only [xLower])).ne
  obtain ⟨farInterior,insideL,insideR,path⟩ := far_contact_after_left_aim_of_no_fan (c := c)
    geo (neg_lt_zero.mpr kPos) qPos obtuse yPos below left right cPos
    aimBelow axis apex disjoint noFan up steering clearsNear
  let a : Ray := ⟨((-k)*c+(K-c)*(w.1/w.2),K),(w.1,-w.2)⟩
  have dropsLeft : a.origin.1+(K-1)*(a.direction.1/(-a.direction.2))<(-k)*1 := by
    change (-k)*c+(K-c)*(w.1/w.2)+(K-1)*(w.1/(-(-w.2)))<(-k)*1
    rw [neg_neg,slope]
    have margin : k*(1-c)<ρ := by
      have bound := mul_le_mul_of_nonneg_left (show 1-c≤1/100 by linarith only [aimLow]) kPos.le
      linarith only [bound,slopeLow,kPos]
    have spacing : 1<(K-c)+(K-1) := by linarith only [farHigh,aimBelow]
    nlinarith only [margin,mul_lt_mul_of_pos_right spacing ρPos]
  obtain ⟨t,first,_,interior,last⟩ := upper_left_landing_of_far_return_of_no_fan (r := a) geo
    (neg_lt_zero.mpr kPos) qPos obtuse yPos below left right apex disjoint noFan axis path rfl
    insideL insideR (neg_lt_zero.mpr up) dropsLeft
  let Z := (advance a.origin a.direction t).2
  have height : Z=K-t*w.2 := by dsimp [Z,advance,a]; ring
  have atLeft := side_at_closed_point geo.left first.1.2.1
  change (-k)*c+(K-c)*(w.1/w.2)+t*w.1-(-k)*Z=0 at atLeft
  rw [slope,horizontal] at atLeft
  have balance : (k+ρ)*Z=2*ρ*K+(k-ρ)*c := by
    nlinarith only [atLeft,congrArg (fun z : ℝ => ρ*z) height]
  have kFar : 0<K := by linarith only [farHigh]
  have exceeds := mul_lt_mul_of_pos_right (show (3/5)*(k+ρ)<2*ρ by linarith only [slopeLow]) kFar
  have positive : 0≤(k-ρ)*c :=
    mul_nonneg (sub_nonneg.mpr slopeHigh.le) cPos.le
  have high : (3/5)*K<Z := by
    apply lt_of_mul_lt_mul_right _ (add_nonneg kPos.le ρPos.le)
    nlinarith only [exceeds,balance,positive]
  have farLeft : (-k)*c+(K-c)*(w.1/w.2)< -(3/7)*k*K := by
    rw [slope]
    nlinarith only [positive,mul_lt_mul_of_pos_right slopeLow kFar]
  exact ⟨farInterior,farLeft,t,interior,high,last⟩


/-- For the remaining upper-right part of the midheight band, the
left–far–left excursion gives a uniform lower bound on the left tilt. -/
theorem left_extension_in_upper_midheight_of_no_fan {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLower : 59/40≤k) (kUpper : k≤7/4)
    (qUpper : q≤1) (wide : 1≤k*q) (farHigh : 5≤K)
    (xLower : 9/20≤x) (xUpper : x≤3/5) (yLower : 11/20≤y) (yUpper : y≤3/5)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    (3/5)*K<max (ms 0).startPoint.2 (ms 0).endPoint.2 := by
  obtain ⟨_,_,t,interior,high,_⟩ :=
    far_left_route_in_upper_midheight_of_no_fan (c := (99/100:ℝ)) geo kLower kUpper qUpper wide
      farHigh xLower xUpper yLower yUpper (by norm_num) (by norm_num) left right apex disjoint noFan
  exact high.trans_le (height_range (MirrorSeparation.reflecting_closed interior)).2

#print axioms left_extension_in_upper_midheight_of_no_fan


/-- The full midheight band admits open escape if the left mirror
ends too low or the far mirror begins too far to the right. -/
theorem escape_in_midheight_band_of_left_or_far_extent
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (extent : max (ms 0).startPoint.2 (ms 0).endPoint.2≤(3/5)*K ∨
      -(3/7)*k*K≤min (ms 3).startPoint.1 (ms 3).endPoint.1) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  by_cases nearbyFar : K≤5*H
  · exact escape_in_midheight_band_of_height_or_right_slope geo heightPos kPos qUpper wide
      yBounds (Or.inl nearbyFar) left right apex disjoint
  by_cases known : y≤11*H/20 ∨ x≤9*H/20 ∨ k≤59/40 ∨ 7/4≤k
  · exact escape_in_extended_midheight_band geo heightPos kPos qUpper wide yBounds known
      left right apex disjoint
  push Not at known
  obtain ⟨yMin,xMin,kMin,kMax⟩ := known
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
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  apply open_fan_scaled_of_normalized_scene geo heightPos left right apex disjoint
  dsimp only
  intro mapped l r corner separate
  by_contra noFan
  obtain ⟨farHit,farLeft,t,leftHit,high,_⟩ :=
    far_left_route_in_upper_midheight_of_no_fan (c := (99/100:ℝ)) mapped kMin.le kMax.le
      qUpper wide ((le_div_iff₀ heightPos).mpr (le_of_not_ge nearbyFar))
      xLow xHigh yLow yHigh (by norm_num) (by norm_num) l r corner separate noFan
  rcases extent with short | farRight
  · have shortStart : (F.point (ms 0).startPoint).2≤(3/5)*(K/H) := by
      rw [show F.point (ms 0).startPoint=(((ms 0).startPoint.1/H),((ms 0).startPoint.2/H))
        from normalized_point H heightPos _]
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right ((le_max_left _ _).trans short) heightPos.le
    have shortEnd : (F.point (ms 0).endPoint).2≤(3/5)*(K/H) := by
      rw [show F.point (ms 0).endPoint=(((ms 0).endPoint.1/H),((ms 0).endPoint.2/H))
        from normalized_point H heightPos _]
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right ((le_max_right _ _).trans short) heightPos.le
    have leftHeight := (height_range (MirrorSeparation.reflecting_closed leftHit)).2
    exact high.not_ge (leftHeight.trans (max_le shortStart shortEnd))
  · have scaledStart : -(3/7)*k*(K/H)≤(F.point (ms 3).startPoint).1 := by
      rw [show F.point (ms 3).startPoint=(((ms 3).startPoint.1/H),((ms 3).startPoint.2/H))
        from normalized_point H heightPos _,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (farRight.trans (min_le_left _ _)) heightPos.le
    have scaledEnd : -(3/7)*k*(K/H)≤(F.point (ms 3).endPoint).1 := by
      rw [show F.point (ms 3).endPoint=(((ms 3).endPoint.1/H),((ms 3).endPoint.2/H))
        from normalized_point H heightPos _,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (farRight.trans (min_le_right _ _)) heightPos.le
    have range := (ObtuseCornerReduction.horizontal_closed mapped.far _).mp
      (MirrorSeparation.reflecting_closed farHit)
    exact farLeft.not_ge ((le_min scaledStart scaledEnd).trans range.1)

/-- Throughout the full midheight band, a left mirror ending at
or below three fifths of the far height permits open escape. -/
theorem escape_in_midheight_band_of_short_left
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (yBounds : y∈Set.Icc (2*H/5) (3*H/5))
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (short : max (ms 0).startPoint.2 (ms 0).endPoint.2≤(3/5)*K) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧
        Escapes ms ⟨(x,y),(h,h*v)⟩) :=
  escape_in_midheight_band_of_left_or_far_extent geo heightPos kPos qUpper wide yBounds
    left right apex disjoint (Or.inl short)

#print axioms far_left_route_in_upper_midheight_of_no_fan
#print axioms escape_in_midheight_band_of_left_or_far_extent

#print axioms escape_in_midheight_band_of_short_left

end OMA.S_mo_286155.FixedApex
