import MirrorPolynomialRayCheck
import ObtuseApexReboundFloor
import ObtuseAdaptiveApexScaled

namespace OMA.S_mo_286155.ObtuseUnfoldedApexReturn

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions
open ObtuseApexEscapeFan ObtuseDirectTipAim ObtuseDirectTipEscape ReflectingBranchCertificate
open AdaptiveApex ReflectingCornerEscapeFan ObtuseNearApexEscape ObtuseReflectingFanCapReturn

private noncomputable def launch (k K x y : ℝ) : Point :=
  (-4*k*K-(1+k*k)*x,2*K*(1-k*k)-(1+k*k)*y)

private noncomputable def rise (k K x y : ℝ) : Point :=
  ((1-k*k)*x+2*k*y,2*K*(1+k*k)+2*k*x-(1-k*k)*y)

/-- The first crossing of the near supporting line when the unfolded
launch has positive vertical velocity. -/
noncomputable def firstIntercept (k K x y : ℝ) : ℝ :=
  x+(1-y)*(launch k K x y).1/(launch k K x y).2

/-- The crossing at height 1 on the descending line aimed at the apex. -/
noncomputable def returnIntercept (k K x y : ℝ) : ℝ :=
  -((rise k K x y).1/(rise k K x y).2)

private theorem launch_reflected {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (x y : ℝ) :
    reflected (ms 0) (launch k K x y)=rise k K x y := by
  obtain ⟨first,second⟩ := reflection_coordinates geo.left (launch k K x y)
  have den : 1+(-k)*(-k)≠0 := (AcuteCapRates.denom_pos (-k)).ne'
  apply Prod.ext
  · apply mul_right_cancel₀ den
    rw [first]
    dsimp [launch,rise]
    ring
  · apply mul_right_cancel₀ den
    rw [second]
    dsimp [launch,rise]
    ring

private theorem rise_aims_at_virtual_apex {ms : Fin 4 → Mirror}
    {k q K x y t : ℝ} (geo : Layout ms (-k) q 1 K)
    (hit : ClosedContact ⟨(x,y),launch k K x y⟩ (ms 0) t) :
    let z := advance (x,y) (launch k K x y) t
    (rise k K x y).2*z.1=(rise k K x y).1*(z.2-2*K) := by
  have on := side_at_closed_point geo.left hit.2.1
  let z := advance (x,y) (launch k K x y) t
  have line : z.1= -(k*z.2) := by
    change z.1-(-k)*z.2=0 at on
    linarith only [on]
  change (rise k K x y).2*z.1=(rise k K x y).1*(z.2-2*K)
  have reduction :
      (rise k K x y).2*z.1-(rise k K x y).1*(z.2-2*K) =
        2*(2*K+k*x-y)*(z.1+k*z.2) := by
    dsimp [z,advance,launch,rise]
    ring
  rw [line] at reduction
  simp only [neg_add_cancel,mul_zero] at reduction
  rw [line]
  exact sub_eq_zero.mp reduction

private theorem tilt_hit_eq {m : Mirror} {k t : ℝ} {r : Ray}
    (line : side m k 0) (hit : ClosedContact r m t) :
    sideValue k r.origin+t*sideValue k r.direction=0 := by
  rw [←sideValue_advance]
  exact side_at_closed_point line hit.2.1

private theorem tilt_line_has_no_transverse_contact {m : Mirror} {k : ℝ} {r : Ray}
    (line : side m k 0) (origin : sideValue k r.origin=0) {t : ℝ}
    (hit : ClosedContact r m t) : False := by
  have eq := tilt_hit_eq line hit
  rw [origin,zero_add] at eq
  have rate := (mul_eq_zero.mp eq).resolve_left hit.1.ne'
  obtain ⟨start,finish⟩ := line
  apply hit.2.2
  dsimp [Mirror.sideRate,Mirror.tangent]
  rw [start,finish]
  change r.direction.1-k*r.direction.2=0 at rate
  calc
    _ = (r.direction.1-k*r.direction.2)*(m.endPoint.2-m.startPoint.2) := by ring
    _ = 0 := by rw [rate,zero_mul]

private theorem exits_from_far_left {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (qPos : 0<q)
    {X U W : ℝ} (outer : X< -k*K) (west : U<0) (up : 0<W)
    (faster : U+q*W<0) (nearLo : -k≤min (ms 2).startPoint.1 (ms 2).endPoint.1) :
    EscapesWithReflectingTips ms ⟨(X,K),(U,-W)⟩ := by
  let r : Ray := ⟨(X,K),(U,-W)⟩
  have moving : r.direction≠(0,0) := fun zero => west.ne (congrArg Prod.fst zero)
  have kHeight : 0<K := zero_lt_one.trans geo.heights
  have leftBound : X<0 := outer.trans (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) kHeight)
  refine ⟨[],r,.nil _,moving,?_⟩
  intro i t hit
  have positive := hit.1
  rcases index_values i with rfl|rfl|rfl|rfl
  · have eq := tilt_hit_eq geo.left hit
    have start : sideValue (-k) r.origin<0 := sub_neg.mpr outer
    have rate : sideValue (-k) r.direction<0 := by
      dsimp [r,sideValue]
      nlinarith only [west,mul_pos kPos up]
    linarith only [eq,start,mul_neg_of_pos_of_neg positive rate]
  · have eq := tilt_hit_eq geo.right hit
    have start : sideValue q r.origin<0 := sub_neg.mpr (leftBound.trans (mul_pos qPos kHeight))
    have rate : sideValue q r.direction<0 := by
      dsimp [r,sideValue]
      linarith only [faster]
    linarith only [eq,start,mul_neg_of_pos_of_neg positive rate]
  · let z := advance r.origin r.direction t
    have level : z.2=1 := level_at_closed_point geo.near hit.2.1
    have member : (z.1,1)∈(ms 2).closedSegment := by rw [←level]; exact hit.2.1
    have bound := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp member).1
    change _≤X+t*U at bound
    have outerNear : X< -k := outer.trans
      (by simpa only [mul_one] using mul_lt_mul_of_neg_left geo.heights (neg_neg_of_pos kPos))
    linarith only [bound,nearLo,outerNear,mul_neg_of_pos_of_neg positive west]
  · have eq := level_at_closed_point geo.far hit.2.1
    change K+t*(-W)=K at eq
    linarith only [eq,mul_neg_of_pos_of_neg positive (neg_neg_of_pos up)]

private theorem descent_to_apex_escapes {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (qPos : 0<q) (thin : 0<1-k*k)
    {X A B : ℝ} (aPos : 0<A) (bPos : 0<B) (steep : A<k*B)
    (aim : B*X+K*A=0)
    (nearLo : -(A/B)<min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightLo : 0<min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    EscapesWithReflectingTips ms ⟨(X,K),(A,-B)⟩ := by
  let r : Ray := ⟨(X,K),(A,-B)⟩
  apply escape_if_every_first_continuation_escapes
  · exact fun zero => aPos.ne' (congrArg Prod.fst zero)
  intro i t first
  let z := advance r.origin r.direction t
  have onAim : B*z.1+A*z.2=0 := by
    change B*(X+t*A)+A*(K+t*(-B))=0
    calc
      _ = B*X+K*A := by ring
      _ = 0 := aim
  have positive := first.1.1
  rcases index_values i with rfl|rfl|rfl|rfl
  · have line := side_at_closed_point geo.left first.1.2.1
    change z.1-(-k)*z.2=0 at line
    have vanish : (A-k*B)*z.2=0 := by
      nlinarith only [congrArg (fun c : ℝ => B*c) line,onAim]
    have yEq := (mul_eq_zero.mp vanish).resolve_left (sub_neg.mpr steep).ne
    have xEq : z.1=0 := by rw [yEq,mul_zero,sub_zero] at line; exact line
    have atApex : z=(0,0) := Prod.ext xEq yEq
    have reflectedDown : (reflected (ms 0) (A,-B)).2<0 := by
      obtain ⟨_,vertical⟩ := reflection_coordinates geo.left (A,-B)
      apply neg_of_mul_neg_left _ (AcuteCapRates.denom_pos (-k)).le
      rw [vertical]
      change 2*(-k)*A+(1-(-k)*(-k))*(-B)<0
      nlinarith only [mul_pos kPos aPos,mul_pos thin bPos]
    change EscapesWithReflectingTips ms ⟨z,reflected (ms 0) (A,-B)⟩
    rw [atApex]
    exact ReflectingApexDrift.escape_downward_from_apex geo one_pos
      (fun zero => reflectedDown.ne (congrArg Prod.snd zero)) reflectedDown.le
  · have line := side_at_closed_point geo.right first.1.2.1
    change z.1-q*z.2=0 at line
    have vanish : (A+q*B)*z.2=0 := by
      nlinarith only [congrArg (fun c : ℝ => B*c) line,onAim]
    have yEq := (mul_eq_zero.mp vanish).resolve_left (add_pos aPos (mul_pos qPos bPos)).ne'
    have bound := (height_range first.1.2.1).1
    change _≤z.2 at bound
    linarith only [bound,rightLo,yEq]
  · have level : z.2=1 := level_at_closed_point geo.near first.1.2.1
    have member : (z.1,1)∈(ms 2).closedSegment := by rw [←level]; exact first.1.2.1
    have bound := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp member).1
    rw [level,mul_one] at onAim
    have crossing : z.1= -(A/B) := by
      rw [←neg_div]
      apply (eq_div_iff bPos.ne').mpr
      nlinarith only [onAim]
    exact ((crossing ▸ nearLo).not_ge bound).elim
  · have eq := level_at_closed_point geo.far first.1.2.1
    change K+t*(-B)=K at eq
    linarith only [eq,mul_neg_of_pos_of_neg positive (neg_neg_of_pos bPos)]


private theorem rise_to_far_escapes {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (thin : 0<1-k*k) (order : k<q)
    {z : Point} {A B : ℝ} (aPos : 0<A) (up : 0<B) (steep : A<k*B)
    (higher : 0<z.2) (left : sideValue (-k) z=0)
    (aim : B*z.1=A*(z.2-2*K))
    (nearLo : -(A/B)<min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightLo : 0<min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    EscapesWithReflectingTips ms ⟨z,(A,B)⟩ := by
  let r : Ray := ⟨z,(A,B)⟩
  have qPos := kPos.trans order
  have alongRise (t : ℝ) :
      let w := advance r.origin r.direction t
      B*w.1=A*(w.2-2*K) := by
    change B*(z.1+t*A)=A*(z.2+t*B-2*K)
    nlinarith only [aim]
  apply escape_if_every_first_continuation_escapes
  · exact fun zero => up.ne' (congrArg Prod.snd zero)
  intro i t first
  have positive := first.1.1
  rcases index_values i with rfl|rfl|rfl|rfl
  · exact (tilt_line_has_no_transverse_contact geo.left left first.1).elim
  · have start : sideValue q z<0 := by
      dsimp [sideValue] at left ⊢
      nlinarith only [left,mul_pos kPos higher,mul_pos qPos higher]
    have rate : sideValue q (A,B)<0 := sub_neg.mpr
      (steep.trans (mul_lt_mul_of_pos_right order up))
    have eq := tilt_hit_eq geo.right first.1
    change sideValue q z+t*sideValue q (A,B)=0 at eq
    linarith only [eq,start,mul_neg_of_pos_of_neg positive rate]
  · let w := advance r.origin r.direction t
    have height : w.2=1 := level_at_closed_point geo.near first.1.2.1
    have member : (w.1,1)∈(ms 2).closedSegment := by rw [←height]; exact first.1.2.1
    have bound := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp member).1
    have stillAim : B*w.1=A*(w.2-2*K) := alongRise t
    rw [height] at stillAim
    have crossLt : w.1< -(A/B) := by
      rw [←neg_div]
      apply (lt_div_iff₀ up).mpr
      have slack := mul_pos aPos (sub_pos.mpr geo.heights)
      nlinarith only [stillAim,slack]
    exact ((crossLt.trans nearLo).not_ge bound).elim
  · let w := advance r.origin r.direction t
    have height : w.2=K := level_at_closed_point geo.far first.1.2.1
    have stillAim : B*w.1=A*(w.2-2*K) := alongRise t
    rw [height] at stillAim
    change EscapesWithReflectingTips ms ⟨w,reflected (ms 3) (A,B)⟩
    rw [reflected_base geo.far,show w=(w.1,K) from Prod.ext rfl height]
    exact descent_to_apex_escapes geo kPos qPos thin aPos up steep
      (by nlinarith only [stillAim]) nearLo rightLo

private theorem ascent_rates {k K x y : ℝ}
    (kPos : 0<k) (thin : 0<1-k*k) (wideLeft : 1≤3*k*k) (farHigh : 1<K)
    (xLo : 0≤x) (yLo : 0<y) (yHi : y<1) :
    0<(rise k K x y).1 ∧ 0<(rise k K x y).2 ∧ (rise k K x y).1<k*(rise k K x y).2 := by
  have A : 0<(rise k K x y).1 := by
    dsimp [rise]
    nlinarith only [mul_nonneg thin.le xLo,mul_pos kPos yLo]
  have ksq : 0≤k*k := mul_nonneg kPos.le kPos.le
  have D : 0<1+k*k := by linarith only [ksq]
  have matter : 0< (3*k*k-1)*x +
      k*((3*k*k-1)+2*(K-1)*(1+k*k)+(3-k*k)*(1-y)) := by
    have correction : 0≤3*k*k-1 := by linarith only [wideLeft]
    have two : 0<2*(K-1)*(1+k*k) :=
      mul_pos (mul_pos two_pos (sub_pos.mpr farHigh)) D
    have three : 0<(3-k*k)*(1-y) :=
      mul_pos (by linarith only [thin]) (sub_pos.mpr yHi)
    exact add_pos_of_nonneg_of_pos (mul_nonneg correction xLo)
      (mul_pos kPos (add_pos (add_pos_of_nonneg_of_pos correction two) three))
  have fast : (rise k K x y).1<k*(rise k K x y).2 := by
    dsimp [rise]
    nlinarith only [matter]
  exact ⟨A,pos_of_mul_pos_right (A.trans fast) kPos.le,fast⟩


private theorem launch_escapes_of_near_gap {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (thin : 0<1-k*k)
    (wideLeft : 1≤3*k*k) (order : k<q)
    {x y : ℝ}
    (fast : (launch k K x y).1+q*(launch k K x y).2<0)
    (xLo : 0≤x) (yLo : 0<y) (yHi : y<1) (xHi : x<q*y)
    (firstGap : 0<(launch k K x y).2 →
      firstIntercept k K x y<min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (returnGap : returnIntercept k K x y<min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightLo : 0<min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    EscapesWithReflectingTips ms ⟨(x,y),launch k K x y⟩ := by
  let r : Ray := ⟨(x,y),launch k K x y⟩
  let U := (launch k K x y).1
  let W := (launch k K x y).2
  have qPos := kPos.trans order
  have KPos : 0<K := zero_lt_one.trans geo.heights
  have D := AcuteCapRates.denom_pos k
  have west : U<0 := by
    dsimp [U,launch]
    nlinarith only [mul_pos kPos KPos,mul_nonneg D.le xLo]
  obtain ⟨aPos,bPos,steep⟩ := ascent_rates kPos thin wideLeft geo.heights xLo yLo yHi
  have leftOfReturn : -k<returnIntercept k K x y := by
    unfold returnIntercept
    have slope := (div_lt_iff₀ bPos).mpr steep
    linarith only [slope]
  apply escape_if_every_first_continuation_escapes
  · exact fun zero => west.ne (congrArg Prod.fst zero)
  intro i t first
  let z := advance r.origin r.direction t
  have positive := first.1.1
  rcases index_values i with rfl|rfl|rfl|rfl
  · have left := side_at_closed_point geo.left first.1.2.1
    have elapsed : 0<1-t*(1+k*k) := by
      change x+t*U-(-k)*(y+t*W)=0 at left
      have fact : (1-t*(1+k*k))*(x+k*y)=t*(2*k*K*(1+k*k)) := by
        dsimp [U,W,launch] at left
        nlinarith only [left]
      have prod := mul_pos positive (mul_pos (mul_pos (mul_pos two_pos kPos) KPos) D)
      rw [←fact] at prod
      exact pos_of_mul_pos_left prod (add_nonneg xLo (mul_pos kPos yLo).le)
    have higher : 0<z.2 := by
      have terms := add_pos (mul_pos elapsed yLo)
        (mul_pos positive (mul_pos (mul_pos two_pos KPos) thin))
      change 0<y+t*W
      dsimp [W,launch]
      nlinarith only [terms]
    change EscapesWithReflectingTips ms ⟨z,reflected (ms 0) (launch k K x y)⟩
    rw [launch_reflected geo,←Prod.eta (rise k K x y)]
    exact rise_to_far_escapes geo kPos thin order aPos bPos steep higher left
      (rise_aims_at_virtual_apex geo first.1) returnGap rightLo
  · have on := side_at_closed_point geo.right first.1.2.1
    change z.1-q*z.2=0 at on
    by_cases before : t*(1+k*k)≤1
    · have stay : (1-t*(1+k*k))*(x-q*y)≤0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr before) (sub_neg.mpr xHi).le
      have slope : -4*k*K-2*q*K*(1-k*k)<0 := by
        nlinarith only [mul_pos kPos KPos,mul_pos (mul_pos qPos KPos) thin]
      have through := mul_neg_of_pos_of_neg positive slope
      change x+t*U-q*(y+t*W)=0 at on
      dsimp [U,W,launch] at on
      nlinarith only [stay,through,on]
    · have low : z.1<0 := by
        have westward := mul_pos positive (mul_pos kPos KPos)
        have weight := mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_of_not_ge before)) xLo
        change x+t*U<0
        dsimp [U,launch]
        nlinarith only [westward,weight]
      have yBound := (height_range first.1.2.1).1
      change _≤z.2 at yBound
      have rightward := mul_pos qPos (rightLo.trans_le yBound)
      linarith only [on,low,rightward]
  · have level : z.2=1 := level_at_closed_point geo.near first.1.2.1
    have member : (z.1,1)∈(ms 2).closedSegment := by rw [←level]; exact first.1.2.1
    have bound := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp member).1
    have time : t*W=1-y := by
      change y+t*W=1 at level
      linarith only [level]
    have wPos : 0<W := pos_of_mul_pos_right
      (time.symm ▸ sub_pos.mpr yHi) positive.le
    have tEq := (eq_div_iff wPos.ne').mpr time
    have crossing : z.1=firstIntercept k K x y := by
      change x+t*U=_
      rw [tEq]
      unfold firstIntercept
      change x+((1-y)/W)*U=x+(1-y)*U/W
      ring
    rw [crossing] at bound
    exact ((firstGap wPos).not_ge bound).elim
  · have level : z.2=K := level_at_closed_point geo.far first.1.2.1
    have time : t*W=K-y := by
      change y+t*W=K at level
      linarith only [level]
    have crossing : W*(z.1+k*K)=K*((rise k K x y).1-k*(rise k K x y).2) := by
      calc
        _ = W*(x+k*K)+(t*W)*U := by
          change W*(x+t*U+k*K)=_
          ring
        _ = _ := by
          rw [time]
          dsimp [W,U,launch,rise]
          ring
    have wPos : 0<t*W := by
      rw [time]
      exact sub_pos.mpr (yHi.trans geo.heights)
    have up : 0<W := pos_of_mul_pos_right wPos positive.le
    have outside : z.1< -k*K := by
      have gap := mul_neg_of_pos_of_neg (zero_lt_one.trans geo.heights) (sub_neg.mpr steep)
      have negative : z.1+k*K<0 := neg_of_mul_neg_right (crossing.symm ▸ gap) up.le
      linarith only [negative]
    change EscapesWithReflectingTips ms ⟨z,reflected (ms 3) (launch k K x y)⟩
    rw [←Prod.eta (launch k K x y),reflected_base geo.far,
      show z=(z.1,K) from Prod.ext rfl level]
    exact exits_from_far_left geo kPos qPos outside west up fast (leftOfReturn.trans returnGap).le

private theorem first_intercept_lt {k q K x y : ℝ}
    (fast : (launch k K x y).1+q*(launch k K x y).2<0)
    (up : 0<(launch k K x y).2) (yHi : y<1) :
    firstIntercept k K x y<x-q*(1-y) := by
  unfold firstIntercept
  have ratio : (launch k K x y).1/(launch k K x y).2< -q := by
    apply (div_lt_iff₀ up).mpr
    linarith only [fast]
  have along := mul_lt_mul_of_pos_left ratio (sub_pos.mpr yHi)
  rw [mul_div_assoc] 
  linarith only [along]

private theorem no_fan_of_no_escape {ms : Fin 4 → Mirror} {x y : ℝ}
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ¬EscapeFan ms (x,y) := by
  rintro ⟨a,b,δ,δPos,independent,fan⟩
  let e := δ/2
  have moving : advance a b e≠(0,0) := by
    intro zero
    have vx := congrArg Prod.fst zero
    have vy := congrArg Prod.snd zero
    change a.1*b.2-a.2*b.1≠0 at independent
    apply independent
    change a.1+e*b.1=0 at vx
    change a.2+e*b.2=0 at vy
    nlinarith only [congrArg (fun z : ℝ => z*b.2) vx,congrArg (fun z : ℝ => z*b.1) vy]
  exact trapped ⟨_,moving,fan e ⟨half_pos δPos,half_lt_self δPos⟩⟩

/-- For the normalized near height 1, the unfolded apex construction
works for a range of both tilted slopes and far heights. Sources on
the direct apex side use the direct shot. The remaining sources use
a launch aimed at the apex unfolded through the left and far supports. -/
theorem escape_in_unfolded_apex_region
    {ms : Fin 4 → Mirror} {k q K x y : ℝ} (geo : Layout ms (-k) q 1 K)
    (kPos : 0<k) (kLt : k<1) (wideLeft : 1≤3*k*k) (wide : 1≤k*q)
    (fast : 2*K*(q*(1-k*k)-2*k)<(1+k*k)*(x+q*y))
    (yLo : 0<y) (yHi : y<1) (left : (-k)*y<x) (right : x<q*y)
    (cutoff : x≤ObtuseDirectApexRegion.sourceCutoff k q*(2-y))
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have thin : 0<1-k*k := by
    have sq : k*k<k := by simpa using mul_lt_mul_of_pos_right kLt kPos
    linarith only [sq,kLt]
  have qAbove : 1<q := by
    by_contra! low
    have small : k*q≤k := by simpa using mul_le_mul_of_nonneg_left low kPos.le
    linarith only [wide,small,kLt]
  have qPos := zero_lt_one.trans qAbove
  by_cases cut : x≤ObtuseDirectApexRegion.sourceCutoff k q*y
  · exact ⟨(-x,-y),fun zero => (neg_neg_of_pos yLo).ne (congrArg Prod.snd zero),
      ObtuseDirectApexRegion.escape_of_cutoff geo kPos qPos one_pos wide
        yLo yHi left right apex cut⟩
  have cPos : 0<ObtuseDirectApexRegion.sourceCutoff k q := by
    unfold ObtuseDirectApexRegion.sourceCutoff
    apply div_pos
    · nlinarith only [kPos,mul_pos qPos thin]
    · nlinarith only [wide,sq_nonneg k]
  have xLo := (mul_pos cPos yLo).le.trans (lt_of_not_ge cut).le
  by_contra trapped
  have noFan := no_fan_of_no_escape trapped
  have rightLo := ObtuseNearApexEscape.right_tip_above_apex_of_no_fan geo
    (neg_neg_of_pos kPos) qPos yLo yHi left right apex (disjoint 0 1 (by decide)) noFan
  have floor := FixedApex.near_left_tip_right_of_apex_rebound_of_no_fan geo
    kPos qPos wide xLo yLo yHi left right apex (by simpa only [mul_one] using cutoff) disjoint noFan
  simp only [mul_one,one_mul] at floor
  have west : (launch k K x y).1<0 := by
    dsimp [launch]
    nlinarith only [mul_pos kPos (zero_lt_one.trans geo.heights),
      mul_nonneg (AcuteCapRates.denom_pos k).le xLo]
  have outward : (launch k K x y).1+q*(launch k K x y).2<0 := by
    dsimp [launch]
    nlinarith only [fast]
  refine trapped ⟨launch k K x y,fun zero => west.ne (congrArg Prod.fst zero),
    launch_escapes_of_near_gap geo kPos thin wideLeft (kLt.trans qAbove)
      outward xLo yLo yHi right (fun up => ?_) ?_ rightLo⟩
  · have room : 0<2-y := by linarith only [yHi]
    have space : x<q*(2-y) := right.trans
      (mul_lt_mul_of_pos_left (by linarith only [yHi]) qPos)
    have before : x-q*(1-y)<x/(2-y) := by
      apply (lt_div_iff₀ room).mpr
      nlinarith only [mul_pos (sub_pos.mpr yHi) (sub_pos.mpr space)]
    exact ((first_intercept_lt outward up yHi).trans before).trans floor
  · obtain ⟨aPos,bPos,_⟩ := ascent_rates kPos thin wideLeft geo.heights xLo yLo yHi
    have below : returnIntercept k K x y<0 := neg_neg_of_pos (div_pos aPos bPos)
    exact below.trans_le ((div_nonneg xLo (by linarith only [yHi])).trans floor.le)

/-- A rectangle of left and right slopes works for every far height
above the near mirror. The source cutoff uses the actual slopes. -/
theorem escape_for_slope_band
    {ms : Fin 4 → Mirror} {k q K x y : ℝ} (geo : Layout ms (-k) q 1 K)
    (kLo : 3/5≤k) (kHi : k<1) (qLo : 5/3≤q) (qHi : q≤15/8)
    (yLo : 0<y) (yHi : y<1) (left : (-k)*y<x) (right : x<q*y)
    (cutoff : x≤ObtuseDirectApexRegion.sourceCutoff k q*(2-y))
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := (by norm_num : (0:ℝ)<3/5).trans_le kLo
  have qPos : 0<q := (by norm_num : (0:ℝ)<5/3).trans_le qLo
  have ksq := mul_le_mul kLo kLo (by norm_num : (0:ℝ)≤3/5) kPos.le
  have kq := mul_le_mul kLo qLo (by norm_num : (0:ℝ)≤5/3) kPos.le
  apply escape_in_unfolded_apex_region geo kPos kHi _ _ _ yLo yHi left right cutoff apex disjoint
  · nlinarith only [ksq]
  · norm_num at kq
    exact kq
  · have qCap : q*(1-k*k)-2*k≤0 := by
      have product := mul_le_mul_of_nonneg_left
        (show 1-k*k≤(16/25:ℝ) by linarith only [ksq]) qPos.le
      linarith only [product,qHi,kLo]
    have low := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg two_pos.le (zero_lt_one.trans geo.heights).le) qCap
    have above : 0<x+q*y := by
      have order : k<q := kHi.trans (by linarith only [qLo])
      have span := mul_pos (sub_pos.mpr order) yLo
      nlinarith only [left,span,mul_pos kPos yLo]
    exact low.trans_lt (mul_pos (AcuteCapRates.denom_pos k) above)

#print axioms escape_in_unfolded_apex_region
#print axioms escape_for_slope_band


/-- At the original tilted slopes, every strictly interior source up
to height 1144/1167 escapes for every far height above the near mirror. -/
theorem escape_for_original_slopes
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yLo : 0<y) (yHi : y≤1144/1167)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    yLo (by linarith only [yHi]) left right _ apex disjoint
  norm_num [ObtuseDirectApexRegion.sourceCutoff]
  linarith only [yHi,right]

#print axioms escape_for_original_slopes


private theorem layout_at_scale {ms : Fin 4 → Mirror} {p q H K d : ℝ}
    (geo : Layout ms p q H K) (dPos : 0<d) :
    Layout (fun i => (normalizationFrame d dPos).mirror (ms i)) p q (H/d) (K/d) := by
  let frame := normalizationFrame d dPos
  have point (z : Point) : frame.point z=(z.1/d,z.2/d) := normalized_point d dPos z
  have tilt {m : Mirror} {s : ℝ} (line : side m s 0) : side (frame.mirror m) s 0 := by
    change (frame.point m.startPoint).1=s*(frame.point m.startPoint).2+0 ∧
      (frame.point m.endPoint).1=s*(frame.point m.endPoint).2+0
    rw [point,point]
    constructor
    · dsimp only
      rw [line.1,add_zero,add_zero,mul_div_assoc]
    · dsimp only
      rw [line.2,add_zero,add_zero,mul_div_assoc]
  have flat {m : Mirror} {a : ℝ} (line : base m a) : base (frame.mirror m) (a/d) := by
    change (frame.point m.startPoint).2=a/d ∧ (frame.point m.endPoint).2=a/d
    rw [point,point]
    exact ⟨congrArg (fun c : ℝ => c/d) line.1,congrArg (fun c : ℝ => c/d) line.2⟩
  exact ⟨tilt geo.left,tilt geo.right,flat geo.near,flat geo.far,
    div_lt_div_of_pos_right geo.heights dPos⟩

private theorem escape_from_scaled_source {ms : Fin 4 → Mirror} {d x y : ℝ}
    (dPos : 0<d) (h : ∃ w : Point, w≠(0,0) ∧
      EscapesWithReflectingTips (fun i => (normalizationFrame d dPos).mirror (ms i))
        ⟨(x/d,y/d),w⟩) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let frame := normalizationFrame d dPos
  obtain ⟨w,moving,escapes⟩ := h
  obtain ⟨v,velocity⟩ := MirrorFrame.vector_surj frame w
  refine ⟨v,(MirrorFrame.vector_ne_zero_iff frame v).mp (by rwa [velocity]),?_⟩
  apply (MirrorTipFrame.map_tip_escape_iff frame ms ⟨(x,y),v⟩).mp
  have mappedRay : frame.ray ⟨(x,y),v⟩=(⟨(x/d,y/d),w⟩ : Ray) := by
    change (⟨frame.point (x,y),frame.vector v⟩ : Ray)=_
    rw [velocity,normalized_point]
  rwa [mappedRay]

private theorem escape_via_normalized_layout
    {ms : Fin 4 → Mirror} {p q H K x y : ℝ} (geo : Layout ms p q H K)
    (hPos : 0<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (normalized : ∀ {scene : Fin 4 → Mirror}, Layout scene p q 1 (K/H) →
      p*(y/H)<x/H → x/H<q*(y/H) →
      ((0,0)∈(ms 0).closedSegment → (0,0)∈(scene 0).closedSegment) →
      (∀ i j, i≠j → Disjoint (scene i).closedSegment (scene j).closedSegment) →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips scene ⟨(x/H,y/H),v⟩) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let frame := normalizationFrame H hPos
  let scene (i : Fin 4) := frame.mirror (ms i)
  have point (z : Point) : frame.point z=(z.1/H,z.2/H) := normalized_point H hPos z
  have mapped : Layout scene p q 1 (K/H) := by
    simpa [scene,frame,hPos.ne'] using layout_at_scale geo hPos
  have corner (apex : (0,0)∈(ms 0).closedSegment) : (0,0)∈(scene 0).closedSegment := by
    have transports := (MirrorFrame.map_closedSegment frame ((0,0):Point) (ms 0)).mpr apex
    simpa [point] using transports
  have apart (i j : Fin 4) (distinct : i≠j) : Disjoint (scene i).closedSegment (scene j).closedSegment :=
    (MirrorFrame.map_disjoint frame (ms i) (ms j)).mpr (disjoint i j distinct)
  have leftMapped : p*(y/H)<x/H := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right left hPos
  have rightMapped : x/H<q*(y/H) := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right right hPos
  exact escape_from_scaled_source hPos (normalized mapped leftMapped rightMapped corner apart)

/-- The slope-band escape theorem in the original length units. -/
theorem escape_for_slope_band_scaled
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (hPos : 0<H) (kLo : 3/5≤k) (kHi : k<1) (qLo : 5/3≤q) (qHi : q≤15/8)
    (yLo : 0<y) (yHi : y<H) (left : (-k)*y<x) (right : x<q*y)
    (cutoff : x≤ObtuseDirectApexRegion.sourceCutoff k q*(2*H-y))
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped leftMapped rightMapped corner apart
  have cutoffMapped : x/H≤ObtuseDirectApexRegion.sourceCutoff k q*(2-y/H) := by
    have scale : (2*H-y)/H=2-y/H := by
      field_simp [hPos.ne']
    rw [←scale,←mul_div_assoc]
    exact div_le_div_of_nonneg_right cutoff hPos.le
  exact escape_for_slope_band mapped kLo kHi qLo qHi
    (div_pos yLo hPos) ((div_lt_one hPos).mpr yHi) leftMapped rightMapped cutoffMapped (corner apex) apart

#print axioms escape_for_slope_band_scaled


/-- The rightmost near crossing that can prevent the unfolded ray
from escaping. For a horizontal or descending launch, the near mirror
can intervene only after a tilted reflection. -/
noncomputable def cornerIntercept (k K x y : ℝ) : ℝ :=
  if 0<(launch k K x y).2 then max (firstIntercept k K x y) (returnIntercept k K x y)
  else returnIntercept k K x y

/-- In the source corner outside the apex cutoff, the near mirror must
contain the critical crossing and the opposing mirror must reach the
explicit height required to interrupt a second escape direction. -/
theorem corner_constraints_of_no_escape
    {ms : Fin 4 → Mirror} {k q K x y : ℝ} (geo : Layout ms (-k) q 1 K)
    (kPos : 0<k) (kLt : k<1) (wideLeft : 1≤3*k*k) (wide : 1≤k*q)
    (fast : 2*K*(q*(1-k*k)-2*k)<(1+k*k)*(x+q*y))
    (yLo : 0<y) (yHi : y<1) (right : x<q*y)
    (corner : ObtuseDirectApexRegion.sourceCutoff k q*(2-y)<x)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    let c := ObtuseDirectApexRegion.sourceCutoff k q
    (cornerIntercept k K x y,1)∈(ms 2).closedSegment ∧
      min (ms 1).startPoint.2 (ms 1).endPoint.2≤(x-c*(2-y))/(q-c) := by
  have thin : 0<1-k*k := by
    have sq : k*k<k := by simpa using mul_lt_mul_of_pos_right kLt kPos
    linarith only [sq,kLt]
  have qAbove : 1<q := by
    by_contra! low
    have small : k*q≤k := by simpa using mul_le_mul_of_nonneg_left low kPos.le
    linarith only [wide,small,kLt]
  have qPos := zero_lt_one.trans qAbove
  let c := ObtuseDirectApexRegion.sourceCutoff k q
  have cPos : 0<c := by
    unfold c ObtuseDirectApexRegion.sourceCutoff
    apply div_pos
    · nlinarith only [kPos,mul_pos qPos thin]
    · nlinarith only [wide,sq_nonneg k]
  have room : 0<2-y := by linarith only [yHi]
  have xPos := (mul_pos cPos room).trans corner
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) yLo).trans xPos
  have cLt : c<q := by
    have span := mul_pos cPos (sub_pos.mpr yHi)
    have rhs : q*y<q := by simpa using mul_lt_mul_of_pos_left yHi qPos
    change c*(2-y)<x at corner
    nlinarith only [span,corner,right,rhs]
  have noFan := no_fan_of_no_escape trapped
  have rightLo := ObtuseNearApexEscape.right_tip_above_apex_of_no_fan geo
    (neg_neg_of_pos kPos) qPos yLo yHi left right apex (disjoint 0 1 (by decide)) noFan
  have west : (launch k K x y).1<0 := by
    dsimp [launch]
    nlinarith only [mul_pos kPos (zero_lt_one.trans geo.heights),
      mul_pos (AcuteCapRates.denom_pos k) xPos]
  have outward : (launch k K x y).1+q*(launch k K x y).2<0 := by
    dsimp [launch]
    nlinarith only [fast]
  have blocked : min (ms 2).startPoint.1 (ms 2).endPoint.1≤cornerIntercept k K x y := by
    by_contra! gap
    have firstGap (up : 0<(launch k K x y).2) :
        firstIntercept k K x y<min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
      simp only [cornerIntercept,up,if_true] at gap
      exact (le_max_left _ _).trans_lt gap
    have returnGap : returnIntercept k K x y<min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
      apply lt_of_le_of_lt _ gap
      unfold cornerIntercept
      split
      · exact le_max_right _ _
      · exact le_rfl
    exact trapped ⟨_,fun zero => west.ne (congrArg Prod.fst zero),
      launch_escapes_of_near_gap geo kPos thin wideLeft (kLt.trans qAbove)
        outward xPos.le yLo yHi right firstGap returnGap rightLo⟩
  let a := x-c*(1-y)
  have aAbove : c<a := by
    change c*(2-y)<x at corner
    dsimp [a]
    linarith only [corner]
  have returnBelow : returnIntercept k K x y<a := by
    obtain ⟨aPos,bPos,_⟩ := ascent_rates kPos thin wideLeft geo.heights xPos.le yLo yHi
    exact (neg_neg_of_pos (div_pos aPos bPos)).trans (cPos.trans aAbove)
  have crossBelow : cornerIntercept k K x y<a := by
    unfold cornerIntercept
    split
    · rename_i up
      apply max_lt _ returnBelow
      have bigger := mul_lt_mul_of_pos_right cLt (sub_pos.mpr yHi)
      have before : x-q*(1-y)<a := by dsimp [a]; linarith only [bigger]
      exact (first_intercept_lt outward up yHi).trans before
    · exact returnBelow
  have reach := (near_far_projection_bounds_of_no_fan geo (neg_neg_of_pos kPos) qPos
    (by linarith only [wide]) yLo yHi left right disjoint noFan).2
  have aimBelowSource : a<x := sub_lt_self _ (mul_pos cPos (sub_pos.mpr yHi))
  have projAboveSource : x<x+(1-y)*(q*K-x)/(K-y) := by
    apply lt_add_of_pos_right
    exact div_pos (mul_pos (sub_pos.mpr yHi)
      (sub_pos.mpr (right.trans (mul_lt_mul_of_pos_left (yHi.trans geo.heights) qPos))))
      (sub_pos.mpr (yHi.trans geo.heights))
  have aimRight : a<max (ms 2).startPoint.1 (ms 2).endPoint.1 :=
    aimBelowSource.trans (projAboveSource.trans reach)
  refine ⟨(ObtuseCornerReduction.horizontal_closed geo.near _).mpr
    ⟨blocked,(crossBelow.trans aimRight).le⟩,?_⟩
  let d := x-c*(2-y)
  have dPos : 0<d := sub_pos.mpr corner
  have aim : 1*x/(2*1-y)+(1-y)/(2*1-y)*d=a := by
    simp only [one_mul,mul_one]
    dsimp only [d,a]
    field_simp [room.ne']
    ring
  have present := horizontal_interior_of_strict_bounds geo.near
    (blocked.trans_lt crossBelow) aimRight
  by_contra! tooHigh
  change d/(q-c)<min (ms 1).startPoint.2 (ms 1).endPoint.2 at tooHigh
  have less := (div_lt_iff₀ (sub_pos.mpr cLt)).mp tooHigh
  have gap : (2*1-y)*d<min (ms 1).startPoint.2 (ms 1).endPoint.2*
      (d-(x-q*(2*1-y))) := by
    simp only [mul_one]
    have Q : d-(x-q*(2-y))=(q-c)*(2-y) := by dsimp only [d]; ring
    rw [Q]
    calc
      _ < (2-y)*(min (ms 1).startPoint.2 (ms 1).endPoint.2*(q-c)) :=
        mul_lt_mul_of_pos_left less room
      _ = _ := by ring
  apply noFan
  apply open_fan_via_near_at_offset geo kPos qPos wide yLo yHi left right dPos _ _ gap _ _
  · simp only [mul_one]
    change x-d≤c*(2-y)
    dsimp only [d]
    linarith
  · simp only [mul_one]
    dsimp only [d]
    nlinarith only [mul_pos cPos room,mul_pos kPos room]
  · rw [aim,mul_one]
    exact aimBelowSource.trans (right.trans (by simpa using mul_lt_mul_of_pos_left yHi qPos))
  · rw [aim]
    exact present

#print axioms corner_constraints_of_no_escape


private theorem flat_missed_below {m : Mirror} {r : Ray} {H t : ℝ}
    (line : base m H) (start : r.origin.2≤H) (down : r.direction.2<0)
    (hit : ClosedContact r m t) : False := by
  have eq := level_at_closed_point line hit.2.1
  change r.origin.2+t*r.direction.2=H at eq
  linarith only [eq,start,mul_neg_of_pos_of_neg hit.1 down]

private theorem tilted_contact_at_known_time {m : Mirror} {k : ℝ} {r : Ray} {T t : ℝ}
    (line : side m k 0) (rate : sideValue k r.direction≠0)
    (atT : sideValue k r.origin+T*sideValue k r.direction=0)
    (hit : ClosedContact r m t) : t=T := by
  have eq := tilt_hit_eq line hit
  have product : (t-T)*sideValue k r.direction=0 := by nlinarith only [eq,atT]
  exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right rate)

private theorem escape_through_near {ms : Fin 4 → Mirror} {k q K T : ℝ}
    (geo : Layout ms (-k) q 1 K) (r : Ray)
    (up : 0<r.direction.2)
    (leftClear : ∀ t, ¬ClosedContact r (ms 0) t)
    (rightClear : ∀ t, ¬ClosedContact r (ms 1) t)
    (time : 0<T) (height : (advance r.origin r.direction T).2=1)
    (member : (advance r.origin r.direction T)∈(ms 2).closedSegment)
    (tail : EscapesWithReflectingTips ms (afterHit r (ms 2) T)) :
    EscapesWithReflectingTips ms r := by
  refine reflect_and_escape ⟨⟨time,member,transverse_to_horizontal geo.near up.ne'⟩,?_⟩ tail
  intro i t before hit
  have timeOrder := mul_lt_mul_of_pos_right before up
  change r.origin.2+T*r.direction.2=1 at height
  rcases index_values i with rfl|rfl|rfl|rfl
  · exact leftClear t hit
  · exact rightClear t hit
  · have eq := level_at_closed_point geo.near hit.2.1
    change r.origin.2+t*r.direction.2=1 at eq
    linarith only [eq,height,timeOrder]
  · have eq := level_at_closed_point geo.far hit.2.1
    change r.origin.2+t*r.direction.2=K at eq
    linarith only [eq,height,timeOrder,geo.heights]

private noncomputable def nearAimUpper : Point := (0,2)

private def AimsFor (r : Ray) (z : Point) : Prop :=
  ∃ a : ℝ, 0<a ∧ advance r.origin r.direction a=z

private theorem aimed_coordinates {r : Ray} {z : Point} {a : ℝ}
    (aim : advance r.origin r.direction a=z) :
    a*r.direction.1=z.1-r.origin.1 ∧ a*r.direction.2=z.2-r.origin.2 := by
  have u := congrArg Prod.fst aim
  have v := congrArg Prod.snd aim
  change r.origin.1+a*r.direction.1=z.1 at u
  change r.origin.2+a*r.direction.2=z.2 at v
  exact ⟨by linarith only [u],by linarith only [v]⟩

private theorem aimed_side {r : Ray} {z : Point} {a k : ℝ}
    (aim : advance r.origin r.direction a=z) :
    sideValue k r.origin+a*sideValue k r.direction=sideValue k z := by
  rw [←sideValue_advance,aim]

private theorem aimed_determinant {r : Ray} {g : Point} {t : ℝ} (aim : AimsFor r g) :
    let z := advance r.origin r.direction t
    (g.2-r.origin.2)*(z.1-r.origin.1)=(g.1-r.origin.1)*(z.2-r.origin.2) := by
  obtain ⟨a,_,endAt⟩ := aim
  obtain ⟨u,v⟩ := aimed_coordinates endAt
  rw [←u,←v]
  dsimp [advance]
  ring

private theorem aimed_tilt_height {r : Ray} {g : Point} {m : Mirror} {k t : ℝ}
    (aim : AimsFor r g) (line : side m k 0) (hit : ClosedContact r m t) :
    let z := advance r.origin r.direction t
    (k*(g.2-r.origin.2)-(g.1-r.origin.1))*z.2=g.2*r.origin.1-g.1*r.origin.2 := by
  have relation := aimed_determinant (t := t) aim
  let z := advance r.origin r.direction t
  have lineEq : z.1=k*z.2 := sub_eq_zero.mp (side_at_closed_point line hit.2.1)
  change (g.2-r.origin.2)*(z.1-r.origin.1)=(g.1-r.origin.1)*(z.2-r.origin.2) at relation
  rw [lineEq] at relation
  nlinarith only [relation]

private theorem image_near_support {m : Mirror} (line : base m 1) (z : Point) :
    ObtuseTwoGlue.image m z=(z.1,2-z.2) := by
  unfold ObtuseTwoGlue.image
  dsimp [RaySegmentTest.toward]
  rw [reflected_base line]
  apply Prod.ext
  · dsimp [advance]
    ring
  · dsimp [advance]
    rw [line.1]
    ring

private theorem aims_after_reflection {ms : Fin 4 → Mirror} {r : Ray} {g : Point}
    {i : Fin 4} {t a : ℝ}
    (endAt : advance r.origin r.direction a=g)
    (before : t<a) (hit : ClosedContact r (ms i) t) :
    AimsFor (afterHit r (ms i) t) (ObtuseTwoGlue.image (ms i) g) := by
  let z := advance r.origin r.direction t
  have leg : advance z r.direction (a-t)=g := by
    rw [←endAt]
    apply Prod.ext <;> dsimp [z,advance] <;> ring
  have rooted := ObtuseTwoGlue.image_fixes_closed (ms i) z hit.2.1
  refine ⟨a-t,sub_pos.mpr before,?_⟩
  change advance z (reflected (ms i) r.direction) (a-t)=_
  rw [←rooted,←ObtuseTwoGlue.image_advance,leg]

private theorem tilt_before_target {ms : Fin 4 → Mirror} {r : Ray} {g : Point}
    {i : Fin 4} {t a k : ℝ} (line : side (ms i) k 0)
    (opposite : sideValue k r.origin*sideValue k g<0)
    (endAt : advance r.origin r.direction a=g) (hit : ClosedContact r (ms i) t) :
    t<a := by
  have atHead := tilt_hit_eq line hit
  have atTarget := aimed_side (k := k) endAt
  have b : sideValue k r.origin= -t*sideValue k r.direction := by linarith only [atHead]
  have c : sideValue k g=(a-t)*sideValue k r.direction := by
    nlinarith only [atHead,atTarget]
  rw [b,c] at opposite
  have eq :
      (-t*sideValue k r.direction)*((a-t)*sideValue k r.direction) =
        -(a-t)*(t*(sideValue k r.direction)^2) := by ring
  rw [eq] at opposite
  have diff := neg_of_mul_neg_left opposite
    (mul_nonneg hit.1.le (sq_nonneg (sideValue k r.direction)))
  linarith only [diff]

private theorem near_aim_transition {ms : Fin 4 → Mirror} {r : Ray} {g : Point} {k q K cap : ℝ}
    (geo : Layout ms (-k) q 1 K) (aim : AimsFor r g)
    (fromBelow : r.origin.2<1) (toAbove : 1<g.2)
    (leftClear : ∀ t, ¬ClosedContact r (ms 0) t)
    (rightClear : ∀ t, ¬ClosedContact r (ms 1) t)
    (capLE : cap≤1)
    (bounds : ∀ s : ℝ, (g.2-r.origin.2)*s=(g.2-1)*r.origin.1+(1-r.origin.2)*g.1 →
      0≤s ∧ s≤cap)
    (cover : min (ms 2).startPoint.1 (ms 2).endPoint.1≤0 ∧
      1≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (tail : ∀ s : ℝ, 0≤s → s≤cap →
      ∀ a : Ray, a.origin=(s,1) →
      AimsFor a (g.1,2-g.2) → EscapesWithReflectingTips ms a) :
    EscapesWithReflectingTips ms r := by
  obtain ⟨a,aPos,endAt⟩ := aim
  have vertical := (aimed_coordinates endAt).2
  have up : 0<r.direction.2 := pos_of_mul_pos_right
    (vertical.symm ▸ sub_pos.mpr (fromBelow.trans toAbove)) aPos.le
  let t := (1-r.origin.2)/r.direction.2
  have mul : t*r.direction.2=1-r.origin.2 := div_mul_cancel₀ _ up.ne'
  have pos : 0<t := div_pos (sub_pos.mpr fromBelow) up
  have before : t<a := by
    apply lt_of_mul_lt_mul_right _ up.le
    rw [mul,vertical]
    linarith only [toAbove]
  let z := advance r.origin r.direction t
  have height : z.2=1 := by
    change r.origin.2+t*r.direction.2=1
    linarith only [mul]
  have relation := aimed_determinant (t := t) ⟨a,aPos,endAt⟩
  change (g.2-r.origin.2)*(z.1-r.origin.1)=(g.1-r.origin.1)*(z.2-r.origin.2) at relation
  rw [height] at relation
  have ⟨lo,hi⟩ := bounds z.1 (by nlinarith only [relation])
  have hit : ClosedContact r (ms 2) t := by
    refine ⟨pos,?_,transverse_to_horizontal geo.near up.ne'⟩
    change z∈(ms 2).closedSegment
    have on := (ObtuseCornerReduction.horizontal_closed geo.near _).mpr
      ⟨cover.1.trans lo,hi.trans (capLE.trans cover.2)⟩
    simpa only [←height,Prod.eta] using on
  apply escape_through_near geo r up leftClear rightClear pos height hit.2.1
  have nextAim := aims_after_reflection endAt before hit
  rw [image_near_support geo.near] at nextAim
  exact tail z.1 lo hi _ (Prod.ext rfl height) nextAim


private structure CloseSlopes (k q : ℝ) : Prop where
  leftLow : 599/1000≤k
  leftHigh : k≤601/1000
  rightLow : 1699/1000≤q
  rightHigh : q≤1701/1000

private theorem CloseSlopes.leftSquare {k q : ℝ} (slopes : CloseSlopes k q) :
    (599/1000:ℝ)^2≤k*k ∧ k*k≤(601/1000:ℝ)^2 := by
  have kPos : 0≤k := (by norm_num : (0:ℝ)≤599/1000).trans slopes.leftLow
  constructor
  · rw [pow_two]
    exact mul_le_mul slopes.leftLow slopes.leftLow (by norm_num) kPos
  · rw [pow_two]
    exact mul_le_mul slopes.leftHigh slopes.leftHigh kPos (by norm_num)

private theorem CloseSlopes.rightSquare {k q : ℝ} (slopes : CloseSlopes k q) :
    (1699/1000:ℝ)^2≤q*q ∧ q*q≤(1701/1000:ℝ)^2 := by
  have qPos : 0≤q := (by norm_num : (0:ℝ)≤1699/1000).trans slopes.rightLow
  constructor
  · rw [pow_two]
    exact mul_le_mul slopes.rightLow slopes.rightLow (by norm_num) qPos
  · rw [pow_two]
    exact mul_le_mul slopes.rightHigh slopes.rightHigh qPos (by norm_num)

private theorem mul_bounds {a b al ah bl bh : ℝ}
    (aLo : al≤a) (aHi : a≤ah) (bLo : bl≤b) (bHi : b≤bh)
    (alPos : 0≤al) (blPos : 0≤bl) :
    al*bl≤a*b ∧ a*b≤ah*bh :=
  ⟨mul_le_mul aLo bLo blPos (alPos.trans aLo),
    mul_le_mul aHi bHi (blPos.trans bLo) (alPos.trans (aLo.trans aHi))⟩

private noncomputable def closeAimRight (q : ℝ) : Point :=
  (4*q/(1+q*q), -(2*(q*q-1)/(1+q*q)))

private noncomputable def closeAimLeft (q : ℝ) : Point :=
  ((closeAimRight q).1,2-(closeAimRight q).2)

private noncomputable def closeAimStart (k q : ℝ) : Point :=
  (-(((1-k*k)*(closeAimLeft q).1+2*k*(closeAimLeft q).2)/(1+k*k)),
   -((2*k*(closeAimLeft q).1-(1-k*k)*(closeAimLeft q).2)/(1+k*k)))

private theorem right_image_close_aim {m : Mirror} {q : ℝ} (line : side m q 0) :
    ObtuseTwoGlue.image m (closeAimRight q)=nearAimUpper := by
  have den := (AcuteCapRates.denom_pos q).ne'
  rw [ObtuseRightFarCoverage.image_coordinates line]
  apply Prod.ext <;> dsimp [sideValue,closeAimRight,nearAimUpper] <;> field_simp [den] <;> ring

private theorem left_image_close_aim {m : Mirror} {k q : ℝ} (line : side m (-k) 0) :
    ObtuseTwoGlue.image m (closeAimStart k q)=closeAimLeft q := by
  have den := (AcuteCapRates.denom_pos k).ne'
  rw [ObtuseRightFarCoverage.image_coordinates line]
  apply Prod.ext <;> dsimp [sideValue,closeAimStart] <;> field_simp [den] <;> ring

private theorem CloseSlopes.rightAim {k q : ℝ} (slopes : CloseSlopes k q) :
    ((1745/1000:ℝ)≤(closeAimRight q).1 ∧ (closeAimRight q).1≤1752/1000) ∧
    ((969/1000:ℝ)≤ -(closeAimRight q).2 ∧ -(closeAimRight q).2≤974/1000) := by
  obtain ⟨qSqLo,qSqHi⟩ := slopes.rightSquare
  have den := AcuteCapRates.denom_pos q
  dsimp [closeAimRight]
  rw [neg_neg]
  constructor <;> constructor
  · apply (le_div_iff₀ den).mpr
    nlinarith only [slopes.rightLow,qSqHi]
  · apply (div_le_iff₀ den).mpr
    nlinarith only [slopes.rightHigh,qSqLo]
  · apply (le_div_iff₀ den).mpr
    nlinarith only [qSqLo]
  · apply (div_le_iff₀ den).mpr
    nlinarith only [qSqHi]

private theorem CloseSlopes.leftAim {k q : ℝ} (slopes : CloseSlopes k q) :
    ((1745/1000:ℝ)≤(closeAimLeft q).1 ∧ (closeAimLeft q).1≤1752/1000) ∧
    ((2969/1000:ℝ)≤(closeAimLeft q).2 ∧ (closeAimLeft q).2≤2974/1000) := by
  obtain ⟨x,lo,hi⟩ := slopes.rightAim
  refine ⟨x,?_,?_⟩
  · change _≤2-(closeAimRight q).2
    linarith only [lo]
  · change 2-(closeAimRight q).2≤_
    linarith only [hi]

private theorem CloseSlopes.startAim {k q : ℝ} (slopes : CloseSlopes k q) :
    ((343/100:ℝ)≤ -(closeAimStart k q).1 ∧ -(closeAimStart k q).1≤346/100) ∧
    ((125/1000:ℝ)≤ -(closeAimStart k q).2 ∧ -(closeAimStart k q).2≤160/1000) := by
  obtain ⟨⟨xLo,xHi⟩,⟨yLo,yHi⟩⟩ := slopes.leftAim
  obtain ⟨sqLo,sqHi⟩ := slopes.leftSquare
  have dPos := AcuteCapRates.denom_pos k
  have wLo : (638799/1000000:ℝ)≤1-k*k := by nlinarith only [sqHi]
  have wHi : 1-k*k≤(641199/1000000:ℝ) := by nlinarith only [sqLo]
  obtain ⟨wxLo,wxHi⟩ := mul_bounds wLo wHi xLo xHi (by norm_num) (by norm_num)
  obtain ⟨wyLo,wyHi⟩ := mul_bounds wLo wHi yLo yHi (by norm_num) (by norm_num)
  obtain ⟨kxLo,kxHi⟩ := mul_bounds slopes.leftLow slopes.leftHigh xLo xHi (by norm_num) (by norm_num)
  obtain ⟨kyLo,kyHi⟩ := mul_bounds slopes.leftLow slopes.leftHigh yLo yHi (by norm_num) (by norm_num)
  dsimp [closeAimStart]
  simp only [neg_neg]
  constructor <;> constructor
  · apply (le_div_iff₀ dPos).mpr
    nlinarith only [wxLo,kyLo,sqHi]
  · apply (div_le_iff₀ dPos).mpr
    nlinarith only [wxHi,kyHi,sqLo]
  · apply (le_div_iff₀ dPos).mpr
    nlinarith only [kxLo,wyHi,sqHi]
  · apply (div_le_iff₀ dPos).mpr
    nlinarith only [kxHi,wyLo,sqLo]

private theorem apex_escape_close_slopes {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (slopes : CloseSlopes k q)
    {s : ℝ} (lo : 0≤s) (hi : s≤1/2) {r : Ray} (origin : r.origin=(s,1))
    (aim : AimsFor r (0,0)) (rightLo : 0<min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    EscapesWithReflectingTips ms r := by
  obtain ⟨a,aPos,endAt⟩ := aim
  obtain ⟨xEq,yEq⟩ := aimed_coordinates endAt
  rw [origin] at xEq yEq
  norm_num at xEq yEq
  have down : r.direction.2<0 := neg_of_mul_neg_right
    (by linarith only [yEq] : a*r.direction.2<0) aPos.le
  have kPos : 0<k := (by norm_num : (0:ℝ)<599/1000).trans_le slopes.leftLow
  have startLeft : 0<sideValue (-k) r.origin := by
    rw [origin]
    dsimp [sideValue]
    linarith only [lo,kPos]
  have startRight : sideValue q r.origin<0 := by
    rw [origin]
    dsimp [sideValue]
    linarith only [hi,slopes.rightLow]
  have atLeft : sideValue (-k) r.origin+a*sideValue (-k) r.direction=0 := by
    simpa only [show sideValue (-k) (0,0)=0 by simp [sideValue]]
      using aimed_side (k := -k) endAt
  have atRight : sideValue q r.origin+a*sideValue q r.direction=0 := by
    simpa only [show sideValue q (0,0)=0 by simp [sideValue]]
      using aimed_side (k := q) endAt
  apply escape_if_every_first_continuation_escapes
  · exact fun zero => down.ne (congrArg Prod.snd zero)
  intro i t first
  rcases index_values i with rfl|rfl|rfl|rfl
  · have rate : sideValue (-k) r.direction ≠ 0 := by
      intro zero
      rw [zero,mul_zero,add_zero] at atLeft
      linarith only [atLeft,startLeft]
    have time : t=a := tilted_contact_at_known_time geo.left rate atLeft first.1
    have turn := (reflection_coordinates geo.left r.direction).2
    have reflectedDown : (reflected (ms 0) r.direction).2<0 := by
      have vertical := congrArg (fun z : ℝ => a*z) turn
      have result : a*(reflected (ms 0) r.direction).2*(1+k*k)=2*k*s-(1-k*k) := by
        nlinarith only [vertical,congrArg (fun z : ℝ => 2*k*z) xEq,
          congrArg (fun z : ℝ => (1-k*k)*z) yEq]
      have motion : 2*k*s≤k := by
        nlinarith only [mul_le_mul_of_nonneg_left hi kPos.le]
      have small : 2*k*s-(1-k*k)<0 := by
        nlinarith only [motion,slopes.leftHigh,slopes.leftSquare.2]
      rw [←result] at small
      have neg := neg_of_mul_neg_left small (AcuteCapRates.denom_pos k).le
      exact neg_of_mul_neg_right neg aPos.le
    change EscapesWithReflectingTips ms
      ⟨advance r.origin r.direction t,reflected (ms 0) r.direction⟩
    rw [time,endAt]
    exact ReflectingApexDrift.escape_downward_from_apex geo one_pos
      (fun zero => reflectedDown.ne (congrArg Prod.snd zero)) reflectedDown.le
  · have rate : sideValue q r.direction ≠ 0 := by
      intro zero
      rw [zero,mul_zero,add_zero] at atRight
      linarith only [atRight,startRight]
    have time : t=a := tilted_contact_at_known_time geo.right rate atRight first.1
    have bound := (height_range first.1.2.1).1
    change _≤(advance r.origin r.direction t).2 at bound
    rw [time,endAt] at bound
    exact (rightLo.not_ge bound).elim
  · exact (flat_missed_below geo.near (by rw [origin]) down first.1).elim
  · exact (flat_missed_below geo.far (by rw [origin]; exact geo.heights.le) down first.1).elim

private theorem close_aim_after_right_escapes {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (slopes : CloseSlopes k q)
    {h : ℝ} (lo : 3/10≤h) (hi : h≤2/5) {r : Ray} (origin : r.origin=(q*h,h))
    (aim : AimsFor r nearAimUpper)
    (cover : min (ms 2).startPoint.1 (ms 2).endPoint.1≤0 ∧ 1≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightLo : 0<min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    EscapesWithReflectingTips ms r := by
  obtain ⟨a,aPos,endAt⟩ := aim
  have sumLo : (2298/1000:ℝ)≤k+q := by linarith only [slopes.leftLow,slopes.rightLow]
  have sumHi : k+q≤(2302/1000:ℝ) := by linarith only [slopes.leftHigh,slopes.rightHigh]
  obtain ⟨prodLo,prodHi⟩ := mul_bounds sumLo sumHi lo hi (by norm_num) (by norm_num)
  have start : 0<sideValue (-k) r.origin := by
    rw [origin]
    dsimp [sideValue]
    nlinarith only [prodLo]
  have leftRate : 0<sideValue (-k) r.direction := by
    have eq := aimed_side (k := -k) endAt
    rw [origin] at eq
    apply pos_of_mul_pos_right _ aPos.le
    norm_num [nearAimUpper,sideValue] at eq ⊢
    nlinarith only [eq,prodHi,slopes.leftLow]
  have leftClear (t : ℝ) (hit : ClosedContact r (ms 0) t) : False := by
    have eq := tilt_hit_eq geo.left hit
    linarith only [eq,start,mul_pos hit.1 leftRate]
  have rightClear (t : ℝ) (hit : ClosedContact r (ms 1) t) : False :=
    tilt_line_has_no_transverse_contact geo.right (by rw [origin]; exact sub_self _) hit
  refine near_aim_transition (cap := 1/2) geo ⟨a,aPos,endAt⟩
    (by rw [origin]; linarith only [hi]) (by norm_num [nearAimUpper])
    leftClear rightClear (by norm_num) ?_ cover ?_
  · intro s eq
    rw [origin] at eq
    norm_num [nearAimUpper] at eq
    have den : 0<2-h := by linarith only [hi]
    obtain ⟨low,high⟩ := mul_bounds slopes.rightLow slopes.rightHigh lo hi (by norm_num) (by norm_num)
    constructor
    · apply nonneg_of_mul_nonneg_left _ den
      rw [mul_comm s,eq]
      linarith only [low]
    · apply le_of_mul_le_mul_left _ den
      rw [eq]
      linarith only [hi,high]
  · intro s sLo sHi a aOrigin aAim
    exact apex_escape_close_slopes geo slopes sLo sHi aOrigin (by simpa [nearAimUpper] using aAim) rightLo

private theorem close_aim_after_first_near_escapes {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (slopes : CloseSlopes k q)
    {s : ℝ} (lo : 0≤s) (hi : s≤1/10) {r : Ray} (origin : r.origin=(s,1))
    (aim : AimsFor r (closeAimRight q))
    (cover : min (ms 2).startPoint.1 (ms 2).endPoint.1≤0 ∧ 1≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightLo : 0<min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    EscapesWithReflectingTips ms r := by
  obtain ⟨a,aPos,endAt⟩ := aim
  obtain ⟨⟨xLo,xHi⟩,⟨yLo,yHi⟩⟩ := slopes.rightAim
  have yEq := (aimed_coordinates endAt).2
  rw [origin] at yEq
  have down : r.direction.2<0 :=
    neg_of_mul_neg_right (by dsimp at yEq; linarith only [yEq,yLo] : a*_<0) aPos.le
  have leftStart : 0<sideValue (-k) r.origin := by
    rw [origin]
    dsimp [sideValue]
    linarith only [lo,slopes.leftLow]
  obtain ⟨_,maxLeft⟩ := mul_bounds slopes.leftLow slopes.leftHigh yLo yHi
    (by norm_num) (by norm_num)
  have leftRate : 0<sideValue (-k) r.direction := by
    have eq := aimed_side (k := -k) endAt
    rw [origin] at eq
    apply pos_of_mul_pos_right _ aPos.le
    dsimp [sideValue] at eq ⊢
    nlinarith only [eq,hi,slopes.leftHigh,xLo,maxLeft]
  apply escape_if_every_first_continuation_escapes (fun zero => down.ne (congrArg Prod.snd zero))
  intro i t first
  rcases index_values i with rfl|rfl|rfl|rfl
  · have eq := tilt_hit_eq geo.left first.1
    linarith only [eq,leftStart,mul_pos first.1.1 leftRate]
  · let z := advance r.origin r.direction t
    have on : z.1=q*z.2 := sub_eq_zero.mp (side_at_closed_point geo.right first.1.2.1)
    have opp : sideValue q r.origin*sideValue q (closeAimRight q)<0 := by
      apply mul_neg_of_neg_of_pos
      · rw [origin]
        dsimp [sideValue]
        linarith only [hi,slopes.rightLow]
      · have qPos : 0<q := by linarith only [slopes.rightLow]
        have downAim : (closeAimRight q).2<0 := by linarith only [yLo]
        dsimp [sideValue]
        linarith only [xLo,mul_neg_of_pos_of_neg qPos downAim]
    have before := tilt_before_target geo.right opp endAt first.1
    have target := aims_after_reflection endAt before first.1
    rw [right_image_close_aim geo.right] at target
    have eq := aimed_tilt_height (show AimsFor r (closeAimRight q) from ⟨a,aPos,endAt⟩) geo.right first.1
    change (q*((closeAimRight q).2-r.origin.2)-((closeAimRight q).1-r.origin.1))*z.2=
      (closeAimRight q).2*r.origin.1-(closeAimRight q).1*r.origin.2 at eq
    rw [origin] at eq
    let b : ℝ := (closeAimRight q).1+q*(1-(closeAimRight q).2)-s
    let num : ℝ := (closeAimRight q).1-(closeAimRight q).2*s
    have hEq : b*z.2=num := by dsimp [b,num] at *; nlinarith only [eq]
    have flLo : (1969/1000:ℝ)≤1-(closeAimRight q).2 := by linarith only [yLo]
    have flHi : 1-(closeAimRight q).2≤(1974/1000:ℝ) := by linarith only [yHi]
    obtain ⟨qYLo,qYHi⟩ := mul_bounds slopes.rightLow slopes.rightHigh flLo flHi
      (by norm_num) (by norm_num)
    obtain ⟨sYLo,sYHi⟩ := mul_bounds yLo yHi lo hi (by norm_num) (by norm_num)
    have bPos : 0<b := by dsimp [b]; linarith only [xLo,qYLo,hi]
    have lower : (3/10)*b≤num := by dsimp [b,num]; nlinarith only [xLo,xHi,qYHi,lo,sYLo]
    have upper : num≤(2/5)*b := by dsimp [b,num]; nlinarith only [xLo,xHi,qYLo,hi,sYHi]
    have zLo : 3/10≤z.2 := by
      apply le_of_mul_le_mul_left _ bPos
      rw [hEq,mul_comm b]
      exact lower
    have zHi : z.2≤2/5 := by
      apply le_of_mul_le_mul_left _ bPos
      rw [hEq,mul_comm b]
      exact upper
    exact close_aim_after_right_escapes geo slopes zLo zHi (Prod.ext on rfl) target cover rightLo
  · exact (flat_missed_below geo.near (by rw [origin]) down first.1).elim
  · exact (flat_missed_below geo.far (by rw [origin]; exact geo.heights.le) down first.1).elim


private theorem close_aim_after_left_escapes {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (slopes : CloseSlopes k q)
    {h : ℝ} (lo : 52/100≤h) (hi : h≤58/100) {r : Ray}
    (origin : r.origin=((-k)*h,h)) (aim : AimsFor r (closeAimLeft q))
    (cover : min (ms 2).startPoint.1 (ms 2).endPoint.1≤0 ∧ 1≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightLo : 0<min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    EscapesWithReflectingTips ms r := by
  obtain ⟨a,aPos,endAt⟩ := aim
  obtain ⟨⟨xLo,xHi⟩,⟨yLo,yHi⟩⟩ := slopes.leftAim
  have sumLo : (2298/1000:ℝ)≤k+q := by linarith only [slopes.leftLow,slopes.rightLow]
  have sumHi : k+q≤(2302/1000:ℝ) := by linarith only [slopes.leftHigh,slopes.rightHigh]
  obtain ⟨startLo,startHi⟩ := mul_bounds sumLo sumHi lo hi (by norm_num) (by norm_num)
  have start : sideValue q r.origin<0 := by
    rw [origin]
    dsimp [sideValue]
    nlinarith only [startLo]
  have rightRate : sideValue q r.direction<0 := by
    have eq := aimed_side (k := q) endAt
    rw [origin] at eq
    have targetY := (mul_bounds slopes.rightLow slopes.rightHigh yLo yHi
      (by norm_num) (by norm_num)).1
    apply neg_of_mul_neg_right _ aPos.le
    dsimp [sideValue] at eq ⊢
    nlinarith only [eq,startHi,targetY,xHi]
  have leftClear (t : ℝ) (hit : ClosedContact r (ms 0) t) : False :=
    tilt_line_has_no_transverse_contact geo.left (by rw [origin]; exact sub_self _) hit
  have rightClear (t : ℝ) (hit : ClosedContact r (ms 1) t) : False := by
    have eq := tilt_hit_eq geo.right hit
    linarith only [eq,start,mul_neg_of_pos_of_neg hit.1 rightRate]
  refine near_aim_transition (cap := 1/10) geo ⟨a,aPos,endAt⟩
    (by rw [origin]; linarith only [hi]) (by linarith only [yLo])
    leftClear rightClear (by norm_num) ?_ cover ?_
  · intro s eq
    rw [origin] at eq
    have hLo : (42/100:ℝ)≤1-h := by linarith only [hi]
    have hHi : 1-h≤(48/100:ℝ) := by linarith only [lo]
    have vLo : (1969/1000:ℝ)≤(closeAimLeft q).2-1 := by linarith only [yLo]
    have vHi : (closeAimLeft q).2-1≤(1974/1000:ℝ) := by linarith only [yHi]
    obtain ⟨aLo,aHi⟩ := mul_bounds hLo hHi xLo xHi (by norm_num) (by norm_num)
    obtain ⟨khLo,khHi⟩ := mul_bounds slopes.leftLow slopes.leftHigh lo hi (by norm_num) (by norm_num)
    obtain ⟨bLo,bHi⟩ := mul_bounds vLo vHi khLo khHi (by norm_num) (by norm_num)
    have den : 0<(closeAimLeft q).2-h := by linarith only [yLo,hi]
    dsimp at eq
    constructor
    · apply nonneg_of_mul_nonneg_left _ den
      rw [mul_comm s,eq]
      nlinarith only [aLo,bHi]
    · apply le_of_mul_le_mul_left _ den
      rw [eq]
      nlinarith only [aHi,bLo,yLo,hi]
  · intro s sLo sHi a aOrigin aAim
    have next : ((closeAimLeft q).1,2-(closeAimLeft q).2)=closeAimRight q := by
      apply Prod.ext
      · rfl
      · dsimp [closeAimLeft]
        ring
    rw [next] at aAim
    exact close_aim_after_first_near_escapes geo slopes sLo sHi aOrigin aAim cover rightLo

private theorem close_aim_initial_escapes {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) (slopes : CloseSlopes k q)
    {x y : ℝ} (xLo : 81/50≤x) (yLo : 39/40≤y) (yHi : y<1) (right : x<q*y)
    (cover : min (ms 2).startPoint.1 (ms 2).endPoint.1≤0 ∧ 1≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightLo : 0<min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    let g := closeAimStart k q
    EscapesWithReflectingTips ms ⟨(x,y),(g.1-x,g.2-y)⟩ := by
  let g := closeAimStart k q
  let r : Ray := ⟨(x,y),(g.1-x,g.2-y)⟩
  have endAt : advance r.origin r.direction 1=g := by
    apply Prod.ext <;> dsimp [r,advance] <;> ring
  have aim : AimsFor r g := ⟨1,one_pos,endAt⟩
  obtain ⟨⟨gxLo,gxHi⟩,⟨gyLo,gyHi⟩⟩ := slopes.startAim
  change (343/100:ℝ)≤ -g.1 at gxLo
  change -g.1≤(346/100:ℝ) at gxHi
  change (125/1000:ℝ)≤ -g.2 at gyLo
  change -g.2≤(160/1000:ℝ) at gyHi
  have qPos : 0<q := by linarith only [slopes.rightLow]
  have kPos : 0<k := by linarith only [slopes.leftLow]
  have xHi : x≤1701/1000 :=
    (right.trans (by simpa using mul_lt_mul_of_pos_left yHi qPos)).le.trans slopes.rightHigh
  have down : r.direction.2<0 := by dsimp [r]; linarith only [gyLo,yLo]
  have startRight : sideValue q r.origin<0 := sub_neg.mpr right
  have rightRate : sideValue q r.direction<0 := by
    dsimp [r,sideValue]
    have high := (mul_bounds slopes.rightLow slopes.rightHigh gyLo gyHi
      (by norm_num) (by norm_num)).2
    have below : q*y≤q := by simpa using mul_le_mul_of_nonneg_left yHi.le qPos.le
    nlinarith only [gxLo,xLo,high,below,slopes.rightHigh]
  apply escape_if_every_first_continuation_escapes (fun zero => down.ne (congrArg Prod.snd zero))
  intro i t first
  rcases index_values i with rfl|rfl|rfl|rfl
  · let z := advance r.origin r.direction t
    have on : z.1=(-k)*z.2 := sub_eq_zero.mp (side_at_closed_point geo.left first.1.2.1)
    have opp : sideValue (-k) r.origin*sideValue (-k) g<0 := by
      apply mul_neg_of_pos_of_neg
      · dsimp [sideValue,r]
        nlinarith only [xLo,mul_pos kPos ((by norm_num : (0:ℝ)<39/40).trans_le yLo)]
      · dsimp [sideValue]
        nlinarith only [gxLo,mul_neg_of_pos_of_neg kPos (by linarith only [gyLo] : g.2<0)]
    have before := tilt_before_target geo.left opp endAt first.1
    have target := aims_after_reflection endAt before first.1
    change AimsFor (afterHit r (ms 0) t) (ObtuseTwoGlue.image (ms 0) (closeAimStart k q)) at target
    rw [left_image_close_aim geo.left] at target
    have eq := aimed_tilt_height aim geo.left first.1
    change ((-k)*(g.2-y)-(g.1-x))*z.2=g.2*x-g.1*y at eq
    let b : ℝ := (-k)*(g.2-y)-(g.1-x)
    let num : ℝ := g.2*x-g.1*y
    have hEq : b*z.2=num := eq
    obtain ⟨tbLo,tbHi⟩ := mul_bounds slopes.leftLow slopes.leftHigh gyLo gyHi (by norm_num) (by norm_num)
    obtain ⟨kyLo,kyHi⟩ := mul_bounds slopes.leftLow slopes.leftHigh yLo yHi.le (by norm_num) (by norm_num)
    obtain ⟨yXLo,yXHi⟩ := mul_bounds gyLo gyHi xLo xHi (by norm_num) (by norm_num)
    obtain ⟨xYLo,xYHi⟩ := mul_bounds gxLo gxHi yLo yHi.le (by norm_num) (by norm_num)
    have bLo : (57/10:ℝ)≤b := by dsimp [b]; nlinarith only [tbLo,kyLo,gxLo,xLo]
    have bHi : b≤(587/100:ℝ) := by dsimp [b]; nlinarith only [tbHi,kyHi,gxHi,xHi]
    have numLo : (307/100:ℝ)≤num := by dsimp [num]; nlinarith only [xYLo,yXHi]
    have numHi : num≤(163/50:ℝ) := by dsimp [num]; nlinarith only [xYHi,yXLo]
    have bPos : 0<b := by linarith only [bLo]
    have zLo : 52/100≤z.2 := by
      apply le_of_mul_le_mul_left _ bPos
      rw [hEq]
      linarith only [bHi,numLo]
    have zHi : z.2≤58/100 := by
      apply le_of_mul_le_mul_left _ bPos
      rw [hEq]
      linarith only [bLo,numHi]
    exact close_aim_after_left_escapes geo slopes zLo zHi (Prod.ext on rfl) target cover rightLo
  · have eq := tilt_hit_eq geo.right first.1
    linarith only [eq,startRight,mul_neg_of_pos_of_neg first.1.1 rightRate]
  · exact (flat_missed_below geo.near yHi.le down first.1).elim
  · exact (flat_missed_below geo.far (yHi.trans geo.heights).le down first.1).elim


/-- Escape in the corner beyond the source cutoff follows once the
unfolded launch crosses the near support at a nonpositive horizontal
coordinate, or starts horizontal or descending. The explicit spacing
inequality guarantees this condition at the original slopes. -/
theorem close_spacing_interior_source_escapes
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (spacing : ((32/25)*K-34/25)*x≤(12/5)*K*(1-y))
    (yLo : 0<y) (yHi : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases covered : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
  · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      yLo yHi left right covered apex disjoint
  have beyond : (286/175:ℝ)*(2-y)<x := by
    have no := lt_of_not_ge covered
    norm_num [ObtuseDirectApexRegion.sourceCutoff] at no
    exact no
  have xLow : (286/175:ℝ)≤x := by linarith only [beyond,yHi]
  have yLow : (1144/1167:ℝ)≤y := by linarith only [beyond,right]
  have xPos : 0<x := by linarith only [xLow]
  have KPos := zero_lt_one.trans geo.heights
  by_contra trapped
  have fast : 2*K*((17/10)*(1-(3/5)*(3/5))-2*(3/5))<
      (1+(3/5)*(3/5))*(x+(17/10)*y) := by
    norm_num
    linarith only [KPos,xPos,yLo]
  have ⟨crossing,_⟩ := corner_constraints_of_no_escape geo (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fast yLo yHi right (lt_of_not_ge covered) apex disjoint trapped
  have returnLE : returnIntercept (3/5) K x y≤0 := by
    obtain ⟨aPos,bPos,_⟩ := ascent_rates (k := 3/5) (K := K) (x := x) (y := y)
      (by norm_num) (by norm_num) (by norm_num) geo.heights xPos.le yLo yHi
    exact neg_nonpos.mpr (div_nonneg aPos.le bPos.le)
  have crossLE : cornerIntercept (3/5) K x y≤0 := by
    unfold cornerIntercept
    split
    · rename_i up
      apply max_le _ returnLE
      let w := (launch (3/5) K x y).2
      have product : ((1-y)*(launch (3/5) K x y).1/w)*w =
          (1-y)*(launch (3/5) K x y).1 := div_mul_cancel₀ _ up.ne'
      apply le_of_mul_le_mul_right _ up
      change firstIntercept (3/5) K x y*w≤0*w
      unfold firstIntercept
      rw [add_mul,product,zero_mul]
      dsimp [w,launch]
      nlinarith only [spacing]
    · exact returnLE
  have coverLo := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp crossing).1.trans crossLE
  have noFan := no_fan_of_no_escape trapped
  have reach := (near_far_projection_bounds_of_no_fan geo (by norm_num) (by norm_num)
    (by norm_num) yLo yHi left right disjoint noFan).2
  have proj : x<x+(1-y)*((17/10)*K-x)/(K-y) := by
    apply lt_add_of_pos_right
    have rightHand : x<(17/10)*K := right.trans
      (mul_lt_mul_of_pos_left (yHi.trans geo.heights) (by norm_num))
    exact div_pos (mul_pos (sub_pos.mpr yHi) (sub_pos.mpr rightHand)) (sub_pos.mpr (yHi.trans geo.heights))
  have coverHi : 1≤max (ms 2).startPoint.1 (ms 2).endPoint.1 :=
    (by linarith only [xLow] : (1:ℝ)≤x).trans (proj.le.trans reach.le)
  have rightLo := ObtuseNearApexEscape.right_tip_above_apex_of_no_fan geo
    (by norm_num) (by norm_num) yLo yHi left right apex (disjoint 0 1 (by decide)) noFan
  let slopes : CloseSlopes (3/5) (17/10) :=
    ⟨by norm_num,by norm_num,by norm_num,by norm_num⟩
  let target := closeAimStart (3/5) (17/10)
  have direction : target.1-x<0 := by
    have bound := slopes.startAim.1.1
    change (343/100:ℝ)≤ -target.1 at bound
    linarith only [bound,xPos]
  exact trapped ⟨(target.1-x,target.2-y),
    fun zero => direction.ne (congrArg Prod.fst zero),
    close_aim_initial_escapes geo slopes
      (by linarith only [xLow]) (by linarith only [yLow]) yHi right ⟨coverLo,coverHi⟩ rightLo⟩

/-- At the original slopes and all spacings up to a gap of 1/16,
every strictly interior source admits an escaping ray with reflecting
tips, for all disjoint mirror extents with the left apex present. -/
theorem close_spacing_all_interior_sources_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (farHigh : K≤17/16) (yLo : 0<y) (yHi : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases covered : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
  · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      yLo yHi left right covered apex disjoint
  have beyond := lt_of_not_ge covered
  norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
  have xPos : 0<x := by linarith only [beyond,yHi]
  have nonpos : (32/25:ℝ)*K-34/25≤0 := by linarith only [farHigh]
  have positive : 0<(12/5:ℝ)*K*(1-y) :=
    mul_pos (mul_pos (by norm_num) (zero_lt_one.trans geo.heights)) (sub_pos.mpr yHi)
  exact close_spacing_interior_source_escapes geo
    ((mul_nonpos_of_nonpos_of_nonneg nonpos xPos.le).trans positive.le)
    yLo yHi left right apex disjoint

/-- The earlier representative source still has the stronger exact
height bound, by the same variable-source argument. -/
theorem close_spacing_corner_source_escapes
    {ms : Fin 4 → Mirror} {K : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (upper : K≤952/891) (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(42/25,199/200),v⟩ := by
  apply close_spacing_interior_source_escapes geo _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) apex disjoint
  norm_num
  linarith only [upper]

#print axioms close_spacing_interior_source_escapes
#print axioms close_spacing_all_interior_sources_escape
#print axioms close_spacing_corner_source_escapes

/-- The whole-triangle escape result at any positive near-mirror height. -/
theorem close_spacing_all_interior_sources_escape_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (yLo : 0<y) (yHi : y<H) (farHigh : K≤(17/16)*H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yLo.trans yHi
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped leftMapped rightMapped corner apart
  exact close_spacing_all_interior_sources_escape mapped ((div_le_iff₀ hPos).mpr farHigh)
    (div_pos yLo hPos) ((div_lt_one hPos).mpr yHi) leftMapped rightMapped (corner apex) apart

#print axioms close_spacing_all_interior_sources_escape_scaled


/-- Close parallel mirrors admit an escaping launch throughout the
interior source triangle for a rectangle of tilted slopes, provided
the left mirror contains the apex. -/
theorem close_spacing_all_sources_slope_band
    {ms : Fin 4 → Mirror} {k q K x y : ℝ} (geo : Layout ms (-k) q 1 K)
    (kLo : 599/1000≤k) (kHi : k≤601/1000) (qLo : 1699/1000≤q) (qHi : q≤1701/1000)
    (farHigh : K≤1059/1000) (yLo : 0<y) (yHi : y<1)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let slopes : CloseSlopes k q := ⟨kLo,kHi,qLo,qHi⟩
  obtain ⟨sqLo,sqHi⟩ := slopes.leftSquare
  have kPos : 0<k := by linarith only [kLo]
  have qPos : 0<q := by linarith only [qLo]
  have kShort : k<1 := by linarith only [kHi]
  have wideLeft : 1≤3*k*k := by nlinarith only [sqLo]
  obtain ⟨crossLo,crossHi⟩ := mul_bounds kLo kHi qLo qHi (by norm_num) (by norm_num)
  have wide : 1≤k*q := by linarith only [crossLo]
  have KPos := zero_lt_one.trans geo.heights
  have wLo : (638799/1000000:ℝ)≤1-k*k := by nlinarith only [sqHi]
  have wHi : 1-k*k≤(641199/1000000:ℝ) := by nlinarith only [sqLo]
  obtain ⟨qwLo,qwHi⟩ := mul_bounds qLo qHi wLo wHi (by norm_num) (by norm_num)
  have inward : 0<x+q*y := by
    have difference : 0<q-k := by linarith only [qLo,kHi]
    nlinarith only [left,mul_pos difference yLo]
  have fast : 2*K*(q*(1-k*k)-2*k)<(1+k*k)*(x+q*y) :=
    (mul_neg_of_pos_of_neg (mul_pos two_pos KPos)
      (by linarith only [qwHi,kLo])).trans
      (mul_pos (AcuteCapRates.denom_pos k) inward)
  let c := ObtuseDirectApexRegion.sourceCutoff k q
  by_cases covered : x≤c*(2-y)
  · exact escape_in_unfolded_apex_region geo kPos kShort wideLeft wide fast
      yLo yHi left right covered apex disjoint
  have beyond : c*(2-y)<x := lt_of_not_ge covered
  have cLow : (81/50:ℝ)≤c := by
    unfold c ObtuseDirectApexRegion.sourceCutoff
    have den : 0<k*k-1+2*k*q := by nlinarith only [wide,sq_nonneg k]
    apply (le_div_iff₀ den).mpr
    nlinarith only [sqHi,crossHi,qwLo,kLo]
  have lower : (81/50:ℝ)*(2-y)<x :=
    (mul_le_mul_of_nonneg_right cLow (by linarith only [yHi])).trans_lt beyond
  have xLow : (81/50:ℝ)≤x := by linarith only [lower,yHi]
  have yLow : (39/40:ℝ)≤y := by
    have bounded := right.trans_le (mul_le_mul_of_nonneg_right qHi yLo.le)
    linarith only [lower,bounded]
  have xPos : 0<x := by linarith only [xLow]
  by_contra trapped
  have ⟨crossing,_⟩ := corner_constraints_of_no_escape geo kPos kShort wideLeft wide
    fast yLo yHi right beyond apex disjoint trapped
  have returnLE : returnIntercept k K x y≤0 := by
    obtain ⟨aPos,bPos,_⟩ := ascent_rates kPos (by linarith only [wLo]) wideLeft
      geo.heights xPos.le yLo yHi
    exact neg_nonpos.mpr (div_nonneg aPos.le bPos.le)
  have crossLE : cornerIntercept k K x y≤0 := by
    unfold cornerIntercept
    split
    · rename_i up
      apply max_le _ returnLE
      let w := (launch k K x y).2
      have product : ((1-y)*(launch k K x y).1/w)*w=(1-y)*(launch k K x y).1 :=
        div_mul_cancel₀ _ up.ne'
      apply le_of_mul_le_mul_right _ up
      change firstIntercept k K x y*w≤0*w
      unfold firstIntercept
      rw [add_mul,product,zero_mul]
      have upper := mul_le_mul farHigh wHi (by linarith only [wLo]) (by norm_num)
      have coefficient : 2*K*(1-k*k)-(1+k*k)≤0 := by nlinarith only [upper,sqLo]
      have balance : x*(launch k K x y).2+(1-y)*(launch k K x y).1=
          x*(2*K*(1-k*k)-(1+k*k))-4*k*K*(1-y) := by
        dsimp [launch]
        ring
      change x*(launch k K x y).2+(1-y)*(launch k K x y).1≤0
      rw [balance]
      exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos xPos.le coefficient).trans
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) kPos.le) KPos.le) (sub_nonneg.mpr yHi.le)))
    · exact returnLE
  have coverLo := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp crossing).1.trans crossLE
  have noFan := no_fan_of_no_escape trapped
  have reach := (near_far_projection_bounds_of_no_fan geo (neg_neg_of_pos kPos) qPos
    (by linarith only [wide]) yLo yHi left right disjoint noFan).2
  have proj : x<x+(1-y)*(q*K-x)/(K-y) := by
    apply lt_add_of_pos_right
    have rightHand : x<q*K := right.trans (mul_lt_mul_of_pos_left (yHi.trans geo.heights) qPos)
    exact div_pos (mul_pos (sub_pos.mpr yHi) (sub_pos.mpr rightHand)) (sub_pos.mpr (yHi.trans geo.heights))
  have coverHi : 1≤max (ms 2).startPoint.1 (ms 2).endPoint.1 :=
    (by linarith only [xLow] : (1:ℝ)≤x).trans (proj.le.trans reach.le)
  have rightLo := ObtuseNearApexEscape.right_tip_above_apex_of_no_fan geo
    (neg_neg_of_pos kPos) qPos yLo yHi left right apex (disjoint 0 1 (by decide)) noFan
  have west : (closeAimStart k q).1-x<0 := by
    linarith only [slopes.startAim.1.1,xPos]
  exact trapped ⟨((closeAimStart k q).1-x,(closeAimStart k q).2-y),
    fun zero => west.ne (congrArg Prod.fst zero),
    close_aim_initial_escapes geo slopes xLow yLow yHi right ⟨coverLo,coverHi⟩ rightLo⟩

/-- The short-spacing slope band in the original units. -/
theorem close_spacing_all_sources_slope_band_scaled
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kLo : 599/1000≤k) (kHi : k≤601/1000) (qLo : 1699/1000≤q) (qHi : q≤1701/1000)
    (farHigh : K≤(1059/1000)*H) (yLo : 0<y) (yHi : y<H)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yLo.trans yHi
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped leftMapped rightMapped corner apart
  exact close_spacing_all_sources_slope_band mapped kLo kHi qLo qHi
    ((div_le_iff₀ hPos).mpr farHigh) (div_pos yLo hPos) ((div_lt_one hPos).mpr yHi)
    leftMapped rightMapped (corner apex) apart

#print axioms close_spacing_all_sources_slope_band
#print axioms close_spacing_all_sources_slope_band_scaled


private def cornerConfig (p q K nearFloor : ℚ) (rightFloor : Option ℚ)
    (nearSpan : Option (ℚ×ℚ)) (i : Fin 4) : ContactRange :=
  match i.val with
  | 0 => ⟨.tilt p,⟨none,none⟩,none⟩
  | 1 => ⟨.tilt q,⟨rightFloor,none⟩,none⟩
  | 2 => ⟨.flat 1,⟨some nearFloor,some q⟩,nearSpan⟩
  | _ => ⟨.flat K,⟨none,none⟩,none⟩

private abbrev tallCornerConfig (nearFloor : ℚ) (nearSpan : Option (ℚ×ℚ)) :=
  cornerConfig (-(3/5)) (17/10) 10 nearFloor (some 0) nearSpan

private def tallCornerWideLaunch : QRay :=
  ⟨(42/25,199/200),(-(49838/9725),-(88611/77800))⟩

private def tallCornerShortLaunch : QRay :=
  ⟨(42/25,199/200),(-(245023632/3783025),-(404866879/30264200))⟩

private theorem tall_corner_wide_check :
    check (tallCornerConfig (-(3/5)) (some (1/20,42/25))) 6 tallCornerWideLaunch=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem tall_corner_short_check :
    check (tallCornerConfig (1/20) none) 9 tallCornerShortLaunch=true := by
  decide +kernel

private theorem corner_config_fits {ms : Fin 4 → Mirror} {p q K nearFloor : ℚ}
    (geo : Layout ms (p:ℝ) (q:ℝ) 1 (K:ℝ)) {rightFloor : Option ℚ}
    (nearLo : (nearFloor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤(q:ℝ))
    (rightLo : ∀ a : ℚ, rightFloor=some a →
      (a:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    {nearSpan : Option (ℚ×ℚ)}
    (covers : ∀ l h : ℚ, nearSpan=some (l,h) →
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤(l:ℝ) ∧
        (h:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1) :
    ∀ i, (cornerConfig p q K nearFloor rightFloor nearSpan i).Fits (ms i) := by
  intro i
  rcases index_values i with rfl | rfl | rfl | rfl
  · refine ⟨?_,fun _ _ => ?_,?_⟩
    · simpa [cornerConfig,Face.fits,Rat.cast_neg,Rat.cast_div] using geo.left
    · simp [cornerConfig,Bounds.containsReal]
    · intro _ _ absent
      simp [cornerConfig] at absent
  · refine ⟨?_,fun z hit => ?_,?_⟩
    · simpa [cornerConfig,Face.fits,Rat.cast_div] using geo.right
    · constructor
      · intro a bound
        have eq : rightFloor=some a := by simpa [cornerConfig] using bound
        exact (rightLo a eq).trans (height_range hit).1
      · simp [cornerConfig]
    · intro _ _ absent
      simp [cornerConfig] at absent
  · refine ⟨?_,fun z hit => ?_,?_⟩
    · simpa [cornerConfig,Face.fits] using geo.near
    · have level := level_at_closed_point geo.near hit
      have present : (z.1,1)∈(ms 2).closedSegment := by rw [←level]; exact hit
      obtain ⟨lo,hi⟩ := (ObtuseCornerReduction.horizontal_closed geo.near _).mp present
      simpa [cornerConfig,Bounds.containsReal,Face.coordReal,Rat.cast_div] using
        And.intro (nearLo.trans lo) (hi.trans nearHi)
    · intro l h span z sign lower upper
      have level : z.2=1 := sub_eq_zero.mp (by
        simpa [cornerConfig,Face.signedReal] using sign)
      obtain ⟨lo,hi⟩ := covers l h (by simpa [cornerConfig] using span)
      change (l:ℝ)≤z.1 at lower
      change z.1≤(h:ℝ) at upper
      have present := (ObtuseCornerReduction.horizontal_closed geo.near _).mpr
        ⟨lo.trans lower,upper.trans hi⟩
      rw [←level] at present
      exact present
  · refine ⟨?_,fun _ _ => ?_,?_⟩
    · simpa [cornerConfig,Face.fits] using geo.far
    · simp [cornerConfig,Bounds.containsReal]
    · intro _ _ absent
      simp [cornerConfig] at absent

private theorem tall_corner_config_fits {ms : Fin 4 → Mirror}
    (geo : Layout ms (-(3/5)) (17/10) 1 10) {nearFloor : ℚ}
    (nearLo : (nearFloor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤(17/10:ℝ))
    (rightLo : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    {nearSpan : Option (ℚ×ℚ)}
    (covers : ∀ l h : ℚ, nearSpan=some (l,h) →
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤(l:ℝ) ∧
        (h:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1) :
    ∀ i, (tallCornerConfig nearFloor nearSpan i).Fits (ms i) := by
  apply corner_config_fits (by simpa [Rat.cast_div,Rat.cast_neg] using geo)
    nearLo (by simpa [Rat.cast_div] using nearHi) _ covers
  intro a equals
  have ha := Option.some.inj equals
  simpa [←ha] using rightLo

/-- The test source in the upper-right corner at far height ten has
an escaping launch for every disjoint placement with the left apex
present. Splitting at a near left endpoint of 1/20 selects one of two
finite exact escape certificates. -/
theorem tall_corner_source_escapes
    {ms : Fin 4 → Mirror} (geo : Layout ms (-(3/5)) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(42/25,199/200),v⟩ := by
  by_contra trapped
  have noFan := no_fan_of_no_escape trapped
  have rightLo := ObtuseNearApexEscape.right_tip_above_apex_of_no_fan geo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apex (disjoint 0 1 (by decide)) noFan
  have nearHi := ObtuseApexDeparture.near_right_extent_of_no_fan geo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) disjoint noFan
  simp only [mul_one] at nearHi
  by_cases wide : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(1/20:ℝ)
  · obtain ⟨leftCorner,_,projection⟩ := corners_of_no_fan geo (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) disjoint noFan
    have covers := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp projection).2
    have wideHi : (42/25:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
      calc
        _ ≤ 42/25+(1-199/200)*((17/10)*10-42/25)/(10-199/200) := by norm_num
        _ ≤ _ := covers
    have floor : (-(3/5):ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
      by_contra! gap
      have hit := (ObtuseCornerReduction.horizontal_closed geo.near (-(3/5))).mpr
        ⟨gap.le,(by norm_num : (-(3/5):ℝ)≤42/25).trans wideHi⟩
      exact Set.disjoint_left.mp (disjoint 0 2 (by decide)) (by simpa using leftCorner) hit
    have fits : ∀ i, (tallCornerConfig (-(3/5)) (some (1/20,42/25)) i).Fits (ms i) := by
      apply tall_corner_config_fits geo (by simpa [Rat.cast_div,Rat.cast_neg] using floor)
        nearHi.le rightLo.le
      intro l h span
      obtain ⟨lEq,hEq⟩ := Prod.mk.inj (Option.some.inj span.symm)
      rw [lEq,hEq]
      exact ⟨by simpa [Rat.cast_div] using wide,by simpa [Rat.cast_div] using wideHi⟩
    have escapes := escapes_of_check ms _ id (fun i => ⟨i,rfl⟩) fits 6
      tallCornerWideLaunch tall_corner_wide_check
    exact trapped ⟨(-(49838/9725),-(88611/77800)),
      fun zero => (by norm_num : (-(49838/9725):ℝ)≠0) (congrArg Prod.fst zero),
      by simpa [tallCornerWideLaunch,QRay.real,ReflectingBranchCertificate.point,
        Rat.cast_div,Rat.cast_neg] using escapes⟩
  · have fits : ∀ i, (tallCornerConfig (1/20) none i).Fits (ms i) := by
      apply tall_corner_config_fits geo (by simpa [Rat.cast_div] using (lt_of_not_ge wide).le)
        nearHi.le rightLo.le
      intro l h absent
      simp at absent
    have escapes := escapes_of_check ms _ id (fun i => ⟨i,rfl⟩) fits 9
      tallCornerShortLaunch tall_corner_short_check
    exact trapped ⟨(-(245023632/3783025),-(404866879/30264200)),
      fun zero => (by norm_num : (-(245023632/3783025):ℝ)≠0) (congrArg Prod.fst zero),
      by simpa [tallCornerShortLaunch,QRay.real,ReflectingBranchCertificate.point,
        Rat.cast_div,Rat.cast_neg] using escapes⟩

#print axioms tall_corner_source_escapes


/-- With the left apex absent, the reflected direct cutoff handles
an interior right apex, and otherwise an open fan misses both tips. -/
theorem escape_without_left_apex_of_reflected_cutoff
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yLo : 0<y) (yHi : y<H) (left : (-k)*y<x) (right : x<q*y)
    (cutoff : -x≤ObtuseDirectApexRegion.sourceCutoff q k*y)
    (absent : (0,0)∉(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  apply no_fan_of_no_escape trapped
  by_cases rightApex : (0,0)∈(ms 1).reflectingSegment
  · exact ObtuseNearApexEscape.right_apex_fan_of_reflected_interior geo left right rightApex disjoint
      (fun mapped mirroredLeft mirroredRight corner apart =>
        open_fan_of_direct_cutoff mapped qPos kPos (by simpa only [mul_comm] using wide)
          yLo yHi mirroredLeft mirroredRight (MirrorSeparation.reflecting_closed corner)
          (apart 0 1 (by decide)) cutoff)
  · have leftApex : (0,0)∉(ms 0).reflectingSegment :=
      fun hit => absent (MirrorSeparation.reflecting_closed hit)
    obtain ⟨δ,pos,sign,signChoice,fan⟩ := open_escape_fan_of_apex_not_interior
      geo yLo yHi left right leftApex rightApex (disjoint 0 1 (by decide))
    exact axis_fan yLo ⟨δ,pos,sign,signChoice,fun t inside => (fan t inside).1⟩

/-- The height-ten corner source escapes for every disjoint placement,
including placements where either tilted mirror omits the apex. -/
theorem tall_corner_source_escapes_all_placements
    {ms : Fin 4 → Mirror} (geo : Layout ms (-(3/5)) (17/10) 1 10)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(42/25,199/200),v⟩ := by
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · exact tall_corner_source_escapes geo apex disjoint
  · exact escape_without_left_apex_of_reflected_cutoff geo (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [ObtuseDirectApexRegion.sourceCutoff]) apex disjoint

/-- The close-spacing escape result for every placement of the apex
on the portion of the triangle satisfying the reflected cutoff. -/
theorem close_spacing_original_slopes_all_placements_of_reflected_cutoff
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (farHigh : K≤17/16) (yLo : 0<y) (yHi : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (cutoff : -x≤ObtuseDirectApexRegion.sourceCutoff (17/10) (3/5)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · exact close_spacing_all_interior_sources_escape geo farHigh yLo yHi left right apex disjoint
  · exact escape_without_left_apex_of_reflected_cutoff geo (by norm_num) (by norm_num)
      (by norm_num) yLo yHi left right cutoff apex disjoint

#print axioms escape_without_left_apex_of_reflected_cutoff
#print axioms tall_corner_source_escapes_all_placements
#print axioms close_spacing_original_slopes_all_placements_of_reflected_cutoff


private theorem reflected_escape {ms : Fin 4 → Mirror} {x y : ℝ}
    (escapes : ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips
      (fun i => ObtuseCornerReduction.flip.mirror (ms (ObtuseApexAllSpans.swap i))) ⟨(-x,y),v⟩) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let frame := ObtuseCornerReduction.flip
  obtain ⟨w,moving,exit⟩ := escapes
  obtain ⟨v,velocity⟩ := MirrorFrame.vector_surj frame w
  refine ⟨v,(MirrorFrame.vector_ne_zero_iff frame v).mp (by rwa [velocity]),?_⟩
  apply (MirrorTipFrame.map_tip_escape_iff frame ms ⟨(x,y),v⟩).mp
  have mapped : frame.ray ⟨(x,y),v⟩=⟨(-x,y),w⟩ := by
    change (⟨frame.point (x,y),frame.vector v⟩ : Ray)=_
    rw [velocity,show frame.point (x,y)=(-x,y) from ObtuseCornerReduction.flip_point _]
  rw [mapped]
  exact ObtuseApexAllSpans.reindex_escape exit

section CloseSpacingFamily

open ReflectingPolynomialCertificate

private def closeFamilyHeight : Linear := ⟨1,1/20⟩

private def closeSourceX : Linear := .const (74/125)
private def closeSourceY : Linear := .const (199/200)

private def closeFamilyLaunch (targetX targetY : Linear) : PolynomialRay :=
  let dx := targetX.sub closeSourceX
  let dy := targetY.sub closeSourceY
  ⟨(.ofLinear closeSourceX,.ofLinear closeSourceY),(dx,dy),
    (closeSourceX.mul dy).sub (closeSourceY.mul dx)⟩

private def closeApexLaunch (height : Linear) : PolynomialRay :=
  closeFamilyLaunch (height.scale (-(680/389))) (height.scale (-(378/389)))

private def closeGapLaunch : PolynomialRay :=
  closeFamilyLaunch
    ((closeFamilyHeight.scale (-(7/85))).add (.const (-(680/389))))
    ((closeFamilyHeight.scale (-(67/34))).add (.const (-(378/389))))

private def closeConfig (height : Linear) (rightEdge floor : ℚ) (needed : Option ℚ) (i : Fin 4) : ReflectingPolynomialCertificate.ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-(17/10)),⟨none,none⟩,none⟩
  | 1 => ⟨.tilt (3/5),⟨none,none⟩,none⟩
  | 2 => ⟨.flat (.const 1),⟨some (.const floor),some (.const (3/5))⟩,
      needed.map (fun t => (Linear.const t,Linear.const rightEdge))⟩
  | _ => ⟨.flat height,⟨none,none⟩,none⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem close_family_wide :
    check (closeConfig closeFamilyHeight (74/125) (-(17/10)) (some (-(97/500)))) 4
      (closeApexLaunch (.const 1))=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem close_family_gap :
    check (closeConfig closeFamilyHeight (74/125) (-(97/500)) (some (-(469/2500)))) 4 closeGapLaunch=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem close_family_short :
    check (closeConfig closeFamilyHeight (74/125) (-(469/2500)) none) 4 (closeApexLaunch closeFamilyHeight)=true := by
  decide +kernel

private theorem close_family_launch_valid (u : ℝ) (tx ty : Linear) :
    (closeFamilyLaunch tx ty).valid u := by
  refine ⟨⟨by norm_num [closeFamilyLaunch,PolynomialRay.real,Quotient.ofLinear,Linear.const,Linear.at],
    by norm_num [closeFamilyLaunch,PolynomialRay.real,Quotient.ofLinear,Linear.const,Linear.at]⟩,?_⟩
  simp [closeFamilyLaunch,PolynomialRay.real,positionAt,directionAt,angular,ObtuseLowerGapMap.moment]

private theorem close_config_fits {ms : Fin 4 → Mirror} {K u : ℝ} {height : Linear} {rightEdge : ℚ}
    (geo : Layout ms (-(17/10)) (3/5) 1 K) (farHeight : height.at u=K)
    {floor : ℚ} (nearLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/5:ℝ))
    {needed : Option ℚ} (coverage : ∀ a : ℚ, needed=some a →
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
        (rightEdge:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1) :
    ∀ i, (closeConfig height rightEdge floor needed i).Fits u (ms i) := by
  intro i
  rcases index_values i with rfl | rfl | rfl | rfl
  · refine ⟨?_,?_,?_⟩
    · simpa [closeConfig,Support.fits,Rat.cast_neg,Rat.cast_div] using geo.left
    · intro z hit
      simp [closeConfig,Bounds.holds]
    · intro l h absent
      simp [closeConfig] at absent
  · refine ⟨?_,?_,?_⟩
    · simpa [closeConfig,Support.fits,Rat.cast_div] using geo.right
    · intro z hit
      simp [closeConfig,Bounds.holds]
    · intro l h absent
      simp [closeConfig] at absent
  · refine ⟨?_,?_,?_⟩
    · simpa [closeConfig,Support.fits,Linear.const,Linear.at] using geo.near
    · intro z hit
      have level := level_at_closed_point geo.near hit
      have present : (z.1,1)∈(ms 2).closedSegment := by rw [←level]; exact hit
      obtain ⟨lower,upper⟩ := (ObtuseCornerReduction.horizontal_closed geo.near _).mp present
      simpa [closeConfig,Bounds.holds,Support.coordReal,Linear.const,Linear.at,Rat.cast_div]
        using And.intro (nearLo.trans lower) (upper.trans nearHi)
    · intro l h span z onLine lower upper
      cases needed with
      | none => simp [closeConfig] at span
      | some a =>
        change some (.const a,.const rightEdge)=some (l,h) at span
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj span.symm)
        have level : z.2=1 := sub_eq_zero.mp (by
          simpa [closeConfig,Support.signedReal,Linear.const,Linear.at] using onLine)
        obtain ⟨minNear,maxNear⟩ := coverage a rfl
        have hlo : (a:ℝ)≤z.1 := by
          simpa [closeConfig,Support.coordReal,Linear.const,Linear.at] using lower
        have hhi : z.1≤(rightEdge:ℝ) := by
          simpa [closeConfig,Support.coordReal,Linear.const,Linear.at,Rat.cast_div]
            using upper
        have present := (ObtuseCornerReduction.horizontal_closed geo.near z.1).mpr
          ⟨minNear.trans hlo,hhi.trans maxNear⟩
        rwa [←level] at present
  · refine ⟨?_,?_,?_⟩
    · simpa [closeConfig,Support.fits,farHeight] using geo.far
    · intro z hit
      simp [closeConfig,Bounds.holds]
    · intro l h absent
      simp [closeConfig] at absent

private theorem close_family_escapes_of_check {ms : Fin 4 → Mirror} {u : ℝ}
    (pos : 0<u) (hi : u≤1) {floor : ℚ} {needed : Option ℚ} {tx ty : Linear}
    (fits : ∀ i, (closeConfig closeFamilyHeight (74/125) floor needed i).Fits u (ms i))
    (checked : check (closeConfig closeFamilyHeight (74/125) floor needed) 4 (closeFamilyLaunch tx ty)=true) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(74/125,199/200),v⟩ := by
  let r := (closeFamilyLaunch tx ty).real u
  have moving := moving_of_check pos hi checked
  have clear : EscapesWithReflectingTips ms r :=
    check_sound pos hi Function.surjective_id fits (close_family_launch_valid u tx ty) checked
  have origin : r.origin=(74/125,199/200) := by
    apply Prod.ext <;> norm_num [r,closeFamilyLaunch,PolynomialRay.real,positionAt,Quotient.at,
      Quotient.ofLinear,Linear.quad,Quadratic.at,closeSourceX,closeSourceY,Linear.const,Linear.at]
  refine ⟨r.direction,moving,?_⟩
  rw [←origin]
  exact clear

/-- At the complementary corner source, all close far heights in this
interval have some escaping ray for every disjoint placement of the mirrors. -/
theorem steep_corner_source_escapes_in_close_height_interval
    {ms : Fin 4 → Mirror} {K : ℝ} (geo : Layout ms (-(17/10)) (3/5) 1 K)
    (high : K≤21/20)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(74/125,199/200),v⟩ := by
  by_contra trapped
  let u := 20*(K-1)
  have uPos : 0<u := by dsimp [u]; linarith only [geo.heights]
  have uHi : u≤1 := by dsimp [u]; linarith only [high]
  have farHeight : closeFamilyHeight.at u=K := by
    norm_num [closeFamilyHeight,Linear.at,u,Rat.cast_div]
    ring
  have noFan := no_fan_of_no_escape trapped
  have nearHi := ObtuseApexDeparture.near_right_extent_of_no_fan geo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) disjoint noFan
  simp only [mul_one] at nearHi
  obtain ⟨leftCorner,_,projection⟩ := corners_of_no_fan geo (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) disjoint noFan
  have covers := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp projection).2
  have coverX : (74/125:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    refine (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) ?_) ?_)).trans covers
    · nlinarith only [geo.heights]
    · linarith only [geo.heights]
  have floor : (-(17/10):ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    by_contra! gap
    have hit := (ObtuseCornerReduction.horizontal_closed geo.near (-(17/10))).mpr
      ⟨gap.le,(by norm_num : (-(17/10):ℝ)≤74/125).trans coverX⟩
    exact Set.disjoint_left.mp (disjoint 0 2 (by decide)) (by simpa using leftCorner) hit
  by_cases wide : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(-(97/500):ℝ)
  · apply trapped (close_family_escapes_of_check uPos uHi
      (close_config_fits geo farHeight (by simpa [Rat.cast_neg,Rat.cast_div] using floor) nearHi.le ?_)
      close_family_wide)
    intro a eq
    obtain rfl := Option.some.inj eq
    exact ⟨by simpa [Rat.cast_neg,Rat.cast_div] using wide,by simpa [Rat.cast_div] using coverX⟩
  by_cases gap : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(-(469/2500):ℝ)
  · apply trapped (close_family_escapes_of_check uPos uHi
      (close_config_fits geo farHeight
        (by simpa [Rat.cast_neg,Rat.cast_div] using (lt_of_not_ge wide).le) nearHi.le ?_)
      close_family_gap)
    intro a eq
    obtain rfl := Option.some.inj eq
    exact ⟨by simpa [Rat.cast_neg,Rat.cast_div] using gap,by simpa [Rat.cast_div] using coverX⟩
  · apply trapped (close_family_escapes_of_check uPos uHi
      (close_config_fits geo farHeight
        (by simpa [Rat.cast_neg,Rat.cast_div] using (lt_of_not_ge gap).le) nearHi.le ?_)
      close_family_short)
    intro a absent
    simp at absent

/-- The upper-left source escapes for arbitrary disjoint segment
placements throughout the full range of spacings up to 5%. -/
theorem left_corner_source_escapes_in_close_height_interval
    {ms : Fin 4 → Mirror} {K : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤21/20)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(-(74/125),199/200),v⟩ := by
  apply reflected_escape
  rw [neg_neg]
  exact steep_corner_source_escapes_in_close_height_interval
    (by simpa only [neg_neg] using flipped_layout geo) high (flipped_disjoint disjoint)

/-- Fixed-height form of the complementary corner escape theorem. -/
theorem steep_corner_source_escapes_all_placements
    {ms : Fin 4 → Mirror} (geo : Layout ms (-(17/10)) (3/5) 1 (21/20))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(74/125,199/200),v⟩ :=
  steep_corner_source_escapes_in_close_height_interval geo le_rfl disjoint

/-- Fixed-height form of the upper-left corner escape theorem. -/
theorem left_corner_close_sample_escapes_all_placements
    {ms : Fin 4 → Mirror} (geo : Layout ms (-(3/5)) (17/10) 1 (21/20))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(-(74/125),199/200),v⟩ :=
  left_corner_source_escapes_in_close_height_interval geo le_rfl disjoint

#print axioms left_corner_source_escapes_in_close_height_interval
#print axioms left_corner_close_sample_escapes_all_placements

end CloseSpacingFamily


section CloseSourceRectangles

open ReflectingPolynomialCertificate
open ReflectingPolynomialCertificate.SourceBox (BoxRay Corner Parameter lin mix pointAt quad rayAt valid)

private inductive MiddleAim
  | farCorner
  | farApex

private structure CloseSourceBox where
  west : ℚ
  east : ℚ
  south : ℚ
  north : ℚ
  spacing : ℚ
  useRatio : Bool
  aim : MiddleAim
  middleUpper : ℚ

private def CloseSourceBox.coverRight (b : CloseSourceBox) : ℚ :=
  if b.useRatio then b.west*b.south else b.west

private noncomputable def CloseSourceBox.horizontal (b : CloseSourceBox) (x y : ℝ) : ℝ :=
  if b.useRatio then x*y else x

private def CloseSourceBox.height (b : CloseSourceBox) : Linear := ⟨1,b.spacing⟩

private def CloseSourceBox.coordinate (b : CloseSourceBox) (x y : ℚ) : Linear :=
  .const (if b.useRatio then x*y else x)

private def CloseSourceBox.sourceX (b : CloseSourceBox) : Corner → Linear
  | .sw => b.coordinate b.west b.south
  | .nw => b.coordinate b.west b.north
  | .se => b.coordinate b.east b.south
  | .ne => b.coordinate b.east b.north

private def CloseSourceBox.sourceY (b : CloseSourceBox) (i : Corner) : Linear :=
  .const (match i with | .sw | .se => b.south | _ => b.north)

private def CloseSourceBox.launch (b : CloseSourceBox) (tx ty : Linear) : BoxRay := fun i =>
  let x := b.sourceX i
  let y := b.sourceY i
  ⟨⟨x.quad,y.quad,.const 1⟩,(tx.sub x,ty.sub y),(ty.mul x).sub (tx.mul y)⟩

private def CloseSourceBox.wideRay (b : CloseSourceBox) : BoxRay :=
  b.launch (.const (-(680/389))) (.const (-(378/389)))

private def CloseSourceBox.middleTarget (b : CloseSourceBox) : PolynomialDirection :=
  match b.aim with
  | .farCorner =>
    ((b.height.scale (-(7/85))).add (.const (-(680/389))),
     (b.height.scale (-(67/34))).add (.const (-(378/389))))
  | .farApex =>
    -- The apex unfolded through far, left, far, then left in reverse flight order.
    (b.height.scale (-(521560/151321)),b.height.scale (12716/151321))

private def CloseSourceBox.middleBudget (b : CloseSourceBox) : ℕ :=
  match b.aim with
  | .farCorner => 4
  | .farApex => 6

private def CloseSourceBox.gapRay (b : CloseSourceBox) : BoxRay :=
  b.launch b.middleTarget.1 b.middleTarget.2

private def CloseSourceBox.shortRay (b : CloseSourceBox) : BoxRay :=
  b.launch (b.height.scale (-(680/389))) (b.height.scale (-(378/389)))

private def CloseSourceBox.Certified (b : CloseSourceBox) : Prop :=
  0<b.spacing ∧ b.west<b.east ∧ b.south<b.north ∧ 0<b.west ∧ 0<b.south ∧
    SourceBox.check (closeConfig b.height b.coverRight (-(17/10)) (some (-(1/5)))) 4 b.wideRay=true ∧
    SourceBox.check (closeConfig b.height b.coverRight (-(1/5)) (some b.middleUpper))
      b.middleBudget b.gapRay=true ∧
    SourceBox.check (closeConfig b.height b.coverRight b.middleUpper none) 4 b.shortRay=true

private theorem box_launch_valid (p : Parameter) (b : CloseSourceBox) (tx ty : Linear) :
    valid p (b.launch tx ty) := by
  refine ⟨by simp [CloseSourceBox.launch],?_⟩
  simp [CloseSourceBox.launch,rayAt,pointAt,angular,ObtuseLowerGapMap.moment,lin]
  ring

private theorem box_launch_origin (p : Parameter) (b : CloseSourceBox) (tx ty : Linear) :
    (rayAt p (b.launch tx ty)).origin=
      (b.horizontal (mix p.x b.west b.east) (mix p.y b.south b.north),mix p.y b.south b.north) := by
  cases e : b.useRatio <;> apply Prod.ext <;>
    simp [rayAt,CloseSourceBox.launch,pointAt,lin,quad,SourceBox.blend,mix,
      CloseSourceBox.sourceX,CloseSourceBox.sourceY,CloseSourceBox.coordinate,CloseSourceBox.horizontal,e,
      Linear.at,Linear.const,Quadratic.at,Linear.quad,Rat.cast_mul] <;> ring

private theorem mix_parameter {l h v : ℝ} (width : l<h) (lo : l≤v) (hi : v≤h) :
    ∃ a∈Set.Icc (0:ℝ) 1, mix a l h=v := by
  let a := (v-l)/(h-l)
  have pos : 0<h-l := sub_pos.mpr width
  refine ⟨a,⟨div_nonneg (sub_nonneg.mpr lo) pos.le,(div_le_one pos).mpr (by linarith only [hi])⟩,?_⟩
  have calcA : a*(h-l)=v-l := div_mul_cancel₀ _ pos.ne'
  dsimp [mix]
  linarith only [calcA]

private theorem box_launch_escapes_of_check {ms : Fin 4 → Mirror} {p : Parameter}
    {x y : ℝ} {b : CloseSourceBox}
    (xEq : b.horizontal (mix p.x b.west b.east) (mix p.y b.south b.north)=x)
    (yEq : mix p.y b.south b.north=y)
    {floor : ℚ} {needed : Option ℚ} {tx ty : Linear} {budget : ℕ}
    (fits : ∀ i, (closeConfig b.height b.coverRight floor needed i).Fits p.u (ms i))
    (checked : SourceBox.check (closeConfig b.height b.coverRight floor needed) budget
      (b.launch tx ty)=true) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let r := rayAt p (b.launch tx ty)
  have moving := SourceBox.moving_of_check p checked
  have escape : EscapesWithReflectingTips ms r :=
    SourceBox.check_sound p Function.surjective_id fits (box_launch_valid p b tx ty) checked
  have origin : r.origin=(x,y) := by rw [box_launch_origin,xEq,yEq]
  refine ⟨r.direction,moving,?_⟩
  rw [←origin]
  exact escape

private theorem box_escape {ms : Fin 4 → Mirror} {K x y t : ℝ} {b : CloseSourceBox}
    (cert : b.Certified)
    (geo : Layout ms (-(17/10)) (3/5) 1 K) (high : K≤1+(b.spacing:ℝ))
    (xBounds : t∈Set.Icc (b.west:ℝ) b.east) (yBounds : y∈Set.Icc (b.south:ℝ) b.north)
    (mappedX : b.horizontal t y=x) (yBelow : y<1) (right : x<(3/5:ℝ)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨spacingPos,xWidth,yWidth,westPos,southPos,wideCert,gapCert,shortCert⟩ := cert
  have yPos : 0<y := (Rat.cast_pos.mpr southPos).trans_le yBounds.1
  have coverLeft : (b.coverRight:ℝ)≤x := by
    rw [←mappedX]
    cases h : b.useRatio
    · simpa [CloseSourceBox.coverRight,CloseSourceBox.horizontal,h] using xBounds.1
    · simpa [CloseSourceBox.coverRight,CloseSourceBox.horizontal,h,Rat.cast_mul] using
        (mul_le_mul xBounds.1 yBounds.1 (Rat.cast_pos.mpr southPos).le
          ((Rat.cast_pos.mpr westPos).trans_le xBounds.1).le)
  have coverPos : 0<b.coverRight := by
    cases h : b.useRatio
    · simpa [CloseSourceBox.coverRight,h] using westPos
    · simpa [CloseSourceBox.coverRight,h] using mul_pos westPos southPos
  have xPos := (Rat.cast_pos.mpr coverPos).trans_le coverLeft
  have left : (-(17/10):ℝ)*y<x := by nlinarith only [xPos,yPos]
  let u := (K-1)/(b.spacing:ℝ)
  have hPos : (0:ℝ)<(b.spacing:ℝ) := Rat.cast_pos.mpr spacingPos
  have uPos : 0<u := div_pos (sub_pos.mpr geo.heights) hPos
  have uHi : u≤1 := (div_le_one hPos).mpr (by linarith only [high])
  have farHeight : b.height.at u=K := by
    have reconstruct : u*(b.spacing:ℝ)=K-1 := div_mul_cancel₀ _ hPos.ne'
    norm_num [CloseSourceBox.height,Linear.at]
    linarith only [reconstruct]
  obtain ⟨ax,hx,xEq⟩ := mix_parameter (Rat.cast_lt.mpr xWidth) xBounds.1 xBounds.2
  obtain ⟨ay,hy,yEq⟩ := mix_parameter (Rat.cast_lt.mpr yWidth) yBounds.1 yBounds.2
  let param : Parameter := ⟨u,ax,ay,uPos,uHi,hx,hy⟩
  have evalX : b.horizontal (mix param.x b.west b.east) (mix param.y b.south b.north)=x := by
    change b.horizontal (mix ax b.west b.east) (mix ay b.south b.north)=x
    rwa [xEq,yEq]
  by_contra trapped
  have noFan := no_fan_of_no_escape trapped
  have nearHi := ObtuseApexDeparture.near_right_extent_of_no_fan geo
    (by norm_num) (by norm_num) (by norm_num) yPos yBelow left right disjoint noFan
  simp only [mul_one] at nearHi
  obtain ⟨leftCorner,_,projection⟩ := corners_of_no_fan geo (by norm_num) (by norm_num)
    yPos yBelow (by norm_num) left right disjoint noFan
  have covers := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp projection).2
  have coverX : x≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    refine (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr yBelow.le) ?_) ?_)).trans covers
    · linarith only [right,yBelow,geo.heights]
    · linarith only [yBelow,geo.heights]
  have floor : (-(17/10):ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    by_contra! gap
    have xAbove : (-(17/10):ℝ)≤x := by
      linarith only [xPos]
    have hit := (ObtuseCornerReduction.horizontal_closed geo.near (-(17/10))).mpr
      ⟨gap.le,xAbove.trans coverX⟩
    exact Set.disjoint_left.mp (disjoint 0 2 (by decide)) (by simpa using leftCorner) hit
  by_cases wide : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(-(1/5):ℝ)
  · apply trapped (box_launch_escapes_of_check (p := param) evalX yEq
      (close_config_fits geo farHeight (by simpa [Rat.cast_neg,Rat.cast_div] using floor) nearHi.le ?_)
      wideCert)
    intro a eq
    obtain rfl := Option.some.inj eq
    exact ⟨by simpa [Rat.cast_neg,Rat.cast_div] using wide,coverLeft.trans coverX⟩
  by_cases gap : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(b.middleUpper:ℝ)
  · apply trapped (box_launch_escapes_of_check (p := param) evalX yEq
      (close_config_fits geo farHeight
        (by simpa [Rat.cast_neg,Rat.cast_div] using (lt_of_not_ge wide).le) nearHi.le ?_)
      (show SourceBox.check (closeConfig b.height b.coverRight (-(1/5)) (some b.middleUpper))
        b.middleBudget (b.launch b.middleTarget.1 b.middleTarget.2)=true from gapCert))
    intro a eq
    obtain rfl := Option.some.inj eq
    exact ⟨gap,coverLeft.trans coverX⟩
  · apply trapped (box_launch_escapes_of_check (p := param) evalX yEq
      (close_config_fits geo farHeight
        (lt_of_not_ge gap).le nearHi.le ?_)
      shortCert)
    intro a absent
    simp at absent

private def narrowCloseBox : CloseSourceBox := ⟨589/1000,593/1000,993/1000,998/1000,1/20,false,.farCorner,-(9/50)⟩
private def middleCloseBox : CloseSourceBox := ⟨584/1000,594/1000,992/1000,998/1000,9/200,false,.farCorner,-(9/50)⟩
private def widestCloseBox : CloseSourceBox := ⟨578/1000,594/1000,992/1000,999/1000,1/30,false,.farCorner,-(9/50)⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
private theorem narrow_close_box_checked : narrowCloseBox.Certified := by
  unfold CloseSourceBox.Certified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
private theorem middle_close_box_checked : middleCloseBox.Certified := by
  unfold CloseSourceBox.Certified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
private theorem widest_close_box_checked : widestCloseBox.Certified := by
  unfold CloseSourceBox.Certified
  decide +kernel

private theorem left_box_escape {ms : Fin 4 → Mirror} {K x y : ℝ} {b : CloseSourceBox}
    (cert : b.Certified) (absolute : b.useRatio=false)
    (below : b.north<1) (inside : b.east<3/5*b.south)
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (high : K≤1+(b.spacing:ℝ))
    (xBounds : x∈Set.Icc (-(b.east:ℝ)) (-(b.west:ℝ)))
    (yBounds : y∈Set.Icc (b.south:ℝ) b.north)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply reflected_escape
  exact box_escape cert (t := -x) (by simpa only [neg_neg] using flipped_layout geo) high
    ⟨by linarith only [xBounds.2],by linarith only [xBounds.1]⟩ yBounds
    (by simp [CloseSourceBox.horizontal,absolute]) (yBounds.2.trans_lt (by exact_mod_cast below))
    (by
      have line : (b.east:ℝ)<((3/5*b.south:ℚ):ℝ) := Rat.cast_lt.mpr inside
      push_cast at line
      linarith only [xBounds.1,yBounds.1,line])
    (flipped_disjoint disjoint)

/-- Every source in any of these three rectangles has an escaping launch for
all disjoint placements with the stated supporting lines and spacing.
The rectangles grow as the allowed separation of the horizontal lines decreases. -/
theorem left_corner_sources_escape_in_close_height_rectangles
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (region :
      (K≤21/20 ∧ x∈Set.Icc (-(593/1000):ℝ) (-(589/1000)) ∧ y∈Set.Icc (993/1000:ℝ) (998/1000)) ∨
      (K≤209/200 ∧ x∈Set.Icc (-(594/1000):ℝ) (-(584/1000)) ∧ y∈Set.Icc (992/1000:ℝ) (998/1000)) ∨
      (K≤31/30 ∧ x∈Set.Icc (-(594/1000):ℝ) (-(578/1000)) ∧ y∈Set.Icc (992/1000:ℝ) (999/1000)))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  rcases region with ⟨high,xBounds,yBounds⟩ | ⟨high,xBounds,yBounds⟩ | ⟨high,xBounds,yBounds⟩
  · exact left_box_escape narrow_close_box_checked rfl (by norm_num [narrowCloseBox])
      (by norm_num [narrowCloseBox]) geo
      (by norm_num [narrowCloseBox,Rat.cast_div]; linarith only [high])
      (by simpa [narrowCloseBox,Rat.cast_div] using xBounds)
      (by simpa [narrowCloseBox,Rat.cast_div] using yBounds) disjoint
  · exact left_box_escape middle_close_box_checked rfl (by norm_num [middleCloseBox])
      (by norm_num [middleCloseBox]) geo
      (by norm_num [middleCloseBox,Rat.cast_div]; linarith only [high])
      (by simpa [middleCloseBox,Rat.cast_div] using xBounds)
      (by simpa [middleCloseBox,Rat.cast_div] using yBounds) disjoint
  · exact left_box_escape widest_close_box_checked rfl (by norm_num [widestCloseBox])
      (by norm_num [widestCloseBox]) geo
      (by norm_num [widestCloseBox,Rat.cast_div]; linarith only [high])
      (by simpa [widestCloseBox,Rat.cast_div] using xBounds)
      (by simpa [widestCloseBox,Rat.cast_div] using yBounds) disjoint

#print axioms left_corner_sources_escape_in_close_height_rectangles


private theorem original_escape_of_reflected_near_cutoff
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (leftApexCase : (0,0)∈(ms 0).closedSegment → K≤17/16 ∨ y≤1144/1167)
    (yPos : 0<y) (yBelow : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (cutoff : -x≤(1133/1965:ℝ)*(2-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases leftApex : (0,0)∈(ms 0).closedSegment
  · rcases leftApexCase leftApex with close | low
    · exact close_spacing_all_interior_sources_escape geo close yPos yBelow left right leftApex disjoint
    · exact escape_for_original_slopes geo yPos low left right leftApex disjoint
  by_cases rightApex : (0,0)∈(ms 1).closedSegment
  · apply ObtuseNearApexEscape.escape_with_right_apex geo
      (by norm_num) (by norm_num) (by norm_num) yPos yBelow left right rightApex
    simp only [mul_one]
    by_cases sign : x≤0
    · right
      refine ⟨sign,?_,Or.inr (by linarith only [left,yBelow])⟩
      norm_num [ObtuseDirectApexRegion.sourceCutoff] at cutoff ⊢
      linarith only [cutoff]
    · left
      norm_num [ObtuseDirectApexRegion.sourceCutoff]
      linarith only [sign,yPos]
  by_contra trapped
  apply no_fan_of_no_escape trapped
  have leftTip : (0,0)∉(ms 0).reflectingSegment :=
    fun hit => leftApex (MirrorSeparation.reflecting_closed hit)
  have rightTip : (0,0)∉(ms 1).reflectingSegment :=
    fun hit => rightApex (MirrorSeparation.reflecting_closed hit)
  obtain ⟨δ,pos,sign,signChoice,fan⟩ := open_escape_fan_of_apex_not_interior
    geo yPos yBelow left right leftTip rightTip (disjoint 0 1 (by decide))
  exact axis_fan yPos ⟨δ,pos,sign,signChoice,fun t inside => (fan t inside).1⟩

/-- At the original tilted slopes, all source positions below the
stated height escape for arbitrary spacing and arbitrary apex placement. -/
theorem original_slopes_lower_sources_escape_all_spacings
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (yHigh : y≤1133/1156) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply original_escape_of_reflected_near_cutoff geo (fun _ => Or.inr (by linarith only [yHigh]))
    yPos (by linarith only [yHigh]) left right _ disjoint
  linarith only [left,yHigh]

private def upperWedge : CloseSourceBox := ⟨1133/1965,3/5,1133/1156,1,53/5,true,.farApex,0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
private theorem upper_wedge_checked : upperWedge.Certified := by
  unfold CloseSourceBox.Certified
  decide +kernel

private theorem upper_left_corner_escapes
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤58/5) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (beyond : (1133/1965:ℝ)*(2-y)< -x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have mirroredRight : -x<(3/5:ℝ)*y := by linarith only [left]
  have nearTop : (1133/1156:ℝ)<y := by linarith only [beyond,mirroredRight]
  have ratioLow : (1133/1965:ℝ)≤ -x/y := by
    apply (le_div_iff₀ yPos).mpr
    linarith only [beyond,yBelow]
  have ratioHigh : -x/y≤(3/5:ℝ) := (div_le_iff₀ yPos).mpr mirroredRight.le
  apply reflected_escape
  refine box_escape upper_wedge_checked (t := -x/y)
    (by simpa only [neg_neg] using flipped_layout geo) ?_ ?_ ?_ ?_ yBelow mirroredRight
    (flipped_disjoint disjoint)
  · norm_num [upperWedge,Rat.cast_div]
    linarith only [high]
  · simpa [upperWedge,Rat.cast_div] using And.intro ratioLow ratioHigh
  · simpa [upperWedge,Rat.cast_div] using And.intro nearTop.le yBelow.le
  · simp [CloseSourceBox.horizontal,upperWedge,div_mul_cancel₀ _ yPos.ne']

/-- When the left tilted mirror omits the apex, the original slopes
admit escape throughout the interior at spacings up to 58/5. -/
theorem original_slopes_escape_without_left_apex_up_to_far_height
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤58/5) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (absent : (0,0)∉(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases cutoff : -x≤(1133/1965:ℝ)*(2-y)
  · exact original_escape_of_reflected_near_cutoff geo (fun apex => (absent apex).elim)
      yPos yBelow left right cutoff disjoint
  · exact upper_left_corner_escapes geo high yPos yBelow left (lt_of_not_ge cutoff) disjoint


private def shallowUpperWedge : CloseSourceBox :=
  ⟨286/175,17/10,1144/1167,1,107/1000,true,.farCorner,0⟩

/-- The far-left corner reflected across the right tilt, far horizontal,
and left tilt, in reverse order of the intended flight. -/
private def shallowFarTarget (height : Linear) : PolynomialDirection :=
  (height.scale (-(96889/33065)),height.scale (5969/6613))

private def shallowFarRay (b : CloseSourceBox) : BoxRay :=
  b.launch (shallowFarTarget b.height).1 (shallowFarTarget b.height).2

private def shallowFarConfig (height : Linear) (floor : ℚ) (span : Option ℚ) (i : Fin 4) :
    ReflectingPolynomialCertificate.ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-(3/5)),⟨none,none⟩,none⟩
  | 1 => ⟨.tilt (17/10),⟨some (.const 0),none⟩,none⟩
  | 2 => ⟨.flat (.const 1),⟨some (.const floor),some (.const (17/10))⟩,
      span.map (fun a => (.const a,.const ((286/175)*(1144/1167))))⟩
  | _ => ⟨.flat height,⟨none,none⟩,none⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
private theorem shallow_far_certificate :
    SourceBox.checkAfterFirst (shallowFarConfig shallowUpperWedge.height 0 none) 0 6
      (shallowFarRay shallowUpperWedge)=true := by decide +kernel

private theorem shallow_far_config_fits {ms : Fin 4 → Mirror} {K u : ℝ} {height : Linear}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (hEq : height.at u=K)
    (rightLo : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    {floor : ℚ} (nearLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤(17/10:ℝ))
    {span : Option ℚ} (covers : ∀ a : ℚ, span=some a →
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
      ((286/175)*(1144/1167):ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1) :
    ∀ i, (shallowFarConfig height floor span i).Fits u (ms i) := by
  intro i
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact ⟨by simpa [shallowFarConfig,Support.fits,Rat.cast_neg,Rat.cast_div] using geo.left,
      by simp [shallowFarConfig,Bounds.holds],by simp [shallowFarConfig]⟩
  · refine ⟨by simpa [shallowFarConfig,Support.fits,Rat.cast_div] using geo.right,?_,
      by simp [shallowFarConfig]⟩
    intro z hit
    simpa [shallowFarConfig,Bounds.holds,Support.coordReal,Linear.const,Linear.at] using
      rightLo.trans (height_range hit).1
  · refine ⟨by simpa [shallowFarConfig,Support.fits,Linear.const,Linear.at] using geo.near,?_,?_⟩
    · intro z hit
      have level := level_at_closed_point geo.near hit
      have present : (z.1,1)∈(ms 2).closedSegment := by rw [←level]; exact hit
      obtain ⟨lo,hi⟩ := (ObtuseCornerReduction.horizontal_closed geo.near _).mp present
      simpa [shallowFarConfig,Bounds.holds,Support.coordReal,Linear.const,Linear.at,Rat.cast_div] using
        And.intro (nearLo.trans lo) (hi.trans nearHi)
    · intro l h eq z sign lower upper
      cases span with
      | none => simp [shallowFarConfig] at eq
      | some a =>
        change some (.const a,.const ((286/175)*(1144/1167)))=some (l,h) at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
        obtain ⟨lo,hi⟩ := covers a rfl
        have level : z.2=1 := sub_eq_zero.mp (by
          simpa [shallowFarConfig,Support.signedReal,Linear.const,Linear.at] using sign)
        have lower' : (a:ℝ)≤z.1 := by
          simpa [shallowFarConfig,Support.coordReal,Linear.const,Linear.at] using lower
        have upper' : z.1≤((286/175)*(1144/1167):ℝ) := by
          simpa [shallowFarConfig,Support.coordReal,Linear.const,Linear.at,Rat.cast_div,Rat.cast_mul]
            using upper
        have good := (ObtuseCornerReduction.horizontal_closed geo.near z.1).mpr
          ⟨lo.trans lower',upper'.trans hi⟩
        rwa [←level] at good
  · exact ⟨by simpa [shallowFarConfig,Support.fits,hEq] using geo.far,
      by simp [shallowFarConfig,Bounds.holds],by simp [shallowFarConfig]⟩

private theorem left_first_toward_low_target {ms : Fin 4 → Mirror} {p q K : ℝ} {source target : Point}
    (geo : Layout ms p q 1 K)
    (sourceLow : 0≤source.2) (sourceHigh : source.2<1)
    (targetLow : 0≤target.2) (targetHigh : target.2<1)
    (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (targetLeft : sideValue p target<0) (targetRight : sideValue q target<0)
    (apex : (0,0)∈(ms 0).closedSegment) (leftCorner : (p,1)∈(ms 0).closedSegment) :
    ∃ t, ClosedFirst ms ⟨source,(target.1-source.1,target.2-source.2)⟩ 0 t := by
  let r : Ray := ⟨source,(target.1-source.1,target.2-source.2)⟩
  have rate (s : ℝ) : sideValue s r.direction=sideValue s target-sideValue s source := by
    dsimp [r,sideValue]
    ring
  have leftRate : sideValue p r.direction<0 := by rw [rate]; linarith only [sourceLeft,targetLeft]
  let t := sideValue p source/(sideValue p source-sideValue p target)
  have den : 0<sideValue p source-sideValue p target := by linarith only [sourceLeft,targetLeft]
  have tPos : 0<t := div_pos sourceLeft den
  have tHi : t<1 := (div_lt_one den).mpr (by linarith only [targetLeft])
  have mulT : t*(sideValue p source-sideValue p target)=sideValue p source :=
    div_mul_cancel₀ _ den.ne'
  let z := advance r.origin r.direction t
  have zLine : z.1=p*z.2 := by
    have sideZero : sideValue p z=0 := by
      change sideValue p (advance r.origin r.direction t)=0
      rw [sideValue_advance,rate]
      change sideValue p source+t*(sideValue p target-sideValue p source)=0
      linarith only [mulT]
    exact sub_eq_zero.mp sideZero
  have heightBounds {s : ℝ} (lo : 0≤s) (hi : s<1) :
      0≤(advance r.origin r.direction s).2 ∧ (advance r.origin r.direction s).2<1 := by
    change 0≤source.2+s*(target.2-source.2) ∧ source.2+s*(target.2-source.2)<1
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hi.le) sourceLow,mul_nonneg lo targetLow]
    · nlinarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr sourceHigh),
        mul_nonneg lo (sub_nonneg.mpr targetHigh.le)]
  obtain ⟨zLo,zHi⟩ := heightBounds tPos.le tHi
  have leftMember : z∈(ms 0).closedSegment := by
    have bottom := (height_range apex).1
    have top := (height_range leftCorner).2
    have actual := tilted_closed geo.left (bottom.trans zLo) (zHi.le.trans top)
    rw [←zLine] at actual
    exact actual
  have contact : ClosedContact r (ms 0) t :=
    ⟨tPos,leftMember,transverse_to_tilt geo.left leftRate.ne⟩
  refine ⟨t,contact,?_⟩
  intro i s earlier hit
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact earlier.ne (closed_contact_time_unique hit contact)
  · have eq := tilt_hit_eq geo.right hit
    rw [rate] at eq
    change sideValue q source+s*(sideValue q target-sideValue q source)=0 at eq
    have remains := mul_neg_of_pos_of_neg (sub_pos.mpr (earlier.trans tHi)) sourceRight
    nlinarith only [eq,remains,mul_neg_of_pos_of_neg hit.1 targetRight]
  · have below := (heightBounds hit.1.le (earlier.trans tHi)).2
    exact below.ne (level_at_closed_point geo.near hit.2.1)
  · have below := (heightBounds hit.1.le (earlier.trans tHi)).2.trans geo.heights
    exact below.ne (level_at_closed_point geo.far hit.2.1)

private theorem shallow_upper_corner_cases
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yBelow : y<1)
    (right : x<(17/10)*y) (beyond : (286/175:ℝ)*(2-y)<x)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (shortEscape : 0≤min (ms 2).startPoint.1 (ms 2).endPoint.1 →
      max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10 →
      0≤min (ms 1).startPoint.2 (ms 1).endPoint.2 →
      x≤max (ms 2).startPoint.1 (ms 2).endPoint.1 →
      ((-(3/5):ℝ),1)∈(ms 0).closedSegment →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have xLow : (286/175:ℝ)<x := by linarith only [beyond,yBelow]
  have yLow : (1144/1167:ℝ)<y := by linarith only [beyond,right]
  have xPos : 0<x := by linarith only [xLow]
  have yPos : 0<y := by linarith only [yLow]
  have left : (-(3/5))*y<x := by linarith only [xPos,yPos]
  have KPos : 0<K := zero_lt_one.trans geo.heights
  by_contra trapped
  have noFan := no_fan_of_no_escape trapped
  have rightLo := ObtuseNearApexEscape.right_tip_above_apex_of_no_fan geo
    (by norm_num) (by norm_num) yPos yBelow left right apex (disjoint 0 1 (by decide)) noFan
  obtain ⟨leftCorner,_,projection⟩ := corners_of_no_fan geo (by norm_num) (by norm_num)
    yPos yBelow (by norm_num) left right disjoint noFan
  have nearHi := ObtuseApexDeparture.near_right_extent_of_no_fan geo
    (by norm_num) (by norm_num) (by norm_num) yPos yBelow left right disjoint noFan
  simp only [mul_one] at nearHi
  have coverX : x≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    have reaches := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp projection).2
    refine (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr yBelow.le) ?_) ?_)).trans reaches
    · linarith only [right,yBelow,geo.heights]
    · linarith only [yBelow,geo.heights]
  by_cases wide : min (ms 2).startPoint.1 (ms 2).endPoint.1≤0
  · let slopes : CloseSlopes (3/5) (17/10) :=
      ⟨by norm_num,by norm_num,by norm_num,by norm_num⟩
    let g := closeAimStart (3/5) (17/10)
    have direction : g.1-x<0 := by
      have limit := slopes.startAim.1.1
      change (343/100:ℝ)≤-g.1 at limit
      linarith only [xPos,limit]
    exact trapped ⟨(g.1-x,g.2-y),fun stop => direction.ne (congrArg Prod.fst stop),
      close_aim_initial_escapes geo slopes (by linarith only [xLow]) (by linarith only [yLow])
        yBelow right ⟨wide,(by linarith only [xLow] : (1:ℝ)≤x).trans coverX⟩ rightLo⟩
  exact trapped (shortEscape (lt_of_not_ge wide).le nearHi.le rightLo.le coverX (by simpa using leftCorner))

private theorem shallow_upper_corner_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤1107/1000) (yBelow : y<1)
    (right : x<(17/10)*y) (beyond : (286/175:ℝ)*(2-y)<x)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
  intro nearLo nearHi rightLo _ leftCorner
  have xPos : 0<x := by linarith only [beyond,yBelow]
  have yLow : (1144/1167:ℝ)<y := by linarith only [beyond,right]
  have yPos : 0<y := by linarith only [yLow]
  have left : (-(3/5))*y<x := by linarith only [xPos,yPos]
  have KPos := zero_lt_one.trans geo.heights
  let b := shallowUpperWedge
  let u := (1000/107)*(K-1)
  have uPos : 0<u := by dsimp [u]; linarith only [geo.heights]
  have uHi : u≤1 := by dsimp [u]; linarith only [high]
  have height : b.height.at u=K := by
    norm_num [b,shallowUpperWedge,CloseSourceBox.height,Linear.at,u]
    ring
  have lower : (286/175:ℝ)≤x/y := by
    apply (le_div_iff₀ yPos).mpr
    linarith only [beyond,yBelow]
  have upper : x/y≤(17/10:ℝ) := (div_le_iff₀ yPos).mpr right.le
  obtain ⟨a,ha,eX⟩ := mix_parameter (by norm_num : (286/175:ℝ)<17/10) lower upper
  obtain ⟨c,hc,eY⟩ := mix_parameter (by norm_num : (1144/1167:ℝ)<1) yLow.le yBelow.le
  let param : Parameter := ⟨u,a,c,uPos,uHi,ha,hc⟩
  let tx := (shallowFarTarget b.height).1
  let ty := (shallowFarTarget b.height).2
  let r := rayAt param (b.launch tx ty)
  let g : Point := (-(96889/33065)*K,(5969/6613)*K)
  have eqOrigin : r.origin=(x,y) := by
    change (rayAt param (b.launch tx ty)).origin=_
    rw [box_launch_origin]
    have ax : mix param.x b.west b.east=x/y := by
      simpa [param,b,shallowUpperWedge,Rat.cast_div] using eX
    have ay : mix param.y b.south b.north=y := by
      simpa [param,b,shallowUpperWedge,Rat.cast_div] using eY
    rw [ax,ay]
    simp [CloseSourceBox.horizontal,b,shallowUpperWedge,div_mul_cancel₀ _ yPos.ne']
  have eqDirection : r.direction=(g.1-x,g.2-y) := by
    have formula : r.direction=(tx.at u-r.origin.1,ty.at u-r.origin.2) := by
      apply Prod.ext <;>
        simp [r,rayAt,CloseSourceBox.launch,pointAt,param,lin,SourceBox.blend,mix] <;> ring
    rw [formula,eqOrigin]
    have scaledAt (a : ℚ) : (b.height.scale a).at u=(a:ℝ)*K := by
      rw [←height]
      simp [Linear.scale,Linear.at]
      ring
    have atX : tx.at u=g.1 := by
      simpa [tx,shallowFarTarget,g,Rat.cast_neg,Rat.cast_div] using scaledAt (-(96889/33065))
    have atY : ty.at u=g.2 := by
      simpa [ty,shallowFarTarget,g,Rat.cast_div] using scaledAt (5969/6613)
    rw [atX,atY]
  have eqRay : r=⟨(x,y),(g.1-x,g.2-y)⟩ := ray_eq eqOrigin eqDirection
  obtain ⟨t,first⟩ := left_first_toward_low_target geo (source := (x,y)) (target := g)
    yPos.le yBelow (by dsimp [g]; linarith only [KPos]) (by dsimp [g]; linarith only [high])
    (by dsimp [sideValue]; linarith only [left]) (by dsimp [sideValue]; linarith only [right])
    (by dsimp [g,sideValue]; linarith only [KPos]) (by dsimp [g,sideValue]; linarith only [KPos])
    apex (by simpa using leftCorner)
  have fits := shallow_far_config_fits geo height rightLo (floor := 0)
    (by simpa using nearLo) nearHi (span := none) (by simp)
  have escape : EscapesWithReflectingTips ms r :=
    SourceBox.check_after_first_sound param (index := id) Function.surjective_id fits
      (box_launch_valid param b tx ty) (i := 0) (eqRay.symm ▸ first) shallow_far_certificate
  have direction : g.1-x<0 := by dsimp [g]; linarith only [KPos,xPos]
  exact ⟨(g.1-x,g.2-y),fun zero => direction.ne (congrArg Prod.fst zero),eqRay ▸ escape⟩


private def widerShallowHeight : Linear := ⟨1107/1000,143/1000⟩

private def nearAlternatingTarget (height : Linear) : PolynomialDirection :=
  ((height.scale (-(402963/756605))).add (.const (-(2606300/756605))),
   (height.scale (-(156991/151321))).add (.const (-(21784/151321))))

private def farAlternatingTarget (height : Linear) : PolynomialDirection :=
  (height.scale (-(5870893/1124210)),height.scale (79899/112421))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem near_alternating_checked :
    SourceBox.check (shallowFarConfig widerShallowHeight 0 (some (1/10))) 8
      (shallowUpperWedge.launch (nearAlternatingTarget widerShallowHeight).1
        (nearAlternatingTarget widerShallowHeight).2)=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem far_alternating_checked :
    SourceBox.check (shallowFarConfig widerShallowHeight (1/10) none) 8
      (shallowUpperWedge.launch (farAlternatingTarget widerShallowHeight).1
        (farAlternatingTarget widerShallowHeight).2)=true := by decide +kernel

private theorem shallow_upper_corner_wider_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (low : 1107/1000<K) (high : K≤5/4) (yBelow : y<1)
    (right : x<(17/10)*y) (beyond : (286/175:ℝ)*(2-y)<x)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
  intro nearLo nearHi rightLo coverX _
  have xLow : (286/175:ℝ)<x := by linarith only [beyond,yBelow]
  have yLow : (1144/1167:ℝ)<y := by linarith only [beyond,right]
  have yPos : 0<y := by linarith only [yLow]
  let u := (1000/143)*(K-1107/1000)
  have uPos : 0<u := by dsimp [u]; linarith only [low]
  have uHi : u≤1 := by dsimp [u]; linarith only [high]
  have farHeight : widerShallowHeight.at u=K := by
    norm_num [widerShallowHeight,Linear.at,u]
    ring
  have lower : (286/175:ℝ)≤x/y := by
    apply (le_div_iff₀ yPos).mpr
    linarith only [beyond,yBelow]
  have upper : x/y≤(17/10:ℝ) := (div_le_iff₀ yPos).mpr right.le
  obtain ⟨a,ha,eX⟩ := mix_parameter (by norm_num : (286/175:ℝ)<17/10) lower upper
  obtain ⟨c,hc,eY⟩ := mix_parameter (by norm_num : (1144/1167:ℝ)<1) yLow.le yBelow.le
  let param : Parameter := ⟨u,a,c,uPos,uHi,ha,hc⟩
  have checked_escape {tx ty : Linear} {floor : ℚ} {span : Option ℚ}
      (fits : ∀ i, (shallowFarConfig widerShallowHeight floor span i).Fits u (ms i))
      (checked : SourceBox.check (shallowFarConfig widerShallowHeight floor span) 8
        (shallowUpperWedge.launch tx ty)=true) :
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
    let r := rayAt param (shallowUpperWedge.launch tx ty)
    have moving := SourceBox.moving_of_check param checked
    have exit : EscapesWithReflectingTips ms r :=
      SourceBox.check_sound param (index := id) Function.surjective_id fits
        (box_launch_valid param _ tx ty) checked
    have origin : r.origin=(x,y) := by
      change (rayAt param (shallowUpperWedge.launch tx ty)).origin=_
      rw [box_launch_origin]
      have ax : mix param.x shallowUpperWedge.west shallowUpperWedge.east=x/y := by
        simpa [param,shallowUpperWedge,Rat.cast_div] using eX
      have ay : mix param.y shallowUpperWedge.south shallowUpperWedge.north=y := by
        simpa [param,shallowUpperWedge,Rat.cast_div] using eY
      rw [ax,ay]
      simp [CloseSourceBox.horizontal,shallowUpperWedge,div_mul_cancel₀ _ yPos.ne']
    refine ⟨r.direction,moving,?_⟩
    rw [←origin]
    exact exit
  by_cases long : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(1/10:ℝ)
  · apply checked_escape
      (shallow_far_config_fits geo farHeight rightLo (floor := 0) (by simpa using nearLo) nearHi ?_)
      near_alternating_checked
    intro a eq
    obtain rfl := Option.some.inj eq
    exact ⟨by simpa [Rat.cast_div] using long,(by linarith only [xLow] :
      ((286/175)*(1144/1167):ℝ)≤x).trans coverX⟩
  · apply checked_escape
      (shallow_far_config_fits geo farHeight rightLo
        (by simpa [Rat.cast_div] using (lt_of_not_ge long).le) nearHi (span := none) (by simp))
      far_alternating_checked


private def rightReboundHeight : Linear := ⟨5/4,3/20⟩

/-- The far-right corner unfolded through both tilted mirrors. -/
private def rightReboundTarget (height : Linear) : PolynomialDirection :=
  (height.scale (-(2154093/1124210)),height.scale (-(551957/112421)))

private def rightReboundConfig (height : Linear) (floor : ℚ) (span : Option ℚ) (i : Fin 4) :
    ReflectingPolynomialCertificate.ContactRange :=
  if i=0 then ⟨.tilt (-(3/5)),⟨none,none⟩,some (.const 0,.const 1)⟩
  else shallowFarConfig height floor span i

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem right_rebound_checked :
    SourceBox.check (rightReboundConfig rightReboundHeight 0 none) 9
      (shallowUpperWedge.launch (rightReboundTarget rightReboundHeight).1
        (rightReboundTarget rightReboundHeight).2)=true := by decide +kernel

private theorem right_rebound_config_fits {ms : Fin 4 → Mirror} {K u : ℝ} {height : Linear}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (hEq : height.at u=K)
    (rightLo : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    {floor : ℚ} (nearLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤(17/10:ℝ))
    (apex : (0,0)∈(ms 0).closedSegment) (leftCorner : (-(3/5),1)∈(ms 0).closedSegment)
    {span : Option ℚ} (covers : ∀ a : ℚ, span=some a →
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
      ((286/175)*(1144/1167):ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1) :
    ∀ i, (rightReboundConfig height floor span i).Fits u (ms i) := by
  intro i
  by_cases left : i=0
  · subst i
    refine ⟨by simpa [rightReboundConfig,Support.fits,Rat.cast_neg,Rat.cast_div] using geo.left,
      by simp [rightReboundConfig,Bounds.holds],?_⟩
    intro l h eq z onSupport lower upper
    change some (.const 0,.const 1)=some (l,h) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
    have zLo : 0≤z.2 := by
      simpa [rightReboundConfig,Support.coordReal,Linear.const,Linear.at] using lower
    have zHi : z.2≤1 := by
      simpa [rightReboundConfig,Support.coordReal,Linear.const,Linear.at] using upper
    have line : z.1=(-(3/5):ℝ)*z.2 := sub_eq_zero.mp (by
      simpa [rightReboundConfig,Support.signedReal,sideValue,Rat.cast_neg,Rat.cast_div] using onSupport)
    have lo := (height_range apex).1
    have hi := (height_range leftCorner).2
    have member := tilted_closed geo.left (lo.trans zLo) (zHi.trans hi)
    rwa [←line] at member
  · simpa [rightReboundConfig,left] using
      (shallow_far_config_fits geo hEq rightLo nearLo nearHi covers i)

private theorem shallow_route_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} {height tx ty : Linear} {floor : ℚ} {span : Option ℚ}
    {budget : ℕ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (low : (height.c0:ℝ)<K) (high : K≤(height.c0:ℝ)+(height.c1:ℝ))
    (width : 0<(height.c1:ℝ)) (yBelow : y<1)
    (right : x<(17/10)*y) (beyond : (286/175:ℝ)*(2-y)<x)
    (apex : (0,0)∈(ms 0).closedSegment) (leftCorner : (-(3/5),1)∈(ms 0).closedSegment)
    (nearLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (rightLo : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (covers : ∀ a : ℚ, span=some a →
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
      ((286/175)*(1144/1167):ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (checked : SourceBox.check (rightReboundConfig height floor span) budget
        (shallowUpperWedge.launch tx ty)=true) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have yLow : (1144/1167:ℝ)<y := by linarith only [beyond,right]
  have yPos : 0<y := by linarith only [yLow]
  let u := (K-(height.c0:ℝ))/(height.c1:ℝ)
  have uPos : 0<u := div_pos (sub_pos.mpr low) width
  have uHi : u≤1 := (div_le_one width).mpr (by linarith only [high])
  have farHeight : height.at u=K := by
    have exactU : u*(height.c1:ℝ)=K-(height.c0:ℝ) := div_mul_cancel₀ _ width.ne'
    dsimp [Linear.at]
    linarith only [exactU]
  have lower : (286/175:ℝ)≤x/y := by
    apply (le_div_iff₀ yPos).mpr
    linarith only [beyond,yBelow]
  have upper : x/y≤(17/10:ℝ) := (div_le_iff₀ yPos).mpr right.le
  obtain ⟨a,ha,eX⟩ := mix_parameter (by norm_num : (286/175:ℝ)<17/10) lower upper
  obtain ⟨c,hc,eY⟩ := mix_parameter (by norm_num : (1144/1167:ℝ)<1) yLow.le yBelow.le
  let param : Parameter := ⟨u,a,c,uPos,uHi,ha,hc⟩
  let r := rayAt param (shallowUpperWedge.launch tx ty)
  have fits := right_rebound_config_fits geo farHeight rightLo nearLo nearHi apex leftCorner covers
  have moving := SourceBox.moving_of_check param checked
  have escape : EscapesWithReflectingTips ms r :=
    SourceBox.check_sound param (index := id) Function.surjective_id fits
      (box_launch_valid param _ tx ty) checked
  have origin : r.origin=(x,y) := by
    change (rayAt param (shallowUpperWedge.launch tx ty)).origin=_
    rw [box_launch_origin]
    have ax : mix param.x shallowUpperWedge.west shallowUpperWedge.east=x/y := by
      simpa [param,shallowUpperWedge,Rat.cast_div] using eX
    have ay : mix param.y shallowUpperWedge.south shallowUpperWedge.north=y := by
      simpa [param,shallowUpperWedge,Rat.cast_div] using eY
    rw [ax,ay]
    simp [CloseSourceBox.horizontal,shallowUpperWedge,div_mul_cancel₀ _ yPos.ne']
  refine ⟨r.direction,moving,?_⟩
  rw [←origin]
  exact escape

private theorem shallow_upper_corner_right_rebound_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (low : 5/4<K) (high : K≤7/5) (yBelow : y<1)
    (right : x<(17/10)*y) (beyond : (286/175:ℝ)*(2-y)<x)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
  intro nearLo nearHi rightLo _ leftCorner
  exact shallow_route_escape geo
    (by simpa [rightReboundHeight,Rat.cast_div] using low)
    (by norm_num [rightReboundHeight,Rat.cast_div]; linarith only [high])
    (by norm_num [rightReboundHeight,Rat.cast_div]) yBelow right beyond apex leftCorner
    (floor := 0) (by simpa using nearLo) nearHi rightLo (span := none) (by simp) right_rebound_checked

/-- At the original tilted slopes and close horizontal spacing, every
interior source escapes, regardless of the placement of all four segments. -/
theorem original_slopes_all_interior_sources_escape_at_close_spacing
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤7/5) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
    · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) yPos yBelow left right cutoff apex disjoint
    have beyond := lt_of_not_ge cutoff
    norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
    by_cases close : K≤1107/1000
    · exact shallow_upper_corner_escape geo close yBelow right beyond apex disjoint
    by_cases intermediate : K≤5/4
    · exact shallow_upper_corner_wider_escape geo (lt_of_not_ge close) intermediate
        yBelow right beyond apex disjoint
    · exact shallow_upper_corner_right_rebound_escape geo (lt_of_not_ge intermediate) high
        yBelow right beyond apex disjoint
  · exact original_slopes_escape_without_left_apex_up_to_far_height geo
      (by linarith only [high]) yPos yBelow left right apex disjoint

/-- The close-spacing result in the original length units. -/
theorem original_slopes_all_interior_sources_escape_at_close_spacing_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (high : K≤(7/5)*H) (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yPos.trans yBelow
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped mappedLeft mappedRight _ apart
  exact original_slopes_all_interior_sources_escape_at_close_spacing mapped
    ((div_le_iff₀ hPos).mpr high) (div_pos yPos hPos) ((div_lt_one hPos).mpr yBelow)
    mappedLeft mappedRight apart

#print axioms original_slopes_all_interior_sources_escape_at_close_spacing_scaled
#print axioms original_slopes_escape_without_left_apex_up_to_far_height
#print axioms original_slopes_lower_sources_escape_all_spacings
#print axioms original_slopes_all_interior_sources_escape_at_close_spacing


private def upperNearHeight : Linear := ⟨3/2,1/10⟩

/-- The apex unfolded through the far support, the tilted mirrors,
and two earlier contacts with the near support. -/
private def upperNearApexTarget (height : Linear) : PolynomialDirection :=
  ((height.scale (-(257040/151321))).add (.const (-(521260/151321))),
   (height.scale (-(159758/151321))).add (.const (-(21784/151321))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem upper_near_apex_checked :
    SourceBox.check (rightReboundConfig upperNearHeight 0 (some (49/100))) 9
      (shallowUpperWedge.launch (upperNearApexTarget upperNearHeight).1
        (upperNearApexTarget upperNearHeight).2)=true := by decide +kernel

private def upperFarApexTarget (height : Linear) : PolynomialDirection :=
  (height.scale (-(1340/389)),height.scale (-(56/389)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem upper_far_apex_checked :
    SourceBox.check (rightReboundConfig upperNearHeight (19/20) none) 9
      (shallowUpperWedge.launch (upperFarApexTarget upperNearHeight).1
        (upperFarApexTarget upperNearHeight).2)=true := by decide +kernel

private def halfSpacingHeight : Linear := ⟨7/5,1/10⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem half_spacing_long_near_checked :
    SourceBox.check (rightReboundConfig halfSpacingHeight 0 (some (49/100))) 9
      (shallowUpperWedge.launch (upperNearApexTarget halfSpacingHeight).1
        (upperNearApexTarget halfSpacingHeight).2)=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem half_spacing_middle_near_checked :
    SourceBox.check (rightReboundConfig halfSpacingHeight (49/100) (some (17/20))) 9
      (shallowUpperWedge.launch (nearAlternatingTarget halfSpacingHeight).1
        (nearAlternatingTarget halfSpacingHeight).2)=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem half_spacing_short_near_checked :
    SourceBox.check (rightReboundConfig halfSpacingHeight (17/20) none) 9
      (shallowUpperWedge.launch (upperFarApexTarget halfSpacingHeight).1
        (upperFarApexTarget halfSpacingHeight).2)=true := by decide +kernel

/-- At the original tilted slopes, every interior source has an escaping
ray when the far height is at most three halves of the near height. -/
theorem original_slopes_all_interior_sources_escape_up_to_half_spacing
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤3/2) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases close : K≤7/5
  · exact original_slopes_all_interior_sources_escape_at_close_spacing geo
      close yPos yBelow left right disjoint
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
    · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) yPos yBelow left right cutoff apex disjoint
    have beyond := lt_of_not_ge cutoff
    norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
    apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
    intro nearLo nearHi rightLo coverX leftCorner
    have lowHeight : (halfSpacingHeight.c0:ℝ)<K := by
      simpa [halfSpacingHeight,Rat.cast_div] using lt_of_not_ge close
    have highHeight : K≤(halfSpacingHeight.c0:ℝ)+(halfSpacingHeight.c1:ℝ) := by
      norm_num [halfSpacingHeight,Rat.cast_div]
      linarith only [high]
    have heightWidth : 0<(halfSpacingHeight.c1:ℝ) := by norm_num [halfSpacingHeight,Rat.cast_div]
    have covers {bound : ℚ}
        (start : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(bound:ℝ))
        (a : ℚ) (eq : some bound=some a) :
        min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
        ((286/175)*(1144/1167):ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
      obtain rfl := Option.some.inj eq
      exact ⟨start,(by linarith only [beyond,yBelow] :
        ((286/175)*(1144/1167):ℝ)≤x).trans coverX⟩
    by_cases long : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(49/100:ℝ)
    · exact shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex leftCorner
        (floor := 0) (by simpa using nearLo) nearHi rightLo
        (covers (bound := 49/100) (by simpa [Rat.cast_div] using long))
        half_spacing_long_near_checked
    by_cases middle : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(17/20:ℝ)
    · exact shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex leftCorner
        (floor := 49/100) (by simpa [Rat.cast_div] using (le_of_not_ge long)) nearHi rightLo
        (covers (bound := 17/20) (by simpa [Rat.cast_div] using middle))
        half_spacing_middle_near_checked
    · exact shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex leftCorner
        (floor := 17/20) (by simpa [Rat.cast_div] using (le_of_not_ge middle)) nearHi rightLo
        (span := none) (by simp) half_spacing_short_near_checked
  · exact original_slopes_escape_without_left_apex_up_to_far_height geo
      (by linarith only [high]) yPos yBelow left right apex disjoint

/-- The half-spacing result in the original length units. -/
theorem original_slopes_all_interior_sources_escape_up_to_half_spacing_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (high : K≤(3/2)*H) (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yPos.trans yBelow
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped mappedLeft mappedRight _ apart
  exact original_slopes_all_interior_sources_escape_up_to_half_spacing mapped
    ((div_le_iff₀ hPos).mpr high) (div_pos yPos hPos) ((div_lt_one hPos).mpr yBelow)
    mappedLeft mappedRight apart

#print axioms original_slopes_all_interior_sources_escape_up_to_half_spacing_scaled

private def upperLeftGapTarget (height : Linear) : PolynomialDirection :=
  ((height.scale (-(680/389))).add (.const (-(700/389))),
   (height.scale (-(378/389))).add (.const (-(1144/389))))

private def upperRightGapTarget (height : Linear) : PolynomialDirection :=
  ((height.scale (-(2267/1945))).add (.const (-(700/389))),
   (height.scale (15/389)).add (.const (-(1144/389))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem upper_left_gap_checked :
    SourceBox.check (rightReboundConfig upperNearHeight (49/100) (some (53/100))) 12
      (shallowUpperWedge.launch (upperLeftGapTarget upperNearHeight).1
        (upperLeftGapTarget upperNearHeight).2)=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem upper_middle_near_checked :
    SourceBox.check (rightReboundConfig upperNearHeight (59/100) (some (9/10))) 12
      (shallowUpperWedge.launch (nearAlternatingTarget upperNearHeight).1
        (nearAlternatingTarget upperNearHeight).2)=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem upper_right_gap_checked :
    SourceBox.check (rightReboundConfig upperNearHeight (9/10) (some (19/20))) 10
      (shallowUpperWedge.launch (upperRightGapTarget upperNearHeight).1
        (upperRightGapTarget upperNearHeight).2)=true := by decide +kernel

/-- At the original slopes and a far height at most 8/5, every interior
source escapes when the near mirror's left endpoint lies outside
the open interval (53/100,59/100). -/
theorem original_slopes_all_interior_sources_escape_of_near_extent
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤8/5) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (nearStart : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(53/100:ℝ) ∨
      (59/100:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases half : K≤3/2
  · exact original_slopes_all_interior_sources_escape_up_to_half_spacing geo
      half yPos yBelow left right disjoint
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
    · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) yPos yBelow left right cutoff apex disjoint
    have beyond := lt_of_not_ge cutoff
    norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
    apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
    intro nearLo nearHi rightLo coverX leftCorner
    have lowHeight : (upperNearHeight.c0:ℝ)<K := by
      simpa [upperNearHeight,Rat.cast_div] using lt_of_not_ge half
    have highHeight : K≤(upperNearHeight.c0:ℝ)+(upperNearHeight.c1:ℝ) := by
      norm_num [upperNearHeight,Rat.cast_div]
      linarith only [high]
    have heightWidth : 0<(upperNearHeight.c1:ℝ) := by norm_num [upperNearHeight,Rat.cast_div]
    have covers {bound : ℚ}
        (start : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(bound:ℝ))
        (a : ℚ) (eq : some bound=some a) :
        min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
        ((286/175)*(1144/1167):ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
      obtain rfl := Option.some.inj eq
      exact ⟨start,(by linarith only [beyond,yBelow] :
        ((286/175)*(1144/1167):ℝ)≤x).trans coverX⟩
    rcases nearStart with long | middleLo
    · by_cases reachesLeft : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(49/100:ℝ)
      · exact shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex leftCorner
          (floor := 0) (by simpa using nearLo) nearHi rightLo
          (covers (bound := 49/100) (by simpa [Rat.cast_div] using reachesLeft))
          upper_near_apex_checked
      · exact shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex leftCorner
          (floor := 49/100) (by simpa [Rat.cast_div] using le_of_not_ge reachesLeft) nearHi rightLo
          (covers (bound := 53/100) (by simpa [Rat.cast_div] using long))
          upper_left_gap_checked
    · by_cases middle : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(9/10:ℝ)
      · exact shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex leftCorner
          (floor := 59/100) (by simpa [Rat.cast_div] using middleLo) nearHi rightLo
          (covers (bound := 9/10) (by simpa [Rat.cast_div] using middle))
          upper_middle_near_checked
      by_cases upperRight : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(19/20:ℝ)
      · exact shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex leftCorner
          (floor := 9/10) (by simpa [Rat.cast_div] using le_of_not_ge middle) nearHi rightLo
          (covers (bound := 19/20) (by simpa [Rat.cast_div] using upperRight))
          upper_right_gap_checked
      · exact shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex leftCorner
          (floor := 19/20) (by simpa [Rat.cast_div] using le_of_not_ge upperRight) nearHi rightLo
          (span := none) (by simp) upper_far_apex_checked
  · exact original_slopes_escape_without_left_apex_up_to_far_height geo
      (by linarith only [high]) yPos yBelow left right apex disjoint

#print axioms original_slopes_all_interior_sources_escape_of_near_extent

private def belowMidHeight : Linear := ⟨3/2,1/20⟩

private def aboveMidHeight : Linear := ⟨31/20,1/20⟩

/-- The far-left corner unfolded through the far, near, and tilted
supports for the intermediate near endpoint at the higher spacing. -/
private def returnedFarTipTarget (height : Linear) : PolynomialDirection :=
  ((height.scale (-(99189/33065))).add (.const (230/6613)),
   (height.scale (-(32417/6613))).add (.const (13224/6613)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem below_mid_height_checked :
    SourceBox.check (rightReboundConfig belowMidHeight (53/100) (some (59/100))) 12
      (shallowUpperWedge.launch (nearAlternatingTarget belowMidHeight).1
        (nearAlternatingTarget belowMidHeight).2)=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem above_mid_height_checked :
    SourceBox.check (rightReboundConfig aboveMidHeight (53/100) (some (59/100))) 12
      (shallowUpperWedge.launch (returnedFarTipTarget aboveMidHeight).1
        (returnedFarTipTarget aboveMidHeight).2)=true := by decide +kernel

/-- Every interior source has an escaping ray at the original tilted slopes
when the horizontal gap is at most three fifths of the near height. -/
theorem original_slopes_all_interior_sources_escape_up_to_three_fifths_spacing
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤8/5) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases half : K≤3/2
  · exact original_slopes_all_interior_sources_escape_up_to_half_spacing geo
      half yPos yBelow left right disjoint
  by_cases nearStart : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(53/100:ℝ) ∨
      (59/100:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1
  · exact original_slopes_all_interior_sources_escape_of_near_extent geo
      high yPos yBelow left right nearStart disjoint
  push Not at nearStart
  obtain ⟨startLo,startHi⟩ := nearStart
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
    · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) yPos yBelow left right cutoff apex disjoint
    have beyond := lt_of_not_ge cutoff
    norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
    apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
    intro _ nearHi rightLo coverX leftCorner
    have nearLo : ((53/100:ℚ):ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
      simpa [Rat.cast_div] using startLo.le
    have covers (a : ℚ) (eq : some (59/100:ℚ)=some a) :
        min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
        ((286/175)*(1144/1167):ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
      obtain rfl := Option.some.inj eq
      exact ⟨by simpa [Rat.cast_div] using startHi.le,(by linarith only [beyond,yBelow] :
        ((286/175)*(1144/1167):ℝ)≤x).trans coverX⟩
    by_cases lower : K≤31/20
    · exact shallow_route_escape geo
        (by simpa [belowMidHeight,Rat.cast_div] using lt_of_not_ge half)
        (by norm_num [belowMidHeight,Rat.cast_div]; linarith only [lower])
        (by norm_num [belowMidHeight,Rat.cast_div]) yBelow right beyond apex leftCorner
        nearLo nearHi rightLo covers below_mid_height_checked
    · exact shallow_route_escape geo
        (by simpa [aboveMidHeight,Rat.cast_div] using lt_of_not_ge lower)
        (by norm_num [aboveMidHeight,Rat.cast_div]; linarith only [high])
        (by norm_num [aboveMidHeight,Rat.cast_div]) yBelow right beyond apex leftCorner
        nearLo nearHi rightLo covers above_mid_height_checked
  · exact original_slopes_escape_without_left_apex_up_to_far_height geo
      (by linarith only [high]) yPos yBelow left right apex disjoint

/-- The three-fifths spacing result in the original length units. -/
theorem original_slopes_all_interior_sources_escape_up_to_three_fifths_spacing_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (high : K≤(8/5)*H) (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yPos.trans yBelow
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped mappedLeft mappedRight _ apart
  exact original_slopes_all_interior_sources_escape_up_to_three_fifths_spacing mapped
    ((div_le_iff₀ hPos).mpr high) (div_pos yPos hPos) ((div_lt_one hPos).mpr yBelow)
    mappedLeft mappedRight apart

#print axioms original_slopes_all_interior_sources_escape_up_to_three_fifths_spacing_scaled

private def aboveThreeFifthsHeight : Linear := ⟨8/5,1/10⟩

private def aboveThreeFifthsCheck (floor : ℚ) (span : Option ℚ) (target : PolynomialDirection) :
    Bool :=
  SourceBox.check (rightReboundConfig aboveThreeFifthsHeight floor span) 12
    (shallowUpperWedge.launch target.1 target.2)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem above_three_fifths_checks :
    aboveThreeFifthsCheck 0 (some (53/100)) (upperNearApexTarget aboveThreeFifthsHeight)=true ∧
    aboveThreeFifthsCheck (49/100) (some (4/5)) (returnedFarTipTarget aboveThreeFifthsHeight)=true ∧
    aboveThreeFifthsCheck (4/5) (some (19/20)) (nearAlternatingTarget aboveThreeFifthsHeight)=true ∧
    aboveThreeFifthsCheck (9/10) (some 1) (upperRightGapTarget aboveThreeFifthsHeight)=true ∧
    aboveThreeFifthsCheck 1 (some (21/20)) (returnedFarTipTarget aboveThreeFifthsHeight)=true ∧
    aboveThreeFifthsCheck (21/20) none (upperFarApexTarget aboveThreeFifthsHeight)=true :=
  by decide +kernel

/-- Every interior source has an escaping ray at the original tilted slopes
when the horizontal gap is at most seven tenths of the near height. -/
theorem original_slopes_all_interior_sources_escape_up_to_seven_tenths_spacing
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤17/10) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases close : K≤8/5
  · exact original_slopes_all_interior_sources_escape_up_to_three_fifths_spacing geo
      close yPos yBelow left right disjoint
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
    · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) yPos yBelow left right cutoff apex disjoint
    have beyond := lt_of_not_ge cutoff
    norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
    apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
    intro nearLo nearHi rightLo coverX leftCorner
    have lowHeight : (aboveThreeFifthsHeight.c0:ℝ)<K := by
      simpa [aboveThreeFifthsHeight,Rat.cast_div] using lt_of_not_ge close
    have highHeight : K≤(aboveThreeFifthsHeight.c0:ℝ)+(aboveThreeFifthsHeight.c1:ℝ) := by
      norm_num [aboveThreeFifthsHeight,Rat.cast_div]
      linarith only [high]
    have heightWidth : 0<(aboveThreeFifthsHeight.c1:ℝ) := by
      norm_num [aboveThreeFifthsHeight,Rat.cast_div]
    have escapeWithin {floor bound : ℚ} {target : PolynomialDirection}
        (startLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
        (startHi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(bound:ℝ))
        (checked : aboveThreeFifthsCheck floor (some bound) target=true) :
        ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
      refine shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex
        leftCorner startLo nearHi rightLo ?_ checked
      intro a eq
      obtain rfl := Option.some.inj eq
      exact ⟨startHi,(by linarith only [beyond,yBelow] :
        ((286/175)*(1144/1167):ℝ)≤x).trans coverX⟩
    obtain ⟨longChecked,midChecked,shortChecked,reboundChecked,tipChecked,farChecked⟩ :=
      above_three_fifths_checks
    by_cases long : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(53/100:ℝ)
    · exact escapeWithin (by simpa using nearLo) (by simpa [Rat.cast_div] using long) longChecked
    by_cases middle : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(4/5:ℝ)
    · exact escapeWithin (by simpa [Rat.cast_div] using
          (le_trans (by norm_num : (49/100:ℝ)≤53/100) (le_of_not_ge long)))
        (by simpa [Rat.cast_div] using middle) midChecked
    by_cases short : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(19/20:ℝ)
    · exact escapeWithin (by simpa [Rat.cast_div] using le_of_not_ge middle)
        (by simpa [Rat.cast_div] using short) shortChecked
    by_cases rebound : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(1:ℝ)
    · exact escapeWithin (by simpa [Rat.cast_div] using
          (le_trans (by norm_num : (9/10:ℝ)≤19/20) (le_of_not_ge short)))
        (by simpa using rebound) reboundChecked
    by_cases tip : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(21/20:ℝ)
    · exact escapeWithin (by simpa using le_of_not_ge rebound)
        (by simpa [Rat.cast_div] using tip) tipChecked
    · exact shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex
        leftCorner (floor := 21/20) (by simpa [Rat.cast_div] using le_of_not_ge tip)
        nearHi rightLo (span := none) (by simp) farChecked
  · exact original_slopes_escape_without_left_apex_up_to_far_height geo
      (by linarith only [high]) yPos yBelow left right apex disjoint

/-- The seven-tenths spacing result in the original length units. -/
theorem original_slopes_all_interior_sources_escape_up_to_seven_tenths_spacing_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (high : K≤(17/10)*H) (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yPos.trans yBelow
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped mappedLeft mappedRight _ apart
  exact original_slopes_all_interior_sources_escape_up_to_seven_tenths_spacing mapped
    ((div_le_iff₀ hPos).mpr high) (div_pos yPos hPos) ((div_lt_one hPos).mpr yBelow)
    mappedLeft mappedRight apart

#print axioms original_slopes_all_interior_sources_escape_up_to_seven_tenths_spacing_scaled

/-- The seven-tenths-spacing result restricted to a far height of at most 33/20. -/
theorem original_slopes_all_interior_sources_escape_up_to_thirteen_twentieths_spacing
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤33/20) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ :=
  original_slopes_all_interior_sources_escape_up_to_seven_tenths_spacing geo
    (high.trans (by norm_num)) yPos yBelow left right disjoint

/-- The restricted result in the original length units. -/
theorem original_slopes_all_interior_sources_escape_up_to_thirteen_twentieths_spacing_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (high : K≤(33/20)*H) (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ :=
  original_slopes_all_interior_sources_escape_up_to_seven_tenths_spacing_scaled geo
    (high.trans (mul_le_mul_of_nonneg_right (by norm_num) (yPos.trans yBelow).le))
    yPos yBelow left right disjoint

private def bridgeHeight : Linear := ⟨17/10,1/10⟩

private def wideHeight : Linear := ⟨9/5,7/10⟩

private def wideFarLeftTarget (height : Linear) : PolynomialDirection :=
  (height.scale (-(3009263/756605)),height.scale (-(178775/151321)))

private def wideSpacingCheck (height : Linear) (floor : ℚ) (span : Option ℚ)
    (target : PolynomialDirection) : Bool :=
  SourceBox.check (rightReboundConfig height floor span) 12
    (shallowUpperWedge.launch target.1 target.2)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem wide_spacing_checks :
    wideSpacingCheck bridgeHeight 0 (some (11/20)) (upperNearApexTarget bridgeHeight)=true ∧
    wideSpacingCheck bridgeHeight (49/100) (some (13/10)) (returnedFarTipTarget bridgeHeight)=true ∧
    wideSpacingCheck bridgeHeight (13/10) none (upperFarApexTarget bridgeHeight)=true ∧
    wideSpacingCheck wideHeight 0 (some (11/20)) (upperNearApexTarget wideHeight)=true ∧
    wideSpacingCheck wideHeight (11/20) none (wideFarLeftTarget wideHeight)=true :=
  by decide +kernel

/-- At the original tilted slopes, a horizontal gap of up to three halves
of the near height still admits an escaping ray from every interior source. -/
theorem original_slopes_all_interior_sources_escape_up_to_three_halves_spacing
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (high : K≤5/2) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases close : K≤17/10
  · exact original_slopes_all_interior_sources_escape_up_to_seven_tenths_spacing geo
      close yPos yBelow left right disjoint
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
    · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) yPos yBelow left right cutoff apex disjoint
    have beyond := lt_of_not_ge cutoff
    norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
    apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
    intro nearLo nearHi rightLo coverX leftCorner
    have launch {h : Linear} {floor : ℚ} {span : Option ℚ} {target : PolynomialDirection}
        (lowHeight : (h.c0:ℝ)<K) (highHeight : K≤(h.c0:ℝ)+(h.c1:ℝ))
        (heightWidth : 0<(h.c1:ℝ))
        (startLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
        (startHi : ∀ a : ℚ, span=some a → min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ))
        (checked : wideSpacingCheck h floor span target=true) :
        ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
      refine shallow_route_escape geo lowHeight highHeight heightWidth yBelow right beyond apex
        leftCorner startLo nearHi rightLo ?_ checked
      intro a eq
      exact ⟨startHi a eq,(by linarith only [beyond,yBelow] :
        ((286/175)*(1144/1167):ℝ)≤x).trans coverX⟩
    have covers {a : ℚ} (hi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ)) :
        ∀ b : ℚ, some a=some b → min (ms 2).startPoint.1 (ms 2).endPoint.1≤(b:ℝ) := by
      intro b eq
      obtain rfl := Option.some.inj eq
      exact hi
    obtain ⟨bridgeLong,bridgeMiddle,bridgeShort,wideLong,wideShort⟩ := wide_spacing_checks
    by_cases bridge : K≤9/5
    · have lo : (bridgeHeight.c0:ℝ)<K := by
        simpa [bridgeHeight,Rat.cast_div] using lt_of_not_ge close
      have hi : K≤(bridgeHeight.c0:ℝ)+(bridgeHeight.c1:ℝ) := by
        norm_num [bridgeHeight,Rat.cast_div]
        linarith only [bridge]
      have width : 0<(bridgeHeight.c1:ℝ) := by norm_num [bridgeHeight,Rat.cast_div]
      by_cases long : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(11/20:ℝ)
      · exact launch lo hi width (by simpa using nearLo)
          (covers (by simpa [Rat.cast_div] using long)) bridgeLong
      by_cases middle : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(13/10:ℝ)
      · exact launch lo hi width (by simpa [Rat.cast_div] using
            (le_trans (by norm_num : (49/100:ℝ)≤11/20) (le_of_not_ge long)))
          (covers (by simpa [Rat.cast_div] using middle)) bridgeMiddle
      · exact launch lo hi width (by simpa [Rat.cast_div] using le_of_not_ge middle)
          (by simp) bridgeShort
    · have lo : (wideHeight.c0:ℝ)<K := by
        simpa [wideHeight,Rat.cast_div] using lt_of_not_ge bridge
      have hi : K≤(wideHeight.c0:ℝ)+(wideHeight.c1:ℝ) := by
        norm_num [wideHeight,Rat.cast_div]
        linarith only [high]
      have width : 0<(wideHeight.c1:ℝ) := by norm_num [wideHeight,Rat.cast_div]
      by_cases long : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(11/20:ℝ)
      · exact launch lo hi width (by simpa using nearLo)
          (covers (by simpa [Rat.cast_div] using long)) wideLong
      · exact launch lo hi width (by simpa [Rat.cast_div] using le_of_not_ge long)
          (by simp) wideShort
  · exact original_slopes_escape_without_left_apex_up_to_far_height geo
      (by linarith only [high]) yPos yBelow left right apex disjoint

/-- The three-halves-spacing result in the original length units. -/
theorem original_slopes_all_interior_sources_escape_up_to_three_halves_spacing_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (high : K≤(5/2)*H) (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yPos.trans yBelow
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped mappedLeft mappedRight _ apart
  exact original_slopes_all_interior_sources_escape_up_to_three_halves_spacing mapped
    ((div_le_iff₀ hPos).mpr high) (div_pos yPos hPos) ((div_lt_one hPos).mpr yBelow)
    mappedLeft mappedRight apart

#print axioms original_slopes_all_interior_sources_escape_up_to_three_halves_spacing_scaled

private structure ReciprocalWedge where
  leftTilt : ℚ
  rightTilt : ℚ
  west : ℚ
  south : ℚ
  anchored : Bool

private def originalReciprocalWedge : ReciprocalWedge :=
  ⟨-(3/5),17/10,286/175,1144/1167,true⟩

private def flippedReciprocalWedge : ReciprocalWedge :=
  ⟨-(17/10),3/5,1133/1965,1133/1156,false⟩

private def reciprocalSourceX (box : ReciprocalWedge) (near : Linear) : Corner → Linear
  | .sw => near.scale (box.west*box.south)
  | .nw => near.scale box.west
  | .se => near.scale (box.rightTilt*box.south)
  | .ne => near.scale box.rightTilt

private def reciprocalSourceY (box : ReciprocalWedge) (near : Linear) : Corner → Linear
  | .sw | .se => near.scale box.south
  | _ => near

private def reciprocalLaunch (box : ReciprocalWedge) (near tx ty : Linear) : BoxRay := fun i =>
  let x := reciprocalSourceX box near i
  let y := reciprocalSourceY box near i
  ⟨⟨x.quad,y.quad,.const 1⟩,(tx.sub x,ty.sub y),(ty.mul x).sub (tx.mul y)⟩

private theorem reciprocal_launch_valid (p : Parameter) (box : ReciprocalWedge) (near tx ty : Linear) :
    valid p (reciprocalLaunch box near tx ty) := by
  refine ⟨by simp [reciprocalLaunch],?_⟩
  simp [reciprocalLaunch,rayAt,pointAt,angular,ObtuseLowerGapMap.moment,lin]
  ring

private theorem reciprocal_launch_origin (p : Parameter) (box : ReciprocalWedge) (near tx ty : Linear) :
    (rayAt p (reciprocalLaunch box near tx ty)).origin=
      (mix p.x box.west box.rightTilt*mix p.y box.south 1*near.at p.u,
       mix p.y box.south 1*near.at p.u) := by
  apply Prod.ext <;>
    simp [rayAt,reciprocalLaunch,reciprocalSourceX,reciprocalSourceY,pointAt,lin,quad,
      SourceBox.blend,mix,Linear.const,Linear.at,Quadratic.at,Linear.quad,Linear.scale,
      Rat.cast_mul] <;> ring

private def reciprocalLayout (box : ReciprocalWedge) (near : Linear) (floor : ℚ)
    (span : Option ℚ) (i : Fin 4) : ReflectingPolynomialCertificate.ContactRange :=
  match i.val with
  | 0 => ⟨.tilt box.leftTilt,⟨none,none⟩,if box.anchored then some (.const 0,near) else none⟩
  | 1 => ⟨.tilt box.rightTilt,⟨if box.anchored then some (.const 0) else none,none⟩,none⟩
  | 2 => ⟨.flat near,⟨some (near.scale floor),some (near.scale box.rightTilt)⟩,
      span.map (fun t => (near.scale t,near.scale (box.west*box.south)))⟩
  | _ => ⟨.flat (.const 1),⟨none,none⟩,none⟩

private def ReciprocalWedge.Anchors (box : ReciprocalWedge) (ms : Fin 4 → Mirror) (H : ℝ) : Prop :=
  box.anchored=true →
    (0,0)∈(ms 0).closedSegment ∧ ((box.leftTilt:ℝ)*H,H)∈(ms 0).closedSegment ∧
    0≤min (ms 1).startPoint.2 (ms 1).endPoint.2

private theorem reciprocal_layout_fits {ms : Fin 4 → Mirror} {H u : ℝ} {near : Linear}
    {box : ReciprocalWedge}
    (geo : Layout ms box.leftTilt box.rightTilt H 1) (height : near.at u=H)
    {floor : ℚ} (nearLo : (floor:ℝ)*H≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤(box.rightTilt:ℝ)*H)
    (anchors : box.Anchors ms H)
    {span : Option ℚ} (covers : ∀ a : ℚ, span=some a →
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ)*H ∧
      (box.west:ℝ)*(box.south:ℝ)*H≤max (ms 2).startPoint.1 (ms 2).endPoint.1) :
    ∀ i, (reciprocalLayout box near floor span i).Fits u (ms i) := by
  intro i
  rcases index_values i with rfl | rfl | rfl | rfl
  · refine ⟨by simpa [reciprocalLayout,Support.fits] using geo.left,
      by simp [reciprocalLayout,Bounds.holds],?_⟩
    intro l h eq z sign lower upper
    by_cases anchored : box.anchored=true
    · have eqSpan : some (.const 0,near)=some (l,h) := by
        simpa [reciprocalLayout,anchored] using eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eqSpan.symm)
      have zLo : 0≤z.2 := by
        simpa [reciprocalLayout,Support.coordReal,Linear.const,Linear.at] using lower
      have zHi : z.2≤H := by simpa [reciprocalLayout,Support.coordReal,height] using upper
      have line : z.1=(box.leftTilt:ℝ)*z.2 := sub_eq_zero.mp (by
        simpa [reciprocalLayout,Support.signedReal,sideValue] using sign)
      have lo := (height_range (anchors anchored).1).1
      have hi := (height_range (anchors anchored).2.1).2
      have member := tilted_closed geo.left (lo.trans zLo) (zHi.trans hi)
      rwa [←line] at member
    · simp [reciprocalLayout,anchored] at eq
  · refine ⟨by simpa [reciprocalLayout,Support.fits] using geo.right,?_,
      by simp [reciprocalLayout]⟩
    intro z hit
    by_cases anchored : box.anchored=true
    · simpa [reciprocalLayout,Bounds.holds,Support.coordReal,Linear.const,Linear.at,anchored] using
        (anchors anchored).2.2.trans (height_range hit).1
    · simp [reciprocalLayout,Bounds.holds,anchored]
  · refine ⟨by simpa [reciprocalLayout,Support.fits,height] using geo.near,?_,?_⟩
    · intro z hit
      have level := level_at_closed_point geo.near hit
      have present : (z.1,H)∈(ms 2).closedSegment := by rw [←level]; exact hit
      obtain ⟨lo,hi⟩ := (ObtuseCornerReduction.horizontal_closed geo.near _).mp present
      simpa [reciprocalLayout,Bounds.holds,Support.coordReal,height] using
        And.intro (nearLo.trans lo) (hi.trans nearHi)
    · intro l h eq z sign lower upper
      cases span with
      | none => simp [reciprocalLayout] at eq
      | some a =>
        change some (near.scale a,near.scale (box.west*box.south))=some (l,h) at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
        obtain ⟨lo,hi⟩ := covers a rfl
        have level : z.2=H := sub_eq_zero.mp (by
          simpa [reciprocalLayout,Support.signedReal,height] using sign)
        have lower' : (a:ℝ)*H≤z.1 := by
          simpa [reciprocalLayout,Support.coordReal,height] using lower
        have upper' : z.1≤(box.west:ℝ)*(box.south:ℝ)*H := by
          simpa [reciprocalLayout,Support.coordReal,Rat.cast_mul,height] using upper
        have good := (ObtuseCornerReduction.horizontal_closed geo.near z.1).mpr
          ⟨lo.trans lower',upper'.trans hi⟩
        rwa [←level] at good
  · exact ⟨by simpa [reciprocalLayout,Support.fits] using geo.far,
      by simp [reciprocalLayout,Bounds.holds],by simp [reciprocalLayout]⟩

private def reciprocalNear (k0 : ℚ) : Linear := ⟨0,1/k0⟩

private theorem reciprocal_route_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} {k0 floor : ℚ} {span : Option ℚ} {tx ty : Linear}
    {box : ReciprocalWedge} (geo : Layout ms box.leftTilt box.rightTilt 1 K)
    (kPos : 0<k0) (high : (k0:ℝ)≤K) (yPos : 0<y)
    (westLt : box.west<box.rightTilt) (southLt : box.south<1)
    (xBounds : (box.west:ℝ)≤x/y ∧ x/y≤box.rightTilt)
    (yBounds : (box.south:ℝ)≤y ∧ y≤1)
    (anchors : box.Anchors ms 1)
    (nearLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤box.rightTilt)
    (covers : ∀ a : ℚ, span=some a →
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
      ((box.west:ℝ)*(box.south:ℝ))≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (checked : SourceBox.check (reciprocalLayout box (reciprocalNear k0) floor span) 12
      (reciprocalLaunch box (reciprocalNear k0) tx ty)=true) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have KPos := zero_lt_one.trans geo.heights
  let frame := normalizationFrame K KPos
  let scene (i : Fin 4) := frame.mirror (ms i)
  apply escape_from_scaled_source KPos
  have layout : Layout scene box.leftTilt box.rightTilt (1/K) 1 := by
    simpa [scene,frame,KPos.ne'] using layout_at_scale geo KPos
  have point (z : Point) : frame.point z=(z.1/K,z.2/K) := normalized_point K KPos z
  have order : Monotone (fun z : ℝ => z/K) :=
    fun _ _ h => div_le_div_of_nonneg_right h KPos.le
  have minX (i : Fin 4) : min (scene i).startPoint.1 (scene i).endPoint.1=
      min (ms i).startPoint.1 (ms i).endPoint.1/K := by
    change min (frame.point (ms i).startPoint).1 (frame.point (ms i).endPoint).1=_
    rw [point,point]
    exact order.map_min.symm
  have maxX (i : Fin 4) : max (scene i).startPoint.1 (scene i).endPoint.1=
      max (ms i).startPoint.1 (ms i).endPoint.1/K := by
    change max (frame.point (ms i).startPoint).1 (frame.point (ms i).endPoint).1=_
    rw [point,point]
    exact order.map_max.symm
  have minY (i : Fin 4) : min (scene i).startPoint.2 (scene i).endPoint.2=
      min (ms i).startPoint.2 (ms i).endPoint.2/K := by
    change min (frame.point (ms i).startPoint).2 (frame.point (ms i).endPoint).2=_
    rw [point,point]
    exact order.map_min.symm
  have mappedAnchors : box.Anchors scene (1/K) := by
    intro anchored
    obtain ⟨apex,leftCorner,rightLo⟩ := anchors anchored
    refine ⟨?_,?_,?_⟩
    · simpa [point] using (MirrorFrame.map_closedSegment frame ((0,0):Point) (ms 0)).mpr apex
    · simpa [point,div_eq_mul_inv] using
        (MirrorFrame.map_closedSegment frame (((box.leftTilt:ℝ),1):Point) (ms 0)).mpr
          (by simpa using leftCorner)
    · rw [minY]
      exact div_nonneg rightLo KPos.le
  have mappedNearLo : (floor:ℝ)*(1/K)≤min (scene 2).startPoint.1 (scene 2).endPoint.1 := by
    simpa only [minX,←mul_div_assoc,mul_one] using order nearLo
  have mappedNearHi : max (scene 2).startPoint.1 (scene 2).endPoint.1≤(box.rightTilt:ℝ)*(1/K) := by
    simpa only [maxX,←mul_div_assoc,mul_one] using order nearHi
  have mappedCovers (a : ℚ) (eq : span=some a) :
      min (scene 2).startPoint.1 (scene 2).endPoint.1≤(a:ℝ)*(1/K) ∧
      ((box.west:ℝ)*(box.south:ℝ))*(1/K)≤max (scene 2).startPoint.1 (scene 2).endPoint.1 := by
    obtain ⟨lo,hi⟩ := covers a eq
    simpa only [minX,maxX,←mul_div_assoc,mul_one] using And.intro (order lo) (order hi)
  let u := (k0:ℝ)/K
  have kPositive : 0<(k0:ℝ) := Rat.cast_pos.mpr kPos
  have uPos : 0<u := div_pos kPositive KPos
  have uLe : u≤1 := (div_le_one KPos).mpr high
  have nearHeight : (reciprocalNear k0).at u=1/K := by
    simp [reciprocalNear,Linear.at,u]
    field_simp [KPos.ne',kPositive.ne']
  obtain ⟨a,ha,eX⟩ := mix_parameter (Rat.cast_lt.mpr westLt) xBounds.1 xBounds.2
  obtain ⟨b,hb,eY⟩ := mix_parameter (by simpa using (Rat.cast_lt.mpr southLt : (box.south:ℝ)<((1:ℚ):ℝ)))
    yBounds.1 yBounds.2
  let param : Parameter := ⟨u,a,b,uPos,uLe,ha,hb⟩
  let r := rayAt param (reciprocalLaunch box (reciprocalNear k0) tx ty)
  have fits := reciprocal_layout_fits layout nearHeight mappedNearLo mappedNearHi mappedAnchors mappedCovers
  have moving := SourceBox.moving_of_check param checked
  have escape : EscapesWithReflectingTips scene r :=
    SourceBox.check_sound param (index := id) Function.surjective_id fits
      (reciprocal_launch_valid param box _ tx ty) checked
  have origin : r.origin=(x/K,y/K) := by
    change (rayAt param (reciprocalLaunch box (reciprocalNear k0) tx ty)).origin=_
    rw [reciprocal_launch_origin]
    change (mix a _ _*mix b _ _*(reciprocalNear k0).at u,mix b _ _*(reciprocalNear k0).at u)=_
    rw [eX,eY,nearHeight,div_mul_cancel₀ _ yPos.ne']
    simp [div_eq_mul_inv]
  exact ⟨r.direction,moving,by rw [←origin]; exact escape⟩

private def reciprocalCheck (box : ReciprocalWedge) (k0 floor : ℚ) (span : Option ℚ)
    (target : PolynomialDirection) : Bool :=
  SourceBox.check (reciprocalLayout box (reciprocalNear k0) floor span) 12
    (reciprocalLaunch box (reciprocalNear k0) target.1 target.2)

private def wideReturnTarget (near far : Linear) : PolynomialDirection :=
  ((far.scale (-(4567/1945))).add (near.scale (-(700/389))),
   (far.scale (-(767/389))).add (near.scale (-(1144/389))))

private def reciprocalLongTarget (near : Linear) : PolynomialDirection :=
  wideReturnTarget near (.const 1)

private def reciprocalMiddleTarget : PolynomialDirection :=
  (.const (-(778300/151321)),.const (-(181542/151321)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem reciprocal_checks :
    reciprocalCheck originalReciprocalWedge (5/2) 0 (some (1/25)) (upperFarApexTarget (reciprocalNear (5/2)))=true ∧
    reciprocalCheck originalReciprocalWedge (5/2) (3/10) (some (11/20)) reciprocalMiddleTarget=true ∧
    reciprocalCheck originalReciprocalWedge (5/2) (11/20) none (wideFarLeftTarget (.const 1))=true ∧
    reciprocalCheck originalReciprocalWedge 10 0 (some (11/20)) (reciprocalLongTarget (reciprocalNear 10))=true :=
  by decide +kernel

/-- With the original tilted slopes and the left mirror containing the apex,
a far height of at least ten guarantees escape for every interior source.
From five halves onward, the same holds when the near mirror's left endpoint
is at most 1/25 or at least 3/10 in normalized coordinates. -/
theorem original_slopes_escape_with_left_apex_at_wide_spacing
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (wide : 5/2≤K) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (covered : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(1/25:ℝ) ∨
      (3/10:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1 ∨ 10≤K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
  · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) yPos yBelow left right cutoff apex disjoint
  have beyond := lt_of_not_ge cutoff
  norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
  apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
  intro nearLo nearHi rightLo coverX leftCorner
  have covers {b : ℚ} (hi : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(b:ℝ)) :
      ∀ a : ℚ, some b=some a →
        min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
        ((286/175)*(1144/1167):ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    intro a eq
    obtain rfl := Option.some.inj eq
    exact ⟨hi,(by linarith only [beyond,yBelow] :
      ((286/175)*(1144/1167):ℝ)≤x).trans coverX⟩
  have yLow : (1144/1167:ℝ)<y := by linarith only [beyond,right]
  have ratioLow : (286/175:ℝ)≤x/y := by
    apply (le_div_iff₀ yPos).mpr
    linarith only [beyond,yBelow]
  have ratioHigh : x/y≤(17/10:ℝ) := (div_le_iff₀ yPos).mpr right.le
  have launch {k0 floor : ℚ} {span : Option ℚ} {target : PolynomialDirection}
      (kPos : 0<k0) (high : (k0:ℝ)≤K)
      (startLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
      (startHi : ∀ a : ℚ, span=some a →
        min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ) ∧
        ((286/175)*(1144/1167):ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
      (checked : reciprocalCheck originalReciprocalWedge k0 floor span target=true) :
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
    exact reciprocal_route_escape (box := originalReciprocalWedge)
      (by simpa [originalReciprocalWedge,Rat.cast_neg,Rat.cast_div] using geo)
      kPos high yPos (by norm_num [originalReciprocalWedge]) (by norm_num [originalReciprocalWedge])
      (by simpa [originalReciprocalWedge,Rat.cast_div] using And.intro ratioLow ratioHigh)
      (by simpa [originalReciprocalWedge,Rat.cast_div] using And.intro yLow.le yBelow.le)
      (by simpa [ReciprocalWedge.Anchors,originalReciprocalWedge,Rat.cast_neg,Rat.cast_div]
        using And.intro apex (And.intro leftCorner rightLo)) startLo
      (by simpa [originalReciprocalWedge,Rat.cast_div] using nearHi)
      (by simpa [originalReciprocalWedge,Rat.cast_div] using startHi) checked
  obtain ⟨veryLong,middle,short,tall⟩ := reciprocal_checks
  by_cases shortMirror : (11/20:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1
  · exact launch (by norm_num) (by simpa [Rat.cast_div] using wide)
      (by simpa [Rat.cast_div] using shortMirror) (by simp) short
  rcases covered with veryLongMirror | middleMirror | tallScene
  · exact launch (by norm_num) (by simpa [Rat.cast_div] using wide) (by simpa using nearLo)
      (covers (by simpa [Rat.cast_div] using veryLongMirror)) veryLong
  · exact launch (by norm_num) (by simpa [Rat.cast_div] using wide)
      (by simpa [Rat.cast_div] using middleMirror)
      (covers (by simpa [Rat.cast_div] using le_of_not_ge shortMirror)) middle
  · exact launch (by norm_num) (by simpa using tallScene) (by simpa using nearLo)
      (covers (by simpa [Rat.cast_div] using le_of_not_ge shortMirror)) tall

/-- At the original slopes, every interior source escapes when the far
height is at least ten times the near height and the left mirror contains the apex. -/
theorem original_slopes_escape_with_left_apex_at_tenfold_far_height_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (wide : 10*H≤K) (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yPos.trans yBelow
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped mappedLeft mappedRight mappedApex apart
  have tall : 10≤K/H := (le_div_iff₀ hPos).mpr wide
  exact original_slopes_escape_with_left_apex_at_wide_spacing mapped
    ((by norm_num : (5/2:ℝ)≤10).trans tall) (div_pos yPos hPos)
    ((div_lt_one hPos).mpr yBelow) mappedLeft mappedRight (mappedApex apex)
    (Or.inr (Or.inr tall)) apart

#print axioms original_slopes_escape_with_left_apex_at_wide_spacing
#print axioms original_slopes_escape_with_left_apex_at_tenfold_far_height_scaled

private def flippedReciprocalLong (near : Linear) : PolynomialDirection :=
  (near.scale (-(680/389)),near.scale (-(378/389)))

private def flippedReciprocalMiddle : PolynomialDirection :=
  (.const (-(2204837/756605)),.const (-(144275/151321)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem flipped_reciprocal_checks :
    reciprocalCheck flippedReciprocalWedge (58/5) (-(17/10)) (some (-(1/5)))
      (flippedReciprocalLong (reciprocalNear (58/5)))=true ∧
    reciprocalCheck flippedReciprocalWedge (58/5) (-(1/5)) (some 0)
      flippedReciprocalMiddle=true ∧
    reciprocalCheck flippedReciprocalWedge (58/5) 0 none (flippedReciprocalLong (.const 1))=true :=
  by decide +kernel

private theorem flipped_reciprocal_corner_escape
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(17/10)) (3/5) 1 K)
    (high : 58/5≤K) (yPos : 0<y) (yBelow : y<1)
    (right : x<(3/5:ℝ)*y) (beyond : (1133/1965:ℝ)*(2-y)<x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have xLow : (1133/1965:ℝ)<x := by linarith only [beyond,yBelow]
  have yLow : (1133/1156:ℝ)<y := by linarith only [beyond,right]
  have left : (-(17/10):ℝ)*y<x := by linarith only [xLow,yPos]
  have ratioLow : (1133/1965:ℝ)≤x/y := by
    apply (le_div_iff₀ yPos).mpr
    linarith only [beyond,yBelow]
  have ratioHigh : x/y≤(3/5:ℝ) := (div_le_iff₀ yPos).mpr right.le
  by_contra trapped
  have noFan := no_fan_of_no_escape trapped
  have nearHi := ObtuseApexDeparture.near_right_extent_of_no_fan geo
    (by norm_num) (by norm_num) (by norm_num) yPos yBelow left right disjoint noFan
  simp only [mul_one] at nearHi
  obtain ⟨leftCorner,_,projection⟩ := corners_of_no_fan geo (by norm_num) (by norm_num)
    yPos yBelow (by norm_num) left right disjoint noFan
  have ends := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp projection).2
  have coverX : x≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    refine (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr yBelow.le) ?_) ?_)).trans ends
    · linarith only [right,yBelow,geo.heights]
    · linarith only [yBelow,geo.heights]
  have floor : (-(17/10):ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    by_contra! gap
    have xAbove : (-(17/10):ℝ)≤x := by linarith only [xLow]
    have hit := (ObtuseCornerReduction.horizontal_closed geo.near (-(17/10))).mpr
      ⟨gap.le,xAbove.trans coverX⟩
    exact Set.disjoint_left.mp (disjoint 0 2 (by decide)) (by simpa using leftCorner) hit
  have launch {floor : ℚ} {span : Option ℚ} {target : PolynomialDirection}
      (nearLo : (floor:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
      (covers : ∀ a : ℚ, span=some a → min (ms 2).startPoint.1 (ms 2).endPoint.1≤(a:ℝ))
      (checked : reciprocalCheck flippedReciprocalWedge (58/5) floor span target=true) :
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
    refine reciprocal_route_escape (box := flippedReciprocalWedge)
      (by simpa [flippedReciprocalWedge,Rat.cast_neg,Rat.cast_div] using geo)
      (by norm_num) (by simpa [Rat.cast_div] using high) yPos
      (by norm_num [flippedReciprocalWedge]) (by norm_num [flippedReciprocalWedge])
      (by simpa [flippedReciprocalWedge,Rat.cast_div] using And.intro ratioLow ratioHigh)
      (by simpa [flippedReciprocalWedge,Rat.cast_div] using And.intro yLow.le yBelow.le)
      (by simp [ReciprocalWedge.Anchors,flippedReciprocalWedge]) nearLo
      (by simpa [flippedReciprocalWedge,Rat.cast_div] using nearHi.le) ?_ checked
    intro a eq
    refine ⟨covers a eq,?_⟩
    apply le_trans _ coverX
    norm_num [flippedReciprocalWedge,Rat.cast_div]
    linarith only [xLow]
  obtain ⟨longChecked,midChecked,shortChecked⟩ := flipped_reciprocal_checks
  by_cases long : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(-(1/5):ℝ)
  · apply trapped (launch (by simpa [Rat.cast_neg,Rat.cast_div] using floor) ?_ longChecked)
    intro a eq
    obtain rfl := Option.some.inj eq
    simpa [Rat.cast_neg,Rat.cast_div] using long
  by_cases middle : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(0:ℝ)
  · apply trapped (launch (by simpa [Rat.cast_neg,Rat.cast_div] using le_of_not_ge long) ?_ midChecked)
    intro a eq
    obtain rfl := Option.some.inj eq
    simpa using middle
  · exact trapped (launch (by simpa using le_of_not_ge middle) (by simp) shortChecked)

/-- At the original tilted slopes, every interior source escapes at any
spacing when the left tilted mirror omits the apex. -/
theorem original_slopes_escape_without_left_apex_all_spacings
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (absent : (0,0)∉(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases low : K≤58/5
  · exact original_slopes_escape_without_left_apex_up_to_far_height geo
      low yPos yBelow left right absent disjoint
  by_cases cutoff : -x≤(1133/1965:ℝ)*(2-y)
  · exact original_escape_of_reflected_near_cutoff geo (fun apex => (absent apex).elim)
      yPos yBelow left right cutoff disjoint
  apply reflected_escape
  exact flipped_reciprocal_corner_escape
    (by simpa only [neg_neg] using flipped_layout geo) (le_of_not_ge low) yPos yBelow
    (by linarith only [left]) (lt_of_not_ge cutoff) (flipped_disjoint disjoint)

/-- The result without the left apex in the original length units. -/
theorem original_slopes_escape_without_left_apex_all_spacings_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (absent : (0,0)∉(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yPos.trans yBelow
  let frame := normalizationFrame H hPos
  let scene (i : Fin 4) := frame.mirror (ms i)
  apply escape_from_scaled_source hPos
  have mapped : Layout scene (-(3/5)) (17/10) 1 (K/H) := by
    simpa [scene,frame,hPos.ne'] using layout_at_scale geo hPos
  have away : (0,0)∉(scene 0).closedSegment := by
    intro hit
    apply absent
    apply (MirrorFrame.map_closedSegment frame ((0,0):Point) (ms 0)).mp
    simpa [frame,normalized_point] using hit
  have apart (i j : Fin 4) (distinct : i≠j) : Disjoint (scene i).closedSegment (scene j).closedSegment :=
    (MirrorFrame.map_disjoint frame (ms i) (ms j)).mpr (disjoint i j distinct)
  exact original_slopes_escape_without_left_apex_all_spacings mapped (div_pos yPos hPos)
    ((div_lt_one hPos).mpr yBelow) (by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right left hPos)
    (by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right right hPos) away apart

/-- At the original tilted slopes, all disjoint mirror placements admit
escape at far heights at least ten times the near height. -/
theorem original_slopes_escape_at_tenfold_far_height_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (wide : 10*H≤K) (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yPos.trans yBelow
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped mappedLeft mappedRight _ apart
  have mappedYPos := div_pos yPos hPos
  have mappedYBelow := (div_lt_one hPos).mpr yBelow
  by_cases apex : (0,0)∈(scene 0).closedSegment
  · have tall : 10≤K/H := (le_div_iff₀ hPos).mpr wide
    exact original_slopes_escape_with_left_apex_at_wide_spacing mapped
      ((by norm_num : (5/2:ℝ)≤10).trans tall) mappedYPos mappedYBelow mappedLeft mappedRight
      apex (Or.inr (Or.inr tall)) apart
  · exact original_slopes_escape_without_left_apex_all_spacings mapped
      mappedYPos mappedYBelow mappedLeft mappedRight apex apart

#print axioms original_slopes_escape_without_left_apex_all_spacings_scaled
#print axioms original_slopes_escape_at_tenfold_far_height_scaled

private def lowBridgeHeight : Linear := ⟨5/2,23/40⟩

private def highBridgeHeight : Linear := ⟨28/5,22/5⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem intermediate_height_checks :
    wideSpacingCheck lowBridgeHeight (1/25) (some (3/10)) (upperNearApexTarget lowBridgeHeight)=true ∧
    wideSpacingCheck highBridgeHeight (1/25) (some (3/10))
      (wideReturnTarget (.const 1) highBridgeHeight)=true := by decide +kernel

/-- At the original tilted slopes, all disjoint placements admit escape
from every interior source at a far height at most 123/40 or above 28/5. -/
theorem original_slopes_escape_outside_intermediate_heights
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : K≤123/40 ∨ 28/5<K) (yPos : 0<y) (yBelow : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases close : K≤5/2
  · exact original_slopes_all_interior_sources_escape_up_to_three_halves_spacing geo
      close yPos yBelow left right disjoint
  by_cases far : 10≤K
  · exact original_slopes_escape_at_tenfold_far_height_scaled geo
      (by simpa using far) yPos yBelow left right disjoint
  by_cases apex : (0,0)∈(ms 0).closedSegment
  · by_cases covered : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(1/25:ℝ) ∨
        (3/10:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1
    · exact original_slopes_escape_with_left_apex_at_wide_spacing geo (le_of_not_ge close)
        yPos yBelow left right apex (covered.imp id Or.inl) disjoint
    have endpoint := not_or.mp covered
    by_cases cutoff : x≤ObtuseDirectApexRegion.sourceCutoff (3/5) (17/10)*(2-y)
    · exact escape_for_slope_band geo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) yPos yBelow left right cutoff apex disjoint
    have beyond := lt_of_not_ge cutoff
    norm_num [ObtuseDirectApexRegion.sourceCutoff] at beyond
    apply shallow_upper_corner_cases geo yBelow right beyond apex disjoint
    intro _ nearHi rightLo coverX leftCorner
    have escapeVia {h : Linear} {target : PolynomialDirection}
        (lo : (h.c0:ℝ)<K) (hi : K≤(h.c0:ℝ)+(h.c1:ℝ)) (width : 0<(h.c1:ℝ))
        (checked : wideSpacingCheck h (1/25) (some (3/10)) target=true) :
        ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
      refine shallow_route_escape geo lo hi width yBelow right beyond apex leftCorner
        (floor := 1/25) (by simpa [Rat.cast_div] using le_of_not_ge endpoint.1) nearHi rightLo ?_ checked
      intro a eq
      obtain rfl := Option.some.inj eq
      exact ⟨by simpa [Rat.cast_div] using le_of_not_ge endpoint.2,
        (by linarith only [beyond,yBelow] : ((286/175)*(1144/1167):ℝ)≤x).trans coverX⟩
    obtain ⟨lowChecked,highChecked⟩ := intermediate_height_checks
    rcases height with low | high
    · exact escapeVia
        (by simpa [lowBridgeHeight,Rat.cast_div] using lt_of_not_ge close)
        (by norm_num [lowBridgeHeight,Rat.cast_div]; linarith only [low])
        (by norm_num [lowBridgeHeight,Rat.cast_div])
        lowChecked
    · exact escapeVia
        (by simpa [highBridgeHeight,Rat.cast_div] using high)
        (by norm_num [highBridgeHeight,Rat.cast_div]; linarith only [lt_of_not_ge far])
        (by norm_num [highBridgeHeight,Rat.cast_div])
        highChecked
  · exact original_slopes_escape_without_left_apex_all_spacings geo yPos yBelow left right
      apex disjoint

/-- The same two far-height ranges in the original length units. -/
theorem original_slopes_escape_outside_intermediate_height_ratios
    {ms : Fin 4 → Mirror} {H K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) H K)
    (height : K≤(123/40)*H ∨ (28/5)*H<K) (yPos : 0<y) (yBelow : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have hPos := yPos.trans yBelow
  apply escape_via_normalized_layout geo hPos left right disjoint
  intro scene mapped mappedLeft mappedRight _ apart
  have bounds : K/H≤123/40 ∨ 28/5<K/H := height.imp
    ((div_le_iff₀ hPos).mpr) ((lt_div_iff₀ hPos).mpr)
  exact original_slopes_escape_outside_intermediate_heights mapped bounds
    (div_pos yPos hPos) ((div_lt_one hPos).mpr yBelow) mappedLeft mappedRight apart

#print axioms original_slopes_escape_outside_intermediate_height_ratios

end CloseSourceRectangles

end OMA.S_mo_286155.ObtuseUnfoldedApexReturn
