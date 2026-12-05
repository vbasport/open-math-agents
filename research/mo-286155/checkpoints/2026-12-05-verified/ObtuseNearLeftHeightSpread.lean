import ObtuseDescendingRightShadow

namespace OMA.S_mo_286155.ObtuseNearLeftHeightSpread

open TrapezoidBase ObtuseWedgePhase ObtuseDirectTipAim ObtuseDirectTipEscape
open MirrorEndpointEvents MirrorTipConventions MirrorInteriorLeg AdaptiveApex
open MirrorEndpointPerturbation ObtuseRightTipAngleIntervals ObtuseNearLeftGapFan
open ObtuseDescendingRightShadow

/-- Crossing height of the infinite support, written in the coordinates
of a virtual source and its reflected launch direction. -/
noncomputable def rightCrossingHeight (source : Point) (q : ℝ) (v : Point) : ℝ :=
  source.2-sideValue q source*v.2/sideValue q v

theorem reflected_slope_area {m : Mirror} {p a b : ℝ} (line : side m p 0) :
    orientedArea (reflected m (a,-1)) (reflected m (b,-1))=a-b := by
  let d := 1+p*p
  let v := reflected m (a,-1)
  let w := reflected m (b,-1)
  have den : 0<d := AcuteCapRates.denom_pos p
  obtain ⟨ax,ay⟩ := reflection_coordinates line (a,-1)
  obtain ⟨bx,byy⟩ := reflection_coordinates line (b,-1)
  change v.1*d=(p*p-1)*a+2*p*(-1) at ax
  change v.2*d=2*p*a+(1-p*p)*(-1) at ay
  change w.1*d=(p*p-1)*b+2*p*(-1) at bx
  change w.2*d=2*p*b+(1-p*p)*(-1) at byy
  apply mul_right_cancel₀ (pow_ne_zero 2 den.ne')
  change orientedArea v w*d^2=(a-b)*d^2
  calc
    _ = (v.1*d)*(w.2*d)-(v.2*d)*(w.1*d) := by dsimp [orientedArea]; ring
    _ = _ := by rw [ax,ay,bx,byy]; dsimp [d]; ring

/-- The exact separation of the crossings, multiplied by the
two support-crossing rates, is the virtual source's signed
separation times the launch-slope difference. -/
theorem right_crossing_height_difference {m : Mirror} {p q a b : ℝ} (line : side m p 0)
    (source : Point)
    (nza : sideValue q (reflected m (a,-1))≠0)
    (nzb : sideValue q (reflected m (b,-1))≠0) :
    let v := reflected m (a,-1)
    let w := reflected m (b,-1)
    (rightCrossingHeight source q v-rightCrossingHeight source q w)*
      sideValue q v*sideValue q w= -(sideValue q source)*(b-a) := by
  let v := reflected m (a,-1)
  let w := reflected m (b,-1)
  let h := rightCrossingHeight source q v
  let j := rightCrossingHeight source q w
  let ra := sideValue q v
  let rb := sideValue q w
  let S := sideValue q source
  have first : (h-source.2)*ra= -(S*v.2) := by
    have scale : (S*v.2/ra)*ra=S*v.2 := div_mul_cancel₀ _ nza
    change (source.2-S*v.2/ra-source.2)*ra=_
    nlinarith only [scale]
  have second : (j-source.2)*rb= -(S*w.2) := by
    have scale : (S*w.2/rb)*rb=S*w.2 := div_mul_cancel₀ _ nzb
    change (source.2-S*w.2/rb-source.2)*rb=_
    nlinarith only [scale]
  change (h-j)*ra*rb= -S*(b-a)
  calc
    _ = ((h-source.2)*ra)*rb-((j-source.2)*rb)*ra := by ring
    _ = S*orientedArea v w := by rw [first,second]; dsimp [ra,rb,sideValue,orientedArea]; ring
    _ = _ := by
      rw [show orientedArea v w=a-b from reflected_slope_area line]
      ring

theorem right_crossing_height_strictAntiOn {m : Mirror} {p q : ℝ} (line : side m p 0)
    (source : Point) (inside : sideValue q source<0) :
    StrictAntiOn (fun u => rightCrossingHeight source q (reflected m (u,-1)))
      {u | 0<sideValue q (reflected m (u,-1))} := by
  intro a ap b bp ordered
  have positive : 0< -(sideValue q source)*(b-a) :=
    mul_pos (neg_pos.mpr inside) (sub_pos.mpr ordered)
  have separation := right_crossing_height_difference line source
    (show 0<sideValue q (reflected m (a,-1)) from ap).ne'
    (show 0<sideValue q (reflected m (b,-1)) from bp).ne'
  change 0<sideValue q (reflected m (a,-1)) at ap
  change 0<sideValue q (reflected m (b,-1)) at bp
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left (separation.symm ▸ positive) bp.le) ap.le)

/-- If a downward ray that just reflected off the left tilt cannot
escape, the next contact must land within the right mirror's span.
The virtual source gives its crossing height with no contact times. -/
theorem required_right_landing_after_left {ms : Fin 4 → Mirror}
    {p q H K L U x Y u s : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (cut : 0≤L) (virtualAbove : H≤Y)
    (bottom : min (ms 1).startPoint.2 (ms 1).endPoint.2=L)
    (top : max (ms 1).startPoint.2 (ms 1).endPoint.2=U)
    (inside : p*H<x+(Y-H)*u)
    (first : ClosedFirst ms ⟨(x+(Y-H)*u,H),(u,-1)⟩ 0 s)
    (down : (reflected (ms 0) (u,-1)).2<0)
    (blocked : ¬EscapesWithReflectingTips ms ⟨(x+(Y-H)*u,H),(u,-1)⟩) :
    let A := ObtuseTwoGlue.image (ms 0) (x,Y)
    let v := reflected (ms 0) (u,-1)
    sideValue q A<0 ∧ 0<sideValue q v ∧ L≤rightCrossingHeight A q v ∧
      rightCrossingHeight A q v≤U := by
  let r : Ray := ⟨(x+(Y-H)*u,H),(u,-1)⟩
  let a := afterHit r (ms 0) s
  let A := ObtuseTwoGlue.image (ms 0) (x,Y)
  let v := reflected (ms 0) (u,-1)
  have hit := first.1
  have leftOrigin : sideValue p a.origin=0 := side_at_closed_point geo.left hit.2.1
  have leave : 0<sideValue p a.direction := by
    have side := leftOrigin
    change sideValue p (advance r.origin r.direction s)=0 at side
    rw [sideValue_advance] at side
    have rate : sideValue p r.direction<0 := by
      by_contra! wrong
      have start : 0<sideValue p r.origin := sub_pos.mpr inside
      exact (add_pos_of_pos_of_nonneg start (mul_nonneg hit.1.le wrong)).ne' side
    change 0<sideValue p (reflected (ms 0) r.direction)
    rw [own_turn geo.left]
    exact neg_pos.mpr rate
  have below : a.origin.2<H := by
    change H+s*(-1)<H
    linarith only [hit.1]
  have existsNext : ∃ i t, ClosedContact a (ms i) t := by
    by_contra! stop
    apply blocked
    apply reflect_and_escape first
    exact ⟨[],a,.nil _,fun zero => down.ne (congrArg Prod.snd zero),stop⟩
  obtain ⟨i,t,next⟩ := existsNext
  let z := advance a.origin a.direction t
  have drops : z.2<a.origin.2 := add_lt_of_neg_right _ (mul_neg_of_pos_of_neg next.1 down)
  have rightNext : i=1 := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point geo.left next.2.1
      rw [sideValue_advance,leftOrigin,zero_add] at on
      exact ((mul_pos next.1 leave).ne' on).elim
    · rfl
    · exact ((drops.trans below).ne (level_at_closed_point geo.near next.2.1)).elim
    · exact ((drops.trans (below.trans geo.heights)).ne
        (level_at_closed_point geo.far next.2.1)).elim
  subst i
  obtain ⟨low,high⟩ := ObtusePairedTipContinuations.closed_point_height_bounds next.2.1
  rw [bottom] at low
  rw [top] at high
  have sourceHeight : 0<a.origin.2 := cut.trans_lt (low.trans_lt drops)
  have rightStart : sideValue q a.origin<0 :=
    sub_neg.mpr ((sub_eq_zero.mp leftOrigin).trans_lt
      (mul_lt_mul_of_pos_right ordered sourceHeight))
  have atRight : sideValue q z=0 := side_at_closed_point geo.right next.2.1
  have rightAt := atRight
  change sideValue q (advance a.origin a.direction t)=0 at rightAt
  rw [sideValue_advance] at rightAt
  have positiveRate : 0<sideValue q v := by
    change 0<sideValue q a.direction
    by_contra! wrong
    exact (add_neg_of_neg_of_nonpos rightStart (mul_nonpos_of_nonneg_of_nonpos next.1.le wrong)).ne rightAt
  have virtualOrigin : r.origin=advance (x,Y) (u,-1) (Y-H) := by
    apply Prod.ext
    · rfl
    · dsimp [r,advance]
      ring
  have imageAt := ObtuseTwoGlue.image_advance (ms 0) r.origin r.direction s
  have imageOrigin : ObtuseTwoGlue.image (ms 0) r.origin=advance A v (Y-H) := by
    rw [virtualOrigin,ObtuseTwoGlue.image_advance]
  rw [ObtuseTwoGlue.image_fixes_closed (ms 0) _ hit.2.1,imageOrigin] at imageAt
  have aPlace : a.origin=advance A v (Y-H+s) := by
    calc
      _ = advance (advance A v (Y-H)) v s := imageAt
      _ = _ := by apply Prod.ext <;> dsimp [advance] <;> ring
  have Aleft : sideValue q A<0 := by
    rw [aPlace,sideValue_advance] at rightStart
    have time : 0≤Y-H+s := add_nonneg (sub_nonneg.mpr virtualAbove) hit.1.le
    linarith only [rightStart,mul_nonneg time positiveRate.le]
  let T := Y-H+s+t
  have zPlace : z=advance A v T := by
    change advance a.origin v t=advance A v T
    rw [aPlace]
    apply Prod.ext <;> dsimp [T,advance] <;> ring
  rw [zPlace,sideValue_advance] at atRight
  have clock : T= -(sideValue q A)/sideValue q v :=
    (eq_div_iff positiveRate.ne').mpr (by linarith only [atRight])
  have height : z.2=rightCrossingHeight A q v := by
    rw [zPlace,clock]
    dsimp [advance,rightCrossingHeight]
    ring
  exact ⟨Aleft,positiveRate,height ▸ low,height ▸ high⟩

private theorem affine_nonnegative_at_left {a b lo hi : ℝ} (width : lo<hi)
    (inside : ∀ u∈Set.Ioo lo hi, 0≤a+b*u) : 0≤a+b*lo := by
  by_contra! neg
  have positive : 0< -a+(-b)*lo := by linarith only [neg]
  obtain ⟨ε,εPos,near⟩ := affine_positive positive
  let d := min (ε/2) ((hi-lo)/2)
  have dPos : 0<d := lt_min (half_pos εPos) (half_pos (sub_pos.mpr width))
  have dNear : d<ε :=
    (min_le_left _ _).trans_lt (half_lt_self εPos)
  have dInside : d<hi-lo :=
    (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr width))
  have member : lo+d∈Set.Ioo lo hi := ⟨lt_add_of_pos_right lo dPos,by linarith only [dInside]⟩
  have little : |lo+d-lo|<ε := by
    rwa [add_sub_cancel_left,abs_of_pos dPos]
  linarith only [inside (lo+d) member,near (lo+d) little]

theorem affine_nonnegative_at_ends {a b lo hi : ℝ} (width : lo<hi)
    (inside : ∀ u∈Set.Ioo lo hi, 0≤a+b*u) : 0≤a+b*lo ∧ 0≤a+b*hi := by
  refine ⟨affine_nonnegative_at_left width inside,?_⟩
  have atUpper := affine_nonnegative_at_left (a := a) (b := -b)
    (neg_lt_neg width) (fun u h => by
      have member : -u∈Set.Ioo lo hi :=
        ⟨by linarith only [h.2],by linarith only [h.1]⟩
      linarith only [inside (-u) member])
  simpa only [neg_mul_neg] using atUpper

private theorem cut_margin_crossing_height {A v : Point} {q L : ℝ}
    (rate : sideValue q v≠0) :
    descendingCutMargin A q L v=(L-rightCrossingHeight A q v)*sideValue q v := by
  have scale := div_mul_cancel₀ (sideValue q A*v.2) rate
  calc
    _ = (L-A.2)*sideValue q v+sideValue q A*v.2 := by
      dsimp [descendingCutMargin,sideValue]
      ring
    _ = (L-A.2)*sideValue q v+(sideValue q A*v.2/sideValue q v)*sideValue q v := by rw [scale]
    _ = _ := by unfold rightCrossingHeight; ring

/-- The branch of original launch slopes with a first lower-horizontal
reflection, then a left reflection whose outgoing ray descends. -/
def NearLeftDownRoute (ms : Fin 4 → Mirror) (p H x y u : ℝ) : Prop :=
  let r : Ray := ⟨(x,y),(u,1)⟩
  let a : Ray := ⟨(x+(H-y)*u,H),(u,-1)⟩
  p*H<a.origin.1 ∧ (reflected (ms 0) a.direction).2<0 ∧
    ClosedFirst ms r 2 (H-y) ∧ ∃ s, ClosedFirst ms a 0 s

/-- A whole open launch interval following the downward near-left route
forces a quantitative right-mirror span if all the rays are trapped.
Endpoint rates and heights follow from interior rays, so the two
boundary launches need not follow the same reflection itinerary. -/
theorem trapped_near_left_interval_requires_right_span {ms : Fin 4 → Mirror}
    {p q H K L U x y lo hi : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (cut : 0≤L) (below : y<H)
    (bottom : min (ms 1).startPoint.2 (ms 1).endPoint.2=L)
    (top : max (ms 1).startPoint.2 (ms 1).endPoint.2=U)
    (width : lo<hi)
    (route : ∀ u∈Set.Ioo lo hi, NearLeftDownRoute ms p H x y u)
    (blocked : ∀ u∈Set.Ioo lo hi, ¬EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩) :
    let A := ObtuseTwoGlue.image (ms 0) (x,2*H-y)
    let va := reflected (ms 0) (lo,-1)
    let vb := reflected (ms 0) (hi,-1)
    sideValue q A<0 ∧ 0<sideValue q va ∧ 0<sideValue q vb ∧
      -(sideValue q A)*(hi-lo)≤(U-L)*sideValue q va*sideValue q vb := by
  let Y := 2*H-y
  let A := ObtuseTwoGlue.image (ms 0) (x,Y)
  let f := (⟨(0,-1),(1,0)⟩ : AffineDirection).turn (ms 0)
  have fEq (u : ℝ) : f.eval u=reflected (ms 0) (u,-1) := by
    dsimp only [f]
    rw [affine_direction_turn_eval]
    simp [AffineDirection.eval]
  have atHeight : Y-H=H-y := by dsimp [Y]; ring
  have above : H≤Y := by dsimp [Y]; linarith only [below]
  have landing (u : ℝ) (member : u∈Set.Ioo lo hi) :
      sideValue q A<0 ∧ 0<sideValue q (f.eval u) ∧
      L≤rightCrossingHeight A q (f.eval u) ∧ rightCrossingHeight A q (f.eval u)≤U := by
    obtain ⟨inside,down,first,s,next⟩ := route u member
    let r : Ray := ⟨(x,y),(u,1)⟩
    let a : Ray := ⟨(x+(H-y)*u,H),(u,-1)⟩
    have bounce : afterHit r (ms 2) (H-y)=a := by
      unfold afterHit
      change (⟨advance (x,y) (u,1) (H-y),reflected (ms 2) (u,1)⟩ : Ray)=a
      rw [reflected_base geo.near u 1]
      apply ray_eq
      · apply Prod.ext
        · rfl
        · dsimp [advance,a]
          ring
      · rfl
    have stuck : ¬EscapesWithReflectingTips ms a := by
      intro escape
      exact blocked u member (reflect_and_escape first (bounce.symm ▸ escape))
    rw [fEq]
    exact required_right_landing_after_left geo ordered cut above bottom top
      (atHeight.symm ▸ inside) (atHeight.symm ▸ next) down (atHeight.symm ▸ stuck)
  have mid : (lo+hi)/2∈Set.Ioo lo hi := ⟨by linarith only [width],by linarith only [width]⟩
  have virtualLeft : sideValue q A<0 := (landing _ mid).1
  have rateAffine (u : ℝ) :
      sideValue q (f.eval u)=sideValue q f.offset+sideValue q f.rate*u := by
    dsimp [sideValue,AffineDirection.eval]
    ring
  have marginAffine (B u : ℝ) :
      descendingCutMargin A q B (f.eval u)=
        descendingCutMargin A q B f.offset+descendingCutMargin A q B f.rate*u := by
    dsimp [descendingCutMargin,AffineDirection.eval]
    ring
  have rateEnds := affine_nonnegative_at_ends width (fun u member => by
    rw [←rateAffine]
    exact (landing u member).2.1.le)
  have lowEnds := affine_nonnegative_at_ends
    (a := -(descendingCutMargin A q L f.offset)) (b := -(descendingCutMargin A q L f.rate))
    width (fun u member => by
      obtain ⟨_,rate,lo,_⟩ := landing u member
      have margin := cut_margin_crossing_height (A := A) (L := L) rate.ne'
      have sign := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lo) rate.le
      rw [marginAffine] at margin
      linarith only [margin,sign])
  have highEnds := affine_nonnegative_at_ends width (fun u member => by
    rw [←marginAffine]
    obtain ⟨_,rate,_,hi⟩ := landing u member
    rw [cut_margin_crossing_height (A := A) (L := U) rate.ne']
    exact mul_nonneg (sub_nonneg.mpr hi) rate.le)
  have positiveEndpoint (u : ℝ) (rate : 0≤sideValue q (f.eval u))
      (low : descendingCutMargin A q L (f.eval u)≤0)
      (high : 0≤descendingCutMargin A q U (f.eval u)) :
      0<sideValue q (f.eval u) := by
    by_contra! notPositive
    have zero := le_antisymm notPositive rate
    have changeInMargin := descending_cut_margin_difference A (f.eval u) q L U
    rw [zero,mul_zero] at changeInMargin
    have lowZero : descendingCutMargin A q L (f.eval u)=0 := by
      linarith only [low,high,changeInMargin]
    have expression :
        descendingCutMargin A q L (f.eval u)=
          (L-A.2)*sideValue q (f.eval u)+sideValue q A*(f.eval u).2 := by
      dsimp [descendingCutMargin,sideValue]
      ring
    rw [zero,mul_zero,zero_add,lowZero] at expression
    have vy : (f.eval u).2=0 :=
      (mul_eq_zero.mp expression.symm).resolve_left virtualLeft.ne
    have vx : (f.eval u).1=0 := by simpa [sideValue,vy] using zero
    have area := reflected_slope_area (a := u) (b := u+1) geo.left
    rw [←fEq u,show f.eval u=(0,0) from Prod.ext vx vy] at area
    simp [orientedArea] at area
  have loRate : 0<sideValue q (f.eval lo) := by
    apply positiveEndpoint
    · rw [rateAffine]; exact rateEnds.1
    · rw [marginAffine]; linarith only [lowEnds.1]
    · rw [marginAffine]; exact highEnds.1
  have hiRate : 0<sideValue q (f.eval hi) := by
    apply positiveEndpoint
    · rw [rateAffine]; exact rateEnds.2
    · rw [marginAffine]; linarith only [lowEnds.2]
    · rw [marginAffine]; exact highEnds.2
  have loHeight : rightCrossingHeight A q (f.eval lo)≤U := by
    have sign : 0≤descendingCutMargin A q U (f.eval lo) := by
      rw [marginAffine]; exact highEnds.1
    rw [cut_margin_crossing_height loRate.ne'] at sign
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left sign loRate)
  have hiHeight : L≤rightCrossingHeight A q (f.eval hi) := by
    have sign : descendingCutMargin A q L (f.eval hi)≤0 := by
      rw [marginAffine]; linarith only [lowEnds.2]
    rw [cut_margin_crossing_height hiRate.ne'] at sign
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left sign hiRate)
  have difference : rightCrossingHeight A q (f.eval lo)-
      rightCrossingHeight A q (f.eval hi)≤U-L := by linarith only [loHeight,hiHeight]
  have scaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right difference loRate.le) hiRate.le
  rw [fEq] at loRate hiRate
  rw [fEq,fEq] at scaled
  rw [right_crossing_height_difference geo.left A loRate.ne' hiRate.ne'] at scaled
  exact ⟨virtualLeft,loRate,hiRate,scaled⟩

/-- A right mirror shorter than the required spread leaves an
escaping direction strictly inside the verified branch. -/
theorem escape_in_near_left_interval_of_short_right {ms : Fin 4 → Mirror}
    {p q H K L U x y lo hi : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (cut : 0≤L) (below : y<H)
    (bottom : min (ms 1).startPoint.2 (ms 1).endPoint.2=L)
    (top : max (ms 1).startPoint.2 (ms 1).endPoint.2=U)
    (width : lo<hi)
    (route : ∀ u∈Set.Ioo lo hi, NearLeftDownRoute ms p H x y u)
    (short : let A := ObtuseTwoGlue.image (ms 0) (x,2*H-y)
      (U-L)*sideValue q (reflected (ms 0) (lo,-1))*sideValue q (reflected (ms 0) (hi,-1))<
        -(sideValue q A)*(hi-lo)) :
    ∃ u∈Set.Ioo lo hi, EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩ := by
  by_contra! blocked
  exact short.not_ge (trapped_near_left_interval_requires_right_span
    geo ordered cut below bottom top width route blocked).2.2.2

private noncomputable def narrowRight : Mirror :=
  ⟨(12/5,4/5),(3,1),by intro equal; have y := congrArg Prod.snd equal; norm_num at y⟩

noncomputable def narrowRightScene (i : Fin 4) : Mirror :=
  if i=1 then narrowRight else shortRightScene i

private theorem left_start : (narrowRightScene 0).startPoint=(1/2,-1) := rfl
private theorem left_end : (narrowRightScene 0).endPoint=(-5/4,5/2) := rfl
private theorem near_start : (narrowRightScene 2).startPoint=(-19/20,2) := rfl
private theorem near_end : (narrowRightScene 2).endPoint=(5,2) := rfl
private theorem far_start : (narrowRightScene 3).startPoint=(-6,4) := rfl
private theorem far_end : (narrowRightScene 3).endPoint=(10,4) := rfl
private theorem right_mirror : narrowRightScene 1=narrowRight := rfl
private theorem original_right_start : (shortRightScene 1).startPoint=(3/2,1/2) := rfl
private theorem original_right_end : (shortRightScene 1).endPoint=(3,1) := rfl

private theorem example_layout : Layout narrowRightScene (-(1/2)) 3 2 4 := by
  constructor <;> norm_num [side,base,left_start,left_end,near_start,near_end,
    far_start,far_end,right_mirror,narrowRight]

private theorem example_low : min (narrowRightScene 1).startPoint.2
    (narrowRightScene 1).endPoint.2=4/5 := by norm_num [right_mirror,narrowRight,min_def]
private theorem example_high : max (narrowRightScene 1).startPoint.2
    (narrowRightScene 1).endPoint.2=1 := by norm_num [right_mirror,narrowRight,max_def]
private theorem old_right_support : side (shortRightScene 1) 3 0 := by
  norm_num [side,original_right_start,original_right_end]

private theorem example_shrinks (j : Fin 4) :
    (narrowRightScene j).closedSegment ⊆ (shortRightScene j).closedSegment := by
  by_cases right : j=1
  · subst j
    intro z member
    obtain ⟨low,high⟩ := ObtusePairedTipContinuations.closed_point_height_bounds member
    rw [example_low] at low
    rw [example_high] at high
    have point : z=(3*z.2,z.2) :=
      Prod.ext (sub_eq_zero.mp (side_at_closed_point example_layout.right member)) rfl
    rw [point]
    apply tilted_closed old_right_support
    · norm_num [original_right_start,original_right_end,min_def]
      exact (by norm_num : (1/2:ℝ)≤4/5).trans low
    · norm_num [original_right_start,original_right_end,max_def]
      exact high
  · simp [narrowRightScene,right]

theorem narrow_right_scene_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (narrowRightScene i).closedSegment (narrowRightScene j).closedSegment :=
  (short_scene_disjoint i j different).mono (example_shrinks i) (example_shrinks j)

private theorem first_after_shortening {r : Ray} {i : Fin 4} {t : ℝ}
    (same : narrowRightScene i=shortRightScene i) (first : ClosedFirst shortRightScene r i t) :
    ClosedFirst narrowRightScene r i t := by
  refine ⟨same.symm ▸ first.1,?_⟩
  intro j s earlier hit
  apply first.2 j s earlier
  by_cases right : j=1
  · subst j
    have rate := ObtuseTiltOnlyTermination.nonzero_support_rate example_layout.right hit.2.2
    exact ⟨hit.1,example_shrinks 1 hit.2.1,transverse_to_tilt old_right_support rate⟩
  · simpa [narrowRightScene,right] using hit

private theorem example_velocity (u : ℝ) :
    reflected (narrowRightScene 0) (u,-1)=((4-3*u)/5,(-3-4*u)/5) := by
  apply Prod.ext <;>
    norm_num [reflected,dot,advance,Mirror.tangent,left_start,left_end] <;> ring

private theorem example_image :
    ObtuseTwoGlue.image (narrowRightScene 0) (-(1/5),3)=(-(57/25),49/25) := by
  norm_num [ObtuseTwoGlue.image,RaySegmentTest.toward,reflected,dot,advance,
    Mirror.tangent,left_start,left_end]

private theorem example_route (u : ℝ) (inBand : u∈Set.Ioo (-(3/5)) (-(1/2))) :
    NearLeftDownRoute narrowRightScene (-(1/2)) 2 (-(1/5)) 1 u := by
  obtain ⟨near,tilt,_⟩ := short_scene_two_bounce_clear_iff inBand.1 inBand.2.le
  have lo := inBand.1
  have oldBounce : afterHit ⟨(-(1/5),1),(u,1)⟩ (shortRightScene 2) 1=
      ⟨(-(1/5)+u,2),(u,-1)⟩ := by
    have same : shortRightScene 2=narrowRightScene 2 := rfl
    rw [same]
    unfold afterHit
    rw [reflected_base example_layout.near u 1]
    norm_num [advance]
  dsimp only [NearLeftDownRoute]
  refine ⟨?_,?_,?_,(4/5+u)/(1/2-u),?_⟩
  · norm_num
    linarith only [lo]
  · rw [example_velocity]
    dsimp
    linarith only [lo]
  · simpa only [show (2:ℝ)-1=1 by norm_num] using first_after_shortening rfl near
  · rw [oldBounce] at tilt
    simpa only [show (2:ℝ)-1=1 by norm_num,one_mul] using first_after_shortening rfl tilt

/-- The interior branch can be certified by comparing its required
crossing-height spread against a right mirror of height span 1/5. -/
theorem narrow_right_example_escape :
    ∃ u∈Set.Ioo (-(3/5)) (-(1/2)),
      EscapesWithReflectingTips narrowRightScene ⟨(-(1/5),1),(u,1)⟩ := by
  apply escape_in_near_left_interval_of_short_right example_layout
    (by norm_num) (by norm_num) (by norm_num) example_low example_high
    (by norm_num) example_route
  norm_num [example_image,example_velocity,sideValue]

theorem narrow_right_example_crossing_spread :
    let A := ObtuseTwoGlue.image (narrowRightScene 0) (-(1/5),3)
    rightCrossingHeight A 3 (reflected (narrowRightScene 0) (-(3/5),-1))-
      rightCrossingHeight A 3 (reflected (narrowRightScene 0) (-(1/2),-1))=6/19 := by
  norm_num [rightCrossingHeight,example_image,example_velocity,sideValue]

#print axioms reflected_slope_area
#print axioms right_crossing_height_difference
#print axioms right_crossing_height_strictAntiOn
#print axioms required_right_landing_after_left
#print axioms trapped_near_left_interval_requires_right_span
#print axioms escape_in_near_left_interval_of_short_right
#print axioms narrow_right_scene_disjoint
#print axioms narrow_right_example_escape
#print axioms narrow_right_example_crossing_spread

end OMA.S_mo_286155.ObtuseNearLeftHeightSpread
