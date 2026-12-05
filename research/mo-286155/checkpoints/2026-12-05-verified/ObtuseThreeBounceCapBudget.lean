import ObtuseNearLeftHeightSpread
import ObtuseCapLandingSpread

namespace OMA.S_mo_286155.ObtuseThreeBounceCapBudget

open TrapezoidBase ObtuseWedgePhase ObtuseDirectTipAim ObtuseDirectTipEscape
open MirrorEndpointEvents MirrorTipConventions MirrorInteriorLeg AdaptiveApex
open ObtuseClosedTiltBridge ObtuseNearLeftHeightSpread ObtuseTipProjectionPair
open ObtuseRightTipAngleIntervals ObtuseDescendingRightShadow

private theorem virtual_origin_after_reflection {m : Mirror} {r : Ray}
    {source : Point} {shift time : ℝ}
    (position : r.origin=advance source r.direction shift)
    (hit : ClosedContact r m time) :
    (afterHit r m time).origin=
      advance (ObtuseTwoGlue.image m source) (afterHit r m time).direction (shift+time) := by
  have transformed := ObtuseTwoGlue.image_advance m r.origin r.direction time
  have originImage := ObtuseTwoGlue.image_advance m source r.direction shift
  rw [←position] at originImage
  rw [ObtuseTwoGlue.image_fixes_closed m _ hit.2.1,originImage] at transformed
  change advance r.origin r.direction time=
    advance (ObtuseTwoGlue.image m source) (reflected m r.direction) (shift+time)
  rw [transformed]
  apply Prod.ext <;> dsimp [advance] <;> ring

private theorem slope_span_of_contact {m : Mirror} {r : Ray} {A : Point} {Y d t : ℝ}
    (baseLine : base m Y) (up : 0<r.direction.2) (Aheight : A.2<Y)
    (position : r.origin=advance A r.direction d) (hit : ClosedContact r m t) :
    r.direction.1/r.direction.2∈horizontalSlopeSpan A m Y := by
  let z := advance r.origin r.direction t
  have level : z.2=Y := level_at_closed_point baseLine hit.2.1
  have whereZ : z=advance A r.direction (d+t) := by
    dsimp only [z]
    conv_lhs => rw [position]
    apply Prod.ext <;> dsimp [advance] <;> ring
  have coordinate : z.1=A.1+(Y-A.2)*(r.direction.1/r.direction.2) := by
    have sum : (d+t)*r.direction.2=Y-A.2 := by
      rw [whereZ] at level
      dsimp [advance] at level
      linarith only [level]
    have identity : (d+t)=(Y-A.2)/r.direction.2 := (eq_div_iff up.ne').mpr sum
    rw [whereZ,identity]
    dsimp [advance]
    ring
  have member : (z.1,Y)∈m.closedSegment := (Prod.ext rfl level : z=(z.1,Y)) ▸ hit.2.1
  obtain ⟨lo,hi⟩ := (ObtuseCornerReduction.horizontal_closed baseLine z.1).mp member
  rw [coordinate] at lo hi
  exact ⟨(div_le_iff₀ (sub_pos.mpr Aheight)).mpr (by nlinarith only [lo]),
    (le_div_iff₀ (sub_pos.mpr Aheight)).mpr (by nlinarith only [hi])⟩

/-- If a trapped ray follows the downward lower-left route, it
must hit the positive part of the right tilt and then one of
the two horizontal mirrors. The doubly reflected image of the
near virtual source gives a common chart for both landings. -/
theorem trapped_near_left_forces_cap_window {ms : Fin 4 → Mirror}
    {p q H K x y u : ℝ} (geo : Layout ms p q H K) (ordered : p<q) (wide : 1+p*q≤0)
    (below : y<H) (positiveRight : ∀ z∈(ms 1).closedSegment, 0<z.2)
    (route : NearLeftDownRoute ms p H x y u)
    (blocked : ¬EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩) :
    let c := doubleImageRay (ms 1) (ms 0) (x,2*H-y) u
    c.origin.2<H ∧ 0<c.direction.2 ∧ c.direction.1/c.direction.2∈
      horizontalSlopeSpan c.origin (ms 2) H ∪ horizontalSlopeSpan c.origin (ms 3) K := by
  let r : Ray := ⟨(x,y),(u,1)⟩
  let a : Ray := ⟨(x+(H-y)*u,H),(u,-1)⟩
  let Y := 2*H-y
  let c := doubleImageRay (ms 1) (ms 0) (x,Y) u
  obtain ⟨fromInside,down,first,s,second⟩ := route
  have afterNear : afterHit r (ms 2) (H-y)=a := by
    unfold afterHit
    change (⟨advance (x,y) (u,1) (H-y),reflected (ms 2) (u,1)⟩ : Ray)=a
    rw [reflected_base geo.near u 1]
    apply ray_eq
    · apply Prod.ext
      · rfl
      · dsimp [a,advance]
        ring
    · rfl
  let b := afterHit a (ms 0) s
  have leftOrigin : sideValue p b.origin=0 := side_at_closed_point geo.left second.1.2.1
  have leave : 0<sideValue p b.direction := by
    have atLeft := leftOrigin
    change sideValue p (advance a.origin a.direction s)=0 at atLeft
    rw [sideValue_advance] at atLeft
    have fromLeft : 0<sideValue p a.origin := sub_pos.mpr fromInside
    have towards : sideValue p a.direction<0 := by
      by_contra! wrong
      exact (add_pos_of_pos_of_nonneg fromLeft (mul_nonneg second.1.1.le wrong)).ne' atLeft
    change 0<sideValue p (reflected (ms 0) a.direction)
    rw [own_turn geo.left]
    exact neg_pos.mpr towards
  have bBelow : b.origin.2<H := by
    change H+s*(-1)<H
    linarith only [second.1.1]
  have bDown : b.direction.2<0 := down
  have bBlocked : ¬EscapesWithReflectingTips ms b := by
    intro exit
    exact blocked (reflect_and_escape first (afterNear.symm ▸ reflect_and_escape second exit))
  have onlyRight (i : Fin 4) (t : ℝ) (next : ClosedContact b (ms i) t) : i=1 := by
    have drop : (advance b.origin b.direction t).2<b.origin.2 :=
      add_lt_of_neg_right _ (mul_neg_of_pos_of_neg next.1 bDown)
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point geo.left next.2.1
      rw [sideValue_advance,leftOrigin,zero_add] at on
      exact ((mul_pos next.1 leave).ne' on).elim
    · rfl
    · exact ((drop.trans bBelow).ne (level_at_closed_point geo.near next.2.1)).elim
    · exact ((drop.trans (bBelow.trans geo.heights)).ne (level_at_closed_point geo.far next.2.1)).elim
  have next : ∃ t, ClosedContact b (ms 1) t := by
    by_contra! noRight
    exact bBlocked ⟨[],b,.nil _,fun stop => bDown.ne (congrArg Prod.snd stop),
      fun i t nc => noRight t (onlyRight i t nc ▸ nc)⟩
  obtain ⟨t,hit⟩ := next
  have third : ClosedFirst ms b 1 t := by
    refine ⟨hit,?_⟩
    intro i τ before earlier
    obtain rfl := onlyRight i τ earlier
    exact before.ne (closed_contact_time_unique earlier hit)
  let v := afterHit b (ms 1) t
  have vPositive : 0<v.origin.2 := positiveRight _ hit.2.1
  have descending : v.origin.2<b.origin.2 :=
    add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hit.1 bDown)
  have inside := positive_left_to_right_turn ordered wide geo.right leftOrigin
    (vPositive.trans descending) hit vPositive
  have up : 0<v.direction.2 := moves_inside_wedge_rises ordered inside
  have fromSource : a.origin=advance (x,Y) a.direction (H-y) := by
    apply Prod.ext
    · rfl
    · dsimp [a,Y,advance]
      ring
  have startB := virtual_origin_after_reflection fromSource second.1
  have startV := virtual_origin_after_reflection startB hit
  have imagePosition : v.origin=advance c.origin v.direction (H-y+s+t) := startV
  have vDirection : v.direction=c.direction := rfl
  have Aheight : c.origin.2<H := by
    have aboveSource : c.origin.2<v.origin.2 := by
      rw [imagePosition]
      exact lt_add_of_pos_right _ (mul_pos
        (add_pos (add_pos (sub_pos.mpr below) second.1.1) hit.1) up)
    exact aboveSource.trans (descending.trans bBelow)
  have complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := index_values i
  have upcoming := inward_bridge_next_cap_or_escape ordered geo.heights complete
    geo.left geo.right geo.near geo.far inside
  change c.origin.2<H ∧ 0<c.direction.2 ∧ c.direction.1/c.direction.2∈
    horizontalSlopeSpan c.origin (ms 2) H ∪ horizontalSlopeSpan c.origin (ms 3) K
  refine ⟨Aheight,vDirection ▸ up,?_⟩
  rw [←vDirection]
  rcases upcoming with ⟨time,nextNear⟩ | ⟨_,⟨time,nextFar⟩ | exit⟩
  · exact .inl (slope_span_of_contact geo.near up Aheight imagePosition nextNear.1)
  · exact .inr (slope_span_of_contact geo.far up (Aheight.trans geo.heights) imagePosition nextFar.1)
  · exact (bBlocked (reflect_and_escape third exit)).elim

private theorem slope_attained_in_open_interval {f : AffineDirection} {lo hi s : ℝ}
    (width : lo<hi) (up : ∀ u∈Set.Ioo lo hi, 0<(f.eval u).2)
    (leftUp : 0<(f.eval lo).2) (rightUp : 0<(f.eval hi).2)
    (loSlope : s<(f.eval lo).1/(f.eval lo).2) (hiSlope : (f.eval hi).1/(f.eval hi).2<s) :
    ∃ u∈Set.Ioo lo hi, (f.eval u).1/(f.eval u).2=s := by
  let g (u : ℝ) := (f.eval u).1-s*(f.eval u).2
  have atLo : 0<g lo := sub_pos.mpr ((lt_div_iff₀ leftUp).mp loSlope)
  have atHi : g hi<0 := sub_neg.mpr ((div_lt_iff₀ rightUp).mp hiSlope)
  have den : 0<g lo-g hi := sub_pos.mpr (atHi.trans atLo)
  let t := g lo/(g lo-g hi)
  have positive : 0<t := div_pos atLo den
  have belowOne : t<1 := (div_lt_one den).mpr (by linarith only [atHi])
  let u := lo+t*(hi-lo)
  have lower : lo<u := lt_add_of_pos_right _ (mul_pos positive (sub_pos.mpr width))
  have upper : u<hi := by
    dsimp only [u]
    linarith only [mul_lt_mul_of_pos_right belowOne (sub_pos.mpr width)]
  have member : u∈Set.Ioo lo hi := ⟨lower,upper⟩
  have clock : t*(g lo-g hi)=g lo := div_mul_cancel₀ _ den.ne'
  have affine : g u=g lo+t*(g hi-g lo) := by
    dsimp [g,u,AffineDirection.eval]
    ring
  have root : g u=0 := by linarith only [clock,affine]
  exact ⟨u,member,(div_eq_iff (up u member).ne').mpr (sub_eq_zero.mp root)⟩

private theorem terminal_slope_separation {f : AffineDirection} {lo hi : ℝ}
    (area : orientedArea (f.eval lo) (f.eval hi)=hi-lo)
    (leftUp : 0<(f.eval lo).2) (rightUp : 0<(f.eval hi).2) :
    ((f.eval lo).1/(f.eval lo).2-(f.eval hi).1/(f.eval hi).2)*
      (f.eval lo).2*(f.eval hi).2=hi-lo := by
  calc
    _ = (((f.eval lo).1/(f.eval lo).2)*(f.eval lo).2)*(f.eval hi).2-
        (((f.eval hi).1/(f.eval hi).2)*(f.eval hi).2)*(f.eval lo).2 := by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ leftUp.ne',div_mul_cancel₀ _ rightUp.ne']
      simpa only [orientedArea,mul_comm] using area

/-- Coverage through an affine reflected fan controls both endpoint
velocities and every slope between the two limiting ratios. -/
theorem affine_slope_fan_covers_open_span {f : AffineDirection} {lo hi : ℝ} (width : lo<hi)
    (area : orientedArea (f.eval lo) (f.eval hi)=hi-lo) (lower upper : Point)
    (cover : ∀ u∈Set.Ioo lo hi, 0<(f.eval u).2 ∧
      (f.eval u).1/(f.eval u).2∈Set.Icc lower.1 lower.2 ∪ Set.Icc upper.1 upper.2) :
    let a := (f.eval lo).1/(f.eval lo).2
    let b := (f.eval hi).1/(f.eval hi).2
    0<(f.eval lo).2 ∧ 0<(f.eval hi).2 ∧ b<a ∧
      Set.Ioo b a ⊆ Set.Icc lower.1 lower.2 ∪ Set.Icc upper.1 upper.2 := by
  let m := min lower.1 upper.1
  let M := max lower.2 upper.2
  have bounds (u : ℝ) (member : u∈Set.Ioo lo hi) :
      0<(f.eval u).2 ∧ m*(f.eval u).2≤(f.eval u).1 ∧
        (f.eval u).1≤M*(f.eval u).2 := by
    obtain ⟨up,marks⟩ := cover u member
    obtain ⟨low,high⟩ : m≤(f.eval u).1/(f.eval u).2 ∧ (f.eval u).1/(f.eval u).2≤M := by
      rcases marks with mark | mark
      · exact ⟨(min_le_left _ _).trans mark.1,mark.2.trans (le_max_left _ _)⟩
      · exact ⟨(min_le_right _ _).trans mark.1,mark.2.trans (le_max_right _ _)⟩
    exact ⟨up,(le_div_iff₀ up).mp low,(div_le_iff₀ up).mp high⟩
  have atY := affine_nonnegative_at_ends (a := f.offset.2) (b := f.rate.2)
    width (fun u member => (cover u member).1.le)
  have atLow := affine_nonnegative_at_ends
    (a := f.offset.1-m*f.offset.2) (b := f.rate.1-m*f.rate.2) width (fun u member => by
      have low := (bounds u member).2.1
      dsimp [AffineDirection.eval] at low
      nlinarith only [low])
  have atHigh := affine_nonnegative_at_ends
    (a := M*f.offset.2-f.offset.1) (b := M*f.rate.2-f.rate.1) width (fun u member => by
      have high := (bounds u member).2.2
      dsimp [AffineDirection.eval] at high
      nlinarith only [high])
  have notZero (u : ℝ) (vy : (f.eval u).2=0)
      (loBound : 0≤(f.offset.1-m*f.offset.2)+(f.rate.1-m*f.rate.2)*u)
      (hiBound : 0≤(M*f.offset.2-f.offset.1)+(M*f.rate.2-f.rate.1)*u) :
      f.eval u=(0,0) := by
    apply Prod.ext
    · dsimp [AffineDirection.eval] at vy ⊢
      have l := congrArg (fun z : ℝ => m*z) vy
      have h := congrArg (fun z : ℝ => M*z) vy
      nlinarith only [loBound,hiBound,l,h]
    · exact vy
  have leftUp : 0<(f.eval lo).2 := by
    rcases lt_or_eq_of_le atY.1 with p | e
    · exact p
    · have zero := notZero lo e.symm atLow.1 atHigh.1
      rw [zero] at area
      simp [orientedArea] at area
      linarith only [area,width]
  have rightUp : 0<(f.eval hi).2 := by
    rcases lt_or_eq_of_le atY.2 with p | e
    · exact p
    · have zero := notZero hi e.symm atLow.2 atHigh.2
      rw [zero] at area
      simp [orientedArea] at area
      linarith only [area,width]
  let a := (f.eval lo).1/(f.eval lo).2
  let b := (f.eval hi).1/(f.eval hi).2
  have gap : b<a := by
    have pos : 0<(a-b)*(f.eval lo).2*(f.eval hi).2 := (terminal_slope_separation area leftUp rightUp).symm ▸ sub_pos.mpr width
    exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left pos rightUp.le) leftUp.le)
  refine ⟨leftUp,rightUp,gap,?_⟩
  intro z band
  obtain ⟨u,member,value⟩ := slope_attained_in_open_interval width
    (fun u member => (cover u member).1) leftUp rightUp band.2 band.1
  exact value ▸ (cover u member).2

/-- Covering all ratios of a positively oriented affine directional
fan by two windows requires their total width to pay for the whole
fan. The endpoint speeds stay positive even though coverage is
assumed only in the open interval. -/
theorem two_windows_bound_affine_slope_fan {f : AffineDirection} {lo hi : ℝ} (width : lo<hi)
    (area : orientedArea (f.eval lo) (f.eval hi)=hi-lo)
    (lower upper : Point) (first : lower.1≤lower.2) (second : upper.1≤upper.2)
    (cover : ∀ u∈Set.Ioo lo hi, 0<(f.eval u).2 ∧
      (f.eval u).1/(f.eval u).2∈Set.Icc lower.1 lower.2 ∪ Set.Icc upper.1 upper.2) :
    hi-lo≤((lower.2-lower.1)+(upper.2-upper.1))*(f.eval lo).2*(f.eval hi).2 := by
  obtain ⟨leftUp,rightUp,gap,slopes⟩ := affine_slope_fan_covers_open_span width area lower upper cover
  have budget := ObtuseCapLandingSpread.interval_cover_length [lower,upper] gap
    (by simpa using And.intro first second) (fun z after before => by
      rcases slopes (show z∈Set.Ioo _ _ from ⟨after,before⟩) with atLower | atUpper
      · exact ⟨lower,by simp,atLower.1,atLower.2⟩
      · exact ⟨upper,by simp,atUpper.1,atUpper.2⟩)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at budget
  have scaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right budget leftUp.le) rightUp.le
  rwa [terminal_slope_separation area leftUp rightUp] at scaled

noncomputable def horizontalSlopeWidth (A : Point) (m : Mirror) (Y : ℝ) : ℝ :=
  (max m.startPoint.1 m.endPoint.1-min m.startPoint.1 m.endPoint.1)/(Y-A.2)

noncomputable def capWindow (A : Point) (m : Mirror) (Y : ℝ) : Point :=
  ((min m.startPoint.1 m.endPoint.1-A.1)/(Y-A.2),
    (max m.startPoint.1 m.endPoint.1-A.1)/(Y-A.2))

private theorem capWindow_order {A : Point} {m : Mirror} {Y : ℝ} (above : A.2<Y) :
    (capWindow A m Y).1≤(capWindow A m Y).2 :=
  div_le_div_of_nonneg_right (sub_le_sub_right min_le_max _) (sub_pos.mpr above).le

private theorem capWindow_width (A : Point) (m : Mirror) (Y : ℝ) :
    (capWindow A m Y).2-(capWindow A m Y).1=horizontalSlopeWidth A m Y := by
  unfold capWindow horizontalSlopeWidth
  dsimp
  rw [←sub_div,sub_sub_sub_cancel_right]

/-- Trapping every ray on the open downward lower-left branch
requires enough combined span at the two horizontal levels after
the next tilt. The widths are measured from the common virtual
source so the two heights can be compared directly. -/
theorem trapped_near_left_interval_requires_cap_budget {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (ordered : p<q) (wide : 1+p*q≤0)
    (below : y<H) (positiveRight : ∀ z∈(ms 1).closedSegment, 0<z.2) (width : lo<hi)
    (route : ∀ u∈Set.Ioo lo hi, NearLeftDownRoute ms p H x y u)
    (blocked : ∀ u∈Set.Ioo lo hi, ¬EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩) :
    let c (u : ℝ) := doubleImageRay (ms 1) (ms 0) (x,2*H-y) u
    let A := (c lo).origin
    A.2<H ∧ hi-lo≤
      (horizontalSlopeWidth A (ms 2) H+horizontalSlopeWidth A (ms 3) K)*
        (c lo).direction.2*(c hi).direction.2 := by
  let c (u : ℝ) := doubleImageRay (ms 1) (ms 0) (x,2*H-y) u
  let A := (c lo).origin
  let f := ((⟨(0,-1),(1,0)⟩ : AffineDirection).turn (ms 0)).turn (ms 1)
  have velocity (u : ℝ) : f.eval u=(c u).direction := by
    dsimp only [f]
    rw [affine_direction_turn_eval,affine_direction_turn_eval]
    simp [c,doubleImageRay,AffineDirection.eval]
  have area : orientedArea (f.eval lo) (f.eval hi)=hi-lo := by
    rw [velocity,velocity]
    change MirrorAngularTipRate.determinant
      (reflected (ms 1) (reflected (ms 0) (lo,-1)))
      (reflected (ms 1) (reflected (ms 0) (hi,-1)))=hi-lo
    rw [reflection_negates_determinant,reflection_negates_determinant]
    dsimp [MirrorAngularTipRate.determinant]
    ring
  have midpoint : (lo+hi)/2∈Set.Ioo lo hi := ⟨by linarith only [width],by linarith only [width]⟩
  have Aheight : A.2<H := (trapped_near_left_forces_cap_window geo ordered wide below positiveRight
      (route _ midpoint) (blocked _ midpoint)).1
  have lowerOrder : (capWindow A (ms 2) H).1≤(capWindow A (ms 2) H).2 :=
    capWindow_order Aheight
  have upperOrder : (capWindow A (ms 3) K).1≤(capWindow A (ms 3) K).2 :=
    capWindow_order (Aheight.trans geo.heights)
  have budget := two_windows_bound_affine_slope_fan width area
    (capWindow A (ms 2) H) (capWindow A (ms 3) K) lowerOrder upperOrder
    (fun u h => by
      rw [velocity]
      exact (trapped_near_left_forces_cap_window geo ordered wide below positiveRight
        (route u h) (blocked u h)).2)
  rw [capWindow_width,capWindow_width,velocity,velocity] at budget
  exact ⟨Aheight,budget⟩

/-- A deficit in the combined horizontal span certifies escape
within the open launch interval, even if the right tilt is long
enough to intercept the whole downward branch. -/
theorem escape_of_small_three_bounce_cap_budget {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (ordered : p<q) (wide : 1+p*q≤0)
    (below : y<H) (positiveRight : ∀ z∈(ms 1).closedSegment, 0<z.2) (width : lo<hi)
    (route : ∀ u∈Set.Ioo lo hi, NearLeftDownRoute ms p H x y u)
    (small : let c (u : ℝ) := doubleImageRay (ms 1) (ms 0) (x,2*H-y) u
      let A := (c lo).origin
      (horizontalSlopeWidth A (ms 2) H+horizontalSlopeWidth A (ms 3) K)*
        (c lo).direction.2*(c hi).direction.2<hi-lo) :
    ∃ u∈Set.Ioo lo hi, EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩ := by
  by_contra! blocked
  exact small.not_ge (trapped_near_left_interval_requires_cap_budget
    geo ordered wide below positiveRight width route blocked).2

private noncomputable def budgetRight : Mirror :=
  ⟨(12/5,4/5),(21/5,7/5),by intro eq; have y := congrArg Prod.snd eq; norm_num at y⟩
private noncomputable def budgetNear : Mirror :=
  ⟨(-17/20,2),(-13/20,2),by intro eq; have x := congrArg Prod.fst eq; norm_num at x⟩
private noncomputable def budgetFar : Mirror :=
  ⟨(6,4),(61/10,4),by intro eq; have x := congrArg Prod.fst eq; norm_num at x⟩

noncomputable def capBudgetScene (i : Fin 4) : Mirror :=
  if i=1 then budgetRight else if i=2 then budgetNear else if i=3 then budgetFar else shortRightScene i

private theorem scene_left : capBudgetScene 0=shortRightScene 0 := rfl
private theorem scene_right : capBudgetScene 1=budgetRight := rfl
private theorem scene_near : capBudgetScene 2=budgetNear := rfl
private theorem scene_far : capBudgetScene 3=budgetFar := rfl
private theorem left_start : (capBudgetScene 0).startPoint=(1/2,-1) := rfl
private theorem left_end : (capBudgetScene 0).endPoint=(-5/4,5/2) := rfl
private theorem old_near_start : (shortRightScene 2).startPoint=(-19/20,2) := rfl
private theorem old_near_end : (shortRightScene 2).endPoint=(5,2) := rfl

private theorem budget_layout : Layout capBudgetScene (-(1/2)) 3 2 4 := by
  constructor <;> norm_num [side,base,left_start,left_end,scene_right,scene_near,scene_far,
    budgetRight,budgetNear,budgetFar]

theorem cap_budget_scene_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (capBudgetScene i).closedSegment (capBudgetScene j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro z a b
  obtain ⟨s,sLo,sHi,atA⟩ := a
  obtain ⟨t,tLo,tHi,atB⟩ := b
  have X := congrArg Prod.fst (atA.symm.trans atB)
  have Y := congrArg Prod.snd (atA.symm.trans atB)
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact different rfl
  all_goals
    norm_num [advance,Mirror.tangent,left_start,left_end,scene_right,scene_near,scene_far,
      budgetRight,budgetNear,budgetFar] at X Y <;> linarith only [sLo,sHi,tLo,tHi,X,Y]

private theorem budget_right_height (z : Point) (hit : z∈(capBudgetScene 1).closedSegment) :
    (4/5:ℝ)≤z.2 := by
  have low := (ObtusePairedTipContinuations.closed_point_height_bounds hit).1
  norm_num [scene_right,budgetRight,min_def] at low
  exact low

private theorem budget_left_velocity (u : ℝ) :
    reflected (capBudgetScene 0) (u,-1)=((4-3*u)/5,(-3-4*u)/5) := by
  apply Prod.ext <;>
    norm_num [reflected,dot,advance,Mirror.tangent,left_start,left_end] <;> ring

theorem budget_double_origin (u : ℝ) :
    (doubleImageRay (capBudgetScene 1) (capBudgetScene 0) (-(1/5),3) u).origin=
      (-(81/125),-(367/125)) := by
  norm_num [doubleImageRay,ObtuseTwoGlue.image,RaySegmentTest.toward,reflected,dot,advance,
    Mirror.tangent,scene_right,budgetRight,left_start,left_end]

theorem budget_double_velocity (u : ℝ) :
    (doubleImageRay (capBudgetScene 1) (capBudgetScene 0) (-(1/5),3) u).direction=
      ((7-24*u)/25,(24+7*u)/25) := by
  change reflected (capBudgetScene 1) (reflected (capBudgetScene 0) (u,-1))=_
  rw [budget_left_velocity]
  apply Prod.ext <;> norm_num [reflected,dot,advance,Mirror.tangent,scene_right,budgetRight] <;> ring

theorem budget_route (u : ℝ) (within : u∈Set.Ioo (-(3/5)) (-(1/2))) :
    NearLeftDownRoute capBudgetScene (-(1/2)) 2 (-(1/5)) 1 u := by
  obtain ⟨lo,hi⟩ := within
  have was := short_scene_two_bounce_clear_iff lo hi.le
  let a : Ray := ⟨(-(1/5)+u,2),(u,-1)⟩
  let s := (4/5+u)/(1/2-u)
  have oldBase : base (shortRightScene 2) 2 := by norm_num [base,old_near_start,old_near_end]
  have oldBounce : afterHit ⟨(-(1/5),1),(u,1)⟩ (shortRightScene 2) 1=a := by
    unfold afterHit
    rw [reflected_base oldBase u 1]
    norm_num [a,advance]
  have previous : ClosedFirst shortRightScene a 0 s := by
    have second := was.2.1
    rwa [oldBounce] at second
  have left : (-(1/2):ℝ)*2< -(1/5)+(2-1)*u := by linarith only [lo]
  have right : -(1/5)+(2-1)*u<(3:ℝ)*2 := by linarith only [hi]
  have onNear : (-(1/5)+(2-1)*u,2)∈(capBudgetScene 2).closedSegment := by
    apply (ObtuseCornerReduction.horizontal_closed budget_layout.near _).mpr
    norm_num [scene_near,budgetNear,min_def,max_def]
    constructor <;> linarith only [lo,hi]
  have near := ObtuseNearLowerGapFan.first_near_of_inside_landing budget_layout
    (by norm_num : (1:ℝ)<2) (by norm_num : (-(1/2):ℝ)*1< -(1/5))
    (by norm_num : (-(1/5):ℝ)<3*1) left right onNear
  have leftContact : ClosedContact a (capBudgetScene 0) s := by
    rw [scene_left]
    exact previous.1
  have second : ClosedFirst capBudgetScene a 0 s := by
    refine ⟨leftContact,?_⟩
    intro i t early hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact early.ne (closed_contact_time_unique hit leftContact)
    · have start : sideValue 3 a.origin<0 := by dsimp [sideValue,a]; linarith only [hi]
      have reserve : 0<ObtuseNearLeftGapFan.descendingCutMargin a.origin 3 (4/5) a.direction := by
        norm_num [a,ObtuseNearLeftGapFan.descendingCutMargin]
        linarith only [hi]
      have clear := ObtuseNearLeftGapFan.descending_stays_left_above_cut start
        (show a.direction.2<0 by norm_num [a]) reserve hit.1.le (budget_right_height _ hit.2.1)
      exact clear.ne (side_at_closed_point budget_layout.right hit.2.1)
    · have height := level_at_closed_point budget_layout.near hit.2.1
      norm_num [a,advance] at height
      linarith only [height,hit.1]
    · have height := level_at_closed_point budget_layout.far hit.2.1
      norm_num [a,advance] at height
      linarith only [height,hit.1]
  dsimp only [NearLeftDownRoute]
  refine ⟨left,?_,near,s,?_⟩
  · rw [budget_left_velocity]
    dsimp
    linarith only [lo]
  · simpa only [show (2:ℝ)-1=1 by norm_num,one_mul,a] using second

theorem cap_budget_example_escape :
    ∃ u∈Set.Ioo (-(3/5)) (-(1/2)),
      EscapesWithReflectingTips capBudgetScene ⟨(-(1/5),1),(u,1)⟩ := by
  apply escape_of_small_three_bounce_cap_budget budget_layout (by norm_num) (by norm_num)
    (by norm_num) (fun z h => (by norm_num : (0:ℝ)<4/5).trans_le (budget_right_height z h))
    (by norm_num) budget_route
  norm_num [budget_double_origin,budget_double_velocity,horizontalSlopeWidth,scene_near,scene_far,
    budgetNear,budgetFar,min_def,max_def]

/-- The right mirror contains the whole projected third-contact
height range, so its span cannot explain the escape in this layout. -/
theorem cap_budget_scene_right_span_covers_crossings {u : ℝ}
    (within : u∈Set.Ioo (-(3/5)) (-(1/2))) :
    let A := ObtuseTwoGlue.image (capBudgetScene 0) (-(1/5),3)
    rightCrossingHeight A 3 (reflected (capBudgetScene 0) (u,-1))∈Set.Icc (4/5) (7/5) := by
  let A := ObtuseTwoGlue.image (capBudgetScene 0) (-(1/5),3)
  have image : A=(-(57/25),49/25) := by
    norm_num [A,ObtuseTwoGlue.image,RaySegmentTest.toward,reflected,dot,advance,
      Mirror.tangent,left_start,left_end]
  have inside : sideValue 3 A<0 := by norm_num [image,sideValue]
  have rate (w : ℝ) (lo : -(3/5)≤w) : 0<sideValue 3 (reflected (capBudgetScene 0) (w,-1)) := by
    rw [budget_left_velocity]
    dsimp [sideValue]
    linarith only [lo]
  have order := right_crossing_height_strictAntiOn budget_layout.left A inside
  have hiBound := order (rate _ le_rfl) (rate _ within.1.le) within.1
  have loBound := order (rate _ within.1.le) (rate _ (within.1.trans within.2).le) within.2
  have high : rightCrossingHeight A 3 (reflected (capBudgetScene 0) (-(3/5),-1))=25/19 := by
    norm_num [rightCrossingHeight,image,budget_left_velocity,sideValue]
  have low : rightCrossingHeight A 3 (reflected (capBudgetScene 0) (-(1/2),-1))=1 := by
    norm_num [rightCrossingHeight,image,budget_left_velocity,sideValue]
  change rightCrossingHeight A 3 (reflected (capBudgetScene 0) (u,-1))∈Set.Icc (4/5) (7/5)
  exact ⟨by linarith only [loBound,low],by linarith only [hiBound,high]⟩

#print axioms trapped_near_left_forces_cap_window
#print axioms affine_slope_fan_covers_open_span
#print axioms two_windows_bound_affine_slope_fan
#print axioms trapped_near_left_interval_requires_cap_budget
#print axioms escape_of_small_three_bounce_cap_budget
#print axioms cap_budget_scene_disjoint
#print axioms cap_budget_example_escape
#print axioms cap_budget_scene_right_span_covers_crossings

end OMA.S_mo_286155.ObtuseThreeBounceCapBudget
