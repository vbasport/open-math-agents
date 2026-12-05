import ObtuseNearLeftGapFan

namespace OMA.S_mo_286155.ObtuseDescendingRightShadow

open TrapezoidBase ObtuseWedgePhase ObtuseDirectTipAim ObtuseDirectTipEscape
open MirrorEndpointEvents MirrorTipConventions MirrorInteriorLeg AdaptiveApex
open ObtuseNearLeftGapFan

theorem descending_cut_margin_difference (o v : Point) (q a b : ℝ) :
    descendingCutMargin o q b v-descendingCutMargin o q a v=(b-a)*sideValue q v := by
  dsimp [descendingCutMargin,sideValue]
  ring

private theorem cut_margin_at_height_reached (o v : Point) (q t : ℝ) :
    descendingCutMargin o q (advance o v t).2 v=
      -(sideValue q (advance o v t))*(-v.2) := by
  rw [←descending_cut_margin_advance o v q (advance o v t).2 t]
  dsimp [descendingCutMargin,sideValue]
  ring

/-- A descending ray starting left of the support hits the segment
exactly when its supporting-line crossing falls between the two
endpoint heights. Equality at either endpoint is a reflecting hit. -/
theorem descending_closed_contact_iff {m : Mirror} {q L U : ℝ} {o v : Point}
    (line : side m q 0)
    (bottom : min m.startPoint.2 m.endPoint.2=L)
    (top : max m.startPoint.2 m.endPoint.2=U)
    (start : sideValue q o<0) (down : v.2<0) :
    (∃ t, ClosedContact ⟨o,v⟩ m t) ↔
      L<o.2 ∧ descendingCutMargin o q L v≤0 ∧ 0≤descendingCutMargin o q U v := by
  let M (h : ℝ) := descendingCutMargin o q h v
  let rate := sideValue q v
  have affine (a b : ℝ) : M b-M a=(b-a)*rate :=
    descending_cut_margin_difference o v q a b
  have positive : 0<M o.2 := by
    have atStart := cut_margin_at_height_reached o v q 0
    simp only [show advance o v 0=o by simp [advance]] at atStart
    change 0<descendingCutMargin o q o.2 v
    rw [atStart]
    exact mul_pos (neg_pos.mpr start) (neg_pos.mpr down)
  have rate_of_nonpositive {h : ℝ} (below : h<o.2) (side : M h≤0) : 0<rate := by
    have rateScale : 0<(o.2-h)*rate := by
      rw [←affine]
      exact sub_pos.mpr (side.trans_lt positive)
    exact pos_of_mul_pos_right rateScale (sub_pos.mpr below).le
  have increasing (rise : 0<rate) {a b : ℝ} (order : a≤b) : M a≤M b := by
    have gap := affine a b
    linarith only [gap,mul_nonneg (sub_nonneg.mpr order) rise.le]
  constructor
  · rintro ⟨t,hit⟩
    let z := advance o v t
    have below : z.2<o.2 := add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hit.1 down)
    have ⟨low,high⟩ := ObtusePairedTipContinuations.closed_point_height_bounds hit.2.1
    rw [bottom] at low
    rw [top] at high
    have atLine : sideValue q z=0 := side_at_closed_point line hit.2.1
    have zero : M z.2=0 := by
      change descendingCutMargin o q (advance o v t).2 v=0
      rw [cut_margin_at_height_reached]
      change -(sideValue q z)*(-v.2)=0
      rw [atLine,neg_zero,zero_mul]
    have rise := rate_of_nonpositive below zero.le
    exact ⟨low.trans_lt below,(increasing rise low).trans zero.le,
      zero.ge.trans (increasing rise high)⟩
  · rintro ⟨above,lower,upper⟩
    have rise := rate_of_nonpositive above lower
    let t := -(sideValue q o)/rate
    have tPos : 0<t := div_pos (neg_pos.mpr start) rise
    have clock : t*sideValue q v= -(sideValue q o) := div_mul_cancel₀ _ rise.ne'
    let z := advance o v t
    have atLine : sideValue q z=0 := by
      change sideValue q (advance o v t)=0
      rw [sideValue_advance,clock,add_neg_cancel]
    have zero : M z.2=0 := by
      change descendingCutMargin o q (advance o v t).2 v=0
      rw [cut_margin_at_height_reached]
      change -(sideValue q z)*(-v.2)=0
      rw [atLine,neg_zero,zero_mul]
    have low : L≤z.2 := by
      by_contra! tooLow
      have diff := affine z.2 L
      linarith only [diff,zero,lower,mul_pos (sub_pos.mpr tooLow) rise]
    have high : z.2≤U := by
      by_contra! tooHigh
      have diff := affine U z.2
      linarith only [diff,zero,upper,mul_pos (sub_pos.mpr tooHigh) rise]
    have place : z=(q*z.2,z.2) := Prod.ext (sub_eq_zero.mp atLine) rfl
    have member : z∈m.closedSegment := by
      rw [place]
      exact tilted_closed line (bottom.symm ▸ low) (top.symm ▸ high)
    exact ⟨t,tPos,member,transverse_to_tilt line rise.ne'⟩

theorem descending_misses_iff {m : Mirror} {q L U : ℝ} {o v : Point}
    (line : side m q 0)
    (bottom : min m.startPoint.2 m.endPoint.2=L)
    (top : max m.startPoint.2 m.endPoint.2=U)
    (start : sideValue q o<0) (down : v.2<0) :
    (∀ t, ¬ClosedContact ⟨o,v⟩ m t) ↔
      o.2≤L ∨ 0<descendingCutMargin o q L v ∨ descendingCutMargin o q U v<0 := by
  rw [←not_exists,descending_closed_contact_iff line bottom top start down]
  simp only [not_and_or,not_lt,not_le]

/-- After a descending reflection on the left, the right segment
is the only one which can still intercept the ray. -/
theorem descending_from_left_clear_iff {ms : Fin 4 → Mirror} {p q H K L U : ℝ} {a : Ray}
    (geo : Layout ms p q H K) (ordered : p<q)
    (left : sideValue p a.origin=0) (outward : 0<sideValue p a.direction)
    (down : a.direction.2<0) (below : a.origin.2≤H)
    (cut : 0≤L)
    (bottom : min (ms 1).startPoint.2 (ms 1).endPoint.2=L)
    (top : max (ms 1).startPoint.2 (ms 1).endPoint.2=U) :
    (∀ i t, ¬ClosedContact a (ms i) t) ↔
      a.origin.2≤L ∨ 0<descendingCutMargin a.origin q L a.direction ∨
        descendingCutMargin a.origin q U a.direction<0 := by
  have rightTest : (∀ t, ¬ClosedContact a (ms 1) t) ↔
      a.origin.2≤L ∨ 0<descendingCutMargin a.origin q L a.direction ∨
        descendingCutMargin a.origin q U a.direction<0 := by
    by_cases low : a.origin.2≤L
    · refine ⟨fun _ => .inl low,fun _ t hit => ?_⟩
      have drops : (advance a.origin a.direction t).2<a.origin.2 :=
        add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hit.1 down)
      have lower := (ObtusePairedTipContinuations.closed_point_height_bounds hit.2.1).1
      rw [bottom] at lower
      exact (drops.trans_le low).not_ge lower
    · have positive : 0<a.origin.2 := cut.trans_lt (lt_of_not_ge low)
      have leftOfRight : sideValue q a.origin<0 :=
        sub_neg.mpr ((sub_eq_zero.mp left).trans_lt (mul_lt_mul_of_pos_right ordered positive))
      cases a
      exact descending_misses_iff geo.right bottom top leftOfRight down
  refine ⟨fun clear => rightTest.mp (clear 1),fun gap i t hit => ?_⟩
  have drops : (advance a.origin a.direction t).2<a.origin.2 :=
    add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hit.1 down)
  rcases index_values i with rfl | rfl | rfl | rfl
  · have on := side_at_closed_point geo.left hit.2.1
    rw [sideValue_advance,left,zero_add] at on
    exact (mul_pos hit.1 outward).ne' on
  · exact rightTest.mpr gap _ hit
  · exact (drops.trans_le below).ne (level_at_closed_point geo.near hit.2.1)
  · exact ((drops.trans_le below).trans geo.heights).ne (level_at_closed_point geo.far hit.2.1)

/-- On a known lower-then-left prefix with a downward last ray,
clearance is equivalent to three affine slope tests. The test
does not need the actual time of the left reflection. -/
theorem after_near_left_clear_iff {ms : Fin 4 → Mirror} {p q H K L U x Y u s : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (cut : 0≤L)
    (bottom : min (ms 1).startPoint.2 (ms 1).endPoint.2=L)
    (top : max (ms 1).startPoint.2 (ms 1).endPoint.2=U)
    (left : p*H<x+(Y-H)*u)
    (contact : ClosedContact ⟨(x+(Y-H)*u,H),(u,-1)⟩ (ms 0) s)
    (down : (reflected (ms 0) (u,-1)).2<0) :
    let a := afterHit ⟨(x+(Y-H)*u,H),(u,-1)⟩ (ms 0) s
    let A := ObtuseTwoGlue.image (ms 0) (x,Y)
    let v := reflected (ms 0) (u,-1)
    (∀ i t, ¬ClosedContact a (ms i) t) ↔
      p*L≤x+(Y-L)*u ∨ 0<descendingCutMargin A q L v ∨ descendingCutMargin A q U v<0 := by
  let r : Ray := ⟨(x+(Y-H)*u,H),(u,-1)⟩
  let a := afterHit r (ms 0) s
  let A := ObtuseTwoGlue.image (ms 0) (x,Y)
  let v := reflected (ms 0) (u,-1)
  change (∀ i t, ¬ClosedContact a (ms i) t) ↔
    p*L≤x+(Y-L)*u ∨ 0<descendingCutMargin A q L v ∨ descendingCutMargin A q U v<0
  have atMirror : sideValue p a.origin=0 := side_at_closed_point geo.left contact.2.1
  have incoming : sideValue p r.direction<0 := by
    have fromInside : 0<sideValue p r.origin := sub_pos.mpr left
    have arrives := atMirror
    change sideValue p (advance r.origin r.direction s)=0 at arrives
    rw [sideValue_advance] at arrives
    by_contra! wrong
    exact (add_pos_of_pos_of_nonneg fromInside (mul_nonneg contact.1.le wrong)).ne' arrives
  have outgoing : 0<sideValue p a.direction := by
    change 0<sideValue p (reflected (ms 0) r.direction)
    rw [own_turn geo.left]
    exact neg_pos.mpr incoming
  have below : a.origin.2≤H := by
    change H+s*(-1)≤H
    linarith only [contact.1]
  have cutClock : x+(Y-L)*u-p*L=(L-a.origin.2)*(-sideValue p r.direction) := by
    have position := sub_eq_zero.mp atMirror
    change x+(Y-H)*u+s*u=p*(H+s*(-1)) at position
    dsimp [a,afterHit,r,advance,sideValue]
    nlinarith only [position]
  have low : a.origin.2≤L ↔ p*L≤x+(Y-L)*u := by
    have rate := neg_pos.mpr incoming
    constructor
    · intro height
      linarith only [cutClock,mul_nonneg (sub_nonneg.mpr height) rate.le]
    · intro signed
      by_contra! high
      linarith only [cutClock,signed,mul_neg_of_neg_of_pos (sub_neg.mpr high) rate]
  have virtualOrigin : r.origin=advance (x,Y) (u,-1) (Y-H) := by
    apply Prod.ext
    · rfl
    · dsimp [r,advance]
      ring
  have hitImage := ObtuseTwoGlue.image_advance (ms 0) r.origin r.direction s
  rw [ObtuseTwoGlue.image_fixes_closed (ms 0) _ contact.2.1] at hitImage
  have originImage : ObtuseTwoGlue.image (ms 0) r.origin=advance A v (Y-H) := by
    rw [virtualOrigin,ObtuseTwoGlue.image_advance]
  have margin (B : ℝ) : descendingCutMargin a.origin q B a.direction=
      descendingCutMargin A q B v := by
    change descendingCutMargin (advance r.origin r.direction s) q B v = _
    rw [hitImage,originImage]
    change descendingCutMargin (advance (advance A v (Y-H)) v s) q B v = _
    rw [descending_cut_margin_advance,descending_cut_margin_advance]
  have terminal := descending_from_left_clear_iff geo ordered atMirror outgoing down below cut bottom top
  rwa [low,margin,margin] at terminal

private noncomputable def shortRight : Mirror :=
  ⟨(3/2,1/2),(3,1),by intro same; have y := congrArg Prod.snd same; norm_num at y⟩

noncomputable def shortRightScene (i : Fin 4) : Mirror :=
  if i=1 then shortRight else earlyLeftExample i

private theorem scene_left_start : (shortRightScene 0).startPoint=(1/2,-1) := rfl
private theorem scene_left_end : (shortRightScene 0).endPoint=(-5/4,5/2) := rfl
private theorem scene_near_start : (shortRightScene 2).startPoint=(-19/20,2) := rfl
private theorem scene_near_end : (shortRightScene 2).endPoint=(5,2) := rfl
private theorem scene_far_start : (shortRightScene 3).startPoint=(-6,4) := rfl
private theorem scene_far_end : (shortRightScene 3).endPoint=(10,4) := rfl
private theorem scene_right : shortRightScene 1=shortRight := rfl
private theorem old_right_start : (earlyLeftExample 1).startPoint=(3/2,1/2) := rfl
private theorem old_right_end : (earlyLeftExample 1).endPoint=(9,3) := rfl

private theorem short_scene_layout : Layout shortRightScene (-(1/2)) 3 2 4 := by
  constructor <;> norm_num [side,base,scene_left_start,scene_left_end,scene_near_start,
    scene_near_end,scene_far_start,scene_far_end,scene_right,shortRight]

private theorem shortLower : min (shortRightScene 1).startPoint.2
    (shortRightScene 1).endPoint.2=1/2 := by norm_num [scene_right,shortRight,min_def]
private theorem shortUpper : max (shortRightScene 1).startPoint.2
    (shortRightScene 1).endPoint.2=1 := by norm_num [scene_right,shortRight,max_def]

theorem short_scene_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (shortRightScene i).closedSegment (shortRightScene j).closedSegment := by
  have subset (k : Fin 4) : (shortRightScene k).closedSegment ⊆ (earlyLeftExample k).closedSegment := by
    by_cases right : k=1
    · subst k
      intro z member
      obtain ⟨low,high⟩ := ObtusePairedTipContinuations.closed_point_height_bounds member
      rw [shortLower] at low
      rw [shortUpper] at high
      have support : side (earlyLeftExample 1) 3 0 := by norm_num [side,old_right_start,old_right_end]
      have point : z=(3*z.2,z.2) :=
        Prod.ext (sub_eq_zero.mp (side_at_closed_point short_scene_layout.right member)) rfl
      have inner : (3*z.2,z.2)∈(earlyLeftExample 1).closedSegment := by
        apply tilted_closed support
        · norm_num [old_right_start,old_right_end,min_def]
          exact low
        · norm_num [old_right_start,old_right_end,max_def]
          exact high.trans (by norm_num)
      exact point.symm ▸ inner
    · simp [shortRightScene,right]
  exact (early_left_example_disjoint i j different).mono (subset i) (subset j)

private theorem short_scene_image :
    ObtuseTwoGlue.image (shortRightScene 0) (-(1/5),3)=(-(57/25),49/25) := by
  norm_num [ObtuseTwoGlue.image,RaySegmentTest.toward,reflected,dot,advance,
    Mirror.tangent,scene_left_start,scene_left_end]

private theorem short_scene_direction (u : ℝ) :
    reflected (shortRightScene 0) (u,-1)=((4-3*u)/5,(-3-4*u)/5) := by
  apply Prod.ext <;> norm_num [reflected,dot,advance,Mirror.tangent,scene_left_start,scene_left_end] <;> ring

/-- The two reflections are actual first hits throughout the slope
band. The last ray is clear on the upper-tip side of the boundary. -/
theorem short_scene_two_bounce_clear_iff {u : ℝ} (lo : -(3/5)<u) (hi : u≤ -(1/2)) :
    let r : Ray := ⟨(-(1/5),1),(u,1)⟩
    let a := afterHit r (shortRightScene 2) 1
    let s := (4/5+u)/(1/2-u)
    let b := afterHit a (shortRightScene 0) s
    ClosedFirst shortRightScene r 2 1 ∧ ClosedFirst shortRightScene a 0 s ∧
      ((∀ i t, ¬ClosedContact b (shortRightScene i) t) ↔ u< -(1/2)) := by
  let r : Ray := ⟨(-(1/5),1),(u,1)⟩
  let a := afterHit r (shortRightScene 2) 1
  let s := (4/5+u)/(1/2-u)
  let b := afterHit a (shortRightScene 0) s
  change ClosedFirst shortRightScene r 2 1 ∧ ClosedFirst shortRightScene a 0 s ∧
    ((∀ i t, ¬ClosedContact b (shortRightScene i) t) ↔ u< -(1/2))
  have leftAt : (-(1/2):ℝ)*2< -(1/5)+(2-1)*u := by linarith only [lo]
  have rightAt : -(1/5)+(2-1)*u<(3:ℝ)*2 := by linarith only [hi]
  have near : (-(1/5)+(2-1)*u,2)∈(shortRightScene 2).closedSegment := by
    apply (ObtuseCornerReduction.horizontal_closed short_scene_layout.near _).mpr
    norm_num [scene_near_start,scene_near_end,min_def,max_def]
    constructor <;> linarith only [lo,hi]
  have nearFirst : ClosedFirst shortRightScene r 2 1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      ObtuseNearLowerGapFan.first_near_of_inside_landing short_scene_layout
        (by norm_num : (1:ℝ)<2) (by norm_num : (-(1/2):ℝ)*1< -(1/5))
        (by norm_num : (-(1/5):ℝ)<3*1) leftAt rightAt near
  have bounce : a=⟨(-(1/5)+u,2),(u,-1)⟩ := by
    dsimp only [a,r,afterHit]
    rw [reflected_base short_scene_layout.near u 1]
    norm_num [advance]
  have den : 0<(1/2:ℝ)-u := by linarith only [hi]
  have sPos : 0<s := div_pos (by linarith only [lo]) den
  have sBound : s<1 := (div_lt_iff₀ den).mpr (by linarith only [hi])
  have scale : s*(1/2-u)=4/5+u := div_mul_cancel₀ _ den.ne'
  have arrives : advance (-(1/5)+u,2) (u,-1) s=((-(1/2))*(2-s),2-s) := by
    apply Prod.ext <;> dsimp [advance] <;> nlinarith only [scale]
  have member : ((-(1/2))*(2-s),2-s)∈(shortRightScene 0).closedSegment := by
    apply tilted_closed short_scene_layout.left <;>
      norm_num [scene_left_start,scene_left_end,min_def,max_def] <;>
      linarith only [sBound,sPos]
  have leftContact : ClosedContact a (shortRightScene 0) s := by
    rw [bounce]
    refine ⟨sPos,arrives.symm ▸ member,transverse_to_tilt short_scene_layout.left ?_⟩
    dsimp [sideValue]
    linarith only [hi]
  have leftFirst : ClosedFirst shortRightScene a 0 s := by
    refine ⟨leftContact,?_⟩
    intro i t early hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact early.ne (closed_contact_time_unique hit leftContact)
    · have start : sideValue 3 (-(1/5)+u,2)<0 := by
        dsimp [sideValue]
        linarith only [hi]
      have margin : 0<descendingCutMargin (-(1/5)+u,2) 3 (1/2) (u,-1) := by
        norm_num [descendingCutMargin]
        linarith only [hi]
      have noHit := (descending_misses_iff short_scene_layout.right shortLower shortUpper
        start (by norm_num : (-1:ℝ)<0)).mpr (.inr (.inl margin))
      rw [bounce] at hit
      exact noHit _ hit
    · rw [bounce] at hit
      have height := level_at_closed_point short_scene_layout.near hit.2.1
      norm_num [advance] at height
      linarith only [height,hit.1]
    · rw [bounce] at hit
      have height := level_at_closed_point short_scene_layout.far hit.2.1
      norm_num [advance] at height
      linarith only [height,hit.1]
  refine ⟨nearFirst,leftFirst,?_⟩
  have down : (reflected (shortRightScene 0) (u,-1)).2<0 := by
    rw [short_scene_direction]
    dsimp
    linarith only [lo]
  have leftInside : (-(1/2):ℝ)*2< -(1/5)+(3-2)*u := by linarith only [lo]
  have actual : ClosedContact ⟨(-(1/5)+(3-2)*u,2),(u,-1)⟩ (shortRightScene 0) s := by
    rw [bounce] at leftContact
    simpa only [show (3:ℝ)-2=1 by norm_num,one_mul] using leftContact
  have exactTest := after_near_left_clear_iff short_scene_layout
    (by norm_num : (-(1/2):ℝ)<3) (by norm_num : (0:ℝ)≤1/2)
    shortLower shortUpper leftInside actual down
  have test :
      (∀ i t, ¬ClosedContact b (shortRightScene i) t) ↔
        (-(1/2):ℝ)*(1/2)≤ -(1/5)+(3-1/2)*u ∨
          0<descendingCutMargin (ObtuseTwoGlue.image (shortRightScene 0) (-(1/5),3))
            3 (1/2) (reflected (shortRightScene 0) (u,-1)) ∨
          descendingCutMargin (ObtuseTwoGlue.image (shortRightScene 0) (-(1/5),3))
            3 1 (reflected (shortRightScene 0) (u,-1))<0 := by
    dsimp only [b]
    rw [bounce]
    simpa only [show (3:ℝ)-2=1 by norm_num,one_mul] using exactTest
  rw [test]
  norm_num [short_scene_image,short_scene_direction,descendingCutMargin]
  constructor
  · rintro (tooLow | lowerGap | upperGap)
    · linarith only [hi,tooLow]
    · linarith only [hi,lowerGap]
    · linarith only [upperGap]
  · intro above
    exact .inr (.inr (by linarith only [above]))

theorem escape_above_short_right_tip {u : ℝ} (lo : -(3/5)<u) (hi : u< -(1/2)) :
    EscapesWithReflectingTips shortRightScene ⟨(-(1/5),1),(u,1)⟩ := by
  obtain ⟨nearFirst,leftFirst,clearance⟩ := short_scene_two_bounce_clear_iff lo hi.le
  apply reflect_and_escape nearFirst
  apply reflect_and_escape leftFirst
  refine ⟨[],_,.nil _,?_,clearance.mpr hi⟩
  intro stopped
  have zero := congrArg Prod.snd stopped
  norm_num [afterHit,reflected_base short_scene_layout.near,short_scene_direction] at zero
  linarith only [lo,zero]

/-- The boundary ray is intercepted exactly at the upper tip. -/
theorem short_right_boundary_upper_tip :
    let r : Ray := ⟨(-(1/5),1),(-(1/2),1)⟩
    let a := afterHit r (shortRightScene 2) 1
    let b := afterHit a (shortRightScene 0) (3/10)
    ClosedContact b (shortRightScene 1) (7/2) ∧
      advance b.origin b.direction (7/2)=(shortRightScene 1).endPoint := by
  let r : Ray := ⟨(-(1/5),1),(-(1/2),1)⟩
  let a := afterHit r (shortRightScene 2) 1
  let b := afterHit a (shortRightScene 0) (3/10)
  change ClosedContact b (shortRightScene 1) (7/2) ∧
    advance b.origin b.direction (7/2)=(shortRightScene 1).endPoint
  have near : a=⟨(-(7/10),2),(-(1/2),-1)⟩ := by
    norm_num [a,r,afterHit,advance,reflected_base short_scene_layout.near]
  have left : b=⟨(-(17/20),17/10),(11/10,-(1/5))⟩ := by
    norm_num [b,near,afterHit,advance,short_scene_direction]
  have atTip : advance b.origin b.direction (7/2)=(shortRightScene 1).endPoint := by
    norm_num [left,scene_right,shortRight,advance]
  refine ⟨⟨by norm_num,atTip.symm ▸ ?_,?_⟩,atTip⟩
  · exact ObtuseDirectTipAim.target_of_tip (.inr rfl)
  · rw [left]
    apply transverse_to_tilt short_scene_layout.right
    norm_num [sideValue]

#print axioms descending_closed_contact_iff
#print axioms descending_misses_iff
#print axioms descending_from_left_clear_iff
#print axioms after_near_left_clear_iff
#print axioms short_scene_disjoint
#print axioms short_scene_two_bounce_clear_iff
#print axioms escape_above_short_right_tip
#print axioms short_right_boundary_upper_tip

end OMA.S_mo_286155.ObtuseDescendingRightShadow
