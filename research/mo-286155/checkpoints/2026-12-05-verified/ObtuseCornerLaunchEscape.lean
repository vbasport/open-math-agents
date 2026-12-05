import ObtuseWestEndpointEscape
import ObtusePerpendicularApexEscape

namespace OMA.S_mo_286155.ObtuseCornerLaunchEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseClosedTiltBridge
open ObtuseLeftNearLeftEscape ObtuseWestLaunchEscape ObtuseWestEndpointEscape

noncomputable def horizontalReboundSlope (p : ℝ) : ℝ := (p*p-1)/(2*p)

noncomputable def upperLandingBound (p H K : ℝ) : ℝ :=
  p*H+horizontalReboundSlope p*(K-H)

/-- Vertical speed after reflecting a unit horizontal westward ray. -/
noncomputable def westReboundRise (p : ℝ) : ℝ := -2*p/(1+p*p)

/-- At height K, the lower-corner reflection is this far inside the
left tilted support. The inputs d and s are the horizontal distance
from the support at the source and the rise to the lower corner. -/
noncomputable def cornerInset (b d s : ℝ) : ℝ := d/(b*d+s)

noncomputable def westCornerLanding (p H K x y : ℝ) : ℝ :=
  p*K+(K-H)*cornerInset (westReboundRise p) (x-p*y) (H-y)

noncomputable def eastCornerLanding (q H K x y : ℝ) : ℝ :=
  -westCornerLanding (-q) H K (-x) y

private theorem west_rise_pos {p : ℝ} (negative : p<0) : 0<westReboundRise p :=
  div_pos (by linarith only [negative]) (AcuteCapRates.denom_pos p)

private theorem west_landing_inside {p H K x y : ℝ}
    (pNeg : p<0) (inside : p*y<x) (below : y<H) (levels : H<K) :
    p*K<westCornerLanding p H K x y := by
  unfold westCornerLanding cornerInset
  have h := mul_pos (west_rise_pos pNeg) (sub_pos.mpr inside)
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr levels)
    (div_pos (sub_pos.mpr inside) (by linarith only [h,below])))

theorem west_landing_lt_uniform_bound {p H K x y : ℝ}
    (pNeg : p<0) (inside : p*y<x) (below : y<H) (levels : H<K) :
    westCornerLanding p H K x y<upperLandingBound p H K := by
  have b := west_rise_pos pNeg
  have bd := mul_pos b (sub_pos.mpr inside)
  have denom : 0<westReboundRise p*(x-p*y)+(H-y) := by linarith only [bd,below]
  have ratio : cornerInset (westReboundRise p) (x-p*y) (H-y)<1/westReboundRise p := by
    unfold cornerInset
    apply (div_lt_div_iff₀ denom b).mpr
    linarith only [below]
  have uniform : horizontalReboundSlope p=p+1/westReboundRise p := by
    unfold horizontalReboundSlope westReboundRise
    field_simp [pNeg.ne,(AcuteCapRates.denom_pos p).ne']
    ring
  have cmp := mul_lt_mul_of_pos_left ratio (sub_pos.mpr levels)
  unfold westCornerLanding upperLandingBound
  rw [uniform]
  nlinarith only [cmp]

private theorem rise_components (p u : ℝ) :
    (westUpVelocity p u).1=(1+p*u)*(westUpVelocity p 0).1+p*u ∧
    (westUpVelocity p u).2=(1+p*u)*(westUpVelocity p 0).2+u := by
  constructor <;> dsimp only [westUpVelocity] <;>
    field_simp [(AcuteCapRates.denom_pos p).ne'] <;> ring

private theorem west_aim_den_pos {p Z x y : ℝ} (pNeg : p<0)
    (above : y<Z) (inside : p*y<x) : 0<x-p*Z := by
  have h := mul_neg_of_neg_of_pos pNeg (sub_pos.mpr above)
  nlinarith only [inside,h]

/-- When aiming at height Z on the left support, the launch reaches
the lower horizontal line at this horizontal coordinate. -/
theorem west_aim_lower_crossing {p H Z x y : ℝ} (pNeg : p<0)
    (above : y<Z) (inside : p*y<x) :
    xAtHeight ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ H =
      p*H+(Z-H)*(x-p*y)/(Z-y) := by
  have den := west_aim_den_pos pNeg above inside
  change x+((H-y)/((Z-y)/(x-p*Z)))*(-1)=p*H+(Z-H)*(x-p*y)/(Z-y)
  rw [div_div_eq_mul_div]
  field_simp [(sub_pos.mpr above).ne']
  ring

private theorem west_aim_escapes_of_far_bounce {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K Z x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (aimAbove : H≤Z) (aimBelow : Z<K)
    (noNear : ∀ s, ¬ClosedContact ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms C) s)
    (farBounce : ∀ s, ClosedContact ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms D) s →
      EscapesWithReflectingTips ms (afterHit ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms D) s))
    (farEdge : (p*Z,Z)∈(ms P).closedSegment →
      westCornerLanding p Z K x y<min (ms D).startPoint.1 (ms D).endPoint.1 ∨
      max (ms D).startPoint.1 (ms D).endPoint.1<westCornerLanding p Z K x y) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ := by
  have yltZ := below.trans_le aimAbove
  let t := x-p*Z
  have tPos : 0<t := west_aim_den_pos pNeg yltZ insideLeft
  let u := (Z-y)/t
  have uPos : 0<u := div_pos (sub_pos.mpr yltZ) tPos
  have riseTime : t*u=Z-y := by rw [mul_comm]; exact div_mul_cancel₀ _ tPos.ne'
  have time : t*(1+p*u)=x-p*y := by
    have z : t=x-p*Z := rfl
    nlinarith only [z,congrArg (fun a : ℝ => p*a) riseTime]
  have rate : 0<1+p*u := pos_of_mul_pos_right (time ▸ sub_pos.mpr insideLeft) tPos.le
  let r : Ray := ⟨(x,y),(-1,u)⟩
  let z : Point := (p*Z,Z)
  have atCorner : advance r.origin r.direction t=z := by
    apply Prod.ext
    · change x+t*(-1)=p*Z
      dsimp only [t]
      ring
    · change y+t*u=Z
      linarith only [riseTime]
  have noRight (s : ℝ) (hit : ClosedContact r (ms Q) s) : False := by
    have onLine := side_at_closed_point right hit.2.1
    rw [sideValue_advance] at onLine
    change x-q*y+s*(-1-q*u)=0 at onLine
    have outgoing : -1-q*u<0 := by linarith only [mul_pos qPos uPos]
    linarith only [onLine,insideRight,mul_neg_of_pos_of_neg hit.1 outgoing]
  have atLeft (s : ℝ) (hit : ClosedContact r (ms P) s) : s=t := by
    have onLine := side_at_closed_point left hit.2.1
    rw [sideValue_advance] at onLine
    change x-p*y+s*(-1-p*u)=0 at onLine
    apply (mul_right_cancel₀ rate.ne' : s*(1+p*u)=t*(1+p*u) → s=t)
    nlinarith only [onLine,time]
  have farLater (s : ℝ) (hit : ClosedContact r (ms D) s) : t<s := by
    have h := level_at_closed_point far hit.2.1
    change y+s*u=K at h
    exact lt_of_mul_lt_mul_right (show t*u<s*u by
      linarith only [h,riseTime,aimBelow]) uPos.le
  by_cases reaches : z∈(ms P).closedSegment
  · have first : ClosedFirst ms r P t := by
      refine ⟨⟨tPos,atCorner.symm ▸ reaches,transverse_to_tilt left (by
        change -1-p*u≠0
        linarith only [rate])⟩,?_⟩
      intro i s before hit
      rcases complete i with rfl | rfl | rfl | rfl
      · exact before.ne (atLeft s hit)
      · exact noRight s hit
      · exact noNear s hit
      · exact before.not_gt (farLater s hit)
    let a : Ray := ⟨z,westUpVelocity p u⟩
    have state : afterHit r (ms P) t=a := by
      have turn : reflected (ms P) (-1,u)=westUpVelocity p u := by
        rw [AcuteCapRates.reflection left (-1) u]
        apply Prod.ext <;> dsimp only [AcuteCapRates.turn,AcuteCapRates.kick,westUpVelocity] <;>
          field_simp [(AcuteCapRates.denom_pos p).ne'] <;> ring
      change (⟨advance r.origin r.direction t,reflected (ms P) (-1,u)⟩ : Ray)=_
      rw [atCorner,turn]
    have baseline : sideValue q (westUpVelocity p 0)<0 := by
      have h := (west_rebound_into_wedge pNeg qPos wide positive).2.2.2
      simpa [westUpVelocity,westRebound] using h
    obtain ⟨wx,wy⟩ := rise_components p u
    have rightRate : sideValue q (westUpVelocity p u)<0 := by
      have split : sideValue q (westUpVelocity p u) =
          (1+p*u)*sideValue q (westUpVelocity p 0)+(p-q)*u := by
        dsimp only [sideValue]
        rw [wx,wy]
        ring
      rw [split]
      exact add_neg (mul_neg_of_pos_of_neg rate baseline)
        (mul_neg_of_neg_of_pos (sub_neg.mpr (pNeg.trans qPos)) uPos)
    have leftRate : sideValue p (westUpVelocity p u)=1+p*u := by
      dsimp only [sideValue,westUpVelocity]
      field_simp [(AcuteCapRates.denom_pos p).ne']
      ring
    have inside : MovesInsideWedge p q a := by
      refine ⟨by simp [a,z,sideValue],?_,?_,rightRate⟩
      · change p*Z-q*Z≤0
        exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (pNeg.trans qPos).le (positive.trans yltZ).le)
      · change 0<sideValue p (westUpVelocity p u)
        rw [leftRate]
        exact rate
    have rises := moves_inside_wedge_rises (pNeg.trans qPos) inside
    obtain ⟨missP,missQ⟩ := moves_inside_wedge_clears_tilts left right inside
    have scaledRise : t*a.direction.2=westReboundRise p*(x-p*y)+(Z-y) := by
      change t*(westUpVelocity p u).2=_
      rw [wy]
      have baseRise : (westUpVelocity p 0).2=westReboundRise p := by
        simp [westUpVelocity,westReboundRise]
      rw [baseRise, mul_add, ←mul_assoc, time, riseTime, mul_comm (x-p*y)]
    have inset : (a.direction.1-p*a.direction.2)/a.direction.2 =
        cornerInset (westReboundRise p) (x-p*y) (Z-y) := by
      have lhs : a.direction.1-p*a.direction.2=1+p*u := leftRate
      unfold cornerInset
      rw [lhs,←scaledRise,←time,mul_div_mul_left _ _ tPos.ne']
    have landing : xAtHeight a K=westCornerLanding p Z K x y := by
      unfold westCornerLanding
      rw [←inset]
      change p*Z+(K-Z)/a.direction.2*a.direction.1=
        p*K+(K-Z)*((a.direction.1-p*a.direction.2)/a.direction.2)
      field_simp [rises.ne']
      ring
    have missFar : ∀ s, ¬ClosedContact a (ms D) s := by
      apply (horizontal_miss_iff far).mp
      exact .inr (.inr (landing ▸ farEdge reaches))
    apply reflect_and_escape first
    rw [state]
    refine ⟨[],a,.nil _,fun zero => rises.ne' (congrArg Prod.snd zero),?_⟩
    intro i s hit
    rcases complete i with rfl | rfl | rfl | rfl
    · exact missP s hit
    · exact missQ s hit
    · have h := level_at_closed_point near hit.2.1
      change Z+s*a.direction.2=H at h
      linarith only [h,aimAbove,mul_pos hit.1 rises]
    · exact missFar s hit
  · have noLeft (s : ℝ) (hit : ClosedContact r (ms P) s) : False :=
      reaches (by simpa only [atLeft s hit,atCorner] using hit.2.1)
    by_cases contacts : ∃ s, ClosedContact r (ms D) s
    · obtain ⟨s,hit⟩ := contacts
      have first : ClosedFirst ms r D s := by
        refine ⟨hit,?_⟩
        intro i w before other
        rcases complete i with rfl | rfl | rfl | rfl
        · exact noLeft w other
        · exact noRight w other
        · exact noNear w other
        · exact before.ne (closed_contact_time_unique other hit)
      exact reflect_and_escape first (farBounce s hit)
    · refine ⟨[],r,.nil _,?_,?_⟩
      · intro zero
        have horizontal := congrArg Prod.fst zero
        norm_num [r] at horizontal
      · intro i s hit
        rcases complete i with rfl | rfl | rfl | rfl
        · exact noLeft s hit
        · exact noRight s hit
        · exact noNear s hit
        · exact contacts ⟨s,hit⟩

private theorem west_aim_crosses_upper_outside {p Z K x y : ℝ} (pNeg : p<0)
    (above : y<Z) (inside : p*y<x) (below : Z<K) :
    xAtHeight ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ K<p*K := by
  rw [west_aim_lower_crossing pNeg above inside]
  have negative := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr below) (sub_pos.mpr inside)) (sub_pos.mpr above)
  linarith only [negative]

private theorem west_aim_escapes_of_contact_clearance {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K Z x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (aimAbove : H≤Z) (aimBelow : Z<K)
    (noNear : ∀ s, ¬ClosedContact ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms C) s)
    (lowerFar : p*K≤min (ms D).startPoint.1 (ms D).endPoint.1)
    (farEdge : (p*Z,Z)∈(ms P).closedSegment →
      westCornerLanding p Z K x y<min (ms D).startPoint.1 (ms D).endPoint.1) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ := by
  apply west_aim_escapes_of_far_bounce ms P Q C D pNeg qPos wide positive below
    insideLeft insideRight complete left right near far aimAbove aimBelow noNear
  · intro s hit
    have lower := ((horizontal_contact_exact far).mp hit).2.2.2.1
    have outside := west_aim_crosses_upper_outside pNeg (below.trans_le aimAbove) insideLeft aimBelow
    exact ((outside.trans_le lowerFar).not_ge lower).elim
  · intro reaches
    exact .inl (farEdge reaches)

private theorem west_aim_escapes_of_lower_miss {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K Z x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (aimAbove : H≤Z) (aimBelow : Z<K)
    (noNear : ∀ s, ¬ClosedContact ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms C) s)
    (farEdge : westCornerLanding p Z K x y<min (ms D).startPoint.1 (ms D).endPoint.1) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ := by
  exact west_aim_escapes_of_contact_clearance ms P Q C D pNeg qPos wide positive below
    insideLeft insideRight complete left right near far aimAbove aimBelow noNear
    ((west_landing_inside pNeg insideLeft (below.trans_le aimAbove) aimBelow).le.trans farEdge.le)
    (fun _ => farEdge)

/-- Aiming at the lower left corner escapes when the lower horizontal
segment misses that corner and the upper span starts sufficiently far right. -/
theorem west_corner_escape_of_landing {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (cornerClear : (p*H,H)∉(ms C).closedSegment)
    (farEdge : westCornerLanding p H K x y<min (ms D).startPoint.1 (ms D).endPoint.1) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,(H-y)/(x-p*H))⟩ := by
  apply west_aim_escapes_of_lower_miss ms P Q C D pNeg qPos wide positive below
    insideLeft insideRight complete left right near far le_rfl levels _ farEdge
  intro s hit
  have bounds := (horizontal_contact_exact near).mp hit
  apply cornerClear
  apply (ObtuseCornerReduction.horizontal_closed near _).mpr
  rw [west_aim_lower_crossing pNeg below insideLeft] at bounds
  simpa only [sub_self,zero_mul,zero_div,add_zero] using
    And.intro bounds.2.2.2.1 bounds.2.2.2.2

private theorem flip_upper_bound (q H K : ℝ) :
    upperLandingBound (-q) H K= -upperLandingBound q H K := by
  unfold upperLandingBound horizontalReboundSlope
  rw [show (-q)*(-q)=q*q by ring,show 2*(-q)= -(2*q) by ring,div_neg]
  ring

/-- The source-independent bound follows from the exact landing. -/
theorem west_corner_escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (cornerClear : (p*H,H)∉(ms C).closedSegment)
    (farEdge : upperLandingBound p H K≤min (ms D).startPoint.1 (ms D).endPoint.1) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,(H-y)/(x-p*H))⟩ := by
  exact west_corner_escape_of_landing ms P Q C D pNeg qPos wide positive below levels
    insideLeft insideRight complete left right near far cornerClear
    ((west_landing_lt_uniform_bound pNeg insideLeft below levels).trans_le farEdge)

/-- The reflected choice aims at the lower right corner. -/
theorem east_corner_escape_of_landing {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (cornerClear : (q*H,H)∉(ms C).closedSegment)
    (farEdge : max (ms D).startPoint.1 (ms D).endPoint.1<eastCornerLanding q H K x y) :
    EscapesWithReflectingTips ms ⟨(x,y),(1,(H-y)/(q*H-x))⟩ := by
  let F := ObtuseCornerReduction.flip
  let mirrors : Fin n → Mirror := fun i => F.mirror (ms i)
  let ray : Ray := ⟨(x,y),(1,(H-y)/(q*H-x))⟩
  have swapped : ∀ i, i=Q ∨ i=P ∨ i=C ∨ i=D := by
    intro i
    rcases complete i with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have clear : ((-q)*H,H)∉(mirrors C).closedSegment := by
    intro hit
    apply cornerClear
    apply (MirrorFrame.map_closedSegment F (q*H,H) (ms C)).mp
    change ObtuseCornerReduction.flip.point (q*H,H)∈(mirrors C).closedSegment
    simpa only [ObtuseCornerReduction.flip_point,Prod.fst,Prod.snd,neg_mul] using hit
  have edge : westCornerLanding (-q) H K (-x) y<
      min (mirrors D).startPoint.1 (mirrors D).endPoint.1 := by
    change westCornerLanding (-q) H K (-x) y<
      min (ObtuseCornerReduction.flip.point (ms D).startPoint).1
        (ObtuseCornerReduction.flip.point (ms D).endPoint).1
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
    change max (ms D).startPoint.1 (ms D).endPoint.1 < -westCornerLanding (-q) H K (-x) y at farEdge
    exact lt_min (by linarith only [le_max_left (ms D).startPoint.1 (ms D).endPoint.1,farEdge])
      (by linarith only [le_max_right (ms D).startPoint.1 (ms D).endPoint.1,farEdge])
  have escaped := west_corner_escape_of_landing mirrors Q P C D (neg_neg_of_pos qPos) (neg_pos.mpr pNeg)
    (show 1+(-q)*(-p)≤0 by nlinarith only [wide]) positive below levels
    (show (-q)*y< -x by nlinarith only [insideRight])
    (show -x<(-p)*y by nlinarith only [insideLeft])
    swapped (ObtuseCornerReduction.flip_line right) (ObtuseCornerReduction.flip_line left)
    (ObtuseCornerReduction.flip_base near) (ObtuseCornerReduction.flip_base far) clear edge
  apply (MirrorTipFrame.map_tip_escape_iff F ms ray).mp
  change EscapesWithReflectingTips mirrors
    ⟨ObtuseCornerReduction.flip.point (x,y),
      ObtuseCornerReduction.flip.vector (1,(H-y)/(q*H-x))⟩
  rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector]
  simpa only [neg_mul, sub_neg_eq_add, neg_neg, sub_eq_add_neg, add_comm] using escaped

/-- The landing of a reflected left aim moves strictly left as the
point aimed at on the left support moves upward. -/
theorem west_corner_landing_strict_decrease {p H Z K x y : ℝ} (pNeg : p<0)
    (inside : p*y<x) (below : y<H) (higher : H<Z) (aimBelow : Z<K) :
    westCornerLanding p Z K x y<westCornerLanding p H K x y := by
  have dPos := sub_pos.mpr inside
  have bd := mul_pos (west_rise_pos pNeg) dPos
  have denH : 0<westReboundRise p*(x-p*y)+(H-y) := by linarith only [bd,below]
  have denZ : 0<westReboundRise p*(x-p*y)+(Z-y) := by linarith only [bd,below,higher]
  have monotone : cornerInset (westReboundRise p) (x-p*y) (Z-y)≤
      cornerInset (westReboundRise p) (x-p*y) (H-y) := by
    unfold cornerInset
    exact div_le_div_of_nonneg_left dPos.le denH (by linarith only [higher])
  have strict := mul_lt_mul_of_pos_right (sub_lt_sub_left higher K) (div_pos dPos denZ)
  have nondescending := mul_le_mul_of_nonneg_left monotone
    (sub_nonneg.mpr (higher.trans aimBelow).le)
  unfold westCornerLanding
  exact add_lt_add_right (strict.trans_le nondescending) _

/-- Even when the exact rebound would land on the far mirror's left
tip, a whole interval of higher aims misses both horizontal mirrors. -/
theorem west_higher_aims_escape_of_landing_le {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (cornerClear : (p*H,H)∉(ms C).closedSegment)
    (farEdge : westCornerLanding p H K x y≤min (ms D).startPoint.1 (ms D).endPoint.1) :
    ∃ ε>0, ∀ Z, H<Z → Z<H+ε →
      EscapesWithReflectingTips ms ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ := by
  obtain ⟨r,rPos,clear⟩ := horizontal_miss_margin near cornerClear
  let ε := min (K-H) (r*(H-y)/(x-p*y))
  have dPos := sub_pos.mpr insideLeft
  have room := div_pos (mul_pos rPos (sub_pos.mpr below)) dPos
  refine ⟨ε,lt_min (sub_pos.mpr levels) room,?_⟩
  intro Z higher close
  have step : Z-H<ε := by linarith only [close]
  have aimBelow : Z<K := by
    have bound := step.trans_le (min_le_left (K-H) (r*(H-y)/(x-p*y)))
    linarith only [bound]
  have band : (Z-H)*(x-p*y)<r*(H-y) := by
    apply (lt_div_iff₀ dPos).mp
    exact step.trans_le (min_le_right (K-H) (r*(H-y)/(x-p*y)))
  let launch : Ray := ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩
  have miss : ∀ s, ¬ClosedContact launch (ms C) s := by
    intro s hit
    have bounds := (horizontal_contact_exact near).mp hit
    apply clear (xAtHeight launch H)
    · change |xAtHeight ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ H-p*H|<r
      rw [west_aim_lower_crossing pNeg (below.trans higher) insideLeft,add_sub_cancel_left,
        abs_of_pos (div_pos (mul_pos (sub_pos.mpr higher) dPos) (sub_pos.mpr (below.trans higher)))]
      exact (div_lt_iff₀ (sub_pos.mpr (below.trans higher))).mpr
        (band.trans_le (mul_le_mul_of_nonneg_left (by linarith only [higher]) rPos.le))
    · exact (ObtuseCornerReduction.horizontal_closed near _).mpr ⟨bounds.2.2.2.1,bounds.2.2.2.2⟩
  exact west_aim_escapes_of_lower_miss ms P Q C D pNeg qPos wide positive below
    insideLeft insideRight complete left right near far higher.le aimBelow miss
    ((west_corner_landing_strict_decrease pNeg insideLeft below higher aimBelow).trans_le farEdge)

/-- The same higher-aim interval works at the right corner when its
exact rebound would reach the far mirror's right tip or farther. -/
theorem east_higher_aims_escape_of_landing_ge {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (cornerClear : (q*H,H)∉(ms C).closedSegment)
    (farEdge : max (ms D).startPoint.1 (ms D).endPoint.1≤eastCornerLanding q H K x y) :
    ∃ ε>0, ∀ Z, H<Z → Z<H+ε →
      EscapesWithReflectingTips ms ⟨(x,y),(1,(Z-y)/(q*Z-x))⟩ := by
  let F := ObtuseCornerReduction.flip
  let mirrors : Fin n → Mirror := fun i => F.mirror (ms i)
  have swapped : ∀ i, i=Q ∨ i=P ∨ i=C ∨ i=D := by
    intro i
    rcases complete i with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have clear : ((-q)*H,H)∉(mirrors C).closedSegment := by
    intro hit
    apply cornerClear
    apply (MirrorFrame.map_closedSegment F (q*H,H) (ms C)).mp
    change ObtuseCornerReduction.flip.point (q*H,H)∈(mirrors C).closedSegment
    simpa only [ObtuseCornerReduction.flip_point,Prod.fst,Prod.snd,neg_mul] using hit
  have edge : westCornerLanding (-q) H K (-x) y≤
      min (mirrors D).startPoint.1 (mirrors D).endPoint.1 := by
    change westCornerLanding (-q) H K (-x) y≤
      min (ObtuseCornerReduction.flip.point (ms D).startPoint).1
        (ObtuseCornerReduction.flip.point (ms D).endPoint).1
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
    change max (ms D).startPoint.1 (ms D).endPoint.1≤ -westCornerLanding (-q) H K (-x) y at farEdge
    exact le_min (by linarith only [le_max_left (ms D).startPoint.1 (ms D).endPoint.1,farEdge])
      (by linarith only [le_max_right (ms D).startPoint.1 (ms D).endPoint.1,farEdge])
  obtain ⟨ε,pos,escaped⟩ := west_higher_aims_escape_of_landing_le mirrors Q P C D
    (neg_neg_of_pos qPos) (neg_pos.mpr pNeg)
    (show 1+(-q)*(-p)≤0 by nlinarith only [wide]) positive below levels
    (show (-q)*y< -x by nlinarith only [insideRight])
    (show -x<(-p)*y by nlinarith only [insideLeft])
    swapped (ObtuseCornerReduction.flip_line right) (ObtuseCornerReduction.flip_line left)
    (ObtuseCornerReduction.flip_base near) (ObtuseCornerReduction.flip_base far) clear edge
  refine ⟨ε,pos,?_⟩
  intro Z higher close
  let ray : Ray := ⟨(x,y),(1,(Z-y)/(q*Z-x))⟩
  apply (MirrorTipFrame.map_tip_escape_iff F ms ray).mp
  change EscapesWithReflectingTips mirrors
    ⟨ObtuseCornerReduction.flip.point (x,y),
      ObtuseCornerReduction.flip.vector (1,(Z-y)/(q*Z-x))⟩
  rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector]
  simpa only [neg_mul, sub_neg_eq_add, neg_neg, sub_eq_add_neg, add_comm] using escaped Z higher close

/-- Even when the far mirror's width is exactly the gap between the
corner rebounds, one side has an interval of escaping higher aims. -/
theorem escape_interval_of_corner_gap_le {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftClear : (p*H,H)∉(ms C).closedSegment) (rightClear : (q*H,H)∉(ms C).closedSegment)
    (width : max (ms D).startPoint.1 (ms D).endPoint.1 -
      min (ms D).startPoint.1 (ms D).endPoint.1≤
        eastCornerLanding q H K x y-westCornerLanding p H K x y) :
    (∃ ε>0, ∀ Z, H<Z → Z<H+ε →
      EscapesWithReflectingTips ms ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩) ∨
    (∃ ε>0, ∀ Z, H<Z → Z<H+ε →
      EscapesWithReflectingTips ms ⟨(x,y),(1,(Z-y)/(q*Z-x))⟩) := by
  by_cases edge : westCornerLanding p H K x y≤min (ms D).startPoint.1 (ms D).endPoint.1
  · exact .inl (west_higher_aims_escape_of_landing_le ms P Q C D pNeg qPos wide positive below levels
      insideLeft insideRight complete left right near far leftClear edge)
  · have other : max (ms D).startPoint.1 (ms D).endPoint.1≤eastCornerLanding q H K x y := by
      linarith only [width,lt_of_not_ge edge]
    exact .inr (east_higher_aims_escape_of_landing_ge ms P Q C D pNeg qPos wide positive below levels
      insideLeft insideRight complete left right near far rightClear other)

/-- An interval of left-support aim heights gives an interval in the
slope coordinate for launches with horizontal velocity -1. This
change of variables also works with p and x both negated. -/
theorem west_higher_aims_give_slope_interval {p H x y ε : ℝ} (pNeg : p<0)
    (inside : p*y<x) (below : y<H) (room : 0<ε) (good : ℝ → Prop)
    (launches : ∀ Z, H<Z → Z<H+ε → good ((Z-y)/(x-p*Z))) :
    ∃ upper>(H-y)/(x-p*H), ∀ u, (H-y)/(x-p*H)<u → u<upper → good u := by
  have higher : H<H+ε := by linarith only [room]
  have d₁ := west_aim_den_pos pNeg below inside
  have d₂ := west_aim_den_pos pNeg (below.trans higher) inside
  refine ⟨(H+ε-y)/(x-p*(H+ε)),?_,?_⟩
  · apply (div_lt_div_iff₀ d₁ d₂).mpr
    nlinarith only [mul_pos room (sub_pos.mpr inside)]
  intro u low high
  have low' : H*(1+p*u)<y+x*u := by
    have h := (div_lt_iff₀ d₁).mp low
    nlinarith only [h]
  have high' : y+x*u<(H+ε)*(1+p*u) := by
    have h := (lt_div_iff₀ d₂).mp high
    nlinarith only [h]
  have rate : 0<1+p*u := by
    apply pos_of_mul_pos_left _ room.le
    linarith only [low'.trans high']
  let Z := (y+x*u)/(1+p*u)
  have above : H<Z := (lt_div_iff₀ rate).mpr low'
  have cap : Z<H+ε := (div_lt_iff₀ rate).mpr high'
  have clock : Z*(1+p*u)=y+x*u := div_mul_cancel₀ _ rate.ne'
  have same : u=(Z-y)/(x-p*Z) :=
    (eq_div_iff (west_aim_den_pos pNeg (below.trans above) inside).ne').mpr
      (by nlinarith only [clock])
  rw [same]
  exact launches Z above cap

/-- The gap test at equality produces an interval of real launch
slopes, on either the westward or the eastward side. -/
theorem escape_slopes_of_corner_gap_le {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftClear : (p*H,H)∉(ms C).closedSegment) (rightClear : (q*H,H)∉(ms C).closedSegment)
    (width : max (ms D).startPoint.1 (ms D).endPoint.1 -
      min (ms D).startPoint.1 (ms D).endPoint.1≤
        eastCornerLanding q H K x y-westCornerLanding p H K x y) :
    (∃ upper>(H-y)/(x-p*H), ∀ u, (H-y)/(x-p*H)<u → u<upper →
      EscapesWithReflectingTips ms ⟨(x,y),(-1,u)⟩) ∨
    (∃ upper>(H-y)/(q*H-x), ∀ u, (H-y)/(q*H-x)<u → u<upper →
      EscapesWithReflectingTips ms ⟨(x,y),(1,u)⟩) := by
  rcases escape_interval_of_corner_gap_le ms P Q C D pNeg qPos wide positive below levels
    insideLeft insideRight complete left right near far leftClear rightClear width
    with ⟨ε,pos,h⟩ | ⟨ε,pos,h⟩
  · exact .inl (west_higher_aims_give_slope_interval pNeg insideLeft below pos
      (fun u => EscapesWithReflectingTips ms ⟨(x,y),(-1,u)⟩) h)
  · have inside : (-q)*y< -x := by nlinarith only [insideRight]
    have aims : ∀ Z, H<Z → Z<H+ε → EscapesWithReflectingTips ms
        ⟨(x,y),(1,(Z-y)/(-x-(-q)*Z))⟩ := by
      intro Z higher cap
      rw [show -x-(-q)*Z=q*Z-x by ring]
      exact h Z higher cap
    have result := west_higher_aims_give_slope_interval (neg_neg_of_pos qPos) inside below pos
      (fun u => EscapesWithReflectingTips ms ⟨(x,y),(1,u)⟩) aims
    rw [show -x-(-q)*H=q*H-x by ring] at result
    exact .inr result

theorem uniform_bound_lt_east_landing {q H K x y : ℝ}
    (qPos : 0<q) (inside : x<q*y) (below : y<H) (levels : H<K) :
    upperLandingBound q H K<eastCornerLanding q H K x y := by
  have h := west_landing_lt_uniform_bound (p:= -q) (x:= -x)
    (neg_neg_of_pos qPos) (by nlinarith only [inside]) below levels
  rw [flip_upper_bound] at h
  simpa only [eastCornerLanding, neg_neg] using neg_lt_neg h

/-- The source-independent east bound follows from the exact landing. -/
theorem east_corner_escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (cornerClear : (q*H,H)∉(ms C).closedSegment)
    (farEdge : max (ms D).startPoint.1 (ms D).endPoint.1≤upperLandingBound q H K) :
    EscapesWithReflectingTips ms ⟨(x,y),(1,(H-y)/(q*H-x))⟩ := by
  exact east_corner_escape_of_landing ms P Q C D pNeg qPos wide positive below levels
    insideLeft insideRight complete left right near far cornerClear
    (farEdge.trans_lt (uniform_bound_lt_east_landing qPos insideRight below levels))

/-- For one source, the two exact landings give a larger allowable
upper-mirror width than the uniform estimate. -/
theorem escape_of_exact_corner_gap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftClear : (p*H,H)∉(ms C).closedSegment) (rightClear : (q*H,H)∉(ms C).closedSegment)
    (width : max (ms D).startPoint.1 (ms D).endPoint.1 -
      min (ms D).startPoint.1 (ms D).endPoint.1<
        eastCornerLanding q H K x y-westCornerLanding p H K x y) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases edge : westCornerLanding p H K x y<min (ms D).startPoint.1 (ms D).endPoint.1
  · exact ⟨(-1,(H-y)/(x-p*H)),by simp,
      west_corner_escape_of_landing ms P Q C D pNeg qPos wide positive below levels
        insideLeft insideRight complete left right near far leftClear edge⟩
  · have other : max (ms D).startPoint.1 (ms D).endPoint.1<eastCornerLanding q H K x y := by
      linarith only [width,le_of_not_gt edge]
    exact ⟨(1,(H-y)/(q*H-x)),by simp,
      east_corner_escape_of_landing ms P Q C D pNeg qPos wide positive below levels
        insideLeft insideRight complete left right near far rightClear other⟩

/-- If the far span is too short to block both corner aims, at least
one escapes from every interior source of the lower triangle. -/
theorem escape_of_short_far_span {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftClear : (p*H,H)∉(ms C).closedSegment) (rightClear : (q*H,H)∉(ms C).closedSegment)
    (width : max (ms D).startPoint.1 (ms D).endPoint.1 -
      min (ms D).startPoint.1 (ms D).endPoint.1≤
        upperLandingBound q H K-upperLandingBound p H K) :
    ∀ x y : ℝ, 0<y → y<H → p*y<x → x<q*y →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  intro x y positive below insideLeft insideRight
  have leftBound := west_landing_lt_uniform_bound pNeg insideLeft below levels
  have rightBound := uniform_bound_lt_east_landing qPos insideRight below levels
  exact escape_of_exact_corner_gap ms P Q C D pNeg qPos wide positive below levels
    insideLeft insideRight complete left right near far leftClear rightClear
    (by linarith only [width,leftBound,rightBound])

private theorem corner_inset_antitone_rise {b c d s : ℝ}
    (bPos : 0<b) (order : b≤c) (dNonneg : 0≤d) (sPos : 0<s) :
    cornerInset c d s≤cornerInset b d s := by
  unfold cornerInset
  have den : 0<b*d+s := add_pos_of_nonneg_of_pos (mul_nonneg bPos.le dNonneg) sPos
  have cmp := add_le_add_left (mul_le_mul_of_nonneg_right order dNonneg) s
  exact div_le_div_of_nonneg_left dNonneg den cmp

private theorem corner_inset_mono_distance {b d e s t : ℝ}
    (bNonneg : 0≤b) (dNonneg : 0≤d) (distance : d≤e) (rise : t≤s) (tPos : 0<t) :
    cornerInset b d s≤cornerInset b e t := by
  unfold cornerInset
  have hd := add_pos_of_nonneg_of_pos (mul_nonneg bNonneg dNonneg) (tPos.trans_le rise)
  have he := add_pos_of_nonneg_of_pos (mul_nonneg bNonneg (dNonneg.trans distance)) tPos
  apply (div_le_div_iff₀ hd he).mpr
  have cmp := (mul_le_mul_of_nonneg_left rise dNonneg).trans
    (mul_le_mul_of_nonneg_right distance (tPos.trans_le rise).le)
  nlinarith only [cmp]

theorem corner_insets_le_at_equal_distances {b d e s : ℝ}
    (bPos : 0<b) (dNonneg : 0≤d) (eNonneg : 0≤e) (sPos : 0<s) :
    cornerInset b d s+cornerInset b e s≤cornerInset (b/2) (d+e) s := by
  have hd := add_pos_of_nonneg_of_pos (mul_nonneg bPos.le dNonneg) sPos
  have he := add_pos_of_nonneg_of_pos (mul_nonneg bPos.le eNonneg) sPos
  have hs : 0<b/2*(d+e)+s := add_pos_of_nonneg_of_pos
    (mul_nonneg (by positivity) (add_nonneg dNonneg eNonneg)) sPos
  unfold cornerInset
  have sum : d/(b*d+s)+e/(b*e+s)=(d*(b*e+s)+e*(b*d+s))/((b*d+s)*(b*e+s)) := by
    field_simp [hd.ne',he.ne']
  rw [sum]
  apply (div_le_div_iff₀ (mul_pos hd he) hs).mpr
  have nonneg : 0≤b*s*(d-e)^2 := mul_nonneg (mul_pos bPos sPos).le (sq_nonneg _)
  nlinarith only [nonneg]

/-- A source-independent lower bound on the exact landing gap at or
below height Y. Using the smaller of the two rebound speeds, the
largest total inset occurs when the two horizontal distances agree. -/
theorem corner_gap_at_or_below_height {p q H K x y Y : ℝ}
    (pNeg : p<0) (qPos : 0<q) (height : y≤Y) (below : Y<H)
    (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y) :
    (q-p)*K-(K-H)*cornerInset (min (westReboundRise p) (westReboundRise (-q))/2)
      ((q-p)*Y) (H-Y) ≤ eastCornerLanding q H K x y-westCornerLanding p H K x y := by
  let b := min (westReboundRise p) (westReboundRise (-q))
  let d := x-p*y
  let e := q*y-x
  let s := H-y
  have bp := west_rise_pos pNeg
  have bq := west_rise_pos (neg_neg_of_pos qPos)
  have bPos : 0<b := lt_min bp bq
  have dNonneg : 0≤d := (sub_pos.mpr insideLeft).le
  have eNonneg : 0≤e := (sub_pos.mpr insideRight).le
  have sPos : 0<s := sub_pos.mpr (height.trans_lt below)
  have total : d+e=(q-p)*y := by dsimp [d,e]; ring
  have first := corner_inset_antitone_rise bPos
    (min_le_left (westReboundRise p) (westReboundRise (-q))) dNonneg sPos
  have second := corner_inset_antitone_rise bPos
    (min_le_right (westReboundRise p) (westReboundRise (-q))) eNonneg sPos
  have sum := (add_le_add first second).trans
    (corner_insets_le_at_equal_distances bPos dNonneg eNonneg sPos)
  have mono := corner_inset_mono_distance (b:=b/2) (by positivity) (add_nonneg dNonneg eNonneg)
    (show d+e≤(q-p)*Y by
      rw [total]
      exact mul_le_mul_of_nonneg_left height (sub_pos.mpr (pNeg.trans qPos)).le)
    (show H-Y≤s by dsimp [s]; linarith only [height]) (sub_pos.mpr below)
  have scaled := mul_le_mul_of_nonneg_left (sum.trans mono) (sub_nonneg.mpr levels.le)
  unfold eastCornerLanding westCornerLanding
  rw [show -x-(-q)*y=e by dsimp [e]; ring]
  change (q-p)*K-(K-H)*cornerInset (b/2) ((q-p)*Y) (H-Y)≤
    -((-q)*K+(K-H)*cornerInset (westReboundRise (-q)) e s)-
      (p*K+(K-H)*cornerInset (westReboundRise p) d s)
  nlinarith only [scaled]

/-- Every source at or below the specified height escapes when the
far mirror is no wider than the lower bound on the corner gap. -/
theorem escape_at_or_below_height_of_far_width {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K Y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (below : Y<H) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftClear : (p*H,H)∉(ms C).closedSegment) (rightClear : (q*H,H)∉(ms C).closedSegment)
    (width : max (ms D).startPoint.1 (ms D).endPoint.1 -
      min (ms D).startPoint.1 (ms D).endPoint.1≤
      (q-p)*K-(K-H)*cornerInset (min (westReboundRise p) (westReboundRise (-q))/2)
        ((q-p)*Y) (H-Y)) :
    ∀ x y : ℝ, 0<y → y≤Y → p*y<x → x<q*y →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  intro x y positive height insideLeft insideRight
  have gap := corner_gap_at_or_below_height pNeg qPos height below levels insideLeft insideRight
  rcases escape_slopes_of_corner_gap_le ms P Q C D pNeg qPos wide positive (height.trans_lt below)
    levels insideLeft insideRight complete left right near far leftClear rightClear (width.trans gap)
    with ⟨upper,margin,escape⟩ | ⟨upper,margin,escape⟩
  · let u := ((H-y)/(x-p*H)+upper)/2
    exact ⟨(-1,u),by simp,escape u (by dsimp [u]; linarith only [margin])
      (by dsimp [u]; linarith only [margin])⟩
  · let u := ((H-y)/(q*H-x)+upper)/2
    exact ⟨(1,u),by simp,escape u (by dsimp [u]; linarith only [margin])
      (by dsimp [u]; linarith only [margin])⟩

/-- For tilted slopes -2 and 2 and horizontal levels 2 and 3, the
width bound increases from 19/2 to 136/13 through source height 1. -/
theorem escape_up_to_height_one_for_symmetric_wider_span {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) 2 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftClear : (-4,2)∉(ms C).closedSegment) (rightClear : (4,2)∉(ms C).closedSegment)
    (width : max (ms D).startPoint.1 (ms D).endPoint.1 -
      min (ms D).startPoint.1 (ms D).endPoint.1 ≤ 136/13) :
    ∀ x y : ℝ, 0<y → y≤1 → (-2)*y<x → x<2*y →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  refine escape_at_or_below_height_of_far_width ms P Q C D (p:= -2) (q:=2) (H:=2) (K:=3) (Y:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    complete left right near far ?_ ?_ ?_
  · norm_num
    exact leftClear
  · norm_num
    exact rightClear
  · have bound : ((2:ℝ)-(-2))*3-(3-2)*
        cornerInset (min (westReboundRise (-2)) (westReboundRise (-2))/2)
          ((2-(-2))*1) (2-1)=136/13 := by
      norm_num [cornerInset,westReboundRise]
    rwa [bound]

/-- The two affine clearance constraints share an open interval.
Here d is the source distance from the tilted support, s is the rise
to the lower mirror, L is the height gap, and N and F are the inward
offsets of the two horizontal mirror edges. -/
private theorem overlapping_clearance_intervals {b d s L N F : ℝ}
    (bPos : 0<b) (dPos : 0<d) (sPos : 0<s) (lPos : 0<L) (nPos : 0<N) (fPos : 0<F)
    (clearance : max 0 (d-N)*L<N*s+F*(s+b*max 0 (d-N))) :
    ∃ a c : ℝ, 0≤a ∧ a<c ∧ c≤L ∧ ∀ δ, a<δ → δ<c →
      (d-N)*δ<N*s ∧ d*L-F*(b*d+s)<(d+F)*δ := by
  let threshold := (d*L-F*(b*d+s))/(d+F)
  let a := max 0 threshold
  have total := add_pos dPos fPos
  have bd := mul_pos bPos dPos
  have aNonneg : 0≤a := le_max_left _ _
  have aBelow : a<L := by
    apply max_lt lPos
    apply (div_lt_iff₀ total).mpr
    have gain := mul_pos fPos (by linarith only [bd,sPos,lPos] : 0<b*d+s+L)
    nlinarith only [gain]
  have aboveThreshold (δ : ℝ) (h : a<δ) : d*L-F*(b*d+s)<(d+F)*δ := by
    have large := (div_lt_iff₀ total).mp ((le_max_right 0 threshold).trans_lt h)
    simpa only [mul_comm δ] using large
  by_cases small : d≤N
  · refine ⟨a,L,aNonneg,aBelow,le_rfl,?_⟩
    intro δ first _
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr small) (aNonneg.trans first.le)).trans_lt
      (mul_pos nPos sPos),aboveThreshold δ first⟩
  · have dN : 0<d-N := sub_pos.mpr (lt_of_not_ge small)
    have strict : (d-N)*L<N*s+F*(s+b*(d-N)) := by
      simpa only [max_eq_right dN.le] using clearance
    have product := mul_lt_mul_of_pos_left strict dPos
    have cross : (d-N)*(d*L-F*(b*d+s)) < (N*s)*(d+F) := by
      nlinarith only [product]
    have nearLimit : threshold<N*s/(d-N) := by
      apply (div_lt_div_iff₀ total dN).mpr
      nlinarith only [cross]
    let c := min L (N*s/(d-N))
    have beforeNear : a<N*s/(d-N) := max_lt (div_pos (mul_pos nPos sPos) dN) nearLimit
    refine ⟨a,c,aNonneg,lt_min aBelow beforeNear,min_le_left _ _,?_⟩
    intro δ first last
    have near := (lt_div_iff₀ dN).mp (last.trans_le (min_le_right L (N*s/(d-N))))
    exact ⟨by simpa only [mul_comm δ] using near,aboveThreshold δ first⟩

/-- The scalar clearance condition is exact for the two strict
affine inequalities on the aim offset between the mirror levels. -/
theorem cap_clearance_iff_exists_offset {b d s L N F : ℝ}
    (bPos : 0<b) (dPos : 0<d) (sPos : 0<s) (lPos : 0<L) (nPos : 0<N) (fPos : 0<F) :
    max 0 (d-N)*L<N*s+F*(s+b*max 0 (d-N)) ↔
      ∃ δ : ℝ, 0<δ ∧ δ<L ∧ (d-N)*δ<N*s ∧ d*L-F*(b*d+s)<(d+F)*δ := by
  constructor
  · intro h
    obtain ⟨a,c,a0,ordered,cBelow,controls⟩ :=
      overlapping_clearance_intervals bPos dPos sPos lPos nPos fPos h
    obtain ⟨δ,lo,hi⟩ := exists_between ordered
    exact ⟨δ,a0.trans_lt lo,hi.trans_le cBelow,controls δ lo hi⟩
  · rintro ⟨δ,_,_,low,high⟩
    by_cases small : d≤N
    · rw [max_eq_left (sub_nonpos.mpr small)]
      simp only [zero_mul, mul_zero, add_zero]
      exact add_pos (mul_pos nPos sPos) (mul_pos fPos sPos)
    · have dn : 0<d-N := sub_pos.mpr (lt_of_not_ge small)
      rw [max_eq_right dn.le]
      have low' := mul_lt_mul_of_pos_left low (add_pos dPos fPos)
      have high' := mul_lt_mul_of_pos_left high dn
      apply lt_of_mul_lt_mul_left _ dPos.le
      nlinarith only [low',high']

private theorem west_escape_for_aim_offset {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y δ : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (step : 0<δ) (short : δ<K-H) :
    let d := x-p*y
    let N := min (ms C).startPoint.1 (ms C).endPoint.1-p*H
    let F := min (ms D).startPoint.1 (ms D).endPoint.1-p*K
    (d-N)*δ<N*(H-y) →
    d*(K-H)-F*(westReboundRise p*d+(H-y))<(d+F)*δ →
    EscapesWithReflectingTips ms ⟨(x,y),(-1,(H+δ-y)/(x-p*(H+δ)))⟩ := by
  dsimp only
  intro lower upper
  let Z := H+δ
  have higher : H<Z := by dsimp [Z]; linarith only [step]
  have aimBelow : Z<K := by dsimp [Z]; linarith only [short]
  have yltZ := below.trans higher
  have den := add_pos (mul_pos (west_rise_pos pNeg) (sub_pos.mpr insideLeft)) (sub_pos.mpr yltZ)
  have misses : ∀ t, ¬ClosedContact ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms C) t := by
    apply (horizontal_miss_iff near).mp
    refine .inr (.inr (.inl ?_))
    rw [west_aim_lower_crossing pNeg yltZ insideLeft]
    have guard : (Z-H)*(x-p*y)/(Z-y)<
        min (ms C).startPoint.1 (ms C).endPoint.1-p*H := by
      apply (div_lt_iff₀ (sub_pos.mpr yltZ)).mpr
      dsimp only [Z]
      nlinarith only [lower]
    linarith only [guard]
  have land : westCornerLanding p Z K x y<min (ms D).startPoint.1 (ms D).endPoint.1 := by
    unfold westCornerLanding cornerInset
    rw [←mul_div_assoc]
    have guard : (K-Z)*(x-p*y)/(westReboundRise p*(x-p*y)+(Z-y))<
        min (ms D).startPoint.1 (ms D).endPoint.1-p*K := by
      apply (div_lt_iff₀ den).mpr
      dsimp only [Z]
      nlinarith only [upper]
    linarith only [guard]
  exact west_aim_escapes_of_lower_miss ms P Q C D pNeg qPos wide positive below
    insideLeft insideRight complete left right near far higher.le aimBelow misses land

/-- An explicit inequality in the two mirror edges gives an open
interval of escaping slopes, by aiming between the horizontal levels. -/
theorem west_escape_slopes_of_cap_insets {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) :
    let d := x-p*y
    let N := min (ms C).startPoint.1 (ms C).endPoint.1-p*H
    let F := min (ms D).startPoint.1 (ms D).endPoint.1-p*K
    0<N → 0<F → max 0 (d-N)*(K-H)<N*(H-y)+F*((H-y)+westReboundRise p*max 0 (d-N)) →
    ∃ lo hi : ℝ, lo<hi ∧ ∀ u, lo<u → u<hi → EscapesWithReflectingTips ms ⟨(x,y),(-1,u)⟩ := by
  dsimp only
  intro nPos fPos clearance
  obtain ⟨a,c,a0,ordered,cBelow,controls⟩ := overlapping_clearance_intervals
    (west_rise_pos pNeg) (sub_pos.mpr insideLeft) (sub_pos.mpr below) (sub_pos.mpr levels)
    nPos fPos clearance
  let startHeight := H+a
  have above : y<startHeight := by dsimp [startHeight]; linarith only [below,a0]
  have steps : ∀ Z, startHeight<Z → Z<startHeight+(c-a) →
      EscapesWithReflectingTips ms ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ := by
    intro Z higher cap
    have lower : a<Z-H := by dsimp [startHeight] at higher; linarith only [higher]
    have upper : Z-H<c := by dsimp [startHeight] at cap; linarith only [cap]
    obtain ⟨low,high⟩ := controls (Z-H) lower upper
    have escape := west_escape_for_aim_offset ms P Q C D pNeg qPos wide positive below insideLeft
      insideRight complete left right near far (a0.trans_lt lower) (upper.trans_le cBelow) low high
    simpa only [add_sub_cancel] using escape
  obtain ⟨hi,larger,escapes⟩ := west_higher_aims_give_slope_interval pNeg insideLeft above
    (sub_pos.mpr ordered) (fun u => EscapesWithReflectingTips ms ⟨(x,y),(-1,u)⟩) steps
  exact ⟨_,hi,larger,escapes⟩

/-- The reflected test uses the right edges of the two horizontal
mirrors and yields a corresponding eastward escape interval. -/
theorem east_escape_slopes_of_cap_insets {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) :
    let d := q*y-x
    let N := q*H-max (ms C).startPoint.1 (ms C).endPoint.1
    let F := q*K-max (ms D).startPoint.1 (ms D).endPoint.1
    0<N → 0<F → max 0 (d-N)*(K-H)<N*(H-y)+F*((H-y)+westReboundRise (-q)*max 0 (d-N)) →
    ∃ lo hi : ℝ, lo<hi ∧ ∀ u, lo<u → u<hi → EscapesWithReflectingTips ms ⟨(x,y),(1,u)⟩ := by
  dsimp only
  intro nPos fPos clearance
  let frame := ObtuseCornerReduction.flip
  let mirrors : Fin n → Mirror := fun i => frame.mirror (ms i)
  have swapped : ∀ i, i=Q ∨ i=P ∨ i=C ∨ i=D := by
    intro i
    rcases complete i with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have endpoint (i : Fin n) : min (mirrors i).startPoint.1 (mirrors i).endPoint.1 =
      -max (ms i).startPoint.1 (ms i).endPoint.1 := by
    change min (ObtuseCornerReduction.flip.point (ms i).startPoint).1
      (ObtuseCornerReduction.flip.point (ms i).endPoint).1=_
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
    exact min_neg_neg _ _
  have reflected := west_escape_slopes_of_cap_insets mirrors Q P C D (p:= -q) (q:= -p) (x:= -x)
    (neg_neg_of_pos qPos) (neg_pos.mpr pNeg) (by nlinarith only [wide])
    positive below levels (by nlinarith only [insideRight]) (by nlinarith only [insideLeft])
    swapped (ObtuseCornerReduction.flip_line right) (ObtuseCornerReduction.flip_line left)
    (ObtuseCornerReduction.flip_base near) (ObtuseCornerReduction.flip_base far)
  dsimp only at reflected
  rw [endpoint C,endpoint D,show -x-(-q)*y=q*y-x by ring,
    show -max (ms C).startPoint.1 (ms C).endPoint.1-(-q)*H=
      q*H-max (ms C).startPoint.1 (ms C).endPoint.1 by ring,
    show -max (ms D).startPoint.1 (ms D).endPoint.1-(-q)*K=
      q*K-max (ms D).startPoint.1 (ms D).endPoint.1 by ring] at reflected
  obtain ⟨lo,hi,ordered,escapes⟩ := reflected nPos fPos clearance
  refine ⟨lo,hi,ordered,?_⟩
  intro u lower upper
  apply (MirrorTipFrame.map_tip_escape_iff frame ms ⟨(x,y),(1,u)⟩).mp
  change EscapesWithReflectingTips mirrors
    ⟨ObtuseCornerReduction.flip.point (x,y),ObtuseCornerReduction.flip.vector (1,u)⟩
  rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector]
  exact escapes u lower upper

/-- A concrete escape interval even when the upper span has width
23/2 and the lower mirror extends from -16/5 to 16/5. The source is
at (0,1) and the tilted supports have slopes -2 and 2. -/
theorem escape_slopes_for_wider_symmetric_caps {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) 2 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (lowerEdge : -(16/5:ℝ)≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (upperEdge : -(23/4:ℝ)≤min (ms D).startPoint.1 (ms D).endPoint.1) :
    ∀ u : ℝ, 4/13<u → u<5/16 → EscapesWithReflectingTips ms ⟨(0,1),(-1,u)⟩ := by
  intro u lower upper
  have rate : 0<1-2*u := by linarith only [upper]
  let Z := 1/(1-2*u)
  have zLow : 13/5<Z := (lt_div_iff₀ rate).mpr (by nlinarith only [lower])
  have zHigh : Z<8/3 := (div_lt_iff₀ rate).mpr (by nlinarith only [upper])
  let δ := Z-2
  have step : 3/5<δ := by dsimp [δ]; linarith only [zLow]
  have cap : δ<2/3 := by dsimp [δ]; linarith only [zHigh]
  have pos : 0<δ := by linarith only [step]
  let N := min (ms C).startPoint.1 (ms C).endPoint.1-(-2)*2
  let F := min (ms D).startPoint.1 (ms D).endPoint.1-(-2)*3
  have nInset : 4/5≤N := by dsimp [N]; linarith only [lowerEdge]
  have fInset : 1/4≤F := by dsimp [F]; linarith only [upperEdge]
  have nearGuard : (2-N)*δ<N*1 := by
    have bound := mul_le_mul_of_nonneg_right (show 2-N≤6/5 by linarith only [nInset]) pos.le
    linarith only [bound,cap,nInset]
  have farGuard : 2*1-F*((4/5)*2+1)<(2+F)*δ := by
    have bound := mul_le_mul_of_nonneg_right fInset
      (show 0≤(4/5:ℝ)*2+1+δ by linarith only [pos])
    nlinarith only [bound,step]
  have clock : Z*(1-2*u)=1 := div_mul_cancel₀ _ rate.ne'
  have slope : u=(2+δ-1)/(0-(-2)*(2+δ)) := by
    apply (eq_div_iff (show (0:ℝ)-(-2)*(2+δ)≠0 by linarith only [pos])).mpr
    dsimp only [δ]
    nlinarith only [clock]
  rw [slope]
  apply west_escape_for_aim_offset ms P Q C D (p:= -2) (q:=2) (H:=2) (K:=3) (δ:=δ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    complete left right near far pos (by linarith only [cap])
  · change (0-(-2)*1-N)*δ<N*(2-1)
    norm_num
    linarith only [nearGuard]
  · change (0-(-2)*1)*(3-2)-F*(westReboundRise (-2)*(0-(-2)*1)+(2-1))<(0-(-2)*1+F)*δ
    norm_num [westReboundRise]
    linarith only [farGuard]

/-- The crossing of the lower level by the ray aimed at height Z
on a tilted support of slope p. This formula is orientation-independent. -/
noncomputable def lowerCrossingOfSupportAim (p H Z x y : ℝ) : ℝ :=
  p*H+(Z-H)*(x-p*y)/(Z-y)

private theorem west_lower_crossing_increases {p H Z K x y : ℝ}
    (inside : p*y<x) (below : y<H) (higher : H<Z) (aimBelow : Z<K) :
    lowerCrossingOfSupportAim p H Z x y<lowerCrossingOfSupportAim p H K x y := by
  have zPos := sub_pos.mpr (below.trans higher)
  have kPos := sub_pos.mpr ((below.trans higher).trans aimBelow)
  have increase := mul_pos (mul_pos (sub_pos.mpr aimBelow) (sub_pos.mpr inside))
    (sub_pos.mpr below)
  unfold lowerCrossingOfSupportAim
  apply add_lt_add_right
  apply (div_lt_div_iff₀ zPos kPos).mpr
  nlinarith only [increase]

private theorem tilt_misses_below_absent_corner {m : Mirror} {p K : ℝ} (left : side m p 0)
    (absent : (p*K,K)∉m.closedSegment) :
    ∃ ε>0, ∀ Z, K-ε<Z → Z<K → (p*Z,Z)∉m.closedSegment := by
  by_cases below : K<min m.startPoint.2 m.endPoint.2
  · refine ⟨1,by norm_num,?_⟩
    intro Z _ bound hit
    exact (bound.trans below).not_ge (ObtuseBelowTipMargin.closed_height_bounds hit).1
  · have above : max m.startPoint.2 m.endPoint.2<K := by
      by_contra! h
      exact absent (tilted_closed left (le_of_not_gt below) h)
    refine ⟨K-max m.startPoint.2 m.endPoint.2,sub_pos.mpr above,?_⟩
    intro Z close _ hit
    have bound := (ObtuseBelowTipMargin.closed_height_bounds hit).2
    change Z≤max m.startPoint.2 m.endPoint.2 at bound
    linarith only [bound,close]

/-- Approach the upper left corner from below on the tilted support.
If the far mirror begins exactly at the corner, disjointness gives a
whole neighborhood where these aims miss the tilted mirror. -/
theorem west_aims_below_far_corner_escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (disjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (nearEdge : lowerCrossingOfSupportAim p H K x y≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (farEdge : p*K≤min (ms D).startPoint.1 (ms D).endPoint.1) :
    ∃ ε>0, ∀ Z, K-ε<Z → Z<K →
      EscapesWithReflectingTips ms ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ := by
  obtain ⟨ε,εPos,εMax,edge⟩ : ∃ ε>0, ε≤K-H ∧ ∀ Z, K-ε<Z → Z<K →
      (p*Z,Z)∈(ms P).closedSegment →
        westCornerLanding p Z K x y<min (ms D).startPoint.1 (ms D).endPoint.1 := by
    rcases lt_or_eq_of_le farEdge with strict | equal
    · let F := min (ms D).startPoint.1 (ms D).endPoint.1-p*K
      let d := x-p*y
      have fPos : 0<F := sub_pos.mpr strict
      have dPos : 0<d := sub_pos.mpr insideLeft
      let ε := min (K-H) (F*(H-y)/d)
      have εMax : ε≤K-H := min_le_left _ _
      refine ⟨ε,lt_min (sub_pos.mpr levels) (div_pos (mul_pos fPos (sub_pos.mpr below)) dPos),
        εMax,?_⟩
      intro Z close aimBelow _
      have h : H<Z := by linarith only [close,εMax]
      have step : (K-Z)*d<F*(H-y) := (lt_div_iff₀ dPos).mp
        ((show K-Z<ε from by linarith only [close]).trans_le (min_le_right _ _))
      have den : H-y<westReboundRise p*d+(Z-y) := by
        linarith only [h,mul_pos (west_rise_pos pNeg) dPos]
      have shift : (K-Z)*d/(westReboundRise p*d+(Z-y))<F :=
        (div_lt_iff₀ ((sub_pos.mpr below).trans den)).mpr
          (step.trans_le (mul_le_mul_of_nonneg_left den.le fPos.le))
      unfold westCornerLanding cornerInset
      rw [←mul_div_assoc]
      change p*K+(K-Z)*d/(westReboundRise p*d+(Z-y))<_
      dsimp only [F] at shift
      linarith only [shift]
    · have corner : (p*K,K)∈(ms D).closedSegment := by
        apply (ObtuseCornerReduction.horizontal_closed far _).mpr
        rw [equal]
        exact ⟨le_rfl,(min_le_left _ _).trans (le_max_left _ _)⟩
      have absent : (p*K,K)∉(ms P).closedSegment :=
        fun hit => Set.disjoint_left.mp disjoint hit corner
      obtain ⟨r,rPos,miss⟩ := tilt_misses_below_absent_corner left absent
      let ε := min (K-H) r
      have εR : ε≤r := min_le_right _ _
      refine ⟨ε,lt_min (sub_pos.mpr levels) rPos,min_le_left _ _,?_⟩
      intro Z close bound hit
      exact (miss Z (by linarith only [close,εR]) bound hit).elim
  refine ⟨ε,εPos,?_⟩
  intro Z close bound
  have h : H<Z := by linarith only [close,εMax]
  have noNear : ∀ t, ¬ClosedContact ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms C) t := by
    apply (horizontal_miss_iff near).mp
    refine .inr (.inr (.inl ?_))
    rw [west_aim_lower_crossing pNeg (below.trans h) insideLeft]
    exact (west_lower_crossing_increases insideLeft below h bound).trans_le nearEdge
  exact west_aim_escapes_of_contact_clearance ms P Q C D pNeg qPos wide positive below
    insideLeft insideRight complete left right near far h.le bound noNear farEdge (edge Z close bound)

/-- A westward aim below the far corner that reaches the upper
horizontal mirror is reflected into the left exterior cone. -/
private theorem west_far_bounce_escapes_outside {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K Z x y s : ℝ} (pNeg : p<0) (qPos : 0<q) (hPos : 0<H)
    (above : y<Z) (aimBelow : Z<K) (levels : H<K) (insideLeft : p*y<x)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (hit : ClosedContact ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms D) s) :
    EscapesWithReflectingTips ms (afterHit ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms D) s) := by
  let t := x-p*Z
  let u := (Z-y)/t
  let ray : Ray := ⟨(x,y),(-1,u)⟩
  have tPos : 0<t := west_aim_den_pos pNeg above insideLeft
  have uPos : 0<u := div_pos (sub_pos.mpr above) tPos
  have riseTime : t*u=Z-y := by rw [mul_comm]; exact div_mul_cancel₀ _ tPos.ne'
  have time : t*(1+p*u)=x-p*y := by
    have hv : t=x-p*Z := rfl
    nlinarith only [hv,congrArg (fun a : ℝ => p*a) riseTime]
  have rate : 0<1+p*u := pos_of_mul_pos_right (time ▸ sub_pos.mpr insideLeft) tPos.le
  have order := pNeg.trans qPos
  have outside : xAtHeight ray K<p*K :=
    west_aim_crosses_upper_outside pNeg above insideLeft aimBelow
  have across : xAtHeight ray K<q*K :=
    outside.trans (mul_lt_mul_of_pos_right order (hPos.trans levels))
  have clock := ((horizontal_contact_exact far).mp hit).2.1
  have location : advance ray.origin ray.direction s=(xAtHeight ray K,K) := by
    apply Prod.ext
    · change ray.origin.1+s*ray.direction.1=xAtHeight ray K
      rw [clock]
      rfl
    · exact level_at_closed_point far hit.2.1
  have bounce : afterHit ray (ms D) s=(⟨(xAtHeight ray K,K),(-1,-u)⟩ : Ray) := by
    change (⟨advance ray.origin ray.direction s,reflected (ms D) (-1,u)⟩ : Ray)=_
    rw [location,reflected_base far]
  have swapped : ∀ i, i=Q ∨ i=P ∨ i=C ∨ i=D := by
    intro i
    rcases complete i with eq | eq | eq | eq
    · exact .inr (.inl eq)
    · exact .inl eq
    · exact .inr (.inr (.inl eq))
    · exact .inr (.inr (.inr eq))
  change EscapesWithReflectingTips ms (afterHit ray (ms D) s)
  rw [bounce]
  apply ObtusePerpendicularApexEscape.outward_ray_escapes (mul_pos_of_neg_of_neg pNeg (sub_neg.mpr order))
    right left near far swapped hPos levels (by simp)
  · exact mul_nonneg_of_nonpos_of_nonpos pNeg.le (sub_nonpos.mpr outside.le)
  · exact mul_nonneg_of_nonpos_of_nonpos pNeg.le (sub_nonpos.mpr across.le)
  · change p*p*|-u|≤p*(-1)
    rw [abs_neg,abs_of_pos uPos]
    nlinarith only [mul_neg_of_neg_of_pos pNeg rate]

/-- The lower-corner approach still escapes if the far cap overhangs
the left support. A direct far hit then points into the exterior
escape cone. If the cap covers the corner, the nearby aims miss
the tilted mirror by disjointness. -/
theorem west_aims_below_far_corner_escape_any_upper_span {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (disjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (nearEdge : lowerCrossingOfSupportAim p H K x y≤min (ms C).startPoint.1 (ms C).endPoint.1) :
    ∃ ε>0, ∀ Z, K-ε<Z → Z<K →
      EscapesWithReflectingTips ms ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ := by
  by_cases farEdge : p*K≤min (ms D).startPoint.1 (ms D).endPoint.1
  · exact west_aims_below_far_corner_escape ms P Q C D pNeg qPos wide positive below levels
      insideLeft insideRight complete left right near far disjoint nearEdge farEdge
  have leftEdge := lt_of_not_ge farEdge
  obtain ⟨ε,pos,εMax,reflects⟩ : ∃ ε>0, ε≤K-H ∧ ∀ Z, K-ε<Z → Z<K →
      (p*Z,Z)∈(ms P).closedSegment →
      max (ms D).startPoint.1 (ms D).endPoint.1<westCornerLanding p Z K x y := by
    by_cases overhang : max (ms D).startPoint.1 (ms D).endPoint.1<p*K
    · refine ⟨K-H,sub_pos.mpr levels,le_rfl,?_⟩
      intro Z close bound _
      have h : y<Z := by linarith only [below,close]
      exact overhang.trans (west_landing_inside pNeg insideLeft h bound)
    · have corner : (p*K,K)∈(ms D).closedSegment :=
        (ObtuseCornerReduction.horizontal_closed far _).mpr ⟨leftEdge.le,le_of_not_gt overhang⟩
      have absent : (p*K,K)∉(ms P).closedSegment :=
        fun hit => Set.disjoint_left.mp disjoint hit corner
      obtain ⟨r,rPos,miss⟩ := tilt_misses_below_absent_corner left absent
      let ε := min (K-H) r
      have εR : ε≤r := min_le_right _ _
      refine ⟨ε,lt_min (sub_pos.mpr levels) rPos,min_le_left _ _,?_⟩
      intro Z close bound hit
      exact (miss Z (by linarith only [close,εR]) bound hit).elim
  refine ⟨ε,pos,?_⟩
  intro Z close bound
  have h : H<Z := by linarith only [close,εMax]
  have noNear : ∀ t, ¬ClosedContact ⟨(x,y),(-1,(Z-y)/(x-p*Z))⟩ (ms C) t := by
    apply (horizontal_miss_iff near).mp
    refine .inr (.inr (.inl ?_))
    rw [west_aim_lower_crossing pNeg (below.trans h) insideLeft]
    exact (west_lower_crossing_increases insideLeft below h bound).trans_le nearEdge
  apply west_aim_escapes_of_far_bounce ms P Q C D pNeg qPos wide positive below
    insideLeft insideRight complete left right near far h.le bound noNear
  · intro s hit
    exact west_far_bounce_escapes_outside ms P Q C D pNeg qPos (positive.trans below)
      (below.trans h) bound levels insideLeft complete left right near far hit
  · intro hit
    exact .inr (reflects Z close bound hit)

private theorem flip_lower_crossing (q H Z x y : ℝ) :
    lowerCrossingOfSupportAim (-q) H Z (-x) y = -lowerCrossingOfSupportAim q H Z x y := by
  unfold lowerCrossingOfSupportAim
  rw [show -x-(-q)*y= -(x-q*y) by ring,mul_neg,neg_div]
  ring

/-- The mirrored approach also permits the far mirror to end
at or beyond the right support. -/
theorem east_aims_below_far_corner_escape_any_upper_span {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (disjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearEdge : max (ms C).startPoint.1 (ms C).endPoint.1≤lowerCrossingOfSupportAim q H K x y) :
    ∃ ε>0, ∀ Z, K-ε<Z → Z<K →
      EscapesWithReflectingTips ms ⟨(x,y),(1,(Z-y)/(q*Z-x))⟩ := by
  let frame := ObtuseCornerReduction.flip
  let mirrors : Fin n → Mirror := fun i => frame.mirror (ms i)
  have swapped : ∀ i, i=Q ∨ i=P ∨ i=C ∨ i=D := by
    intro i
    rcases complete i with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have endpoint (i : Fin n) : min (mirrors i).startPoint.1 (mirrors i).endPoint.1 =
      -max (ms i).startPoint.1 (ms i).endPoint.1 := by
    change min (ObtuseCornerReduction.flip.point (ms i).startPoint).1
      (ObtuseCornerReduction.flip.point (ms i).endPoint).1=_
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
    exact min_neg_neg _ _
  have lower : lowerCrossingOfSupportAim (-q) H K (-x) y≤
      min (mirrors C).startPoint.1 (mirrors C).endPoint.1 := by
    rw [flip_lower_crossing,endpoint C]
    exact neg_le_neg nearEdge
  obtain ⟨ε,pos,escaped⟩ := west_aims_below_far_corner_escape_any_upper_span mirrors Q P C D
    (neg_neg_of_pos qPos) (neg_pos.mpr pNeg)
    (show 1+(-q)*(-p)≤0 by nlinarith only [wide]) positive below levels
    (show (-q)*y< -x by nlinarith only [insideRight])
    (show -x<(-p)*y by nlinarith only [insideLeft])
    swapped (ObtuseCornerReduction.flip_line right) (ObtuseCornerReduction.flip_line left)
    (ObtuseCornerReduction.flip_base near) (ObtuseCornerReduction.flip_base far)
    ((MirrorFrame.map_disjoint frame (ms Q) (ms D)).mpr disjoint) lower
  refine ⟨ε,pos,?_⟩
  intro Z close bound
  apply (MirrorTipFrame.map_tip_escape_iff frame ms ⟨(x,y),(1,(Z-y)/(q*Z-x))⟩).mp
  change EscapesWithReflectingTips mirrors
    ⟨ObtuseCornerReduction.flip.point (x,y),
      ObtuseCornerReduction.flip.vector (1,(Z-y)/(q*Z-x))⟩
  rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector]
  have h := escaped Z close bound
  rw [show -x-(-q)*Z=q*Z-x by ring] at h
  exact h

theorem east_aims_below_far_corner_escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (disjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearEdge : max (ms C).startPoint.1 (ms C).endPoint.1≤lowerCrossingOfSupportAim q H K x y)
    (_farEdge : max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) :
    ∃ ε>0, ∀ Z, K-ε<Z → Z<K →
      EscapesWithReflectingTips ms ⟨(x,y),(1,(Z-y)/(q*Z-x))⟩ := by
  exact east_aims_below_far_corner_escape_any_upper_span ms P Q C D pNeg qPos wide
    positive below levels insideLeft insideRight complete left right near far disjoint nearEdge

theorem gap_between_far_aims_at_lower_level {p q H K x y : ℝ} (below : y<K) :
    lowerCrossingOfSupportAim q H K x y-lowerCrossingOfSupportAim p H K x y =
      (q-p)*K*(H-y)/(K-y) := by
  unfold lowerCrossingOfSupportAim
  field_simp [(sub_pos.mpr below).ne']
  ring

/-- If the upper mirror stays within the tilted supports, a lower mirror
no wider than the full far-corner projection cannot trap this source.
Both width equality and an upper endpoint on a support are allowed. -/
theorem escape_of_short_lower_span_under_far_corners {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (farLeft : p*K≤min (ms D).startPoint.1 (ms D).endPoint.1)
    (farRight : max (ms D).startPoint.1 (ms D).endPoint.1≤q*K)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1 -
      min (ms C).startPoint.1 (ms C).endPoint.1≤(q-p)*K*(H-y)/(K-y)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases edge : lowerCrossingOfSupportAim p H K x y≤min (ms C).startPoint.1 (ms C).endPoint.1
  · obtain ⟨ε,εPos,escape⟩ := west_aims_below_far_corner_escape ms P Q C D pNeg qPos wide
      positive below levels insideLeft insideRight complete left right near far leftDisjoint edge farLeft
    let Z := K-ε/2
    exact ⟨(-1,(Z-y)/(x-p*Z)),by simp,escape Z
      (by dsimp [Z]; linarith only [εPos]) (by dsimp [Z]; linarith only [εPos])⟩
  · have gap := gap_between_far_aims_at_lower_level (p:=p) (q:=q) (H:=H) (x:=x) (below.trans levels)
    have other : max (ms C).startPoint.1 (ms C).endPoint.1≤lowerCrossingOfSupportAim q H K x y := by
      linarith only [nearWidth,gap,lt_of_not_ge edge]
    obtain ⟨ε,εPos,escape⟩ := east_aims_below_far_corner_escape ms P Q C D pNeg qPos wide
      positive below levels insideLeft insideRight complete left right near far rightDisjoint other farRight
    let Z := K-ε/2
    exact ⟨(1,(Z-y)/(q*Z-x)),by simp,escape Z
      (by dsimp [Z]; linarith only [εPos]) (by dsimp [Z]; linarith only [εPos])⟩

/-- With slopes -2 and 2 and levels 2 and 3, the upper mirror may span
the entire width from -6 to 6. Every interior source through height 1
escapes if the lower mirror has width at most 6. -/
theorem escape_up_to_height_one_under_full_far_span {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) 2 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (farLeft : (-6:ℝ)≤min (ms D).startPoint.1 (ms D).endPoint.1)
    (farRight : max (ms D).startPoint.1 (ms D).endPoint.1≤6)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1 -
      min (ms C).startPoint.1 (ms C).endPoint.1≤6) :
    ∀ x y : ℝ, 0<y → y≤1 → (-2)*y<x → x<2*y →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  intro x y positive height insideLeft insideRight
  have width : (6:ℝ)≤(2-(-2))*3*(2-y)/(3-y) := by
    apply (le_div_iff₀ (show 0<3-y by linarith only [height])).mpr
    linarith only [height]
  exact escape_of_short_lower_span_under_far_corners ms P Q C D
    (by norm_num) (by norm_num) (by norm_num) positive (by linarith only [height]) (by norm_num)
    insideLeft insideRight complete left right near far leftDisjoint rightDisjoint
    (by linarith only [farLeft]) (by linarith only [farRight]) (nearWidth.trans width)

/-- Complete trapping forces the lower mirror to cover both extreme
far-corner projections strictly, including when the upper span overhangs. -/
theorem trapped_lower_span_strictly_covers_far_projections_any_upper_span {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    min (ms C).startPoint.1 (ms C).endPoint.1<lowerCrossingOfSupportAim p H K x y ∧
      lowerCrossingOfSupportAim q H K x y<max (ms C).startPoint.1 (ms C).endPoint.1 := by
  constructor
  · by_contra! edge
    obtain ⟨ε,εPos,escape⟩ := west_aims_below_far_corner_escape_any_upper_span ms P Q C D pNeg qPos wide
      positive below levels insideLeft insideRight complete left right near far leftDisjoint edge
    let Z := K-ε/2
    exact trapped ⟨(-1,(Z-y)/(x-p*Z)),by simp,escape Z
      (by dsimp [Z]; linarith only [εPos]) (by dsimp [Z]; linarith only [εPos])⟩
  · by_contra! edge
    obtain ⟨ε,εPos,escape⟩ := east_aims_below_far_corner_escape_any_upper_span ms P Q C D pNeg qPos wide
      positive below levels insideLeft insideRight complete left right near far rightDisjoint edge
    let Z := K-ε/2
    exact trapped ⟨(1,(Z-y)/(q*Z-x)),by simp,escape Z
      (by dsimp [Z]; linarith only [εPos]) (by dsimp [Z]; linarith only [εPos])⟩

theorem trapped_lower_span_strictly_covers_far_projections {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (_farLeft : p*K≤min (ms D).startPoint.1 (ms D).endPoint.1)
    (_farRight : max (ms D).startPoint.1 (ms D).endPoint.1≤q*K)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    min (ms C).startPoint.1 (ms C).endPoint.1<lowerCrossingOfSupportAim p H K x y ∧
      lowerCrossingOfSupportAim q H K x y<max (ms C).startPoint.1 (ms C).endPoint.1 := by
  exact trapped_lower_span_strictly_covers_far_projections_any_upper_span ms P Q C D pNeg qPos wide
    positive below levels insideLeft insideRight complete left right near far leftDisjoint rightDisjoint trapped

/-- For arbitrary upper spans, trapping requires the lower mirror to
be wider than the projection interval of the two upper corners. -/
theorem escape_of_short_lower_span_any_upper_span {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1 -
      min (ms C).startPoint.1 (ms C).endPoint.1≤(q-p)*K*(H-y)/(K-y)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  obtain ⟨a,b⟩ := trapped_lower_span_strictly_covers_far_projections_any_upper_span ms P Q C D
    pNeg qPos wide positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped
  have gap := gap_between_far_aims_at_lower_level (p:=p) (q:=q) (H:=H) (x:=x) (below.trans levels)
  linarith only [a,b,gap,nearWidth]

#print axioms west_aims_below_far_corner_escape_any_upper_span
#print axioms east_aims_below_far_corner_escape_any_upper_span
#print axioms trapped_lower_span_strictly_covers_far_projections_any_upper_span
#print axioms escape_of_short_lower_span_any_upper_span
#print axioms trapped_lower_span_strictly_covers_far_projections
#print axioms east_aims_below_far_corner_escape
#print axioms escape_of_short_lower_span_under_far_corners
#print axioms escape_up_to_height_one_under_full_far_span
#print axioms west_aims_below_far_corner_escape
#print axioms cap_clearance_iff_exists_offset
#print axioms east_escape_slopes_of_cap_insets
#print axioms escape_slopes_for_wider_symmetric_caps
#print axioms west_escape_slopes_of_cap_insets
#print axioms west_aim_lower_crossing
#print axioms west_corner_landing_strict_decrease
#print axioms west_higher_aims_escape_of_landing_le
#print axioms east_higher_aims_escape_of_landing_ge
#print axioms escape_interval_of_corner_gap_le
#print axioms west_higher_aims_give_slope_interval
#print axioms escape_slopes_of_corner_gap_le
#print axioms west_landing_lt_uniform_bound
#print axioms west_corner_escape_of_landing
#print axioms east_corner_escape_of_landing
#print axioms west_corner_escape
#print axioms east_corner_escape
#print axioms escape_of_exact_corner_gap
#print axioms escape_of_short_far_span
#print axioms corner_gap_at_or_below_height
#print axioms escape_at_or_below_height_of_far_width
#print axioms escape_up_to_height_one_for_symmetric_wider_span

end OMA.S_mo_286155.ObtuseCornerLaunchEscape
