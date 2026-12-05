import ObtusePairedPressureCover

namespace OMA.S_mo_286155.ObtuseOutwardTipCone

open TrapezoidBase MirrorInteriorLeg MirrorTipConventions MirrorEndpointEvents ObtuseDirectTipAim
open ObtuseWedgePhase ObtuseRightTipCandidates AdaptiveApex
open ReflectingCornerEscapeFan
open ObtuseApexAllSpans (swap reindex_escape)

private theorem upward_escape_of_clearance {n : ℕ} (ms : Fin n → Mirror) (D : Fin n)
    {x H K u : ℝ} (far : base (ms D) K)
    (onlyFar : ∀ i t, ClosedContact ⟨(x,H),(u,1)⟩ (ms i) t → i=D)
    (clearDown : (x+(K-H)*u,K)∈(ms D).closedSegment →
      ∀ i b, ¬ClosedContact ⟨(x+(K-H)*u,K),(u,-1)⟩ (ms i) b) :
    EscapesWithReflectingTips ms ⟨(x,H),(u,1)⟩ := by
  let launch : Ray := ⟨(x,H),(u,1)⟩
  by_cases hitsFar : ∃ t, ClosedContact launch (ms D) t
  · obtain ⟨t,hit⟩ := hitsFar
    have level := level_at_closed_point far hit.2.1
    change H+t*1=K at level
    have time : t=K-H := by linarith only [level]
    have first : ClosedFirst ms launch D t := by
      refine ⟨hit,?_⟩
      intro i b earlier other
      obtain rfl := onlyFar i b other
      exact earlier.ne (closed_contact_time_unique other hit)
    apply ObtuseDirectTipEscape.reflect_and_escape first
    let A := x+(K-H)*u
    have position : advance launch.origin launch.direction t=(A,K) := by
      apply Prod.ext
      · change x+t*u=x+(K-H)*u
        rw [time]
      · exact level
    have landed : (A,K)∈(ms D).closedSegment := position ▸ hit.2.1
    have outgoing : afterHit launch (ms D) t=⟨(A,K),(u,-1)⟩ := by
      unfold afterHit
      change (⟨advance launch.origin launch.direction t,reflected (ms D) (u,1)⟩ : Ray)=_
      rw [position,reflected_base far]
    rw [outgoing]
    exact ⟨[],_,.nil _,by simp,clearDown landed⟩
  · exact ⟨[],launch,.nil _,by simp [launch],fun i t hit =>
      hitsFar ⟨t,onlyFar i t hit ▸ hit⟩⟩

/-- The part of either tilt above the lower level is behind the
outward launch. The upper mirror either misses the ray or sends it
down beyond the outermost tilted point before it can reach a tilt. -/
theorem outward_upward_escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {x H K M X s u : ℝ} (levels : H<K)
    (outward : 0<s*u)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (near : base (ms C) H) (far : base (ms D) K)
    (tip : ∀ z∈(ms C).closedSegment, s*z.1≤s*x)
    (tilts : ∀ i, (i=P ∨ i=Q) → ∀ z∈(ms i).closedSegment,
      z.2≤M ∧ s*z.1≤X ∧ (H<z.2 → s*z.1≤s*x))
    (reboundClear : (x+(K-H)*u,K)∈(ms D).closedSegment →
      X<s*x+((K-H)+(K-M))*(s*u)) :
    EscapesWithReflectingTips ms ⟨(x,H),(u,1)⟩ := by
  let launch : Ray := ⟨(x,H),(u,1)⟩
  have onlyFar (i : Fin n) (t : ℝ) (hit : ClosedContact launch (ms i) t) : i=D := by
    let z := advance launch.origin launch.direction t
    have yAbove : H<z.2 := by
      change H<H+t*1
      linarith only [hit.1]
    have beyond : s*x<s*z.1 := by
      change s*x<s*(x+t*u)
      nlinarith only [mul_pos hit.1 outward]
    rcases complete i with atP | atQ | atC | atD
    · exact (beyond.not_ge (tilts i (.inl atP) z hit.2.1 |>.2.2 yAbove)).elim
    · exact (beyond.not_ge (tilts i (.inr atQ) z hit.2.1 |>.2.2 yAbove)).elim
    · have height := level_at_closed_point (atC.symm ▸ near) hit.2.1
      exact (yAbove.ne height.symm).elim
    · exact atD
  apply upward_escape_of_clearance ms D far onlyFar
  intro landed
  let A := x+(K-H)*u
  have clear := reboundClear landed
  intro i b contact
  let z := advance (A,K) (u,-1) b
  have under : z.2<K := by
    change K+b*(-1)<K
    linarith only [contact.1]
  have moves : s*x<s*z.1 := by
    change s*x<s*(x+(K-H)*u+b*u)
    nlinarith only [mul_pos (sub_pos.mpr levels) outward,mul_pos contact.1 outward]
  have beyondTilt (name : i=P ∨ i=Q) : s*z.1≤X := (tilts i name z contact.2.1).2.1
  have afterTilt (name : i=P ∨ i=Q) : X<s*z.1 := by
    have height := (tilts i name z contact.2.1).1
    change K+b*(-1)≤M at height
    have atTime : K-M≤b := by linarith only [height]
    have slide := mul_le_mul_of_nonneg_right atTime outward.le
    change X<s*(x+(K-H)*u+b*u)
    nlinarith only [slide,clear]
  rcases complete i with atP | atQ | atC | atD
  · exact (afterTilt (.inl atP)).not_ge (beyondTilt (.inl atP))
  · exact (afterTilt (.inr atQ)).not_ge (beyondTilt (.inr atQ))
  · exact moves.not_ge (tip z (atC ▸ contact.2.1))
  · exact under.ne (level_at_closed_point (atD.symm ▸ far) contact.2.1)

/-- Any nonescaping outward launch must hit the upper segment and
have insufficient horizontal drift to clear the tilted segments. -/
theorem nonescaping_outward_upward_bounds {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {x H K M X s u : ℝ} (levels : H<K) (outward : 0<s*u)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (near : base (ms C) H) (far : base (ms D) K)
    (tip : ∀ z∈(ms C).closedSegment, s*z.1≤s*x)
    (tilts : ∀ i, (i=P ∨ i=Q) → ∀ z∈(ms i).closedSegment,
      z.2≤M ∧ s*z.1≤X ∧ (H<z.2 → s*z.1≤s*x))
    (trapped : ¬EscapesWithReflectingTips ms ⟨(x,H),(u,1)⟩) :
    (x+(K-H)*u,K)∈(ms D).closedSegment ∧ s*x+((K-H)+(K-M))*(s*u)≤X := by
  have necessary : ¬((x+(K-H)*u,K)∈(ms D).closedSegment →
      X<s*x+((K-H)+(K-M))*(s*u)) :=
    fun clear => trapped (outward_upward_escape ms P Q C D levels outward complete
      near far tip tilts clear)
  exact ⟨by by_contra absent; exact necessary (fun contact => (absent contact).elim),
    by by_contra! exceeds; exact necessary (fun _ => exceeds)⟩

/-- A whole outward half-chart escapes when each upper landing gives
enough horizontal drift on its descending leg. The hypothesis is an
affine inequality in the upper landing coordinate. -/
theorem outward_upward_fan_of_upper_extent {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {x H K M X s : ℝ} (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (near : base (ms C) H) (far : base (ms D) K)
    (tip : ∀ z∈(ms C).closedSegment, s*z.1≤s*x)
    (tilts : ∀ i, (i=P ∨ i=Q) → ∀ z∈(ms i).closedSegment,
      z.2≤M ∧ s*z.1≤X ∧ (H<z.2 → s*z.1≤s*x))
    (extent : ∀ z∈(ms D).closedSegment,
      (K-H)*X < (K-H)*(s*z.1)+(K-M)*(s*z.1-s*x)) :
    ∀ u, 0<s*u → EscapesWithReflectingTips ms ⟨(x,H),(u,1)⟩ := by
  intro u outward
  apply outward_upward_escape ms P Q C D levels outward complete near far tip tilts
  intro hit
  have extentAt := extent _ hit
  change (K-H)*X<(K-H)*(s*(x+(K-H)*u))+
    (K-M)*(s*(x+(K-H)*u)-s*x) at extentAt
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr levels.le)
  calc
    (K-H)*X < (K-H)*(s*(x+(K-H)*u))+(K-M)*(s*(x+(K-H)*u)-s*x) := extentAt
    _ = (K-H)*(s*x+((K-H)+(K-M))*(s*u)) := by ring

private theorem escape_via_lower_gap {ms : Fin 4 → Mirror}
    {p q H K x y u : ℝ} (geo : Layout ms p q H K) (pNeg : p<0)
    (below : y<H) (west : p*y<x) (east : x<q*y)
    (eastward : 0<u)
    (outsideNear : max (ms 2).startPoint.1 (ms 2).endPoint.1<x+(H-y)*u)
    (topRight : x+(H-y)*u<q*H)
    (tail : EscapesWithReflectingTips ms ⟨(x+(H-y)*u,H),(u,1)⟩) :
    EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩ := by
  let T := H-y
  let z := x+T*u
  have positive : 0<T := sub_pos.mpr below
  have topLeft : p*H<z := (mul_lt_mul_of_neg_left below pNeg).trans
    (west.trans (lt_add_of_pos_right x (mul_pos positive eastward)))
  let r : Ray := ⟨(x,y),(u,1)⟩
  have cut : advance r.origin r.direction T=(z,H) := by
    apply Prod.ext
    · rfl
    · dsimp [r,advance,T]
      ring
  apply ReflectingCornerAims.prepend_clear (r := r) (T := T) positive.le
  · intro i t early hit
    let a := t/T
    have aLo : 0≤a := div_nonneg hit.1.le positive.le
    have aHi : a≤1 := (div_le_one positive).mpr early
    let point := advance r.origin r.direction t
    have tEq : a*T=t := div_mul_cancel₀ _ positive.ne'
    have mixX : point.1=(1-a)*x+a*z := by
      change x+t*u=(1-a)*x+a*(x+T*u)
      rw [←tEq]
      ring
    have mixY : point.2=(1-a)*y+a*H := by
      change y+t*1=(1-a)*y+a*H
      rw [←tEq]
      dsimp [T]
      ring
    have leftOfRight : point.1<q*point.2 := by
      have sourceGap := sub_pos.mpr east
      have topGap := sub_pos.mpr topRight
      have gap : 0<(1-a)*(q*y-x)+a*(q*H-z) := by
        rcases eq_or_lt_of_le aLo with zero | positiveA
        · simpa only [←zero,sub_zero,one_mul,zero_mul,add_zero] using sourceGap
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr aHi) sourceGap.le)
            (mul_pos positiveA topGap)
      rw [mixX,mixY]
      nlinarith only [gap]
    have rightOfLeft : p*point.2<point.1 := by
      have sourceGap := sub_pos.mpr west
      have topGap := sub_pos.mpr topLeft
      have gap : 0<(1-a)*(x-p*y)+a*(z-p*H) := by
        rcases eq_or_lt_of_le aLo with zero | positiveA
        · simpa only [←zero,sub_zero,one_mul,zero_mul,add_zero] using sourceGap
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr aHi) sourceGap.le)
            (mul_pos positiveA topGap)
      rw [mixX,mixY]
      nlinarith only [gap]
    rcases index_values i with rfl | rfl | rfl | rfl
    · have onLeft := side_at_closed_point geo.left hit.2.1
      exact rightOfLeft.ne (sub_eq_zero.mp onLeft).symm
    · have onRight := side_at_closed_point geo.right hit.2.1
      exact leftOfRight.ne (sub_eq_zero.mp onRight)
    · have level := level_at_closed_point geo.near hit.2.1
      change y+t*1=H at level
      have tNear : t=T := by dsimp [T]; linarith only [level]
      have member := hit.2.1
      rw [tNear,cut] at member
      have inside := (ObtuseCornerReduction.horizontal_closed geo.near z).mp member
      exact outsideNear.not_ge inside.2
    · have level := level_at_closed_point geo.far hit.2.1
      change y+t*1=K at level
      dsimp [T] at early
      linarith only [early,level,geo.heights]
  · rwa [cut]

/-- From any source inside the wedge below the lower level, aim
through its right gap. An outward upper mirror sends the ray down
beyond both tilted segments. This gives a whole open launch interval. -/
theorem escape_interval_of_far_beyond_tilts {ms : Fin 4 → Mirror}
    {p q H K X x y : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (below : y<H) (west : p*y<x) (east : x<q*y)
    (rightGap : max (ms 2).startPoint.1 (ms 2).endPoint.1 < q*H)
    (tiltedExtent : ∀ i, (i=0 ∨ i=1) → ∀ z∈(ms i).closedSegment, z.2≤H ∧ z.1≤X)
    (farBeyond : ∀ z∈(ms 3).closedSegment, X<z.1) :
    ∃ lo hi : ℝ, lo<hi ∧
      ∀ u, lo<u → u<hi → EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩ := by
  let T := H-y
  let W := max (ms 2).startPoint.1 (ms 2).endPoint.1
  have positive : 0<T := sub_pos.mpr below
  have sourceRight : x<q*H := east.trans (mul_lt_mul_of_pos_left below qPos)
  let lo := (max x W-x)/T
  let hi := (q*H-x)/T
  have width : lo<hi := div_lt_div_of_pos_right
    (sub_lt_sub_right (max_lt sourceRight rightGap) x) positive
  refine ⟨lo,hi,width,?_⟩
  intro u lower upper
  let z := x+T*u
  have beyond : max x W<z := by
    have inequality := (div_lt_iff₀ positive).mp lower
    change max x W-x<u*T at inequality
    nlinarith only [inequality]
  have topRight : z<q*H := by
    have inequality := (lt_div_iff₀ positive).mp upper
    change u*T<q*H-x at inequality
    nlinarith only [inequality]
  have eastward : 0<u := by
    have drift : 0<T*u := by
      have gain := (le_max_left x W).trans_lt beyond
      change x<x+T*u at gain
      linarith only [gain]
    exact pos_of_mul_pos_right drift positive.le
  apply escape_via_lower_gap geo pNeg below west east eastward
    ((le_max_right x W).trans_lt beyond) topRight
  apply outward_upward_escape ms 0 1 2 3 (M := H) (X := X) (s := 1) geo.heights
    (by simpa using eastward) index_values geo.near geo.far
  · intro point onNear
    have level := level_at_closed_point geo.near onNear
    have position : point=(point.1,H) := Prod.ext rfl level
    rw [position] at onNear
    have within := (ObtuseCornerReduction.horizontal_closed geo.near point.1).mp onNear
    simpa only [one_mul] using within.2.trans ((le_max_right x W).trans_lt beyond).le
  · intro i name point onTilt
    obtain ⟨height,abscissa⟩ := tiltedExtent i name point onTilt
    exact ⟨height,by simpa using abscissa,fun higher => (higher.not_ge height).elim⟩
  · intro hitFar
    have farther := farBeyond _ hitFar
    simp only [one_mul] at *
    have positiveDrift := mul_pos (sub_pos.mpr geo.heights) eastward
    linarith only [farther,positiveDrift]

/-- When the tilted segments end at or below the lower horizontal
support, a sufficiently rightward launch can clear the right gap.
Any upper rebound then stays to the right of both tilted supports.
The upper segment may have any width or horizontal position. -/
theorem escape_interval_of_low_tilts {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (steeper : -p≤q)
    (below : y<H) (west : p*y<x) (east : x<q*y)
    (rightGap : max (ms 2).startPoint.1 (ms 2).endPoint.1<q*H)
    (tops : ∀ i, (i=0 ∨ i=1) → ∀ z∈(ms i).closedSegment, z.2≤H) :
    ∃ lo hi : ℝ, lo<hi ∧
      ∀ u, lo<u → u<hi → EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩ := by
  let T := H-y
  let d := K-H
  let W := max (ms 2).startPoint.1 (ms 2).endPoint.1
  let reach := q*H-x
  have positiveT : 0<T := sub_pos.mpr below
  have positiveD : 0<d := sub_pos.mpr geo.heights
  have positiveReach : 0<reach := sub_pos.mpr (east.trans (mul_lt_mul_of_pos_left below qPos))
  have roundTrip : 0<T+2*d := by linarith only [positiveT,positiveD]
  let lo := max (-p) (max ((W-x)/T) (reach/(T+2*d)))
  let hi := reach/T
  have nearWidth : (W-x)/T<hi :=
    div_lt_div_of_pos_right (sub_lt_sub_right rightGap x) positiveT
  have driftWidth : reach/(T+2*d)<hi :=
    div_lt_div_of_pos_left positiveReach positiveT (by linarith only [positiveD])
  have tiltWidth : -p<hi := by
    apply steeper.trans_lt
    apply (lt_div_iff₀ positiveT).mpr
    dsimp [T,reach]
    nlinarith only [east]
  refine ⟨lo,hi,max_lt tiltWidth (max_lt nearWidth driftWidth),?_⟩
  intro u lower upper
  have large : -p<u := (le_max_left _ _).trans_lt lower
  have moves : 0<u := (neg_pos.mpr pNeg).trans large
  have pastGap : W<x+T*u := by
    have bound : (W-x)/T<u := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt lower
    have path := (div_lt_iff₀ positiveT).mp bound
    linarith only [path]
  have staysInside : x+T*u<q*H := by
    have path := (lt_div_iff₀ positiveT).mp upper
    change u*T<q*H-x at path
    linarith only [path]
  have farRight : q*H<x+(T+2*d)*u := by
    have bound : reach/(T+2*d)<u := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt lower
    have path := (div_lt_iff₀ roundTrip).mp bound
    change q*H-x<u*(T+2*d) at path
    linarith only [path]
  have leftRight : p*H<x+(T+2*d)*u := by
    have atSource := (mul_lt_mul_of_neg_left below pNeg).trans west
    have gain := mul_pos roundTrip moves
    linarith only [atSource,gain]
  apply escape_via_lower_gap geo pNeg below west east moves pastGap staysInside
  let z := x+T*u
  change EscapesWithReflectingTips ms ⟨(z,H),(u,1)⟩
  apply upward_escape_of_clearance ms 3 geo.far
  · intro i t contact
    have above : H<(advance (z,H) (u,1) t).2 := by
      change H<H+t*1
      linarith only [contact.1]
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact (above.not_ge (tops 0 (.inl rfl) _ contact.2.1)).elim
    · exact (above.not_ge (tops 1 (.inr rfl) _ contact.2.1)).elim
    · exact (above.ne (level_at_closed_point geo.near contact.2.1).symm).elim
    · rfl
  · intro _ i t contact
    let point := advance (z+(K-H)*u,K) (u,-1) t
    have afterH (h : point.2≤H) : d≤t := by
      change K+t*(-1)≤H at h
      dsimp [d]
      linarith only [h]
    have horizontal (h : point.2≤H) : q*H<point.1 := by
      have extra := mul_le_mul_of_nonneg_right (afterH h) moves.le
      change q*H<x+T*u+d*u+t*u
      linarith only [extra,farRight]
    rcases index_values i with rfl | rfl | rfl | rfl
    · have height := tops 0 (.inl rfl) point contact.2.1
      have leftBound := mul_nonneg (sub_nonneg.mpr (afterH height))
        (show 0≤u+p by linarith only [large])
      have outside : p*point.2<point.1 := by
        change p*(K+t*(-1))<x+T*u+d*u+t*u
        dsimp [d] at *
        nlinarith only [leftRight,leftBound]
      exact outside.ne (sub_eq_zero.mp (side_at_closed_point geo.left contact.2.1)).symm
    · have height := tops 1 (.inr rfl) point contact.2.1
      have rayRight := (mul_le_mul_of_nonneg_left height qPos.le).trans_lt (horizontal height)
      exact rayRight.ne (sub_eq_zero.mp (side_at_closed_point geo.right contact.2.1)).symm
    · have height := level_at_closed_point geo.near contact.2.1
      have abscissa : point=(point.1,H) := Prod.ext rfl height
      have member := contact.2.1
      change point∈(ms 2).closedSegment at member
      rw [abscissa] at member
      have inside := (ObtuseCornerReduction.horizontal_closed geo.near point.1).mp member
      exact (horizontal height.le).not_ge (inside.2.trans rightGap.le)
    · have height := level_at_closed_point geo.far contact.2.1
      change K+t*(-1)=K at height
      linarith only [height,contact.1]

/-- With both tilted mirrors at or below the lower support and a
gap at each end of the lower mirror, the steeper side supplies an
escape interval for every interior source below that level. -/
theorem escape_interval_of_low_tilts_and_both_gaps {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (below : y<H) (west : p*y<x) (east : x<q*y)
    (leftGap : p*H<min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightGap : max (ms 2).startPoint.1 (ms 2).endPoint.1<q*H)
    (tops : ∀ i, (i=0 ∨ i=1) → ∀ z∈(ms i).closedSegment, z.2≤H) :
    ∃ lo hi : ℝ, lo<hi ∧
      ∀ u, lo<u → u<hi → EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩ := by
  by_cases steeper : -p≤q
  · exact escape_interval_of_low_tilts geo pNeg qPos steeper below west east rightGap tops
  let F := ObtuseCornerReduction.flip
  let flipped (i : Fin 4) := F.mirror (ms (swap i))
  have mirrored : Layout flipped (-q) (-p) H K := flipped_layout geo
  have mirroredGap : max (flipped 2).startPoint.1 (flipped 2).endPoint.1<(-p)*H := by
    change max (F.point (ms 2).startPoint).1 (F.point (ms 2).endPoint).1<_
    simp only [F,ObtuseCornerReduction.flip_point,max_neg_neg]
    linarith only [leftGap]
  have mirroredTops (i : Fin 4) (tilted : i=0 ∨ i=1) (z : Point)
      (onMirror : z∈(flipped i).closedSegment) : z.2≤H := by
    obtain ⟨w,rfl⟩ := MirrorFrame.point_surj F z
    have belongs := (MirrorFrame.map_closedSegment F w (ms (swap i))).mp onMirror
    have original : swap i=0 ∨ swap i=1 := by
      rcases tilted with rfl | rfl
      · exact .inr rfl
      · exact .inl rfl
    simpa only [F,ObtuseCornerReduction.flip_point] using tops (swap i) original w belongs
  obtain ⟨a,b,width,escape⟩ := escape_interval_of_low_tilts mirrored (neg_neg_of_pos qPos) (neg_pos.mpr pNeg)
    (by linarith only [lt_of_not_ge steeper]) below
    (by linarith only [east] : (-q)*y < -x) (by linarith only [west] : -x < (-p)*y)
    mirroredGap mirroredTops
  refine ⟨-b,-a,neg_lt_neg width,?_⟩
  intro u low high
  have reaches := escape (-u) (by linarith only [high]) (by linarith only [low])
  have imageRay : F.ray ⟨(x,y),(u,1)⟩=⟨(-x,y),(-u,1)⟩ := by
    simp [F,MirrorFrame.Frame.ray,ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector]
  rw [←imageRay] at reaches
  apply (MirrorTipFrame.map_tip_escape_iff F ms ⟨(x,y),(u,1)⟩).mp
  exact reindex_escape reaches

/-- In the strictly separated four-mirror arrangement, no extra
gap hypothesis is needed. Without an escape fan the corner aims
force both gaps, and those gaps yield the fan. -/
theorem open_fan_of_low_tilts {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (obtuse : 1+p*q≤0) (yPos : 0<y) (below : y<H) (west : p*y<x) (east : x<q*y)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tops : ∀ i, (i=0 ∨ i=1) → ∀ z∈(ms i).closedSegment, z.2≤H) :
    EscapeFan ms (x,y) := by
  by_contra noFan
  obtain ⟨nearLeft,leftProjection,_⟩ :=
    corners_of_no_fan geo pNeg qPos yPos below obtuse west east apart noFan
  let flip := ObtuseCornerReduction.flip
  let flipped (i : Fin 4) := flip.mirror (ms (swap i))
  have noFlippedFan : ¬EscapeFan flipped (-x,y) := fun fan => noFan (unflip_fan fan)
  obtain ⟨flippedLeft,_,_⟩ :=
    corners_of_no_fan (flipped_layout geo) (neg_lt_zero.mpr qPos) (neg_pos.mpr pNeg)
      yPos below (by nlinarith only [obtuse]) (by linarith only [east])
      (by linarith only [west]) (flipped_disjoint apart) noFlippedFan
  have nearRight : (q*H,H)∈(ms 1).closedSegment := by
    apply (MirrorFrame.map_closedSegment flip _ (ms 1)).mp
    rw [ObtuseCornerReduction.flip_point]
    simpa [flipped,swap,neg_mul] using flippedLeft
  have missesLeft : (p*H,H)∉(ms 2).closedSegment :=
    Set.disjoint_left.mp (apart 0 2 (by decide)) nearLeft
  have missesRight : (q*H,H)∉(ms 2).closedSegment :=
    Set.disjoint_left.mp (apart 1 2 (by decide)) nearRight
  let t := (H-y)/(K-y)
  let X := x+t*(p*K-x)
  have den := sub_pos.mpr (below.trans geo.heights)
  have positive : 0<t := div_pos (sub_pos.mpr below) den
  have small : t<1 := (div_lt_one den).mpr (by linarith only [geo.heights])
  have time : t*(K-y)=H-y := div_mul_cancel₀ _ den.ne'
  have onLine : (X,H)∈(ms 2).closedSegment := by
    convert leftProjection using 1
    dsimp [X,t]
    ring_nf
  have lower : p*H<X := by
    have affine : X-p*H=(1-t)*(x-p*y) := by
      dsimp [X]
      nlinarith only [congrArg (fun z : ℝ => p*z) time]
    rw [←sub_pos,affine]
    exact mul_pos (sub_pos.mpr small) (sub_pos.mpr west)
  have upper : X<q*H := by
    have drops : p*K-x<0 := by
      nlinarith only [west,mul_neg_of_neg_of_pos pNeg den]
    have inward : X<x := add_lt_of_neg_right x (mul_neg_of_pos_of_neg positive drops)
    exact (inward.trans east).trans (mul_lt_mul_of_pos_left below qPos)
  obtain ⟨insideLeft,insideRight⟩ := (ObtuseCornerReduction.horizontal_closed geo.near X).mp onLine
  have leftGap : p*H<min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    by_contra! noGap
    exact missesLeft ((ObtuseCornerReduction.horizontal_closed geo.near (p*H)).mpr
      ⟨noGap,lower.le.trans insideRight⟩)
  have rightGap : max (ms 2).startPoint.1 (ms 2).endPoint.1<q*H := by
    by_contra! noGap
    exact missesRight ((ObtuseCornerReduction.horizontal_closed geo.near (q*H)).mpr
      ⟨insideLeft.trans upper.le,noGap⟩)
  obtain ⟨lo,hi,width,escape⟩ :=
    escape_interval_of_low_tilts_and_both_gaps geo pNeg qPos below west east leftGap rightGap tops
  apply noFan
  refine ⟨(lo,1),(1,0),hi-lo,sub_pos.mpr width,by simp [orientedArea],?_⟩
  intro u range
  have changeDirection : advance (lo,1) (1,0) u=(lo+u,1) := by simp [advance]
  rw [changeDirection]
  exact escape _ (lt_add_of_pos_right lo range.1) (by linarith only [range.2])

/-- This case is determined by the upper endpoint of each tilted
segment. Endpoints at the lower horizontal level are included. -/
theorem open_fan_of_low_tilt_endpoints {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (obtuse : 1+p*q≤0) (yPos : 0<y) (below : y<H) (west : p*y<x) (east : x<q*y)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (leftTop : max (ms 0).startPoint.2 (ms 0).endPoint.2≤H)
    (rightTop : max (ms 1).startPoint.2 (ms 1).endPoint.2≤H) : EscapeFan ms (x,y) := by
  apply open_fan_of_low_tilts geo pNeg qPos obtuse yPos below west east apart
  rintro i (rfl | rfl) z member
  · exact (ObtusePairedTipContinuations.closed_point_height_bounds member).2.trans leftTop
  · exact (ObtusePairedTipContinuations.closed_point_height_bounds member).2.trans rightTop

#print axioms outward_upward_escape
#print axioms nonescaping_outward_upward_bounds
#print axioms outward_upward_fan_of_upper_extent
#print axioms escape_interval_of_far_beyond_tilts
#print axioms escape_interval_of_low_tilts
#print axioms escape_interval_of_low_tilts_and_both_gaps
#print axioms open_fan_of_low_tilts
#print axioms open_fan_of_low_tilt_endpoints

end OMA.S_mo_286155.ObtuseOutwardTipCone
