import ObtuseUpperTipShadow
import MirrorForcedHorizontalLanding
import ObtuseApexDeparture

namespace OMA.S_mo_286155.ObtuseFarGapReturn

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg MirrorClearPath MirrorEndpointPerturbation AdaptiveApex
open ObtuseDirectTipAim ObtuseApexEscapeFan ObtuseNearApexEscape ReflectingCornerEscapeFan

theorem forced_next_interior {ms : Fin 4 → Mirror} {o : Point} {h v : ℝ}
    {word : List (Fin 4)} {r : Ray} {i : Fin 4}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,v)⟩ word r) (noFan : ¬EscapeFan ms o)
    (clear : ∀ j, j≠i → ∀ s, ¬ClosedContact r (ms j) s) :
    ∃ t, ClosedFirst ms r i t ∧ advance r.origin r.direction t∈(ms i).reflectingSegment := by
  obtain ⟨j,t,contact⟩ := contact_after_interior_prefix_of_no_fan axis outside disjoint path noFan
  have same : j=i := by
    by_contra different
    exact clear j different t contact
  subst j
  refine ⟨t,⟨contact,?_⟩,
    MirrorForcedHorizontalLanding.isolated_contact_is_interior axis outside disjoint path clear contact noFan⟩
  intro j s early earlier
  by_cases same : j=i
  · subst j
    exact early.ne (closed_contact_time_unique earlier contact)
  · exact clear j same s earlier

/-- An upward ray whose positive flight clears every support except
the far level must reflect in the interior of the far segment in a
layout without an escaping interval. -/
theorem far_contact_of_upward_leg_with_inward_rate_of_no_fan
    {ms : Fin 4 → Mirror} {p q H K h v : ℝ} {o : Point} {word : List (Fin 4)} {r : Ray}
    (geo : Layout ms p q H K) (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,v)⟩ word r) (noFan : ¬EscapeFan ms o)
    (startLeft : 0≤sideValue p r.origin) (startRight : sideValue q r.origin≤0)
    (up : 0<r.direction.2) (leftRate : 0<sideValue p r.direction) (rightRate : sideValue q r.direction≤0)
    (rightStrict : sideValue q r.origin<0 ∨ sideValue q r.direction<0)
    (nearClear : ∀ s, ¬ClosedContact r (ms 2) s) :
    let farPoint : Point := (r.origin.1+(K-r.origin.2)*(r.direction.1/r.direction.2),K)
    farPoint∈(ms 3).reflectingSegment ∧ 0<sideValue p farPoint ∧ sideValue q farPoint<0 ∧
      ClearPrefix ms ⟨o,(h,v)⟩ (word++[3]) ⟨farPoint,(r.direction.1,-r.direction.2)⟩ := by
  have inside (s : ℝ) (positive : 0<s) :
      0<sideValue p (advance r.origin r.direction s) ∧
        sideValue q (advance r.origin r.direction s)<0 := by
    rw [sideValue_advance,sideValue_advance]
    refine ⟨add_pos_of_nonneg_of_pos startLeft (mul_pos positive leftRate),?_⟩
    rcases rightStrict with origin | rate
    · exact add_neg_of_neg_of_nonpos origin (mul_nonpos_of_nonneg_of_nonpos positive.le rightRate)
    · exact add_neg_of_nonpos_of_neg startRight (mul_neg_of_pos_of_neg positive rate)
  have clear : ∀ j, j≠3 → ∀ s, ¬ClosedContact r (ms j) s := by
    intro j other s contact
    rcases index_values j with rfl | rfl | rfl | rfl
    · exact (inside s contact.1).1.ne' (side_at_closed_point geo.left contact.2.1)
    · exact (inside s contact.1).2.ne (side_at_closed_point geo.right contact.2.1)
    · exact nearClear s contact
    · exact other rfl
  obtain ⟨t,far,interior⟩ := forced_next_interior axis outside disjoint path noFan clear
  have level := level_at_closed_point geo.far far.1.2.1
  change r.origin.2+t*r.direction.2=K at level
  have time : t=(K-r.origin.2)/r.direction.2 := (eq_div_iff up.ne').mpr (by linarith only [level])
  let point : Point := (r.origin.1+(K-r.origin.2)*(r.direction.1/r.direction.2),K)
  have shape : advance r.origin r.direction t=point := by
    refine Prod.ext ?_ (level_at_closed_point geo.far far.1.2.1)
    change r.origin.1+t*r.direction.1=_
    rw [time]
    ring
  have velocity : reflected (ms 3) r.direction=(r.direction.1,-r.direction.2) := by
    simpa only [Prod.eta] using reflected_base geo.far r.direction.1 r.direction.2
  have afterFar : afterHit r (ms 3) t=(⟨point,(r.direction.1,-r.direction.2)⟩ : Ray) := by
    change (⟨advance r.origin r.direction t,reflected (ms 3) r.direction⟩ : Ray)=_
    rw [shape,velocity]
  have tail := extend_at_interior_contact path far interior
  rw [afterFar] at tail
  have strict := inside t far.1.1
  rw [shape] at strict interior
  exact ⟨interior,strict.1,strict.2,tail⟩

/-- An upward ray whose positive flight clears every support except
the far level must reflect in the interior of the far segment in a
layout without an escaping interval. -/
theorem far_contact_after_clear_upward_leg_of_no_fan
    {ms : Fin 4 → Mirror} {p q H K h v : ℝ} {o : Point} {word : List (Fin 4)} {r : Ray}
    (geo : Layout ms p q H K) (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,v)⟩ word r) (noFan : ¬EscapeFan ms o)
    (startLeft : 0≤sideValue p r.origin) (startRight : sideValue q r.origin<0)
    (up : 0<r.direction.2) (leftRate : 0<sideValue p r.direction) (rightRate : sideValue q r.direction≤0)
    (nearClear : ∀ s, ¬ClosedContact r (ms 2) s) :
    let farPoint : Point := (r.origin.1+(K-r.origin.2)*(r.direction.1/r.direction.2),K)
    farPoint∈(ms 3).reflectingSegment ∧ 0<sideValue p farPoint ∧ sideValue q farPoint<0 ∧
      ClearPrefix ms ⟨o,(h,v)⟩ (word++[3]) ⟨farPoint,(r.direction.1,-r.direction.2)⟩ :=
  far_contact_of_upward_leg_with_inward_rate_of_no_fan geo axis outside disjoint path noFan
    startLeft startRight.le up leftRate rightRate (Or.inl startRight) nearClear

/-- Aiming first at the left mirror and passing left of the nearer
horizontal segment forces an interior far reflection if the outgoing
slope stays between the tilted supports. -/
theorem far_contact_after_left_aim_of_no_fan
    {ms : Fin 4 → Mirror} {p q H K x y c : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (cPos : 0<c) (cBelow : c<H) (axis : p*c-x≠0)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y))
    (up : 0<(reflected (ms 0) (p*c-x,c-y)).2)
    (steering : let w := reflected (ms 0) (p*c-x,c-y); p*w.2<w.1 ∧ w.1≤q*w.2)
    (nearGap : let w := reflected (ms 0) (p*c-x,c-y)
      p*c+(H-c)*(w.1/w.2)<min (ms 2).startPoint.1 (ms 2).endPoint.1) :
    let w := reflected (ms 0) (p*c-x,c-y)
    let farPoint : Point := (p*c+(K-c)*(w.1/w.2),K)
    farPoint∈(ms 3).reflectingSegment ∧ sideValue p farPoint>0 ∧ sideValue q farPoint<0 ∧
      ClearPrefix ms ⟨(x,y),(p*c-x,c-y)⟩ [0,3] ⟨farPoint,(w.1,-w.2)⟩ := by
  let r : Ray := ⟨(x,y),(p*c-x,c-y)⟩
  let w := reflected (ms 0) r.direction
  let z : Point := (p*c,c)
  let a : Ray := ⟨z,w⟩
  obtain ⟨leftCorner,_,_⟩ := corners_of_no_fan geo pNeg qPos yPos below wide left right disjoint noFan
  have interior : z∈(ms 0).reflectingSegment :=
    tilted_reflecting_of_height_bounds geo.left ((height_range apex).1.trans_lt cPos)
      (cBelow.trans_le (height_range leftCorner).2)
  have atLeft : sideValue p z=0 := by simp [z,sideValue]
  have insideRight : sideValue q z<0 := by
    change p*c-q*c<0
    exact sub_neg.mpr (mul_lt_mul_of_pos_right (pNeg.trans qPos) cPos)
  have reaches : advance r.origin r.direction 1=z := by
    apply Prod.ext <;> dsimp [advance,r,z] <;> ring
  have transverse : sideValue p r.direction≠0 := by
    change p*c-x-p*(c-y)≠0
    exact ne_of_lt (by linarith only [left])
  have closed : ClosedContact r (ms 0) 1 :=
    ⟨one_pos,reaches.symm ▸ MirrorSeparation.reflecting_closed interior,transverse_to_tilt geo.left transverse⟩
  have first := first_of_leg geo closed ⟨sub_nonneg.mpr left.le,sub_nonpos.mpr right.le,below.le⟩
    (reaches.symm ▸ (show InTriangle p q H z from ⟨atLeft.ge,insideRight.le,cBelow.le⟩))
    (Or.inl (sub_pos.mpr left)) (Or.inl (sub_neg.mpr right)) (Or.inl below)
  have next : afterHit r (ms 0) 1=a := by
    change (⟨advance r.origin r.direction 1,w⟩ : Ray)=a
    rw [reaches]
  have firstLeg : ClearPrefix ms r [0] a := by
    rw [←next]
    exact extend_at_interior_contact .nil first (reaches.symm ▸ interior)
  have nearClear : ∀ t, ¬ClosedContact a (ms 2) t := by
    intro t contact
    have level := level_at_closed_point geo.near contact.2.1
    change c+t*w.2=H at level
    have time : t=(H-c)/w.2 := (eq_div_iff up.ne').mpr (by linarith only [level])
    have xCoord : (advance a.origin a.direction t).1=p*c+(H-c)*(w.1/w.2) := by
      change p*c+t*w.1=_
      rw [time]
      ring
    have shape : advance a.origin a.direction t=(p*c+(H-c)*(w.1/w.2),H) :=
      Prod.ext xCoord (level_at_closed_point geo.near contact.2.1)
    exact nearGap.not_ge ((ObtuseCornerReduction.horizontal_closed geo.near _).mp
      (shape ▸ contact.2.1)).1
  exact far_contact_after_clear_upward_leg_of_no_fan geo axis
    (source_outside_layout geo left right below) disjoint firstLeg noFan atLeft.ge insideRight
    up (sub_pos.mpr steering.1) (sub_nonpos.mpr steering.2) nearClear

#print axioms far_contact_after_left_aim_of_no_fan


/-- An interior trajectory coming down from the far mirror and
passing to the left of the near corner must reflect on the upper
left mirror. Otherwise it continues past the right segment's
positive lower endpoint and escapes. -/
theorem upper_left_landing_of_far_return_of_no_fan
    {ms : Fin 4 → Mirror} {p q H K x y h v : ℝ} {word : List (Fin 4)} {r : Ray}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) (axis : h≠0)
    (path : ClearPrefix ms ⟨(x,y),(h,v)⟩ word r)
    (atFar : r.origin.2=K) (insideLeft : 0<sideValue p r.origin)
    (insideRight : sideValue q r.origin<0) (down : r.direction.2<0)
    (crossesLeft : r.origin.1+(K-H)*(r.direction.1/(-r.direction.2))<p*H) :
    ∃ t, ClosedFirst ms r 0 t ∧ H<(advance r.origin r.direction t).2 ∧
      advance r.origin r.direction t∈(ms 0).reflectingSegment ∧
      ClearPrefix ms ⟨(x,y),(h,v)⟩ (word++[0]) (afterHit r (ms 0) t) := by
  let u := (K-H)/(-r.direction.2)
  have uPos : 0<u := div_pos (sub_pos.mpr geo.heights) (neg_pos.mpr down)
  have atNear : (advance r.origin r.direction u).2=H := by
    change r.origin.2+u*r.direction.2=H
    have product : u*(-r.direction.2)=K-H := div_mul_cancel₀ _ (neg_pos.mpr down).ne'
    linarith only [atFar,product]
  have horizontal : (advance r.origin r.direction u).1=
      r.origin.1+(K-H)*(r.direction.1/(-r.direction.2)) := by
    dsimp [advance,u]
    ring
  have nearLeft : sideValue p (advance r.origin r.direction u)<0 := by
    unfold sideValue
    rw [atNear,horizontal]
    exact sub_neg.mpr crossesLeft
  have leftRate : sideValue p r.direction<0 := by
    rw [sideValue_advance] at nearLeft
    by_contra! nonnegative
    linarith only [insideLeft,nearLeft,mul_nonneg uPos.le nonnegative]
  let T := sideValue p r.origin/(-sideValue p r.direction)
  have positive : 0<T := div_pos insideLeft (neg_pos.mpr leftRate)
  have balance : T*(-sideValue p r.direction)=sideValue p r.origin :=
    div_mul_cancel₀ _ (neg_pos.mpr leftRate).ne'
  have leftAtT : sideValue p (advance r.origin r.direction T)=0 := by
    rw [sideValue_advance]
    linarith only [balance]
  have beforeNear : T<u := by
    apply (div_lt_iff₀ (neg_pos.mpr leftRate)).mpr
    rw [sideValue_advance] at nearLeft
    linarith only [nearLeft]
  have high : H<(advance r.origin r.direction T).2 := by
    rw [←atNear]
    change r.origin.2+u*r.direction.2<r.origin.2+T*r.direction.2
    linarith only [mul_lt_mul_of_neg_right beforeNear down]
  have onRightAtT : sideValue q (advance r.origin r.direction T)<0 := by
    let z := advance r.origin r.direction T
    change z.1-p*z.2=0 at leftAtT
    change z.1-q*z.2<0
    have zPos := (yPos.trans below).trans high
    exact (show z.1=p*z.2 from sub_eq_zero.mp leftAtT) ▸
      sub_neg.mpr (mul_lt_mul_of_pos_right (pNeg.trans qPos) zPos)
  obtain ⟨gap,_,_⟩ := ObtuseUpperTipShadow.left_upper_extent_of_no_fan
    geo pNeg qPos wide yPos below left right disjoint noFan
  have nearEdge : p*H<min (ms 2).startPoint.1 (ms 2).endPoint.1 := by linarith only [gap]
  have rightTip := right_tip_above_apex_of_no_fan geo pNeg qPos yPos below left right
    apex (disjoint 0 1 (by decide)) noFan
  have clear : ∀ j, j≠0 → ∀ s, ¬ClosedContact r (ms j) s := by
    intro j other s contact
    rcases index_values j with rfl | rfl | rfl | rfl
    · exact other rfl
    · let z := advance r.origin r.direction s
      have posHeight : 0<z.2 := rightTip.trans_le (height_range contact.2.1).1
      have atRight := side_at_closed_point geo.right contact.2.1
      by_cases early : s≤T
      · by_cases nonpos : sideValue q r.direction≤0
        · rw [sideValue_advance] at atRight
          linarith only [insideRight,atRight,mul_nonpos_of_nonneg_of_nonpos contact.1.le nonpos]
        · rw [sideValue_advance] at atRight onRightAtT
          linarith only [atRight,onRightAtT,
            mul_le_mul_of_nonneg_right early (lt_of_not_ge nonpos).le]
      · have nowLeft : sideValue p z<0 := by
          rw [sideValue_advance] at leftAtT
          change sideValue p (advance r.origin r.direction s)<0
          rw [sideValue_advance]
          linarith only [leftAtT,mul_lt_mul_of_neg_right (lt_of_not_ge early) leftRate]
        change z.1-p*z.2<0 at nowLeft
        change z.1-q*z.2=0 at atRight
        linarith only [atRight,nowLeft,mul_lt_mul_of_pos_right (pNeg.trans qPos) posHeight]
    · have level := level_at_closed_point geo.near contact.2.1
      have time : s=u := by
        change r.origin.2+s*r.direction.2=H at level
        change r.origin.2+u*r.direction.2=H at atNear
        exact mul_right_cancel₀ down.ne (by linarith only [level,atNear])
      subst s
      have shape : advance r.origin r.direction u=
          (r.origin.1+(K-H)*(r.direction.1/(-r.direction.2)),H) := Prod.ext horizontal atNear
      exact ((crossesLeft.trans nearEdge).not_ge)
        ((ObtuseCornerReduction.horizontal_closed geo.near _).mp (shape ▸ contact.2.1)).1
    · have level := level_at_closed_point geo.far contact.2.1
      change r.origin.2+s*r.direction.2=K at level
      linarith only [level,atFar,mul_neg_of_pos_of_neg contact.1 down]
  obtain ⟨t,first,interior⟩ := forced_next_interior axis (source_outside_layout geo left right below)
    disjoint path noFan clear
  have hitSide := side_at_closed_point geo.left first.1.2.1
  rw [sideValue_advance] at hitSide leftAtT
  have equal : t=T := mul_right_cancel₀ leftRate.ne (by linarith only [hitSide,leftAtT])
  exact ⟨t,first,equal.symm ▸ high,interior,extend_at_interior_contact path first interior⟩


/-- If a downward ray clears the left support and passes right of the
near corner, it must meet the right tilt above the near level. -/
theorem upper_right_landing_of_downward_leg_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y h v : ℝ} {word : List (Fin 4)} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) (axis : h≠0)
    (path : ClearPrefix ms ⟨(x,y),(h,v)⟩ word r)
    (aboveNear : H<r.origin.2) (belowFar : r.origin.2≤K)
    (startLeft : 0≤sideValue (-k) r.origin) (startRight : sideValue q r.origin<0)
    (down : r.direction.2<0) (leftRate : 0<sideValue (-k) r.direction)
    (crossesRight : q*H<r.origin.1+(r.origin.2-H)*(r.direction.1/(-r.direction.2))) :
    ∃ t, ClosedFirst ms r 1 t ∧ H<(advance r.origin r.direction t).2 ∧
      advance r.origin r.direction t∈(ms 1).reflectingSegment ∧
      ClearPrefix ms ⟨(x,y),(h,v)⟩ (word++[1]) (afterHit r (ms 1) t) := by
  let u := (r.origin.2-H)/(-r.direction.2)
  have uPos : 0<u := div_pos (sub_pos.mpr aboveNear) (neg_pos.mpr down)
  have atNear : (advance r.origin r.direction u).2=H := by
    change r.origin.2+u*r.direction.2=H
    have product : u*(-r.direction.2)=r.origin.2-H := div_mul_cancel₀ _ (neg_pos.mpr down).ne'
    linarith only [product]
  have horizontal : (advance r.origin r.direction u).1=
      r.origin.1+(r.origin.2-H)*(r.direction.1/(-r.direction.2)) := by
    dsimp [advance,u]
    ring
  have nearRight : 0<sideValue q (advance r.origin r.direction u) := by
    unfold sideValue
    rw [horizontal,atNear]
    exact sub_pos.mpr crossesRight
  have rightRate : 0<sideValue q r.direction := by
    rw [sideValue_advance] at nearRight
    by_contra! nonpositive
    linarith only [startRight,nearRight,mul_nonpos_of_nonneg_of_nonpos uPos.le nonpositive]
  have nearBound := ObtuseApexDeparture.near_right_extent_of_no_fan geo kPos qPos wide
    yPos below left right disjoint noFan
  have clear : ∀ j, j≠1 → ∀ s, ¬ClosedContact r (ms j) s := by
    intro j other s hit
    rcases index_values j with rfl | rfl | rfl | rfl
    · have side := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at side
      exact (add_pos_of_nonneg_of_pos startLeft (mul_pos hit.1 leftRate)).ne' side
    · exact other rfl
    · have level := level_at_closed_point geo.near hit.2.1
      have time : s=u := by
        change r.origin.2+s*r.direction.2=H at level
        change r.origin.2+u*r.direction.2=H at atNear
        exact mul_right_cancel₀ down.ne (by linarith only [level,atNear])
      subst s
      have shape : advance r.origin r.direction u=
          (r.origin.1+(r.origin.2-H)*(r.direction.1/(-r.direction.2)),H) := Prod.ext horizontal atNear
      exact (nearBound.trans crossesRight).not_ge
        ((ObtuseCornerReduction.horizontal_closed geo.near _).mp (shape ▸ hit.2.1)).2
    · have level := level_at_closed_point geo.far hit.2.1
      change r.origin.2+s*r.direction.2=K at level
      linarith only [belowFar,level,mul_neg_of_pos_of_neg hit.1 down]
  obtain ⟨t,first,interior⟩ := forced_next_interior axis (source_outside_layout geo left right below)
    disjoint path noFan clear
  have atRight := side_at_closed_point geo.right first.1.2.1
  rw [sideValue_advance] at atRight nearRight
  have early : t<u := by
    by_contra! late
    linarith only [atRight,nearRight,mul_le_mul_of_nonneg_right late rightRate.le]
  have high : H<(advance r.origin r.direction t).2 := by
    rw [←atNear]
    change r.origin.2+u*r.direction.2<r.origin.2+t*r.direction.2
    linarith only [mul_lt_mul_of_neg_right early down]
  exact ⟨t,first,high,interior,extend_at_interior_contact path first interior⟩

#print axioms upper_left_landing_of_far_return_of_no_fan


/-- This normalized source is in the remaining upper-right band.
The return from the far level forces the left segment to reach
above seven twelfths of the far height, uniformly for K ≥ 5. -/
theorem upper_extent_in_midheight_example_of_no_fan {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-31/20) 1 1 K) (farHigh : 5≤K)
    (nearEdge : (-29/20:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (119/200,3/5)) :
    (7/12)*K<max (ms 0).startPoint.2 (ms 0).endPoint.2 := by
  let w : Point := (-148839/136100,22993/13610)
  have turn : reflected (ms 0) (((-31/20:ℝ)*(9/10)-119/200),(9/10-3/5))=w := by
    rw [AcuteCapRates.reflection geo.left]
    norm_num [w,AcuteCapRates.turn,AcuteCapRates.kick]
  have gap : let v := reflected (ms 0) (((-31/20:ℝ)*(9/10)-119/200),(9/10-3/5))
      (-31/20)*(9/10)+(1-9/10)*(v.1/v.2)<min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    dsimp only
    rw [turn]
    exact (by norm_num [w] : (-31/20:ℝ)*(9/10)+(1-9/10)*(w.1/w.2)< -29/20).trans_le nearEdge
  have contacts := far_contact_after_left_aim_of_no_fan (c := (9/10:ℝ)) geo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apex disjoint noFan (by rw [turn]; norm_num [w]) (by dsimp only; rw [turn]; norm_num [w]) gap
  dsimp only at contacts
  rw [turn] at contacts
  obtain ⟨_,insideL,insideR,path⟩ := contacts
  let r : Ray := ⟨((-31/20)*(9/10)+(K-9/10)*(w.1/w.2),K),(w.1,-w.2)⟩
  have dropsLeft : r.origin.1+(K-1)*(r.direction.1/(-r.direction.2))<(-31/20:ℝ)*1 := by
    norm_num [r,w]
    linarith only [farHigh]
  obtain ⟨t,first,_,interior,_⟩ := upper_left_landing_of_far_return_of_no_fan (r := r) geo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) apex disjoint noFan (by norm_num) path rfl
    insideL insideR (by norm_num [r,w]) dropsLeft
  have onSupport := side_at_closed_point geo.left first.1.2.1
  have high : (7/12)*K<(advance r.origin r.direction t).2 := by
    norm_num [r,w,advance,sideValue] at onSupport ⊢
    linarith only [onSupport,farHigh]
  exact high.trans_le (height_range (MirrorSeparation.reflecting_closed interior)).2

/-- In this family, a shorter left segment allows an open family
of escaping directions under either endpoint convention. -/
theorem escape_in_short_upper_left_midheight_example {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-31/20) 1 1 K) (farHigh : 5≤K)
    (nearEdge : (-29/20:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (short : max (ms 0).startPoint.2 (ms 0).endPoint.2≤(7/12)*K) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(119/200,3/5),(h,h*v)⟩ ∧
        Escapes ms ⟨(119/200,3/5),(h,h*v)⟩) := by
  apply common_escape_interval_of_fan
    (source_outside_layout geo (by norm_num) (by norm_num) (by norm_num)) disjoint
  by_contra noFan
  exact (upper_extent_in_midheight_example_of_no_fan geo farHigh nearEdge apex disjoint noFan).not_ge short

#print axioms escape_in_short_upper_left_midheight_example


/-- An upward interior ray that crosses the right support before the
far level must meet the right segment. If it misses, the only next
reflection could be on a far overhang. From that overhang the
exterior drift forces escape. -/
theorem right_contact_before_far_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y h v : ℝ} {word : List (Fin 4)} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) (axis : h≠0)
    (path : ClearPrefix ms ⟨(x,y),(h,v)⟩ word r)
    (aboveNear : H<r.origin.2) (belowFar : r.origin.2<K)
    (startLeft : 0≤sideValue (-k) r.origin) (startRight : sideValue q r.origin<0)
    (up : 0<r.direction.2) (leftRate : 0<sideValue (-k) r.direction)
    (farBeyond : q*K<r.origin.1+(K-r.origin.2)*(r.direction.1/r.direction.2)) :
    ∃ t, ClosedFirst ms r 1 t ∧ (advance r.origin r.direction t).2<K := by
  let T := (K-r.origin.2)/r.direction.2
  have pos : 0<T := div_pos (sub_pos.mpr belowFar) up
  have reachesFar : (advance r.origin r.direction T).2=K := by
    change r.origin.2+T*r.direction.2=K
    linarith only [div_mul_cancel₀ (K-r.origin.2) up.ne']
  have horizontal : (advance r.origin r.direction T).1=
      r.origin.1+(K-r.origin.2)*(r.direction.1/r.direction.2) := by
    dsimp [advance,T]
    ring
  have beyond : 0<sideValue q (advance r.origin r.direction T) := by
    unfold sideValue
    rw [horizontal,reachesFar]
    exact sub_pos.mpr farBeyond
  have rightRate : 0<sideValue q r.direction := by
    have rate := beyond
    rw [sideValue_advance] at rate
    by_contra! nonpositive
    linarith only [rate,startRight,mul_nonpos_of_nonneg_of_nonpos pos.le nonpositive]
  have clearLeft (s : ℝ) : ¬ClosedContact r (ms 0) s := by
    intro hit
    have side := side_at_closed_point geo.left hit.2.1
    rw [sideValue_advance] at side
    exact (add_pos_of_nonneg_of_pos startLeft (mul_pos hit.1 leftRate)).ne' side
  have clearNear (s : ℝ) : ¬ClosedContact r (ms 2) s := by
    intro hit
    have level := level_at_closed_point geo.near hit.2.1
    change r.origin.2+s*r.direction.2=H at level
    linarith only [level,aboveNear,mul_pos hit.1 up]
  have timeFar (s : ℝ) (hit : ClosedContact r (ms 3) s) : s=T := by
    have level := level_at_closed_point geo.far hit.2.1
    change r.origin.2+s*r.direction.2=K at level
    change r.origin.2+T*r.direction.2=K at reachesFar
    exact mul_right_cancel₀ up.ne' (by linarith only [level,reachesFar])
  have sourceOutside := source_outside_layout geo left right below
  have existsRight : ∃ t, ClosedContact r (ms 1) t := by
    by_contra! missing
    have clear : ∀ j, j≠3 → ∀ s, ¬ClosedContact r (ms j) s := by
      intro j other s
      rcases index_values j with rfl | rfl | rfl | rfl
      · exact clearLeft s
      · exact missing s
      · exact clearNear s
      · exact fun _ => other rfl
    obtain ⟨t,far,interior⟩ := forced_next_interior axis sourceOutside disjoint path noFan clear
    have returned := extend_at_interior_contact path far interior
    have out : 0<sideValue q (advance r.origin r.direction t) := by
      rw [timeFar t far.1]
      exact beyond
    have state := ObtuseApexDeparture.exterior_after_far geo kPos qPos (yPos.trans below) far.1 out up
    have dominance : q*r.direction.2<r.direction.1 := sub_pos.mp rightRate
    have nearBound := ObtuseApexDeparture.near_right_extent_of_no_fan geo kPos qPos wide
      yPos below left right disjoint noFan
    have awayNear : (afterHit r (ms 3) t).origin.2≠H :=
      fun equality => geo.heights.ne (equality.symm.trans (level_at_closed_point geo.far far.1.2.1))
    exact ObtuseApexDeparture.exterior_prefix_impossible geo kPos qPos (yPos.trans below)
      ((mul_pos qPos up).trans dominance) up dominance.le nearBound
      sourceOutside disjoint noFan axis returned state awayNear
  obtain ⟨t,contact⟩ := existsRight
  have side := side_at_closed_point geo.right contact.2.1
  rw [sideValue_advance] at side beyond
  have early : t<T := by
    by_contra! late
    linarith only [side,beyond,mul_le_mul_of_nonneg_right late rightRate.le]
  refine ⟨t,⟨contact,?_⟩,?_⟩
  · intro j s earlier hit
    rcases index_values j with rfl | rfl | rfl | rfl
    · exact clearLeft s hit
    · exact earlier.ne (closed_contact_time_unique hit contact)
    · exact clearNear s hit
    · exact (earlier.trans early).ne (timeFar s hit)
  · rw [←reachesFar]
    change r.origin.2+t*r.direction.2<r.origin.2+T*r.direction.2
    exact add_lt_add_right (mul_lt_mul_of_pos_right early up) _

#print axioms right_contact_before_far_of_no_fan

end OMA.S_mo_286155.ObtuseFarGapReturn
