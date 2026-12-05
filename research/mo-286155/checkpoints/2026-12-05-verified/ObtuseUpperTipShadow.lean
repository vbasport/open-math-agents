import ReflectingCornerEscapeFan
import ObtuseNearApexTipBound

namespace OMA.S_mo_286155.ObtuseUpperTipShadow

open TrapezoidBase MirrorTipConventions MirrorEndpointPerturbation MirrorInteriorLeg
open AdaptiveApex ReflectingCornerEscapeFan ObtuseApexEscapeFan
open ObtuseWedgePhase MirrorEndpointEvents MirrorClearPath ObtuseDirectTipAim
open ObtuseNearApexEscape

private theorem right_projection_formula {q H x y Y : ℝ} (up : y<Y) :
    x+(H-y)*(q*Y-x)/(Y-y)=q*H-(q*y-x)*(Y-H)/(Y-y) := by
  field_simp [(sub_pos.mpr up).ne']
  ring

/-- Without an escape fan, the right cover of the near mirror must
include the projection of the upper tip and the right tilted mirror
must extend strictly above the near level. -/
theorem right_upper_extent_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let U := max (ms 1).startPoint.2 (ms 1).endPoint.2
    let g := q*H-max (ms 2).startPoint.1 (ms 2).endPoint.1
    let D := q*y-x
    0<g ∧ g<D ∧ H+g*(H-y)/(D-g)≤U := by
  let U := max (ms 1).startPoint.2 (ms 1).endPoint.2
  let M := max (ms 2).startPoint.1 (ms 2).endPoint.1
  let g := q*H-M
  let D := q*y-x
  have dPos : 0<D := sub_pos.mpr right
  have bPos : 0<H-y := sub_pos.mpr below
  have corner : (q*H,H)∈(ms 1).closedSegment := by
    by_contra miss
    exact noFan (near_corner_escape_fan geo pNeg qPos yPos below left right miss)
  obtain ⟨_,_,projection⟩ := corners_of_no_fan geo pNeg qPos yPos below wide left right disjoint noFan
  have nearTip : H≤U := (height_range corner).2
  have mBounds := (ObtuseCornerReduction.horizontal_closed geo.near _).mp projection
  have projFar := right_projection_formula (q:=q) (H:=H) (x:=x) (below.trans geo.heights)
  have projectedLeft : x+(H-y)*(q*K-x)/(K-y)<q*H := by
    rw [projFar]
    exact sub_lt_self _ (div_pos (mul_pos dPos (sub_pos.mpr geo.heights)) (sub_pos.mpr (below.trans geo.heights)))
  have gPos : 0<g := by
    apply sub_pos.mpr
    by_contra! reach
    have nearCorner := (ObtuseCornerReduction.horizontal_closed geo.near (q*H)).mpr
      ⟨mBounds.1.trans projectedLeft.le,reach⟩
    exact Set.disjoint_left.mp (disjoint 1 2 (by decide)) corner nearCorner
  have projU := right_projection_formula (q:=q) (H:=H) (x:=x) (below.trans_le nearTip)
  have constrained : x+(H-y)*(q*U-x)/(U-y)≤M := by
    by_cases short : U<K
    · by_contra! gap
      exact noFan (open_fan_over_right_upper_tip geo pNeg qPos yPos below
        left right nearTip short gap)
    · have high : K≤U := le_of_not_gt short
      have kPos : 0<K-y := sub_pos.mpr (below.trans geo.heights)
      have uPos : 0<U-y := sub_pos.mpr (below.trans_le nearTip)
      have ratio : (K-H)/(K-y)≤(U-H)/(U-y) := by
        apply (div_le_div_iff₀ kPos uPos).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr high) bPos.le]
      have projections : D*(K-H)/(K-y)≤D*(U-H)/(U-y) := by
        rw [mul_div_assoc,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ratio dPos.le
      rw [projU]
      have order : q*H-D*(U-H)/(U-y)≤q*H-D*(K-H)/(K-y) :=
        sub_le_sub_left projections _
      exact order.trans (projFar ▸ mBounds.2)
  have clearance : g≤D*(U-H)/(U-y) := by
    rw [projU] at constrained
    change q*H-D*(U-H)/(U-y)≤M at constrained
    change q*H-M≤D*(U-H)/(U-y)
    linarith only [constrained]
  have balance : g*(H-y)≤(D-g)*(U-H) := by
    have bound := (le_div_iff₀ (sub_pos.mpr (below.trans_le nearTip))).mp clearance
    nlinarith only [bound]
  have positive := mul_pos gPos bPos
  have advancePos : 0<U-H := by
    by_contra! short
    have eq := le_antisymm short (sub_nonneg.mpr nearTip)
    rw [eq,mul_zero] at balance
    exact positive.not_ge balance
  have netPos : 0<D-g := by
    by_contra! stop
    exact positive.not_ge (balance.trans (mul_nonpos_of_nonpos_of_nonneg stop advancePos.le))
  have height : H+g*(H-y)/(D-g)≤U := by
    have add := (div_le_iff₀ netPos).mpr (by simpa only [mul_comm (D-g) (U-H)] using balance)
    linarith only [add]
  exact ⟨gPos,(sub_pos.mp netPos),height⟩

/-- The left upper endpoint satisfies the reflected form of the
right endpoint bound. -/
theorem left_upper_extent_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let U := max (ms 0).startPoint.2 (ms 0).endPoint.2
    let g := min (ms 2).startPoint.1 (ms 2).endPoint.1-p*H
    let D := x-p*y
    0<g ∧ g<D ∧ H+g*(H-y)/(D-g)≤U := by
  let F := ObtuseCornerReduction.flip
  let swap := ObtuseApexAllSpans.swap
  let scene (i : Fin 4) := F.mirror (ms (swap i))
  have mapped : Layout scene (-q) (-p) H K := flipped_layout geo
  have apart : ∀ i j, i≠j → Disjoint (scene i).closedSegment (scene j).closedSegment :=
    flipped_disjoint disjoint
  have outside : ¬EscapeFan scene (-x,y) := fun fan => noFan (unflip_fan fan)
  have result := right_upper_extent_of_no_fan mapped (neg_lt_zero.mpr qPos) (neg_pos.mpr pNeg)
    (by nlinarith only [wide]) yPos below (by nlinarith only [right]) (by nlinarith only [left])
    apart outside
  have high : max (scene 1).startPoint.2 (scene 1).endPoint.2=
      max (ms 0).startPoint.2 (ms 0).endPoint.2 := by
    change max (F.point (ms 0).startPoint).2 (F.point (ms 0).endPoint).2=_
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
  have edge : max (scene 2).startPoint.1 (scene 2).endPoint.1=
      -min (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    change max (F.point (ms 2).startPoint).1 (F.point (ms 2).endPoint).1=_
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
    exact max_neg_neg _ _
  have gap : (-p)*H-max (scene 2).startPoint.1 (scene 2).endPoint.1=
      min (ms 2).startPoint.1 (ms 2).endPoint.1-p*H := by rw [edge]; ring
  have rate : (-p)*y-(-x)=x-p*y := by ring
  dsimp only at result ⊢
  rwa [gap,rate,high] at result

/-- A tilted mirror ending at or below the near parallel mirror rules
out trapping under either tip convention. -/
theorem common_interval_if_tilt_ends_at_near {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (short : max (ms 0).startPoint.2 (ms 0).endPoint.2≤H ∨
      max (ms 1).startPoint.2 (ms 1).endPoint.2≤H) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  classical
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  by_contra noFan
  rcases short with l | r
  · obtain ⟨positive,within,high⟩ := left_upper_extent_of_no_fan geo pNeg qPos wide
      yPos below left right disjoint noFan
    have extra := div_pos (mul_pos positive (sub_pos.mpr below)) (sub_pos.mpr within)
    linarith only [l,high,extra]
  · obtain ⟨positive,within,high⟩ := right_upper_extent_of_no_fan geo pNeg qPos wide
      yPos below left right disjoint noFan
    have extra := div_pos (mul_pos positive (sub_pos.mpr below)) (sub_pos.mpr within)
    linarith only [r,high,extra]

/-- The near right corner is an interior reflecting point in any
layout lacking an escape interval. -/
theorem right_near_corner_interior_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) : (q*H,H)∈(ms 1).reflectingSegment := by
  have lo : min (ms 1).startPoint.2 (ms 1).endPoint.2<H := by
    by_contra! high
    exact noFan (open_fan_below_right_near_tip geo pNeg qPos yPos below left right high)
  obtain ⟨positive,within,bound⟩ :=
    right_upper_extent_of_no_fan geo pNeg qPos wide yPos below left right disjoint noFan
  have extra := div_pos (mul_pos positive (sub_pos.mpr below)) (sub_pos.mpr within)
  have hi : H<max (ms 1).startPoint.2 (ms 1).endPoint.2 := by linarith only [bound,extra]
  exact tilted_reflecting_of_height_bounds geo.right lo hi

/-- The upward ray reflected at the near right corner must hit the
far mirror at its exact landing point in any layout without an escape fan. -/
theorem far_right_corner_return_required_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let w := AcuteCapRates.turn q (q*H-x) (H-y)
    (q*H+(K-H)*w.1/w.2,K)∈(ms 3).closedSegment := by
  let X := q*H-x
  let B := H-y
  let r : Ray := ⟨(x,y),(X,B)⟩
  let w := AcuteCapRates.turn q X B
  let z : Point := (q*H,H)
  let a : Ray := ⟨z,w⟩
  have hPos := yPos.trans below
  have bPos : 0<B := sub_pos.mpr below
  have outward : q*B<X := by dsimp [X,B]; nlinarith only [right]
  have xPos : 0<X := (mul_pos qPos bPos).trans outward
  have pStart : 0<sideValue p r.origin := sub_pos.mpr left
  have qStart : sideValue q r.origin<0 := sub_neg.mpr right
  have land : advance r.origin r.direction 1=z := by
    apply Prod.ext <;> dsimp [r,X,B,z,advance] <;> ring
  have endLeft : 0<sideValue p z := by
    dsimp [sideValue,z]
    linarith only [mul_pos qPos hPos,mul_neg_of_neg_of_pos pNeg hPos]
  have endRight : sideValue q z=0 := sub_self _
  have corner := right_near_corner_interior_of_no_fan geo pNeg qPos wide
    yPos below left right disjoint noFan
  have interior : advance r.origin r.direction 1∈(ms 1).reflectingSegment := land.symm ▸ corner
  have contact : ClosedContact r (ms 1) 1 := ⟨one_pos,MirrorSeparation.reflecting_closed interior,
    transverse_to_tilt geo.right (sub_pos.mpr outward).ne'⟩
  have first := first_of_leg geo contact ⟨pStart.le,qStart.le,below.le⟩
    (land.symm ▸ (show InTriangle p q H z from ⟨endLeft.le,endRight.le,le_rfl⟩))
    (Or.inl pStart) (Or.inl qStart) (Or.inl below)
  have turned : reflected (ms 1) r.direction=w := AcuteCapRates.reflection geo.right X B
  have after : afterHit r (ms 1) 1=a := ray_eq land turned
  have path : ClearPrefix ms r [1] a := by
    rw [←after]
    exact extend_at_interior_contact .nil first interior
  obtain ⟨j,t,next⟩ := contact_after_interior_prefix_of_no_fan xPos.ne'
    (source_outside_layout geo left right below) disjoint path noFan
  let f := AcuteCapRates.kick q X B
  have kickNeg : f<0 := by
    unfold f AcuteCapRates.kick
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr outward)) (AcuteCapRates.denom_pos q)
  have up : 0<w.2 := by
    change 0<B-q*f
    linarith only [bPos,mul_neg_of_pos_of_neg qPos kickNeg]
  have awayRight : sideValue q w<0 := by
    rw [←turned,own_turn geo.right]
    exact neg_neg_of_pos (sub_pos.mpr outward)
  have awayLeft : 0<sideValue p w := by
    change 0<X+f-p*(B-q*f)
    have base : 0<X-p*B :=
      sub_pos.mpr ((mul_neg_of_neg_of_pos pNeg bPos).trans xPos)
    nlinarith only [base,mul_nonneg_of_nonpos_of_nonpos wide kickNeg.le]
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 from
      (by have val : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
          rcases val with e | e | e | e
          · exact Or.inl (Fin.ext e)
          · exact Or.inr (Or.inl (Fin.ext e))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext e)))) with rfl | rfl | rfl | rfl
  · have on := side_at_closed_point geo.left next.2.1
    rw [sideValue_advance] at on
    exact ((add_pos endLeft (mul_pos next.1 awayLeft)).ne' on).elim
  · have on := side_at_closed_point geo.right next.2.1
    rw [sideValue_advance] at on
    change sideValue q z+t*sideValue q w=0 at on
    rw [endRight,zero_add] at on
    exact ((mul_neg_of_pos_of_neg next.1 awayRight).ne on).elim
  · have on := level_at_closed_point geo.near next.2.1
    change H+t*w.2=H at on
    linarith only [on,mul_pos next.1 up]
  · have level := level_at_closed_point geo.far next.2.1
    change H+t*w.2=K at level
    have time : t=(K-H)/w.2 := (eq_div_iff up.ne').mpr (by linarith only [level])
    have point : advance a.origin a.direction t=(q*H+(K-H)*w.1/w.2,K) := by
      refine Prod.ext ?_ level
      change q*H+t*w.1=q*H+(K-H)*w.1/w.2
      rw [time,div_mul_eq_mul_div]
    change (q*H+(K-H)*w.1/w.2,K)∈(ms 3).closedSegment
    exact point ▸ next.2.1

private theorem reflected_turn (p X B : ℝ) :
    AcuteCapRates.turn (-p) (-X) B=
      (-(AcuteCapRates.turn p X B).1,(AcuteCapRates.turn p X B).2) := by
  have kick : AcuteCapRates.kick (-p) (-X) B= -AcuteCapRates.kick p X B := by
    unfold AcuteCapRates.kick
    rw [show 1+(-p)*(-p)=1+p*p by ring,←neg_div]
    congr 1
    ring
  unfold AcuteCapRates.turn
  rw [kick]
  apply Prod.ext <;> dsimp <;> ring

/-- The left near-corner reflection imposes the mirrored return
condition on the far mirror. -/
theorem far_left_corner_return_required_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let w := AcuteCapRates.turn p (p*H-x) (H-y)
    (p*H+(K-H)*w.1/w.2,K)∈(ms 3).closedSegment := by
  let F := ObtuseCornerReduction.flip
  let swap := ObtuseApexAllSpans.swap
  let scene (i : Fin 4) := F.mirror (ms (swap i))
  let w := AcuteCapRates.turn p (p*H-x) (H-y)
  have mapped : Layout scene (-q) (-p) H K := flipped_layout geo
  have apart : ∀ i j, i≠j → Disjoint (scene i).closedSegment (scene j).closedSegment :=
    flipped_disjoint disjoint
  have outside : ¬EscapeFan scene (-x,y) := fun fan => noFan (unflip_fan fan)
  have result := far_right_corner_return_required_of_no_fan mapped
    (neg_lt_zero.mpr qPos) (neg_pos.mpr pNeg) (by nlinarith only [wide])
    yPos below (by nlinarith only [right]) (by nlinarith only [left]) apart outside
  have horizontal : (-p)*H-(-x)= -(p*H-x) := by ring
  have turns : AcuteCapRates.turn (-p) ((-p)*H-(-x)) (H-y)=(-w.1,w.2) := by
    rw [horizontal]
    exact reflected_turn p _ _
  have landing : (-p)*H+(K-H)*(-w.1)/w.2= -(p*H+(K-H)*w.1/w.2) := by
    rw [mul_neg,neg_div]
    ring
  change (p*H+(K-H)*w.1/w.2,K)∈(ms 3).closedSegment
  apply (MirrorFrame.map_closedSegment F _ (ms 3)).mp
  rw [ObtuseCornerReduction.flip_point]
  change (-(p*H+(K-H)*w.1/w.2),K)∈(scene 3).closedSegment
  dsimp only at result
  rw [turns] at result
  exact landing ▸ result

#print axioms right_upper_extent_of_no_fan
#print axioms left_upper_extent_of_no_fan
#print axioms common_interval_if_tilt_ends_at_near
#print axioms far_right_corner_return_required_of_no_fan
#print axioms far_left_corner_return_required_of_no_fan

end OMA.S_mo_286155.ObtuseUpperTipShadow
