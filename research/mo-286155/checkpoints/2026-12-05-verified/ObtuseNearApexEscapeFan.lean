import ObtuseNearApexEscape

namespace OMA.S_mo_286155.ObtuseNearApexEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg AdaptiveApex MirrorClearPath MirrorEndpointPerturbation

theorem extend_at_interior_contact {n : ℕ} {ms : Fin n → Mirror}
    {start r : Ray} {word : List (Fin n)} {i : Fin n} {t : ℝ}
    (path : ClearPrefix ms start word r) (first : ClosedFirst ms r i t)
    (inside : advance r.origin r.direction t∈(ms i).reflectingSegment) :
    ClearPrefix ms start (word++[i]) (afterHit r (ms i) t) := by
  have firstOpen : First ms r i t :=
    ⟨⟨first.1.1,inside,sub_ne_zero.mp first.1.2.2⟩,
      fun j u early hit => first.2 j u early (closed_contact_of_hit hit)⟩
  exact .next path firstOpen (fun j u positive early cross member =>
    first.2 j u early ⟨positive,member,sub_ne_zero.mpr cross⟩)

/-- When the two central contacts lie in the reflecting interiors and
the final reflected ray descends, the same two contacts and escape
persist for an open interval under both endpoint conventions. -/
theorem common_interval_via_near_and_apex_down {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (xPos : 0<x)
    (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (near : (H*x/(2*H-y),H)∈(ms 2).reflectingSegment)
    (down : 2*k*x+(k*k-1)*(2*H-y)≤0)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    let h := H*x/(2*H-y)-x
    HoldsNear (H-y) (fun v => ∃ b, ClearPrefix ms ⟨(x,y),(h,v)⟩ [2,0] b ∧
      (∀ j t, ¬ClosedContact b (ms j) t) ∧
      EscapesWithReflectingTips ms ⟨(x,y),(h,v)⟩ ∧ Escapes ms ⟨(x,y),(h,v)⟩) := by
  let a := H*x/(2*H-y)
  let b := H-y
  let r : Ray := ⟨(x,y),(a-x,b)⟩
  let next : Ray := ⟨(a,H),(-(b*a/H),-b)⟩
  let t := H/b
  have hPos := yPos.trans below
  have bPos : 0<b := sub_pos.mpr below
  have tall : 0<2*H-y := by linarith only [hPos,below]
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) yPos).trans xPos
  have axis : a-x≠0 := by
    apply (sub_neg.mpr (show a<x from (div_lt_iff₀ tall).mpr ?_)).ne
    nlinarith only [mul_pos bPos xPos]
  obtain ⟨aLeft,aRight,first,afterward⟩ :=
    near_contact_for_apex geo kPos qPos yPos below left right (MirrorSeparation.reflecting_closed near)
  change ClosedFirst ms r 2 1 at first
  change afterHit r (ms 2) 1=next at afterward
  have landing : advance r.origin r.direction 1=(a,H) := congrArg Ray.origin afterward
  have prefixPath : ClearPrefix ms r [2] next := by
    rw [←afterward]
    exact extend_at_interior_contact .nil first (landing.symm ▸ near)
  obtain ⟨atApex,second⟩ :=
    apex_contact_from_near geo hPos bPos aLeft aRight (MirrorSeparation.reflecting_closed apex)
  change advance next.origin next.direction t=(0,0) at atApex
  change ClosedFirst ms next 0 t at second
  have full : ClearPrefix ms r [2,0] (afterHit next (ms 0) t) :=
    extend_at_interior_contact prefixPath second (atApex.symm ▸ apex)
  let w := reflected (ms 0) next.direction
  have finalEq : afterHit next (ms 0) t=(⟨(0,0),w⟩ : Ray) := ray_eq atApex rfl
  have wDown : w.2≤0 := by
    obtain ⟨_,law⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.left next.direction
    change w.2*(1+(-k)*(-k))=2*(-k)*(-(b*a/H))+(1-(-k)*(-k))*(-b) at law
    apply nonpos_of_mul_nonpos_right _ (AcuteCapRates.denom_pos (-k))
    rw [mul_comm,law]
    have ax : b*a/H=b*x/(2*H-y) := by
      let d := 2*H-y
      have hd : d≠0 := tall.ne'
      change b*(H*x/d)/H=b*x/d
      field_simp [hd,hPos.ne']
    rw [ax]
    apply nonpos_of_mul_nonpos_right _ tall
    have balance := div_mul_cancel₀ (b*x) tall.ne'
    have amount := mul_nonpos_of_nonneg_of_nonpos bPos.le down
    nlinarith only [congrArg (fun z : ℝ => 2*k*z) balance,amount]
  have clear : ∀ j u, ¬ClosedContact (afterHit next (ms 0) t) (ms j) u := by
    rw [finalEq]
    exact ReflectingApexDrift.clear_downward_from_apex geo hPos wDown
  exact MirrorEscapeStability.both_escape_near_clear_path axis
    (source_outside_layout geo left right below) disjoint full clear

theorem horizontal_interior_of_strict_bounds {m : Mirror} {x H : ℝ}
    (line : base m H) (lo : min m.startPoint.1 m.endPoint.1<x)
    (hi : x<max m.startPoint.1 m.endPoint.1) : (x,H)∈m.reflectingSegment := by
  obtain ⟨t,tLo,tHi,point⟩ :=
    (ObtuseCornerReduction.horizontal_closed line x).mpr ⟨lo.le,hi.le⟩
  have neStart : x≠m.startPoint.1 := by
    intro atStart
    rcases le_total m.startPoint.1 m.endPoint.1 with order | order
    · rw [min_eq_left order,atStart] at lo
      exact lt_irrefl _ lo
    · rw [max_eq_left order,atStart] at hi
      exact lt_irrefl _ hi
  have neEnd : x≠m.endPoint.1 := by
    intro atEnd
    rcases le_total m.startPoint.1 m.endPoint.1 with order | order
    · rw [max_eq_right order,atEnd] at hi
      exact lt_irrefl _ hi
    · rw [min_eq_right order,atEnd] at lo
      exact lt_irrefl _ lo
  refine ⟨t,lt_of_le_of_ne tLo ?_,lt_of_le_of_ne tHi ?_,point⟩
  · intro zero
    apply neStart
    simpa [←zero,advance] using congrArg Prod.fst point
  · intro one
    apply neEnd
    have atEnd := congrArg Prod.fst point
    change x=m.startPoint.1+t*(m.endPoint.1-m.startPoint.1) at atEnd
    rw [one] at atEnd
    linarith only [atEnd]

/-- In the absence of an escape fan, the two forced corner projections
place the near aim in the reflecting interior. -/
theorem near_interior_if_no_escape_fan {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (coverage : K≤2*H ∨ x≤k*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) : (H*x/(2*H-y),H)∈(ms 2).reflectingSegment := by
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) yPos).trans_le xLo
  obtain ⟨_,leftAim,rightAim⟩ := ReflectingCornerEscapeFan.corners_of_no_fan geo
    (neg_neg_of_pos kPos) qPos yPos below (by nlinarith only [wide]) left right disjoint noFan
  obtain ⟨lo,hi⟩ := projections_bracket_near_apex_aim geo kPos qPos yPos below xLo right coverage
  exact horizontal_interior_of_strict_bounds geo.near
    (((ObtuseCornerReduction.horizontal_closed geo.near _).mp leftAim).1.trans_lt lo)
    (hi.trans_le ((ObtuseCornerReduction.horizontal_closed geo.near _).mp rightAim).2)

/-- If a downward two-reflection route is aimed strictly between the
corner projections, either it or a corner route gives an escape fan. -/
theorem open_fan_via_near_or_corner_down {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xPos : 0<x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (coverage : K≤2*H ∨ x≤k*(2*H-y))
    (down : 2*k*x+(k*k-1)*(2*H-y)≤0)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  classical
  by_contra noFan
  have near :=
    near_interior_if_no_escape_fan geo kPos qPos wide xPos.le yPos below right coverage disjoint noFan
  obtain ⟨δ,positive,interval⟩ :=
    common_interval_via_near_and_apex_down geo kPos qPos xPos yPos below right apex near down disjoint
  let a := H*x/(2*H-y)
  have bPos := sub_pos.mpr below
  have dPos : 0<2*H-y := by linarith only [below,yPos]
  have axis : a-x≠0 := (sub_neg.mpr ((div_lt_iff₀ dPos).mpr
    (by nlinarith only [mul_pos bPos xPos]))).ne
  apply noFan
  refine ⟨(a-x,H-y),(0,1),δ,positive,?_,?_⟩
  · simpa [orientedArea] using axis
  · intro u ends
    have safe : |(H-y+u)-(H-y)|<δ := by
      rw [add_sub_cancel_left,abs_of_pos ends.1]
      exact ends.2
    obtain ⟨_,_,_,escape,_⟩ := interval (H-y+u) safe
    simpa [advance] using escape

theorem right_apex_fan_of_reflected_interior {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 1).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (reflectedFan : ∀ {scene : Fin 4 → Mirror}, Layout scene (-q) k H K →
      (-q)*y< -x → -x<k*y → (0,0)∈(scene 0).reflectingSegment →
      (∀ i j, i≠j → Disjoint (scene i).closedSegment (scene j).closedSegment) →
      EscapeFan scene (-x,y)) : EscapeFan ms (x,y) := by
  let flip := ObtuseCornerReduction.flip
  let swap := ObtuseApexAllSpans.swap
  let scene (i : Fin 4) := flip.mirror (ms (swap i))
  have reflectedGeo : Layout scene (-q) k H K := by
    simpa only [neg_neg] using ReflectingCornerEscapeFan.flipped_layout geo
  have reflectedApex : (0,0)∈(scene 0).reflectingSegment := by
    have maps := (MirrorFrame.map_reflectingSegment flip ((0,0):Point) (ms 1)).mpr apex
    simpa [scene,flip,swap,ObtuseApexAllSpans.swap,ObtuseCornerReduction.flip_point] using maps
  have reflectedDisjoint : ∀ i j, i≠j →
      Disjoint (scene i).closedSegment (scene j).closedSegment :=
    ReflectingCornerEscapeFan.flipped_disjoint disjoint
  exact ReflectingCornerEscapeFan.unflip_fan
    (reflectedFan reflectedGeo (by nlinarith only [right]) (by nlinarith only [left])
      reflectedApex reflectedDisjoint)

private theorem right_apex_fan_via_near_down {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xNeg : x<0) (yPos : 0<y) (below : y<H) (left : (-k)*y<x)
    (apex : (0,0)∈(ms 1).reflectingSegment)
    (coverage : K≤2*H ∨ -x≤q*(2*H-y))
    (down : 2*q*(-x)+(q*q-1)*(2*H-y)≤0)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  have right : x<q*y := xNeg.trans (mul_pos qPos yPos)
  exact right_apex_fan_of_reflected_interior geo left right apex disjoint
    (fun mapped _ r corner apart => open_fan_via_near_or_corner_down mapped qPos kPos
      (by nlinarith only [wide]) (neg_pos.mpr xNeg) yPos below r corner coverage down apart)

/-- Sources to the left of the axis with a reflecting interior right
apex have a common escape interval in the downward departure region. -/
theorem common_interval_right_apex_via_near_down {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xNeg : x<0) (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 1).reflectingSegment)
    (coverage : K≤2*H ∨ -x≤q*(2*H-y))
    (down : 2*q*(-x)+(q*q-1)*(2*H-y)≤0)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  exact common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
    (right_apex_fan_via_near_down geo kPos qPos wide xNeg yPos below left apex coverage down disjoint)

private theorem right_apex_direct_fan {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (qHi : q≤1) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 1).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  let flip := ObtuseCornerReduction.flip
  let swap := ObtuseApexAllSpans.swap
  let scene (i : Fin 4) := flip.mirror (ms (swap i))
  have reflectedGeo : Layout scene (-q) k H K := by
    simpa only [neg_neg] using ReflectingCornerEscapeFan.flipped_layout geo
  have reflectedApex : (0,0)∈(scene 0).closedSegment := by
    have maps := (MirrorFrame.map_closedSegment flip ((0,0):Point) (ms 1)).mpr apex
    simpa [scene,flip,swap,ObtuseApexAllSpans.swap,ObtuseCornerReduction.flip_point] using maps
  have reflectedDisjoint : Disjoint (scene 0).closedSegment (scene 1).closedSegment :=
    ReflectingCornerEscapeFan.flipped_disjoint disjoint 0 1 (by decide)
  have cutoff : -x≤ObtuseDirectApexRegion.sourceCutoff q k*y :=
    (neg_nonpos.mpr xLo).trans (mul_pos (small_tilt_cutoff_pos qPos qHi kPos wide) yPos).le
  exact ReflectingCornerEscapeFan.unflip_fan
    (open_fan_of_direct_cutoff reflectedGeo qPos kPos (by nlinarith only [wide]) yPos below
      (by nlinarith only [right]) (by nlinarith only [left]) reflectedApex reflectedDisjoint cutoff)

theorem common_interval_near_apex_of_right_branch {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1≤k*q) (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (nearApex : k*y≤q*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (rightBranch : (0,0)∈(ms 1).reflectingSegment → x<0 → EscapeFan ms (x,y)) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have kPos : 0<k := by linarith only [large]
  have hPos := yPos.trans below
  have twice : 0≤2*H-y := by linarith only [hPos,below]
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  by_cases leftApex : (0,0)∈(ms 0).closedSegment
  · have product := mul_le_mul_of_nonneg_right qHi twice
    have sourceLow : y≤2*H/3 := by
      nlinarith only [nearApex,product,mul_nonneg (show 0≤k-2 by linarith only [large]) yPos.le]
    exact open_fan_large_tilt_triangle geo hPos large qPos qHi (by nlinarith only [wide])
      yPos below (Or.inr sourceLow) left right leftApex disjoint
  by_cases rightApex : (0,0)∈(ms 1).reflectingSegment
  · by_cases xNeg : x<0
    · exact rightBranch rightApex xNeg
    · exact right_apex_direct_fan geo kPos qPos qHi wide (le_of_not_gt xNeg) yPos below
        left right (MirrorSeparation.reflecting_closed rightApex) disjoint
  · obtain ⟨δ,positive,σ,sign,interval⟩ := ObtuseApexEscapeFan.open_escape_fan_of_apex_not_interior
      geo yPos below left right (fun apex => leftApex (MirrorSeparation.reflecting_closed apex))
      rightApex (disjoint 0 1 (by decide))
    exact axis_fan yPos ⟨δ,positive,σ,sign,fun u hu => (interval u hu).1⟩


/-- In the near-apex region, an open interval works for both tip
conventions over every segment length and every apex placement. -/
theorem common_interval_near_apex_all_placements {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1≤k*q) (shallow : q*q≤1/3)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (nearApex : k*y≤q*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  apply common_interval_near_apex_of_right_branch geo large qPos qHi wide yPos below left right
    nearApex disjoint
  intro rightApex xNeg
  have hPos := yPos.trans below
  have twice : 0≤2*H-y := by linarith only [hPos,below]
  have bound : -x≤q*(2*H-y) := (by linarith only [left] : -x≤k*y).trans nearApex
  have product := mul_le_mul_of_nonneg_left bound (show 0≤2*q by linarith only [qPos])
  have negative := mul_nonpos_of_nonneg_of_nonpos twice
    (show 3*q*q-1≤0 by nlinarith only [shallow])
  have down : 2*q*(-x)+(q*q-1)*(2*H-y)≤0 := by nlinarith only [product,negative]
  exact right_apex_fan_via_near_down geo (by linarith only [large]) qPos wide xNeg yPos below left
    rightApex (Or.inr bound) down disjoint

#print axioms common_interval_via_near_and_apex_down
#print axioms open_fan_via_near_or_corner_down
#print axioms common_interval_right_apex_via_near_down
#print axioms common_interval_near_apex_all_placements

end OMA.S_mo_286155.ObtuseNearApexEscape
