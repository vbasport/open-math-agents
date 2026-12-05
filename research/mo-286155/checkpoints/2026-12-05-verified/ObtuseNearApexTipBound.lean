import ObtuseNearApexOffsetFan

namespace OMA.S_mo_286155.ObtuseNearApexEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg AdaptiveApex MirrorEndpointPerturbation MirrorClearPath ObtuseDirectTipAim
open ObtuseDirectApexRegion ObtuseApexEscapeFan ReflectingCornerEscapeFan

private theorem right_near_corner_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (noFan : ¬EscapeFan ms (x,y)) : (q*H,H)∈(ms 1).closedSegment := by
  by_contra missing
  exact noFan (near_corner_escape_fan geo pNeg qPos yPos below left right missing)

/-- A layout without an escape fan has a strictly positive opposing
endpoint height when the left mirror contains the apex. -/
theorem right_tip_above_apex_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    0<min (ms 1).startPoint.2 (ms 1).endPoint.2 := by
  have nearCorner := right_near_corner_of_no_fan geo pNeg qPos yPos below left right noFan
  by_contra! low
  have high := (yPos.trans below).le.trans (height_range nearCorner).2
  have member : (q*0,0)∈(ms 1).closedSegment :=
    ObtuseDirectTipEscape.tilted_closed geo.right low high
  exact Set.disjoint_left.mp disjoint apex (by simpa only [mul_zero] using member)

private theorem critical_shift_geometry_of_no_fan {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (coverage : sourceCutoff k q≤k ∨ K≤2*H)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let C := sourceCutoff k q
    let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
    let c := x-C*(H-y)
    C<q ∧ C*(2*H-y)<x ∧ 0<L ∧ (-k)*H<c ∧ c<q*H ∧ (c,H)∈(ms 2).reflectingSegment := by
  let C := sourceCutoff k q
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  let V := 2*H-y
  let b := H-y
  let c := x-C*b
  have hPos := yPos.trans below
  have bPos : 0<b := sub_pos.mpr below
  have vAbove : y<V := by dsimp [V]; linarith only [below]
  have vPos := yPos.trans vAbove
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) yPos).trans_le xLo
  have oppPos : 0<L := right_tip_above_apex_of_no_fan geo (neg_neg_of_pos kPos) qPos
    yPos below left right (MirrorSeparation.reflecting_closed apex) (disjoint 0 1 (by decide)) noFan
  have beyond : C*V<x := by
    by_contra! bound
    have cap : K≤2*H ∨ x≤k*V := by
      rcases coverage with flat | close
      · exact Or.inr (bound.trans (mul_le_mul_of_nonneg_right flat vPos.le))
      · exact Or.inl close
    exact noFan (open_fan_via_near_or_corner_cutoff geo kPos qPos wide xLo yPos below
      right apex cap bound disjoint)
  obtain ⟨cutLeft,cutRight⟩ := cutoff_bounds kPos qPos wide
  have smaller : C<q := lt_of_le_of_ne cutRight (by
    intro equal
    rw [show C=q from equal] at beyond
    exact (beyond.trans right).not_ge (mul_le_mul_of_nonneg_left vAbove.le qPos.le))
  have cRight : c<q*H := by
    have lower : -q<C := negative_right_slope_below_cutoff kPos wide
    dsimp [c]
    nlinarith only [right,mul_lt_mul_of_pos_right lower bPos]
  have den : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have leftBracket : C*(K-y)<k*K+x := by
    rcases coverage with compare | close
    · have times := mul_le_mul_of_nonneg_right compare den.le
      nlinarith only [times,mul_pos kPos yPos,xLo]
    · by_cases compare : C≤k
      · have times := mul_le_mul_of_nonneg_right compare den.le
        nlinarith only [times,mul_pos kPos yPos,xLo]
      · have times := mul_le_mul_of_nonneg_left close (sub_nonneg.mpr (le_of_not_ge compare))
        dsimp [V] at beyond
        nlinarith only [times,beyond,mul_pos kPos hPos]
  have rightBracket : x-q*K<C*(K-y) := by
    have lower : -q<C := negative_right_slope_below_cutoff kPos wide
    have times := mul_lt_mul_of_pos_right lower den
    nlinarith only [right,times]
  have aimLow : x+(H-y)*((-k)*K-x)/(K-y)<c := by
    have low : b*((-k)*K-x)/(K-y)< -(C*b) :=
      (div_lt_iff₀ den).mpr (by nlinarith only [mul_lt_mul_of_pos_right leftBracket bPos])
    linarith only [show b*((-k)*K-x)/(K-y)< -(C*b) from low]
  have aimHigh : c<x+(H-y)*(q*K-x)/(K-y) := by
    have high : -(C*b)<b*(q*K-x)/(K-y) :=
      (lt_div_iff₀ den).mpr (by nlinarith only [mul_lt_mul_of_pos_right rightBracket bPos])
    linarith only [show -(C*b)<b*(q*K-x)/(K-y) from high]
  obtain ⟨_,l,r⟩ := corners_of_no_fan geo (neg_neg_of_pos kPos) qPos yPos below
    (by nlinarith only [wide]) left right disjoint noFan
  have hit : (c,H)∈(ms 2).reflectingSegment :=
    horizontal_interior_of_strict_bounds geo.near
      (((ObtuseCornerReduction.horizontal_closed geo.near _).mp l).1.trans_lt aimLow)
      (aimHigh.trans_le ((ObtuseCornerReduction.horizontal_closed geo.near _).mp r).2)
  have cLeft : (-k)*H<c := by
    have product := mul_lt_mul_of_pos_right cutLeft hPos
    change C*(2*H-y)<x at beyond
    change (-k)*H<x-C*(H-y)
    nlinarith only [product,beyond]
  exact ⟨smaller,beyond,oppPos,cLeft,cRight,hit⟩

/-- In a layout with no escape fan, the opposing mirror must reach
the support crossing of the critical shifted near-mirror ray. -/
theorem right_tip_bound_of_no_fan {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (coverage : sourceCutoff k q≤k ∨ K≤2*H)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let C := sourceCutoff k q
    let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
    C<q ∧ C*(2*H-y)<x ∧ 0<L ∧ L≤(x-C*(2*H-y))/(q-C) := by
  let C := sourceCutoff k q
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  let V := 2*H-y
  let b := H-y
  let c := x-C*b
  have hPos := yPos.trans below
  have vPos : 0<V := by dsimp [V]; linarith only [below,hPos]
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) yPos).trans_le xLo
  obtain ⟨smaller,beyond,oppPos,_,cRight,hit⟩ :=
    critical_shift_geometry_of_no_fan geo kPos qPos wide xLo yPos below right apex coverage
      disjoint noFan
  have cutLeft := (cutoff_bounds kPos qPos wide).1
  let d₀ := x-C*V
  have offset : 0<d₀ := sub_pos.mpr beyond
  have shifted : H*x/V+b/V*d₀=c := by
    field_simp [vPos.ne']
    dsimp [d₀,V,b,c]
    ring
  have aimRate : d₀<x-(-k)*V := by
    have product := mul_lt_mul_of_pos_right cutLeft vPos
    dsimp [d₀]
    nlinarith only [product]
  have outward : x-d₀≤C*V := by dsimp [d₀]; linarith
  have bound : L≤d₀/(q-C) := by
    by_contra! high
    have exceeds : d₀<L*(q-C) := (div_lt_iff₀ (sub_pos.mpr smaller)).mp high
    have gap : V*d₀<L*(d₀-(x-q*V)) := by
      have eq : d₀-(x-q*V)=V*(q-C) := by dsimp [d₀]; ring
      rw [eq]
      nlinarith only [mul_lt_mul_of_pos_right exceeds vPos]
    have hitShift : (H*x/V+b/V*d₀,H)∈(ms 2).reflectingSegment := by rwa [shifted]
    have sideShift : H*x/V+b/V*d₀<q*H := by rwa [shifted]
    exact noFan (open_fan_via_near_at_offset geo kPos qPos wide yPos below left right
      offset outward aimRate gap sideShift hitShift)
  exact ⟨smaller,beyond,oppPos,bound⟩

/-- In a layout without an escape fan, a one-sided interval of shifted
aims reflects inside both the near mirror and the opposing tilted mirror. -/
theorem right_prefix_after_shift_of_no_fan {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (coverage : sourceCutoff k q≤k ∨ K≤2*H)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let c := x-sourceCutoff k q*(H-y)
    ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ, ∃ stop : Ray,
      ClearPrefix ms ⟨(x,y),(c+e-x,H-y)⟩ [2,1] stop ∧
        min (ms 1).startPoint.2 (ms 1).endPoint.2<stop.origin.2 ∧ stop.origin.2<H ∧
        sideValue q stop.origin=0 ∧ 0<sideValue (-k) stop.origin ∧
        stop.direction=reflected (ms 1) (c+e-x,-(H-y)) := by
  let C := sourceCutoff k q
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  let b := H-y
  let V := 2*H-y
  let c := x-C*b
  have hPos := yPos.trans below
  have bPos : 0<b := sub_pos.mpr below
  have hV : H<V := by dsimp [V]; linarith only [below]
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) yPos).trans_le xLo
  obtain ⟨smaller,beyond,tipPos,cLeft,cRight,near⟩ :=
    critical_shift_geometry_of_no_fan geo kPos qPos wide xLo yPos below right apex coverage
      disjoint noFan
  obtain ⟨_,_,_,tipBound⟩ := right_tip_bound_of_no_fan geo kPos qPos wide xLo yPos below right
    apex coverage disjoint noFan
  have nearCorner := right_near_corner_of_no_fan geo (neg_neg_of_pos kPos) qPos yPos below
    left right noFan
  have top : H≤max (ms 1).startPoint.2 (ms 1).endPoint.2 := (height_range nearCorner).2
  let h₀ := (x-C*V)/(q-C)
  have gPos := sub_pos.mpr smaller
  have h₀Eq : h₀*(q-C)=x-C*V := div_mul_cancel₀ _ gPos.ne'
  have h₀Hi : h₀<H := by
    apply (div_lt_iff₀ gPos).mpr
    change c<q*H at cRight
    dsimp [c,b,V] at cRight ⊢
    nlinarith only [cRight]
  let B := b*(q-C)
  have BPos : 0<B := mul_pos bPos gPos
  have base : B*h₀=b*(x-C*V) := by
    dsimp only [B]
    rw [mul_assoc,mul_comm (q-C) h₀,h₀Eq]
  let hi := max (ms 2).startPoint.1 (ms 2).endPoint.1
  have room := ObtuseNearEndpointJump.horizontal_reflecting_range geo.near near
  let δ := min (q*H-c) (hi-c)
  change ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ, ∃ stop : Ray,
      ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1] stop ∧ L<stop.origin.2 ∧ stop.origin.2<H ∧
      sideValue q stop.origin=0 ∧ 0<sideValue (-k) stop.origin ∧
      stop.direction=reflected (ms 1) (c+e-x,-b)
  refine ⟨δ,lt_min (sub_pos.mpr cRight) (sub_pos.mpr room.2),?_⟩
  intro e span
  let z := c+e
  let r : Ray := ⟨(x,y),(z-x,b)⟩
  let a : Ray := ⟨(z,H),(z-x,-b)⟩
  have moves : c<z := lt_add_of_pos_right _ span.1
  have zLeft : (-k)*H<z := cLeft.trans moves
  have zRight : z<q*H := by
    have space := span.2.trans_le (min_le_left (q*H-c) (hi-c))
    dsimp [z]
    linarith only [space]
  have zHi : z<hi := by
    have space := span.2.trans_le (min_le_right (q*H-c) (hi-c))
    dsimp [z]
    linarith only [space]
  have present : (z,H)∈(ms 2).reflectingSegment :=
    horizontal_interior_of_strict_bounds geo.near (room.1.trans moves) zHi
  obtain ⟨first,after⟩ := near_contact_at geo below left right zLeft zRight
    (MirrorSeparation.reflecting_closed present)
  change ClosedFirst ms r 2 1 at first
  change afterHit r (ms 2) 1=a at after
  have landing : advance r.origin r.direction 1=(z,H) := congrArg Ray.origin after
  have firstPath : ClearPrefix ms r [2] a := by
    rw [←after]
    exact extend_at_interior_contact .nil first (landing.symm ▸ present)
  let h := (B*h₀+e*V)/(B+e)
  have denom : 0<B+e := add_pos BPos span.1
  have hEq : h*(B+e)=B*h₀+e*V := div_mul_cancel₀ _ denom.ne'
  have hLo : h₀<h := (lt_div_iff₀ denom).mpr (by
    nlinarith only [mul_lt_mul_of_pos_right (h₀Hi.trans hV) span.1])
  have hHi : h<H := by
    apply (div_lt_iff₀ denom).mpr
    have margin := mul_lt_mul_of_pos_right zRight bPos
    change (c+e)*b<q*H*b at margin
    dsimp [V,c,b,B] at base margin ⊢
    nlinarith only [base,margin]
  have inRight : (q*h,h)∈(ms 1).reflectingSegment := by
    have lower : L<h := tipBound.trans_lt hLo
    have upper := hHi.trans_le top
    have closed := ObtuseDirectTipEscape.tilted_closed geo.right lower.le upper.le
    by_contra misses
    rcases tip_of_closed_not_interior closed misses with atStart | atEnd
    · have height : h=(ms 1).startPoint.2 := congrArg Prod.snd atStart
      rcases le_total (ms 1).startPoint.2 (ms 1).endPoint.2 with order | order
      · have impossible : (ms 1).startPoint.2<(ms 1).startPoint.2 := by
          simpa only [L,min_eq_left order,height] using lower
        exact lt_irrefl _ impossible
      · have impossible : (ms 1).startPoint.2<(ms 1).startPoint.2 := by
          simpa only [max_eq_left order,height] using upper
        exact lt_irrefl _ impossible
    · have height : h=(ms 1).endPoint.2 := congrArg Prod.snd atEnd
      rcases le_total (ms 1).startPoint.2 (ms 1).endPoint.2 with order | order
      · have impossible : (ms 1).endPoint.2<(ms 1).endPoint.2 := by
          simpa only [max_eq_right order,height] using upper
        exact lt_irrefl _ impossible
      · have impossible : (ms 1).endPoint.2<(ms 1).endPoint.2 := by
          simpa only [L,min_eq_right order,height] using lower
        exact lt_irrefl _ impossible
  let t := (H-h)/b
  have tPos : 0<t := div_pos (sub_pos.mpr hHi) bPos
  have arrival : advance a.origin a.direction t=(q*h,h) := by
    apply Prod.ext
    · have eq : b*z+(H-h)*(z-x)=b*(q*h) := by
        dsimp [z,c,V,B,b] at base hEq ⊢
        nlinarith only [hEq,base]
      change z+((H-h)/b)*(z-x)=q*h
      field_simp [bPos.ne']
      nlinarith only [eq]
    · change H+((H-h)/b)*(-b)=h
      field_simp [bPos.ne']
      ring
  have rate : sideValue q a.direction=B+e := by
    dsimp [a,sideValue,z,c,B]
    ring
  have hitClosed : ClosedContact a (ms 1) t :=
    ⟨tPos,arrival.symm ▸ (MirrorSeparation.reflecting_closed inRight),
      transverse_to_tilt geo.right (by rw [rate]; exact denom.ne')⟩
  have hPositive : 0<h := tipPos.trans (tipBound.trans_lt hLo)
  have endLeft : 0<sideValue (-k) (q*h,h) := by
    dsimp [sideValue]
    nlinarith only [mul_pos (add_pos kPos qPos) hPositive]
  have endRight : sideValue q (q*h,h)=0 := sub_self _
  have stop : InTriangle (-k) q H (q*h,h) := ⟨endLeft.le,endRight.le,hHi.le⟩
  have second := first_of_leg geo hitClosed ⟨(sub_pos.mpr zLeft).le,(sub_neg.mpr zRight).le,le_rfl⟩
    (arrival.symm ▸ stop) (Or.inl (sub_pos.mpr zLeft)) (Or.inl (sub_neg.mpr zRight))
    (Or.inr (by rw [arrival]; exact hHi))
  have full := extend_at_interior_contact firstPath second (arrival.symm ▸ inRight)
  refine ⟨afterHit a (ms 1) t,full,?_,?_,?_,?_,rfl⟩
  · change L<(advance a.origin a.direction t).2
    rw [arrival]
    exact tipBound.trans_lt hLo
  · change (advance a.origin a.direction t).2<H
    rwa [arrival]
  · change sideValue q (advance a.origin a.direction t)=0
    rwa [arrival]
  · change 0<sideValue (-k) (advance a.origin a.direction t)
    rwa [arrival]

theorem contact_after_interior_prefix_of_no_fan {ms : Fin 4 → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin 4)} {a : Ray}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word a) (noFan : ¬EscapeFan ms o) :
    ∃ j t, ClosedContact a (ms j) t := by
  by_contra! clear
  obtain ⟨δ,positive,escapes⟩ := MirrorEscapeStability.both_escape_near_clear_path
    axis outside disjoint path clear
  apply noFan
  refine ⟨(h,u),(0,1),δ,positive,?_,?_⟩
  · simpa [orientedArea] using axis
  · intro e span
    have near : |(u+e)-u|<δ := by
      rw [add_sub_cancel_left,abs_of_pos span.1]
      exact span.2
    obtain ⟨_,_,_,escape,_⟩ := escapes (u+e) near
    simpa [advance] using escape

/-- When the cutoff rates point into the wedge after the opposing
reflection, the shifted interval in a hypothetical trap must reach
a horizontal mirror as its next contact. -/
theorem shifted_prefix_reaches_cap_of_no_fan {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (coverage : sourceCutoff k q≤k ∨ K≤2*H)
    (returnRate : sourceCutoff k q+sourceCutoff q k≤0)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let c := x-sourceCutoff k q*(H-y)
    ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ, ∃ stop : Ray,
      ClearPrefix ms ⟨(x,y),(c+e-x,H-y)⟩ [2,1] stop ∧
      0<stop.direction.2 ∧ ∃ j t, (j=2 ∨ j=3) ∧ ClosedFirst ms stop j t := by
  let C := sourceCutoff k q
  let D := sourceCutoff q k
  let b := H-y
  let c := x-C*b
  have bPos : 0<b := sub_pos.mpr below
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) yPos).trans_le xLo
  obtain ⟨δ,positive,prefixFor⟩ := right_prefix_after_shift_of_no_fan geo kPos qPos wide
    xLo yPos below right apex coverage disjoint noFan
  let room := if 0<C*b then C*b else 1
  have roomPos : 0<room := by dsimp [room]; split <;> positivity
  refine ⟨min δ room,lt_min positive roomPos,?_⟩
  intro e span
  obtain ⟨a,path,_,heightHi,qOrigin,pOrigin,direction⟩ :=
    prefixFor e ⟨span.1,span.2.trans_le (min_le_left _ _)⟩
  have incoming : c+e-x=e-C*b := by dsimp [c]; ring
  have axis : c+e-x≠0 := by
    rw [incoming]
    by_cases sign : 0<C*b
    · have bound := span.2.trans_le (min_le_right δ room)
      have tight : e<C*b := by simpa [room,sign] using bound
      exact (sub_neg.mpr tight).ne
    · exact (sub_pos.mpr ((le_of_not_gt sign).trans_lt span.1)).ne'
  obtain ⟨j,t,contact⟩ := contact_after_interior_prefix_of_no_fan axis
    (source_outside_layout geo left right below) disjoint path noFan
  have rightClear (s : ℝ) : ¬ClosedContact a (ms 1) s := by
    intro hit
    have qRate : sideValue q a.direction<0 := by
      rw [direction,own_turn geo.right]
      have smaller := (cutoff_bounds kPos qPos wide).2
      have gain := mul_nonneg (sub_nonneg.mpr smaller) bPos.le
      change -((c+e-x)-q*(-b))<0
      rw [incoming]
      nlinarith only [span.1,gain]
    have on := side_at_closed_point geo.right hit.2.1
    rw [sideValue_advance,qOrigin,zero_add] at on
    exact (mul_neg_of_pos_of_neg hit.1 qRate).ne on
  have jRight : j≠1 := fun eq => rightClear t (eq ▸ contact)
  have pRate : 0<sideValue (-k) a.direction := by
    let A := q*q-1+2*q*k
    have aPos : 0<A := by dsimp [A]; nlinarith only [wide,sq_nonneg q]
    have eq : D*A=2*q-k*(q*q-1) := by
      unfold D sourceCutoff
      exact div_mul_cancel₀ _ aPos.ne'
    have coords := ObtuseDirectTipEscape.reflection_coordinates geo.right (c+e-x,-b)
    have first := coords.1
    have second := coords.2
    change (reflected (ms 1) (c+e-x,-b)).1*(1+q*q)=(q*q-1)*(c+e-x)+2*q*(-b) at first
    change (reflected (ms 1) (c+e-x,-b)).2*(1+q*q)=2*q*(c+e-x)+(1-q*q)*(-b) at second
    have scaled : sideValue (-k) a.direction*(1+q*q)=A*(e-(C+D)*b) := by
      rw [direction]
      dsimp [sideValue,A]
      rw [incoming] at first second ⊢
      nlinarith only [first,congrArg (fun z : ℝ => k*z) second,
        congrArg (fun z : ℝ => b*z) eq]
    have extra : 0<e-(C+D)*b := by
      linarith only [span.1,mul_nonpos_of_nonpos_of_nonneg returnRate bPos.le]
    apply pos_of_mul_pos_left _ (AcuteCapRates.denom_pos q).le
    rw [scaled]
    exact mul_pos aPos extra
  have leftClear (s : ℝ) : ¬ClosedContact a (ms 0) s := by
    intro hit
    have on := side_at_closed_point geo.left hit.2.1
    rw [sideValue_advance] at on
    exact (add_pos pOrigin (mul_pos hit.1 pRate)).ne' on
  have jLeft : j≠0 := fun eq => leftClear t (eq ▸ contact)
  have indices (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases values with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have cap : j=2 ∨ j=3 := ((indices j).resolve_left jLeft).resolve_left jRight
  have atCap : H≤(advance a.origin a.direction t).2 := by
    rcases cap with rfl | rfl
    · exact (level_at_closed_point geo.near contact.2.1).symm.le
    · exact geo.heights.le.trans (level_at_closed_point geo.far contact.2.1).symm.le
  have up : 0<a.direction.2 := by
    change H≤a.origin.2+t*a.direction.2 at atCap
    exact pos_of_mul_pos_right (by linarith only [atCap,heightHi] : 0<t*a.direction.2) contact.1.le
  by_cases nearHit : ∃ s, ClosedContact a (ms 2) s
  · obtain ⟨s,nearContact⟩ := nearHit
    refine ⟨a,path,up,2,s,Or.inl rfl,nearContact,?_⟩
    intro i u early hit
    rcases indices i with rfl | rfl | rfl | rfl
    · exact leftClear u hit
    · exact rightClear u hit
    · exact early.ne (closed_contact_time_unique hit nearContact)
    · have atFar := level_at_closed_point geo.far hit.2.1
      have atNear := level_at_closed_point geo.near nearContact.2.1
      change a.origin.2+u*a.direction.2=K at atFar
      change a.origin.2+s*a.direction.2=H at atNear
      linarith only [atFar,atNear,geo.heights,mul_lt_mul_of_pos_right early up]
  · have farContact : ClosedContact a (ms 3) t := by
      rcases cap with rfl | rfl
      · exact (nearHit ⟨t,contact⟩).elim
      · exact contact
    refine ⟨a,path,up,3,t,Or.inr rfl,farContact,?_⟩
    intro i u early hit
    rcases indices i with rfl | rfl | rfl | rfl
    · exact leftClear u hit
    · exact rightClear u hit
    · exact nearHit ⟨u,hit⟩
    · exact early.ne (closed_contact_time_unique hit farContact)

#print axioms right_tip_bound_of_no_fan
#print axioms right_prefix_after_shift_of_no_fan
#print axioms shifted_prefix_reaches_cap_of_no_fan

end OMA.S_mo_286155.ObtuseNearApexEscape
