import ObtuseBelowUpperTipFan

namespace OMA.S_mo_286155.ObtuseNearLowerGapFan

open TrapezoidBase ObtuseWedgePhase ObtuseDirectTipAim ObtuseDirectTipEscape
open MirrorEndpointEvents MirrorTipConventions MirrorInteriorLeg AdaptiveApex
open ObtuseReflectingFanCapReturn

private theorem affine_positive_between {a b l h z : ℝ}
    (within : l≤z ∧ z≤h) (lo : 0<a+b*l) (hi : 0<a+b*h) :
    0<a+b*z := by
  by_cases inc : 0≤b
  · exact lo.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left within.1 inc) _)
  · exact hi.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left within.2
      (le_of_not_ge inc)) _)

private theorem virtual_clearance {p q L Y x u h : ℝ}
    (inside : L≤h ∧ h≤Y)
    (left : p*Y<x) (right : x<q*Y)
    (leftCut : p*L<x+(Y-L)*u) (rightCut : x+(Y-L)*u<q*L) :
    p*h<x+(Y-h)*u ∧ x+(Y-h)*u<q*h := by
  constructor
  · have positive := affine_positive_between (a := x+Y*u) (b := -(p+u)) inside
      (by nlinarith only [leftCut]) (by nlinarith only [left])
    nlinarith only [positive]
  · have positive := affine_positive_between (a := -(x+Y*u)) (b := q+u) inside
      (by nlinarith only [rightCut]) (by nlinarith only [right])
    nlinarith only [positive]

/-- An upward ray which starts inside the wedge and lands in its
interior at the lower horizontal mirror has that mirror as its
first contact. -/
theorem first_near_of_inside_landing {ms : Fin 4 → Mirror} {p q H K x y u : ℝ}
    (geo : Layout ms p q H K) (below : y<H) (left : p*y<x) (right : x<q*y)
    (leftAt : p*H<x+(H-y)*u) (rightAt : x+(H-y)*u<q*H)
    (lands : (x+(H-y)*u,H)∈(ms 2).closedSegment) :
    ClosedFirst ms ⟨(x,y),(u,1)⟩ 2 (H-y) := by
  let r : Ray := ⟨(x,y),(u,1)⟩
  let T := H-y
  have tPos : 0<T := sub_pos.mpr below
  have point : advance r.origin r.direction T=(x+T*u,H) := by
    apply Prod.ext
    · rfl
    · dsimp [advance,r,T]
      ring
  refine ⟨⟨tPos,point.symm ▸ lands,transverse_to_horizontal geo.near
    (show (1:ℝ)≠0 by norm_num)⟩,?_⟩
  intro i t early hit
  let z := advance r.origin r.direction t
  have height : z.2=y+t := by simp [z,r,advance]
  have across : z.1=x+t*u := rfl
  have low : z.2<H := by change t<H-y at early; linarith only [height,early]
  have earlyLeft : p*z.2<z.1 := by
    have good := affine_positive_between (a := x-p*y) (b := u-p)
      ⟨hit.1.le,early.le⟩ (by simpa using sub_pos.mpr left)
      (by nlinarith only [leftAt])
    rw [height,across]
    nlinarith only [good]
  have earlyRight : z.1<q*z.2 := by
    have good := affine_positive_between (a := q*y-x) (b := q-u)
      ⟨hit.1.le,early.le⟩ (by simpa using sub_pos.mpr right)
      (by nlinarith only [rightAt])
    rw [height,across]
    nlinarith only [good]
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact earlyLeft.ne (sub_eq_zero.mp (side_at_closed_point geo.left hit.2.1)).symm
  · exact earlyRight.ne (sub_eq_zero.mp (side_at_closed_point geo.right hit.2.1))
  · exact low.ne (level_at_closed_point geo.near hit.2.1)
  · exact (low.trans geo.heights).ne (level_at_closed_point geo.far hit.2.1)

/-- If a descending ray stays inside the wedge down to a lower
bound for the right mirror, only the left mirror can meet it.
A nonascending left reflection then stays below the right mirror. -/
theorem escape_after_near_below_right {ms : Fin 4 → Mirror} {p q H K x u L Y : ℝ}
    (geo : Layout ms p q H K) (cutBelow : L<H) (virtualAbove : H<Y)
    (left : p*Y<x) (right : x<q*Y)
    (leftCut : p*L<x+(Y-L)*u) (rightCut : x+(Y-L)*u<q*L)
    (rightLow : ∀ z∈(ms 1).closedSegment, L≤z.2)
    (nonascending : (reflected (ms 0) (u,-1)).2≤0) :
    EscapesWithReflectingTips ms ⟨(x+(Y-H)*u,H),(u,-1)⟩ := by
  let r : Ray := ⟨(x+(Y-H)*u,H),(u,-1)⟩
  have hit_height (s : ℝ) : (advance r.origin r.direction s).2=H-s := by
    dsimp [r,advance]
    ring
  have hit_across (s : ℝ) : (advance r.origin r.direction s).1=x+(Y-(H-s))*u := by
    dsimp [r,advance]
    ring
  have wedge (s : ℝ) (time : 0<s) (high : L≤(advance r.origin r.direction s).2) :
      let z := advance r.origin r.direction s
      p*z.2<z.1 ∧ z.1<q*z.2 := by
    change p*(advance r.origin r.direction s).2<(advance r.origin r.direction s).1 ∧
      (advance r.origin r.direction s).1<q*(advance r.origin r.direction s).2
    rw [hit_height,hit_across]
    rw [hit_height] at high
    exact virtual_clearance
      ⟨high,by linarith only [time,virtualAbove]⟩ left right leftCut rightCut
  have onlyLeft (i : Fin 4) (s : ℝ) (hit : ClosedContact r (ms i) s) : i=0 := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · rfl
    · have high := rightLow _ hit.2.1
      exact ((wedge s hit.1 high).2.ne
        (sub_eq_zero.mp (side_at_closed_point geo.right hit.2.1))).elim
    · have height := level_at_closed_point geo.near hit.2.1
      rw [hit_height] at height
      linarith only [height,hit.1]
    · have height := level_at_closed_point geo.far hit.2.1
      rw [hit_height] at height
      linarith only [height,hit.1,geo.heights]
  by_cases turns : ∃ s, ClosedContact r (ms 0) s
  · obtain ⟨s,hit⟩ := turns
    have first : ClosedFirst ms r 0 s := by
      refine ⟨hit,?_⟩
      intro j t earlier other
      obtain rfl := onlyLeft j t other
      exact earlier.ne (closed_contact_time_unique other hit)
    let a := afterHit r (ms 0) s
    have start : sideValue p a.origin=0 := side_at_closed_point geo.left hit.2.1
    have cutoff : a.origin.2<L := by
      by_contra! high
      exact (wedge s hit.1 high).1.ne (sub_eq_zero.mp start).symm
    have fromLeft : 0<sideValue p r.origin := by
      have atH := virtual_clearance ⟨cutBelow.le,virtualAbove.le⟩
        left right leftCut rightCut
      exact sub_pos.mpr atH.1
    have incoming : sideValue p r.direction<0 := by
      have relation := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at relation
      by_contra! nonnegative
      exact (add_pos_of_pos_of_nonneg fromLeft (mul_nonneg hit.1.le nonnegative)).ne' relation
    have outward : 0<sideValue p a.direction := by
      change 0<sideValue p (reflected (ms 0) r.direction)
      rw [own_turn geo.left]
      exact neg_pos.mpr incoming
    apply reflect_and_escape first
    refine ⟨[],a,.nil _,?_,?_⟩
    · intro stopped
      exact outward.ne' (by simp [stopped,sideValue])
    · intro j t next
      let z := advance a.origin a.direction t
      have low : z.2<L := by
        have bound : z.2≤a.origin.2 :=
          add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos next.1.le nonascending)
        exact bound.trans_lt cutoff
      rcases index_values j with rfl | rfl | rfl | rfl
      · have signed := side_at_closed_point geo.left next.2.1
        rw [sideValue_advance,start,zero_add] at signed
        exact (mul_pos next.1 outward).ne' signed
      · exact low.not_ge (rightLow z next.2.1)
      · exact (low.trans cutBelow).ne (level_at_closed_point geo.near next.2.1)
      · exact (low.trans (cutBelow.trans geo.heights)).ne (level_at_closed_point geo.far next.2.1)
  · refine ⟨[],r,.nil _,?_,?_⟩
    · intro stopped
      have zero : (-1:ℝ)=0 := congrArg Prod.snd stopped
      norm_num at zero
    · intro j t hit
      obtain rfl := onlyLeft j t hit
      exact turns ⟨t,hit⟩

noncomputable def lowerSlope (ms : Fin 4 → Mirror) (p H x y L : ℝ) : ℝ :=
  max ((min (ms 2).startPoint.1 (ms 2).endPoint.1-x)/(H-y))
    (max ((p*L-x)/(2*H-y-L)) ((p*p-1)/(-2*p)))

noncomputable def upperSlope (ms : Fin 4 → Mirror) (q H x y L : ℝ) : ℝ :=
  min ((max (ms 2).startPoint.1 (ms 2).endPoint.1-x)/(H-y))
    ((q*L-x)/(2*H-y-L))

/-- These five slope bounds certify a family of rays which first
reflect from the lower horizontal mirror. They pass below the
right tilt, even if the left tilt reflects them once more. -/
theorem escape_between_lower_gap_slopes {ms : Fin 4 → Mirror}
    {p q H K x y L u : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (below : y<H) (left : p*y<x) (right : x<q*y) (cutBelow : L<H)
    (rightLow : ∀ z∈(ms 1).closedSegment, L≤z.2)
    (lo : lowerSlope ms p H x y L<u) (hi : u<upperSlope ms q H x y L) :
    EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩ := by
  let Y := 2*H-y
  have rise : 0<H-y := sub_pos.mpr below
  have above : H<Y := by dsimp [Y]; linarith only [below]
  have drop : 0<Y-L := sub_pos.mpr (cutBelow.trans above)
  have leftVirtual : p*Y<x :=
    (mul_lt_mul_of_neg_left (below.trans above) pNeg).trans left
  have rightVirtual : x<q*Y :=
    right.trans (mul_lt_mul_of_pos_left (below.trans above) qPos)
  obtain ⟨capLow,cutLow,angle⟩ := max_lt_iff.mp lo |>.imp_right (fun h => max_lt_iff.mp h)
  obtain ⟨capHigh,cutHigh⟩ := lt_min_iff.mp hi
  have leftL : p*L<x+(Y-L)*u := by
    have bound := (div_lt_iff₀ drop).mp cutLow
    linarith only [bound]
  have rightL : x+(Y-L)*u<q*L := by
    have bound := (lt_div_iff₀ drop).mp cutHigh
    linarith only [bound]
  have inside := virtual_clearance ⟨cutBelow.le,above.le⟩ leftVirtual rightVirtual leftL rightL
  have same : Y-H=H-y := by dsimp [Y]; ring
  rw [same] at inside
  have lands : (x+(H-y)*u,H)∈(ms 2).closedSegment := by
    apply (ObtuseCornerReduction.horizontal_closed geo.near _).mpr
    constructor
    · have lower := (div_lt_iff₀ rise).mp capLow
      linarith only [lower]
    · have upper := (lt_div_iff₀ rise).mp capHigh
      linarith only [upper]
  have first := first_near_of_inside_landing geo below left right inside.1 inside.2 lands
  apply reflect_and_escape first
  have after : afterHit ⟨(x,y),(u,1)⟩ (ms 2) (H-y)=⟨(x+(Y-H)*u,H),(u,-1)⟩ := by
    unfold afterHit
    rw [reflected_base geo.near u 1]
    apply ray_eq
    · apply Prod.ext
      · change x+(H-y)*u=x+(Y-H)*u
        rw [same]
      · dsimp [advance]
        ring
    · rfl
  rw [after]
  apply escape_after_near_below_right geo cutBelow above leftVirtual rightVirtual leftL rightL rightLow
  obtain ⟨_,vertical⟩ := reflection_coordinates geo.left (u,-1)
  have angleBound := (div_lt_iff₀ (show 0< -2*p by linarith only [pNeg])).mp angle
  apply le_of_not_gt
  intro up
  have pos := mul_pos up (AcuteCapRates.denom_pos p)
  rw [vertical] at pos
  dsimp at pos
  nlinarith only [pos,angleBound]

/-- A nonempty intersection of the slope bounds gives an open
interval of directions for the lower-horizontal return route. -/
theorem open_fan_below_right_after_near {ms : Fin 4 → Mirror} {p q H K x y L : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (below : y<H) (left : p*y<x) (right : x<q*y) (cutBelow : L<H)
    (rightLow : ∀ z∈(ms 1).closedSegment, L≤z.2)
    (room : lowerSlope ms p H x y L<upperSlope ms q H x y L) :
    EscapeFan ms (x,y) := by
  let lo := lowerSlope ms p H x y L
  let hi := upperSlope ms q H x y L
  refine ⟨(lo,1),(1,0),hi-lo,sub_pos.mpr room,by norm_num [orientedArea],?_⟩
  intro e inside
  let u := lo+e
  have loLt : lo<u := lt_add_of_pos_right lo inside.1
  have hiLt : u<hi := by
    have step := inside.2
    change e<hi-lo at step
    dsimp only [u]
    linarith only [step]
  have direction : advance (lo,1) (1,0) e=(u,1) := by simp [advance,u,add_comm]
  rw [direction]
  exact escape_between_lower_gap_slopes geo pNeg qPos below left right cutBelow rightLow loLt hiLt

private noncomputable def exampleLeft : Mirror :=
  ⟨(2,-2),(-5/2,5/2),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

private noncomputable def exampleRight : Mirror :=
  ⟨(1,1/2),(6,3),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

private noncomputable def exampleNear : Mirror :=
  ⟨(-19/10,2),(7/2,2),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

private noncomputable def exampleFar : Mirror :=
  ⟨(-6,4),(9,4),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

noncomputable def wideNearExample (i : Fin 4) : Mirror :=
  if i=0 then exampleLeft else if i=1 then exampleRight else if i=2 then exampleNear else exampleFar

private theorem example_at_left : wideNearExample 0=exampleLeft := rfl
private theorem example_at_right : wideNearExample 1=exampleRight := rfl
private theorem example_at_near : wideNearExample 2=exampleNear := rfl
private theorem example_at_far : wideNearExample 3=exampleFar := rfl

private theorem example_layout : Layout wideNearExample (-1) 2 2 4 := by
  constructor <;> norm_num [side,base,example_at_left,example_at_right,example_at_near,
    example_at_far,exampleLeft,exampleRight,exampleNear,exampleFar]

theorem wide_near_example_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (wideNearExample i).closedSegment (wideNearExample j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro z onI onJ
  obtain ⟨a,loA,hiA,atA⟩ := onI
  obtain ⟨b,loB,hiB,atB⟩ := onJ
  have X := congrArg Prod.fst (atA.symm.trans atB)
  have Y := congrArg Prod.snd (atA.symm.trans atB)
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact different rfl
  all_goals
    norm_num [advance,Mirror.tangent,example_at_left,example_at_right,example_at_near,
      example_at_far,exampleLeft,exampleRight,exampleNear,exampleFar] at X Y <;>
    linarith only [loA,hiA,loB,hiB,X,Y]

theorem wide_near_covers_both_upper_tip_projections :
    let l := max (wideNearExample 0).startPoint.2 (wideNearExample 0).endPoint.2
    let r := max (wideNearExample 1).startPoint.2 (wideNearExample 1).endPoint.2
    let cₗ := 1/10+(2-1)*(((-1)*l-1/10)/(l-1))
    let cᵣ := 1/10+(2-1)*((2*r-1/10)/(r-1))
    2<l ∧ 2<r ∧
      min (wideNearExample 2).startPoint.1 (wideNearExample 2).endPoint.1<cₗ ∧
      cᵣ<max (wideNearExample 2).startPoint.1 (wideNearExample 2).endPoint.1 := by
  norm_num [example_at_left,example_at_right,example_at_near,exampleLeft,exampleRight,
    exampleNear,max_def,min_def]

/-- The cap covers the projections of both tall upper tips, but the
reflected lower-gap slopes give explicit escaping directions. -/
theorem wide_near_example_escape {u : ℝ} (lo : 0<u) (hi : u<9/25) :
    EscapesWithReflectingTips wideNearExample ⟨(1/10,1),(u,1)⟩ := by
  apply escape_between_lower_gap_slopes (L := 1/2) example_layout
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro z member
    have low := (ObtusePairedTipContinuations.closed_point_height_bounds member).1
    norm_num [example_at_right,exampleRight,min_def] at low
    exact low
  · norm_num [lowerSlope,example_at_near,exampleNear,max_def,min_def]
    exact lo
  · norm_num [upperSlope,example_at_near,exampleNear,max_def,min_def]
    exact hi

#print axioms first_near_of_inside_landing
#print axioms escape_after_near_below_right
#print axioms escape_between_lower_gap_slopes
#print axioms open_fan_below_right_after_near
#print axioms wide_near_example_disjoint
#print axioms wide_near_covers_both_upper_tip_projections
#print axioms wide_near_example_escape

end OMA.S_mo_286155.ObtuseNearLowerGapFan
