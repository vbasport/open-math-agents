import ObtuseDownwardReturnCoverage

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorEndpointPerturbation AdaptiveApex
open MirrorClearPath MirrorEndpointEvents MirrorTipConventions ObtuseDirectTipAim ObtuseNearApexEscape
open ObtuseApexEscapeFan ObtuseFarGapReturn
open ObtuseDirectApexRegion (sourceCutoff)

private theorem right_contact_height_after_horizontal
    {m : Mirror} {q P M t : ℝ} {w : Point} (line : side m q 0)
    (up : 0<w.2) (rate : 0<w.1+q*w.2)
    (contact : ClosedContact ⟨((P*w.1-M)/w.2,P),(w.1,-w.2)⟩ m t) :
    let X := (P*w.1-M)/w.2
    let Y := (2*P*w.1-M)/(w.1+q*w.2)
    advance (X,P) (w.1,-w.2) t=(q*Y,Y) := by
  let X := (P*w.1-M)/w.2
  let Y := (2*P*w.1-M)/(w.1+q*w.2)
  have on := side_at_closed_point line contact.2.1
  change X+t*w.1-q*(P+t*(-w.2))=0 at on
  have land : (P-t*w.2)*(w.1+q*w.2)=2*P*w.1-M := by
    have scaled := congrArg (fun u : ℝ => u*w.2) on
    have xEq : X*w.2=P*w.1-M := div_mul_cancel₀ _ up.ne'
    nlinarith only [scaled,xEq]
  have level : P-t*w.2=Y := (eq_div_iff rate.ne').mpr land
  apply Prod.ext
  · change X+t*w.1=q*Y
    nlinarith only [on,congrArg (fun h : ℝ => q*h) level]
  · change P+t*(-w.2)=Y
    linarith only [level,show t*(-w.2)= -(t*w.2) by ring]

/-- If the downward return looks only toward the right tilt, and
its descent from the far horizontal level would pass right of the
near segment, the fifth hit is on the right tilt for every small
positive displacement in a layout without an escape interval. -/
theorem fixed_right_fifth_reflection_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (crossesBelow :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let A := q*q-1+2*q*k
      let F := (A*s+(2*q-k*(q*q-1)))*(H-y)
      (1+q*q)*((H-y)*(x-s*(2*H-y)))<H*F)
    (towardHorizontals :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      0<v.2 ∧ sideValue q v<0)
    (descendsRight :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      k*v.2<v.1)
    (farClearsNear :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      let N := (H-y)*(x-s*(2*H-y))
      q*H*v.2<(2*K-H)*v.1-N)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
    let b := H-y
    let V := 2*H-y
    let N := b*(x-s*V)
    let c := x-s*b
    let v := shiftedReturnDirection ms b s 0
    let d := reflected (ms 0) (reflected (ms 1) (1,0))
    ∃ (j : Fin 4) (P : ℝ), ((j=2 ∧ P=H) ∨ (j=3 ∧ P=K)) ∧
      (j=2 ↔ horizontalCoversOnRight (ms 2) H N V v d) ∧
      ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ,
        let w := shiftedReturnDirection ms b s e
        let Y := (2*P*w.1-(N+e*V))/(w.1+q*w.2)
        (q*Y,Y)∈(ms 1).reflectingSegment ∧ Y<P ∧ 0<w.2 ∧
          ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1,0,j,1]
            ⟨(q*Y,Y),reflected (ms 1) (w.1,-w.2)⟩ := by
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let b := H-y
  let V := 2*H-y
  let N := b*(x-s*V)
  let c := x-s*b
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  change k*v.2<v.1 at descendsRight
  change q*H*v.2<(2*K-H)*v.1-N at farClearsNear
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans_le xLo
  have nearExtent := ObtuseApexDeparture.near_right_extent_of_no_fan geo kPos qPos wide
    yPos below left right disjoint noFan
  obtain ⟨j,P,chosen,nearIff,δ,δPos,forShift⟩ := fixed_fourth_reflection_of_no_fan
    geo kPos qPos wide xLo yPos below right apex crossesBelow towardHorizontals disjoint noFan
  have leftMargin : 0<(v.1-k*v.2)+(d.1-k*d.2)*0 := by
    simpa only [mul_zero,add_zero] using sub_pos.mpr descendsRight
  have nearMargin : 0<((2*K-H)*v.1-N-q*H*v.2)+((2*K-H)*d.1-V-q*H*d.2)*0 := by
    simpa only [mul_zero,add_zero] using sub_pos.mpr farClearsNear
  obtain ⟨ε,εPos,stays⟩ := (affine_positive leftMargin).and (affine_positive nearMargin)
  let limit := if 0<s*b then s*b else 1
  have limitPos : 0<limit := by dsimp [limit]; split <;> positivity
  let radius := min (min δ ε) limit
  have radiusPos : 0<radius := lt_min (lt_min δPos εPos) limitPos
  refine ⟨j,P,chosen,nearIff,radius,radiusPos,?_⟩
  intro e span
  have eδ : e<δ := span.2.trans_le ((min_le_left _ _).trans (min_le_left δ ε))
  have eε : |e-0|<ε := by
    rw [sub_zero,abs_of_pos span.1]
    exact span.2.trans_le ((min_le_left _ _).trans (min_le_right δ ε))
  obtain ⟨leftStays,nearStays⟩ := stays e eε
  obtain ⟨up,startLeft,_,path⟩ := forShift e ⟨span.1,eδ⟩
  let w := shiftedReturnDirection ms b s e
  let M := N+e*V
  let X := (P*w.1-M)/w.2
  let a : Ray := ⟨(X,P),(w.1,-w.2)⟩
  change 0<w.2 at up
  have wEq : w=(v.1+e*d.1,v.2+e*d.2) := shiftedReturnDirection_affine ms b s e
  have rateLeft : 0<sideValue (-k) a.direction := by
    change 0<w.1-(-k)*(-w.2)
    rw [wEq]
    nlinarith only [leftStays]
  have rateRight : 0<w.1+q*w.2 := by
    change 0<w.1-(-k)*(-w.2) at rateLeft
    nlinarith only [rateLeft,mul_pos kPos up,mul_pos qPos up]
  have nearBeyond : q*H*w.2<(2*K-H)*w.1-M := by
    rw [wEq]
    dsimp [M]
    nlinarith only [nearStays]
  have clear (i : Fin 4) (other : i≠1) (t : ℝ) : ¬ClosedContact a (ms i) t := by
    intro hit
    have down : 0<t*w.2 := mul_pos hit.1 up
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at on
      exact (add_pos startLeft (mul_pos hit.1 rateLeft)).ne' on
    · exact other rfl
    · have level := level_at_closed_point geo.near hit.2.1
      change P+t*(-w.2)=H at level
      rcases chosen with ⟨_,h⟩ | ⟨_,h⟩
      · nlinarith only [level,h,down]
      · have xEq : X*w.2=P*w.1-M := div_mul_cancel₀ _ up.ne'
        have atX : (advance a.origin a.direction t).1*w.2=(2*K-H)*w.1-M := by
          change (X+t*w.1)*w.2=_
          nlinarith only [xEq,congrArg (fun z : ℝ => z*w.1) level,
            congrArg (fun z : ℝ => z*w.1) h]
        have on : ((advance a.origin a.direction t).1,H)∈(ms 2).closedSegment := by
          have yEq : (advance a.origin a.direction t).2=H := level
          rw [←yEq]
          exact hit.2.1
        have upper := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp on).2
        have bound := (mul_le_mul_of_nonneg_right upper up.le).trans_lt
          (mul_lt_mul_of_pos_right nearExtent up)
        rw [atX] at bound
        exact nearBeyond.not_gt bound
    · have level := level_at_closed_point geo.far hit.2.1
      change P+t*(-w.2)=K at level
      rcases chosen with ⟨_,h⟩ | ⟨_,h⟩
      · nlinarith only [level,h,down,geo.heights]
      · nlinarith only [level,h,down]
  have axis : c+e-x≠0 := by
    rw [show c+e-x=e-s*b by dsimp [c]; ring]
    by_cases pos : 0<s*b
    · have smallAxis : e<s*b := by
        simpa only [limit,if_pos pos] using span.2.trans_le (min_le_right (min δ ε) limit)
      exact (sub_neg.mpr smallAxis).ne
    · exact (sub_pos.mpr ((le_of_not_gt pos).trans_lt span.1)).ne'
  have path' : ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1,0,j] a := path
  obtain ⟨t,first,interior⟩ := forced_next_interior axis
    (source_outside_layout geo left right below) disjoint path' noFan clear
  let Y := (2*P*w.1-M)/(w.1+q*w.2)
  have arrival : advance a.origin a.direction t=(q*Y,Y) :=
    right_contact_height_after_horizontal geo.right up rateRight first.1
  have height : Y<P := by
    have yEq := congrArg Prod.snd arrival
    change P+t*(-w.2)=Y at yEq
    linarith only [yEq,mul_pos first.1.1 up]
  have lands : (q*Y,Y)∈(ms 1).reflectingSegment := by
    rw [←arrival]
    exact interior
  have tail := extend_at_interior_contact path' first interior
  have next : afterHit a (ms 1) t=(⟨(q*Y,Y),reflected (ms 1) (w.1,-w.2)⟩ : Ray) := by
    change (⟨advance a.origin a.direction t,reflected (ms 1) (w.1,-w.2)⟩ : Ray)=_
    rw [arrival]
  rw [next] at tail
  exact ⟨lands,height,up,tail⟩

#print axioms fixed_right_fifth_reflection_of_no_fan

/-- In the far-return branch, a right contact above the near level
followed by an upward direction inside both supports forces the
sixth interior reflection to be on the far horizontal segment. -/
theorem fixed_far_sixth_reflection_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (crossesBelow :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let A := q*q-1+2*q*k
      let F := (A*s+(2*q-k*(q*q-1)))*(H-y)
      (1+q*q)*((H-y)*(x-s*(2*H-y)))<H*F)
    (towardHorizontals :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      0<v.2 ∧ sideValue q v<0)
    (descendsRight :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      k*v.2<v.1)
    (farBranch :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let b := H-y
      let V := 2*H-y
      let N := b*(x-s*V)
      let v := shiftedReturnDirection ms b s 0
      let d := reflected (ms 0) (reflected (ms 1) (1,0))
      ¬horizontalCoversOnRight (ms 2) H N V v d)
    (highRight :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      let N := (H-y)*(x-s*(2*H-y))
      H*(v.1+q*v.2)<2*K*v.1-N)
    (rightTurn :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      let u := reflected (ms 1) (v.1,-v.2)
      0<u.2 ∧ 0<sideValue (-k) u)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
    let b := H-y
    let V := 2*H-y
    let N := b*(x-s*V)
    let c := x-s*b
    ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ,
      let w := shiftedReturnDirection ms b s e
      let u := reflected (ms 1) (w.1,-w.2)
      let Z := (K*u.1+(2*K*w.1-(N+e*V)))/u.2
      0<u.2 ∧ (Z,K)∈(ms 3).reflectingSegment ∧
        ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1,0,3,1,3] ⟨(Z,K),(u.1,-u.2)⟩ := by
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let b := H-y
  let V := 2*H-y
  let N := b*(x-s*V)
  let c := x-s*b
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  let u := reflected (ms 1) (v.1,-v.2)
  let g := reflected (ms 1) (d.1,-d.2)
  change H*(v.1+q*v.2)<2*K*v.1-N at highRight
  obtain ⟨turnUp,turnLeft⟩ := rightTurn
  change 0<u.2 at turnUp
  change 0<sideValue (-k) u at turnLeft
  have farClearsNear : q*H*v.2<(2*K-H)*v.1-N := by nlinarith only [highRight]
  obtain ⟨j,P,chosen,nearIff,δ,δPos,forShift⟩ := fixed_right_fifth_reflection_of_no_fan
    geo kPos qPos wide xLo yPos below right apex crossesBelow towardHorizontals
      descendsRight farClearsNear disjoint noFan
  have cap : j=3 ∧ P=K := by
    rcases chosen with ⟨i,_⟩ | both
    · exact (farBranch (nearIff.mp i)).elim
    · exact both
  obtain ⟨farIndex,farLevel⟩ := cap
  subst j
  subst P
  have riseMargin : 0<(2*K*v.1-N-H*(v.1+q*v.2))+(2*K*d.1-V-H*(d.1+q*d.2))*0 :=
    by simpa only [mul_zero,add_zero] using sub_pos.mpr highRight
  have upMargin : 0<u.2+g.2*0 := by simpa only [mul_zero,add_zero] using turnUp
  have leftMargin : 0<sideValue (-k) u+sideValue (-k) g*0 := by
    simpa only [mul_zero,add_zero] using turnLeft
  have descentMargin : 0<(v.1-k*v.2)+(d.1-k*d.2)*0 := by
    simpa only [mul_zero,add_zero] using sub_pos.mpr descendsRight
  obtain ⟨ε,εPos,stays⟩ :=
    (affine_positive riseMargin).and ((affine_positive upMargin).and
      ((affine_positive leftMargin).and (affine_positive descentMargin)))
  let limit := if 0<s*b then s*b else 1
  have limitPos : 0<limit := by dsimp [limit]; split <;> positivity
  let radius := min (min δ ε) limit
  refine ⟨radius,lt_min (lt_min δPos εPos) limitPos,?_⟩
  intro e span
  have eδ := span.2.trans_le ((min_le_left _ _).trans (min_le_left δ ε))
  have eε : |e-0|<ε := by
    rw [sub_zero,abs_of_pos span.1]
    exact span.2.trans_le ((min_le_left _ _).trans (min_le_right δ ε))
  obtain ⟨rise,stillUp,stillLeft,stillDescent⟩ := stays e eε
  obtain ⟨hitRight,belowFar,wUp,path⟩ := forShift e ⟨span.1,eδ⟩
  let w := shiftedReturnDirection ms b s e
  let M := N+e*V
  let B := 2*K*w.1-M
  let Y := B/(w.1+q*w.2)
  let U := reflected (ms 1) (w.1,-w.2)
  let a : Ray := ⟨(q*Y,Y),U⟩
  change 0<w.2 at wUp
  change Y<K at belowFar
  change (q*Y,Y)∈(ms 1).reflectingSegment at hitRight
  have wEq : w=(v.1+e*d.1,v.2+e*d.2) := shiftedReturnDirection_affine ms b s e
  have turnEq : U=(u.1+e*g.1,u.2+e*g.2) := by
    unfold U u g
    rw [wEq]
    apply Prod.ext <;> dsimp [reflected,dot] <;> ring
  have up : 0<U.2 := by rw [turnEq]; dsimp; linarith only [stillUp]
  have leftRate : 0<sideValue (-k) U := by
    rw [turnEq]
    dsimp [sideValue] at stillLeft ⊢
    nlinarith only [stillLeft]
  have above : H*(w.1+q*w.2)<B := by
    dsimp only [B,M]
    rw [wEq]
    nlinarith only [rise]
  have denom : 0<w.1+q*w.2 := by
    have descends : k*w.2<w.1 := by rw [wEq]; nlinarith only [stillDescent]
    nlinarith only [descends,mul_pos kPos wUp,mul_pos qPos wUp]
  have high : H<Y := (lt_div_iff₀ denom).mpr above
  have positive := (yPos.trans below).trans high
  have qRate : sideValue q U= -(w.1+q*w.2) := by
    change sideValue q (reflected (ms 1) (w.1,-w.2))=_
    rw [own_turn geo.right]
    dsimp [sideValue]
    ring
  have clear (i : Fin 4) (other : i≠3) (t : ℝ) : ¬ClosedContact a (ms i) t := by
    intro hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at on
      change q*Y-(-k)*Y+t*sideValue (-k) U=0 at on
      nlinarith only [on,mul_pos (add_pos kPos qPos) positive,mul_pos hit.1 leftRate]
    · have on := side_at_closed_point geo.right hit.2.1
      rw [sideValue_advance] at on
      change (q*Y-q*Y)+t*sideValue q U=0 at on
      rw [qRate] at on
      linarith only [on,mul_pos hit.1 denom,show t*(-(w.1+q*w.2))= -(t*(w.1+q*w.2)) by ring]
    · have on := level_at_closed_point geo.near hit.2.1
      change Y+t*U.2=H at on
      linarith only [on,high,mul_pos hit.1 up]
    · exact other rfl
  have axis : c+e-x≠0 := by
    rw [show c+e-x=e-s*b by dsimp [c]; ring]
    by_cases pos : 0<s*b
    · have tight : e<s*b := by
        simpa only [limit,if_pos pos] using span.2.trans_le (min_le_right (min δ ε) limit)
      exact (sub_neg.mpr tight).ne
    · exact (sub_pos.mpr ((le_of_not_gt pos).trans_lt span.1)).ne'
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans_le xLo
  have path' : ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1,0,3,1] a := path
  obtain ⟨t,first,interior⟩ := forced_next_interior axis
    (source_outside_layout geo left right below) disjoint path' noFan clear
  have atFar := level_at_closed_point geo.far first.1.2.1
  change Y+t*U.2=K at atFar
  let Z := (K*U.1+B)/U.2
  have crossing : advance a.origin a.direction t=(Z,K) := by
    refine Prod.ext ?_ atFar
    apply (eq_div_iff up.ne').mpr
    change (q*Y+t*U.1)*U.2=K*U.1+B
    have yEq : Y*(w.1+q*w.2)=B := div_mul_cancel₀ _ denom.ne'
    change U.1-q*U.2= -(w.1+q*w.2) at qRate
    have flux : Y*(q*U.2-U.1)=B := by
      nlinarith only [congrArg (fun z : ℝ => Y*z) qRate,yEq]
    nlinarith only [congrArg (fun z : ℝ => z*U.1) atFar,flux]
  have land : (Z,K)∈(ms 3).reflectingSegment := by rw [←crossing]; exact interior
  have tail := extend_at_interior_contact path' first interior
  have turn : reflected (ms 3) U=(U.1,-U.2) := by
    simpa only [Prod.eta] using reflected_base geo.far U.1 U.2
  have next : afterHit a (ms 3) t=(⟨(Z,K),(U.1,-U.2)⟩ : Ray) := by
    change (⟨advance a.origin a.direction t,reflected (ms 3) U⟩ : Ray)=_
    rw [crossing,turn]
  rw [next] at tail
  exact ⟨up,land,tail⟩

#print axioms fixed_far_sixth_reflection_of_no_fan

theorem horizontal_limit_of_interior_interval
    {m : Mirror} {P N V : ℝ} (flat : base m P) {v d : Point}
    (up : 0<v.2)
    (cover : ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ,
      0<v.2+e*d.2 ∧
        ((P*(v.1+e*d.1)-(N+e*V))/(v.2+e*d.2),P)∈m.reflectingSegment) :
    ((P*v.1-N)/v.2,P)∈m.closedSegment := by
  obtain ⟨δ,δPos,forShift⟩ := cover
  obtain ⟨ε,εPos,windows⟩ :=
    horizontal_covers_on_right_locally_iff (N := N) (V := V) (v := v) (d := d) flat
  let e := min δ ε/2
  have ePos : 0<e := half_pos (lt_min δPos εPos)
  have small : e<min δ ε := half_lt_self (lt_min δPos εPos)
  have eδ := small.trans_le (min_le_left δ ε)
  have eε : |e-0|<ε := by
    simpa only [sub_zero,abs_of_pos ePos] using (small.trans_le (min_le_right δ ε))
  obtain ⟨shiftUp,hit⟩ := forShift e ⟨ePos,eδ⟩
  obtain ⟨low,high⟩ := (windows e eε ePos shiftUp).mp (MirrorSeparation.reflecting_closed hit)
  have base {a b : ℝ} (margin : rightMargin a b) : 0≤a := by
    rcases margin with pos | ⟨zero,_⟩
    · exact pos.le
    · exact zero.ge
  exact (ObtuseCornerReduction.horizontal_closed flat _).mpr
    ⟨(le_div_iff₀ up).mpr (sub_nonneg.mp (base low)),
     (div_le_iff₀ up).mpr (sub_nonneg.mp (base high))⟩

/-- The far segment must contain the limiting sixth landing in
the height-ten example whenever the fourth hit is on the far side. -/
theorem height_ten_far_sixth_landing_of_no_fan
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (nearMiss : (174625/610202:ℝ)<min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (7/5,9/10)) :
    ((3132646/357491:ℝ),10)∈(ms 3).closedSegment := by
  have mapped : Layout ms (-(3/5)) (17/10) 1 10 := by
    convert geo using 2
    ring
  have picked : min (sourceCutoff (3/5) (17/10))
      (((3/5:ℝ)*10+7/5)/(10-9/10)) = (74/91:ℝ) := by
    rw [min_eq_right (by norm_num [sourceCutoff])]
    norm_num
  have finished := shifted_return_direction_for_far_height_ten mapped
  let v : Point := (478823/6017830,305101/3008915)
  let u : Point := (-(773/15470),919/7735)
  have finalTurn : reflected (ms 1) (v.1,-v.2)=u := by
    obtain ⟨first,second⟩ := ObtuseDirectTipEscape.reflection_coordinates mapped.right (v.1,-v.2)
    apply Prod.ext
    · dsimp [u,v] at first ⊢
      norm_num at first
      linarith only [first]
    · dsimp [u,v] at second ⊢
      norm_num at second
      linarith only [second]
  have interval := fixed_far_sixth_reflection_of_no_fan (x := 7/5) (y := 9/10) mapped
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) apex (by rw [picked]; norm_num)
    (by simp only [picked,finished]; norm_num [sideValue])
    (by simp only [picked,finished]; norm_num)
    (by
      simp only [picked,finished,horizontalCoversOnRight]
      intro cover
      rcases cover.1 with pos | ⟨zero,_⟩
      · nlinarith only [pos,nearMiss]
      · nlinarith only [zero,nearMiss])
    (by simp only [picked,finished]; norm_num)
    (by simp only [picked,finished]; change 0<(reflected (ms 1) (v.1,-v.2)).2 ∧
          0<sideValue (-(3/5)) (reflected (ms 1) (v.1,-v.2))
        rw [finalTurn]
        norm_num [u,sideValue]) disjoint noFan
  have up : 0<u.2 := by norm_num [u]
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  let g := reflected (ms 1) (d.1,-d.2)
  let V := (11/10:ℝ)
  let N := (23/455:ℝ)
  have ratios : ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ,
      0<u.2+e*g.2 ∧
      ((10*(u.1+e*g.1)-(-(20*v.1-N)+e*(-(20*d.1-V))))/(u.2+e*g.2),10)
        ∈(ms 3).reflectingSegment := by
    obtain ⟨δ,δPos,forShift⟩ := interval
    refine ⟨δ,δPos,?_⟩
    intro e span
    obtain ⟨shiftUp,hit,_⟩ := forShift e span
    let w := shiftedReturnDirection ms (1-9/10) (74/91) e
    let U := reflected (ms 1) (w.1,-w.2)
    have wEq : w=(v.1+e*d.1,v.2+e*d.2) := by
      have eq := shiftedReturnDirection_affine ms (1-9/10) (74/91) e
      simpa only [w,finished,v,d] using eq
    have turnEq : U=(u.1+e*g.1,u.2+e*g.2) := by
      have linear : reflected (ms 1) (v.1+e*d.1,-(v.2+e*d.2))=
          ((reflected (ms 1) (v.1,-v.2)).1+e*g.1,(reflected (ms 1) (v.1,-v.2)).2+e*g.2) := by
        apply Prod.ext <;> dsimp [reflected,dot,g] <;> ring
      unfold U
      rw [wEq,linear,finalTurn]
    have virtual : (2*1-(9/10:ℝ))=V := by norm_num [V]
    have numerator : (1-(9/10:ℝ))*(7/5-(74/91)*V)=N := by norm_num [N,V]
    simp only [picked,virtual,numerator] at shiftUp hit
    change 0<U.2 at shiftUp
    change ((10*U.1+(2*10*w.1-(N+e*V)))/U.2,10)∈(ms 3).reflectingSegment at hit
    rw [turnEq,wEq] at hit
    have coordinate : 10*(u.1+e*g.1)+(2*10*(v.1+e*d.1)-(N+e*V))=
        10*(u.1+e*g.1)-(-(20*v.1-N)+e*(-(20*d.1-V))) := by ring
    rw [coordinate] at hit
    exact ⟨by simpa only [turnEq] using shiftUp,hit⟩
  have limit := horizontal_limit_of_interior_interval mapped.far up ratios
  have coordinate : (10*u.1-(-(20*v.1-N)))/u.2=(3132646/357491:ℝ) := by
    norm_num [u,v,N]
  rwa [coordinate] at limit

#print axioms height_ten_far_sixth_landing_of_no_fan

/-- Missing the sixth landing in the height-ten far branch gives
an open interval of escaping rays. -/
theorem open_fan_for_height_ten_when_far_sixth_landing_is_missing
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (nearMiss : (174625/610202:ℝ)<min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (farMiss : ((3132646/357491:ℝ),10)∉(ms 3).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (7/5,9/10) := by
  by_contra noFan
  exact farMiss (height_ten_far_sixth_landing_of_no_fan geo apex nearMiss disjoint noFan)

#print axioms open_fan_for_height_ten_when_far_sixth_landing_is_missing

end OMA.S_mo_286155.FixedApex
