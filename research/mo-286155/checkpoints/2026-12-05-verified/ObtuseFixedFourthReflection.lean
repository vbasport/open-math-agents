import ObtuseShiftedEndpointCoverage

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorEndpointPerturbation AdaptiveApex
open MirrorClearPath MirrorEndpointEvents MirrorTipConventions ObtuseReflectingFanCapReturn
open ObtuseApexEscapeFan ObtuseNearApexEscape ObtuseDirectTipAim
open ObtuseDirectApexRegion (sourceCutoff)

private theorem horizontal_return_interior_near
    {ms : Fin 4 → Mirror} {m : Mirror} {P x b s V : ℝ}
    (flat : base m P) (bPos : 0<b)
    (up : 0<(shiftedReturnDirection ms b s 0).2)
    (movesLeft :
      let d := reflected (ms 0) (reflected (ms 1) (1,0))
      x*d.2+V*d.1<P)
    (covers : horizontalCoversOnRight m P (b*(x-s*V)) V (shiftedReturnDirection ms b s 0)
      (reflected (ms 0) (reflected (ms 1) (1,0)))) :
    HoldsNear 0 (fun e => 0<e →
      let w := shiftedReturnDirection ms b s e
      0<w.2 → ((P*w.1-(b*(x-s*V)+e*V))/w.2,P)∈m.reflectingSegment) := by
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  let N := b*(x-s*V)
  let lo := min m.startPoint.1 m.endPoint.1
  let hi := max m.startPoint.1 m.endPoint.1
  have bounds := (shifted_return_covers_iff_left_open bPos up movesLeft).mp covers
  change lo<(P*v.1-N)/v.2 ∧ (P*v.1-N)/v.2≤hi at bounds
  have positive : 0<(P*v.1-N-lo*v.2)+(P*d.1-V-lo*d.2)*0 := by
    simpa only [mul_zero,add_zero] using sub_pos.mpr ((lt_div_iff₀ up).mp bounds.1)
  apply (affine_positive positive).imp
  intro e low ePos
  dsimp only
  intro wUp
  let w := shiftedReturnDirection ms b s e
  have wEq : w=(v.1+e*d.1,v.2+e*d.2) := shiftedReturnDirection_affine ms b s e
  change 0<w.2 at wUp
  change ((P*w.1-(N+e*V))/w.2,P)∈m.reflectingSegment
  apply horizontal_interior_of_strict_bounds flat
  · apply (lt_div_iff₀ wUp).mpr
    rw [wEq]
    nlinarith only [low]
  · apply lt_of_lt_of_le _ bounds.2
    apply (div_lt_div_iff₀ wUp up).mpr
    rw [wEq]
    have formula := shifted_return_projected_motion ms b s x V P e
    change ((P*v.1-N)+(P*d.1-V)*e)*v.2-(P*v.1-N)*(v.2+e*d.2)=
      e*b*(x*d.2+V*d.1-P) at formula
    have negative := mul_neg_of_pos_of_neg (mul_pos ePos bPos) (sub_neg.mpr movesLeft)
    nlinarith only [formula,negative]

private theorem horizontal_return_miss_near
    {ms : Fin 4 → Mirror} {m : Mirror} {P N b s V : ℝ} (flat : base m P)
    (miss : ¬horizontalCoversOnRight m P N V (shiftedReturnDirection ms b s 0)
      (reflected (ms 0) (reflected (ms 1) (1,0)))) :
    HoldsNear 0 (fun e => 0<e →
      let w := shiftedReturnDirection ms b s e
      0<w.2 → ((P*w.1-(N+e*V))/w.2,P)∉m.closedSegment) := by
  apply (horizontal_covers_on_right_locally_iff (N := N) (V := V)
    (v := shiftedReturnDirection ms b s 0)
    (d := reflected (ms 0) (reflected (ms 1) (1,0))) flat).imp
  intro e iffCover ePos
  dsimp only
  intro wUp
  have wEq := shiftedReturnDirection_affine ms b s e
  dsimp only at wEq
  rw [wEq] at wUp ⊢
  exact fun on => miss ((iffCover ePos wUp).mp on)

private theorem extend_left_return_at_horizontal
    {ms : Fin 4 → Mirror} {k q H K Y N P : ℝ} {j : Fin 4} {w : Point}
    {launch : Ray} {word : List (Fin 4)} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (yPos : 0<Y) (below : Y<H) (up : 0<w.2)
    (rightRate : sideValue q w<0) (flux : Y*sideValue (-k) w=N) (nPos : 0<N)
    (chosen : (j=2 ∧ P=H) ∨ (j=3 ∧ P=K))
    (nearMiss : j=3 → ((H*w.1-N)/w.2,H)∉(ms 2).closedSegment)
    (land : ((P*w.1-N)/w.2,P)∈(ms j).reflectingSegment)
    (prefixPath : ClearPrefix ms launch word ⟨((-k)*Y,Y),w⟩) :
    let X := (P*w.1-N)/w.2
    0<sideValue (-k) (X,P) ∧ sideValue q (X,P)<0 ∧
      ClearPrefix ms launch (word++[j]) ⟨(X,P),(w.1,-w.2)⟩ := by
  let r : Ray := ⟨((-k)*Y,Y),w⟩
  have flat : base (ms j) P := by
    rcases chosen with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact geo.near
    · exact geo.far
  have yP : Y<P := by
    rcases chosen with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact below
    · exact below.trans geo.heights
  let t := (P-Y)/w.2
  have tPos : 0<t := div_pos (sub_pos.mpr yP) up
  have atP : Y+t*w.2=P := by
    have eq : t*w.2=P-Y := div_mul_cancel₀ _ up.ne'
    linarith only [eq]
  have shape : advance r.origin r.direction t=((P*w.1-N)/w.2,P) := by
    refine Prod.ext ?_ atP
    apply (eq_div_iff up.ne').mpr
    change (((-k)*Y+t*w.1)*w.2)=P*w.1-N
    change Y*(w.1-(-k)*w.2)=N at flux
    nlinarith only [flux,congrArg (fun h : ℝ => h*w.1) atP]
  have contact : ClosedContact r (ms j) t :=
    ⟨tPos,shape.symm ▸ MirrorSeparation.reflecting_closed land,
      transverse_to_horizontal flat up.ne'⟩
  have leftRate : 0<sideValue (-k) w := by
    rw [←flux] at nPos
    exact pos_of_mul_pos_right nPos yPos.le
  have rightStart : sideValue q r.origin<0 := by
    change (-k)*Y-q*Y<0
    nlinarith only [mul_pos (add_pos kPos qPos) yPos]
  have first : ClosedFirst ms r j t := by
    refine ⟨contact,?_⟩
    intro i u early hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have side := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at side
      change ((-k)*Y-(-k)*Y)+u*sideValue (-k) w=0 at side
      linarith only [side,mul_pos hit.1 leftRate]
    · have side := side_at_closed_point geo.right hit.2.1
      rw [sideValue_advance] at side
      exact (add_neg rightStart (mul_neg_of_pos_of_neg hit.1 rightRate)).ne side
    · rcases chosen with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact early.ne (closed_contact_time_unique hit contact)
      · exact nearMiss rfl (horizontal_contact_projects geo.near up flux hit)
    · rcases chosen with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have atK := level_at_closed_point geo.far hit.2.1
        change Y+u*w.2=K at atK
        linarith only [atK,atP,geo.heights,mul_lt_mul_of_pos_right early up]
      · exact early.ne (closed_contact_time_unique hit contact)
  have full := extend_at_interior_contact prefixPath first (shape.symm ▸ land)
  have turn : reflected (ms j) w=(w.1,-w.2) := by
    simpa only [Prod.eta] using reflected_base flat w.1 w.2
  have next : afterHit r (ms j) t=(⟨((P*w.1-N)/w.2,P),(w.1,-w.2)⟩ : Ray) := by
    change (⟨advance r.origin r.direction t,reflected (ms j) w⟩ : Ray)=_
    rw [shape,turn]
  rw [next] at full
  dsimp only
  refine ⟨?_,?_,full⟩
  · rw [←shape,sideValue_advance]
    change 0<((-k)*Y-(-k)*Y)+t*sideValue (-k) w
    linarith only [mul_pos tPos leftRate]
  · rw [←shape,sideValue_advance]
    exact add_neg rightStart (mul_neg_of_pos_of_neg tPos rightRate)

/-- A single horizontal mirror is the fourth interior reflection
for the entire one-sided return family close to the limiting aim.
It is the near mirror exactly when its endpoint test passes. -/
theorem fixed_fourth_reflection_of_no_fan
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
        let X := (P*w.1-(N+e*V))/w.2
        0<w.2 ∧ 0<sideValue (-k) (X,P) ∧ sideValue q (X,P)<0 ∧
        ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1,0,j] ⟨(X,P),(w.1,-w.2)⟩ := by
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let b := H-y
  let V := 2*H-y
  let N := b*(x-s*V)
  let c := x-s*b
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  have bPos : 0<b := sub_pos.mpr below
  have hPos := yPos.trans below
  have vPos : 0<V := by dsimp [V]; linarith only [hPos,below]
  obtain ⟨up,inward⟩ := towardHorizontals
  change 0<v.2 at up
  change sideValue q v<0 at inward
  have dx : d.1<0 := upward_shifted_return_rotation_is_leftward geo kPos qPos wide bPos
    (min_le_left _ _) up
  have dy : d.2≤0 := (shifted_tilt_rotation_direction_bounds geo kPos qPos wide).2
  have motion : x*d.2+V*d.1<0 :=
    add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos xLo dy)
      (mul_neg_of_pos_of_neg vPos dx)
  have choice : ∃ (j : Fin 4) (P : ℝ), ((j=2 ∧ P=H) ∨ (j=3 ∧ P=K)) ∧
      (j=2 ↔ horizontalCoversOnRight (ms 2) H N V v d) ∧
      HoldsNear 0 (fun e => 0<e →
        let w := shiftedReturnDirection ms b s e
        0<w.2 → ((P*w.1-(N+e*V))/w.2,P)∈(ms j).reflectingSegment ∧
          (j=3 → ((H*w.1-(N+e*V))/w.2,H)∉(ms 2).closedSegment)) := by
    by_cases near : horizontalCoversOnRight (ms 2) H N V v d
    · refine ⟨2,H,Or.inl ⟨rfl,rfl⟩,⟨fun _ => near,fun _ => rfl⟩,?_⟩
      apply (horizontal_return_interior_near geo.near bPos up (motion.trans hPos) near).imp
      intro e interior ePos
      dsimp only
      intro wUp
      exact ⟨interior ePos wUp,fun other => ((by decide : (2:Fin 4)≠3) other).elim⟩
    · have far := (shifted_return_endpoint_coverage_of_no_fan geo kPos qPos wide
        xLo yPos below right apex crossesBelow ⟨up,inward⟩ disjoint noFan).resolve_left near
      refine ⟨3,K,Or.inr ⟨rfl,rfl⟩,⟨fun same => ((by decide : (3:Fin 4)≠2) same).elim,
        fun covered => (near covered).elim⟩,?_⟩
      have lands := horizontal_return_interior_near geo.far bPos up
        (motion.trans (hPos.trans geo.heights)) far
      have misses := horizontal_return_miss_near geo.near near
      apply (lands.and misses).imp
      intro e both pos
      dsimp only
      intro wUp
      exact ⟨both.1 pos wUp,fun _ => both.2 pos wUp⟩
  obtain ⟨j,P,chosen,nearIff,endpoints⟩ := choice
  have localDirection : HoldsNear 0 (fun e =>
      let w := shiftedReturnDirection ms b s e
      0<w.2 ∧ sideValue q w<0) := by
    have upAffine : 0<v.2+d.2*0 := by simpa only [mul_zero,add_zero] using up
    have rightAffine : 0< -sideValue q v+(-sideValue q d)*0 := by
      simpa only [mul_zero,add_zero,neg_pos] using inward
    apply ((affine_positive upAffine).and (affine_positive rightAffine)).imp
    intro e stable
    let w := shiftedReturnDirection ms b s e
    have wEq : w=(v.1+e*d.1,v.2+e*d.2) := shiftedReturnDirection_affine ms b s e
    change 0<w.2 ∧ sideValue q w<0
    rw [wEq]
    refine ⟨?_,?_⟩
    · simpa only [mul_comm d.2 e] using stable.1
    · have signed := stable.2
      dsimp [sideValue] at signed ⊢
      nlinarith only [signed]
  obtain ⟨η,ηPos,nearFacts⟩ := endpoints.and localDirection
  obtain ⟨δ,δPos,prefixFor⟩ := finite_projection_shifted_left_return_with_projection_of_no_fan
    geo kPos qPos wide xLo yPos below right apex crossesBelow disjoint noFan
  have shift := finite_projection_right_tip_bound_of_no_fan geo kPos qPos wide
    xLo yPos below right apex disjoint noFan
  have beyond : s*V<x := shift.2.1
  have nPos : 0<N := mul_pos bPos (sub_pos.mpr beyond)
  refine ⟨j,P,chosen,nearIff,min η δ,lt_min ηPos δPos,?_⟩
  intro e span
  let w := shiftedReturnDirection ms b s e
  have eη : |e-0|<η := by
    rw [sub_zero,abs_of_pos span.1]
    exact span.2.trans_le (min_le_left _ _)
  obtain ⟨contactData,wUp,wRight⟩ := nearFacts e eη
  obtain ⟨land,nearMiss⟩ := contactData span.1 wUp
  obtain ⟨Y,Yinside,flux,path⟩ := prefixFor e ⟨span.1,span.2.trans_le (min_le_right _ _)⟩
  have wEq : w=reflected (ms 0) (reflected (ms 1) (c+e-x,-b)) := by
    unfold w shiftedReturnDirection
    rw [show c+e-x=e-s*b by dsimp [c]; ring]
  have balanced : Y*sideValue (-k) w=N+e*V := by rw [wEq]; exact flux
  have path' : ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1,0] ⟨((-k)*Y,Y),w⟩ := by
    simpa only [wEq] using path
  refine ⟨wUp,?_⟩
  exact extend_left_return_at_horizontal geo kPos qPos Yinside.1 Yinside.2 wUp wRight
    balanced (add_pos nPos (mul_pos span.1 vPos)) chosen nearMiss land path'

#print axioms fixed_fourth_reflection_of_no_fan

/-- If the fourth reflection is on the near horizontal segment
and the downward return is to the right of the left support, a
right tip above the predicted fifth contact leaves an escape interval. -/
theorem open_fan_after_four_reflections_below_right_tip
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
    (nearCover :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let b := H-y
      let V := 2*H-y
      let N := b*(x-s*V)
      let v := shiftedReturnDirection ms b s 0
      let d := reflected (ms 0) (reflected (ms 1) (1,0))
      horizontalCoversOnRight (ms 2) H N V v d)
    (descendsRight :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      k*v.2<v.1)
    (undercuts :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      let N := (H-y)*(x-s*(2*H-y))
      let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
      2*H*v.1-N<L*(v.1+q*v.2))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  by_contra noFan
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let b := H-y
  let V := 2*H-y
  let N := b*(x-s*V)
  let c := x-s*b
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  change k*v.2<v.1 at descendsRight
  change 2*H*v.1-N<L*(v.1+q*v.2) at undercuts
  obtain ⟨j,P,chosen,nearIff,δ,δPos,forShift⟩ := fixed_fourth_reflection_of_no_fan
    geo kPos qPos wide xLo yPos below right apex crossesBelow towardHorizontals disjoint noFan
  have nearIndex : j=2 := nearIff.mpr nearCover
  subst j
  have nearHeight : P=H := by
    rcases chosen with ⟨_,h⟩ | ⟨impossible,_⟩
    · exact h
    · exact ((by decide : (2:Fin 4)≠3) impossible).elim
  subst P
  have leftMargin : 0<(v.1-k*v.2)+(d.1-k*d.2)*0 := by
    simpa only [mul_zero,add_zero] using sub_pos.mpr descendsRight
  have tipMargin : 0<(L*(v.1+q*v.2)-(2*H*v.1-N))+(L*(d.1+q*d.2)-(2*H*d.1-V))*0 := by
    simpa only [mul_zero,add_zero] using sub_pos.mpr undercuts
  obtain ⟨η,ηPos,small⟩ := (affine_positive leftMargin).and (affine_positive tipMargin)
  let axisRoom := if 0<s*b then s*b else 1
  have axisRoomPos : 0<axisRoom := by dsimp [axisRoom]; split <;> positivity
  let room := min (min δ η) axisRoom
  have roomPos : 0<room := lt_min (lt_min δPos ηPos) axisRoomPos
  let e := room/2
  have ePos : 0<e := half_pos roomPos
  have eRoom : e<room := half_lt_self roomPos
  have eδ : e<δ := eRoom.trans_le ((min_le_left _ _).trans (min_le_left δ η))
  have eη : |e-0|<η := by
    rw [sub_zero,abs_of_pos ePos]
    exact eRoom.trans_le ((min_le_left _ _).trans (min_le_right δ η))
  obtain ⟨leftRange,tipRange⟩ := small e eη
  obtain ⟨wUp,leftAtNear,_,path⟩ := forShift e ⟨ePos,eδ⟩
  let w := shiftedReturnDirection ms b s e
  let X := (H*w.1-(N+e*V))/w.2
  let a : Ray := ⟨(X,H),(w.1,-w.2)⟩
  have wEq : w=(v.1+e*d.1,v.2+e*d.2) := shiftedReturnDirection_affine ms b s e
  have leftRate : 0<sideValue (-k) a.direction := by
    change 0<w.1-(-k)*(-w.2)
    rw [wEq]
    nlinarith only [leftRange]
  have gap : 2*H*w.1-(N+e*V)<L*(w.1+q*w.2) := by
    rw [wEq]
    nlinarith only [tipRange]
  have movingRight : 0<w.1+q*w.2 := by
    change 0<w.1-(-k)*(-w.2) at leftRate
    nlinarith only [leftRate,mul_pos kPos wUp,mul_pos qPos wUp]
  have axis : c+e-x≠0 := by
    rw [show c+e-x=e-s*b by dsimp [c]; ring]
    by_cases positive : 0<s*b
    · have bound := eRoom.trans_le (min_le_right (min δ η) axisRoom)
      have smallAxis : e<s*b := by simpa only [axisRoom,if_pos positive] using bound
      exact (sub_neg.mpr smallAxis).ne
    · exact (sub_pos.mpr ((le_of_not_gt positive).trans_lt ePos)).ne'
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans_le xLo
  have path' : ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1,0,2] a := path
  obtain ⟨i,t,hit⟩ := contact_after_interior_prefix_of_no_fan axis
    (source_outside_layout geo left right below) disjoint path' noFan
  have downward : 0<t*w.2 := mul_pos hit.1 wUp
  rcases index_values i with rfl | rfl | rfl | rfl
  · have on := side_at_closed_point geo.left hit.2.1
    rw [sideValue_advance] at on
    have positive : 0<sideValue (-k) a.origin+t*sideValue (-k) a.direction :=
      add_pos leftAtNear (mul_pos hit.1 leftRate)
    exact positive.ne' on
  · have on := side_at_closed_point geo.right hit.2.1
    let Y := H-t*w.2
    have tip : L≤Y := by
      have lower := (height_range hit.2.1).1
      change L≤H+t*(-w.2) at lower
      dsimp [Y]
      linarith only [lower]
    have cross : X+t*w.1=q*Y := by
      change X+t*w.1-q*(H+t*(-w.2))=0 at on
      dsimp [Y]
      linarith only [on,show q*(H+t*(-w.2))=q*(H-t*w.2) by ring]
    have xEq : X*w.2=H*w.1-(N+e*V) := div_mul_cancel₀ _ (ne_of_gt wUp)
    have hEq : Y*(w.1+q*w.2)=2*H*w.1-(N+e*V) := by
      have eq := congrArg (fun z : ℝ => z*w.2) cross
      dsimp [Y] at eq ⊢
      nlinarith only [eq,xEq]
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right tip movingRight.le)) (hEq.symm ▸ gap)
  · have on := level_at_closed_point geo.near hit.2.1
    change H+t*(-w.2)=H at on
    linarith only [on,downward]
  · have on := level_at_closed_point geo.far hit.2.1
    change H+t*(-w.2)=K at on
    linarith only [on,downward,geo.heights]

#print axioms open_fan_after_four_reflections_below_right_tip

/-- In the height-ten example, catching the near return still leaves
an escape interval if the right mirror starts above 136135/315868. -/
theorem open_fan_after_four_reflections_for_far_height_ten
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (nearInside : min (ms 2).startPoint.1 (ms 2).endPoint.1<(174625/610202:ℝ) ∧
      (174625/610202:ℝ)<max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightHigh : (136135/315868:ℝ)<min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (7/5,9/10) := by
  have mapped : Layout ms (-(3/5)) (17/10) 1 10 := by
    convert geo using 2
    ring
  have picked : min (sourceCutoff (3/5) (17/10))
      (((3/5:ℝ)*10+7/5)/(10-9/10)) = (74/91:ℝ) := by
    rw [min_eq_right (by norm_num [sourceCutoff])]
    norm_num
  have finished := shifted_return_direction_for_far_height_ten mapped
  apply open_fan_after_four_reflections_below_right_tip mapped
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) apex (by rw [picked]; norm_num) _ _ _ _ disjoint
  · simp only [picked,finished]
    norm_num [sideValue]
  · simp only [picked,finished,horizontalCoversOnRight]
    constructor
    · left
      norm_num
      nlinarith only [nearInside.1]
    · left
      norm_num
      nlinarith only [nearInside.2]
  · simp only [picked,finished]
    norm_num
  · simp only [picked,finished]
    nlinarith only [rightHigh]

#print axioms open_fan_after_four_reflections_for_far_height_ten

end OMA.S_mo_286155.FixedApex
