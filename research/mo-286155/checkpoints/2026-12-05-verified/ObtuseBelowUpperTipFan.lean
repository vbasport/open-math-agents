import ObtuseOutwardTipCone

namespace OMA.S_mo_286155.ObtuseBelowUpperTipFan

open TrapezoidBase MirrorInteriorLeg MirrorTipConventions MirrorEndpointEvents
open ObtuseWedgePhase ObtuseDirectTipAim ObtuseDirectTipEscape
open ObtuseRightTipCandidates ObtuseRightTipAngleIntervals
open MirrorEndpointPerturbation AdaptiveApex ReflectingCornerEscapeFan

/-- The numerator of the descending ray's signed horizontal clearance
at a selected height after a reflection on the upper horizontal line. -/
noncomputable def reboundMargin (A : Point) (K B k : ℝ) (v : Point) : ℝ :=
  (A.1-k*B)*v.2+(2*K-A.2-B)*v.1

private theorem rebound_margin_at_right_hit {m : Mirror} {r : Ray} {t X Y K B k : ℝ}
    (hit : advance r.origin r.direction t ∈ m.closedSegment)
    (point : advance r.origin r.direction t=(X,Y)) :
    reboundMargin (ObtuseTwoGlue.image m r.origin) K B k (reflected m r.direction) =
      reboundMargin (X,Y) K B k (reflected m r.direction) := by
  have image := ObtuseTwoGlue.image_advance m r.origin r.direction t
  rw [ObtuseTwoGlue.image_fixes_closed m _ hit,point] at image
  have x := congrArg Prod.fst image
  have y := congrArg Prod.snd image
  dsimp [advance] at x y
  simp only [reboundMargin]
  rw [x,y]
  ring

private theorem affine_margin_near {u : ℝ} {v : AffineDirection} {A : Point} {K B k : ℝ}
    (positive : 0<reboundMargin A K B k (v.eval u)) :
    HoldsNear u (fun w => 0<reboundMargin A K B k (v.eval w)) := by
  have linear (w : ℝ) : reboundMargin A K B k (v.eval w) =
      reboundMargin A K B k v.offset+reboundMargin A K B k v.rate*w := by
    dsimp [reboundMargin,AffineDirection.eval]
    ring
  exact (affine_positive ((linear u) ▸ positive)).imp fun w near => (linear w).symm ▸ near

private theorem affine_x_positive_near {u : ℝ} {v : AffineDirection} (positive : 0<(v.eval u).1) :
    HoldsNear u (fun w => 0<(v.eval w).1) :=
  affine_positive positive

private theorem affine_y_positive_near {u : ℝ} {v : AffineDirection} (positive : 0<(v.eval u).2) :
    HoldsNear u (fun w => 0<(v.eval w).2) :=
  affine_positive positive

/-- The rising ray after the right tilt meets at most the upper
horizontal segment. Its reflected descent clears each tilt if its
projected line is to the right at the two selected edge heights. -/
theorem rising_from_right_then_escape {ms : Fin 4 → Mirror}
    {p q H K h U L : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (height : 0<H) (aboveNear : H≤h) (belowTop : h≤U) (topBelowFar : U<K)
    (leftLow : ∀ z∈(ms 0).closedSegment, L≤z.2)
    (rightTop : ∀ z∈(ms 1).closedSegment, z.2≤U)
    (nearBound : ∀ z∈(ms 2).closedSegment, z.1≤q*H)
    {v : Point} (eastward : 0<v.1) (up : 0<v.2) (inward : sideValue q v<0)
    (aboveRight : 0<reboundMargin (q*h,h) K U q v)
    (outsideLeft : 0<reboundMargin (q*h,h) K L p v) :
    EscapesWithReflectingTips ms ⟨(q*h,h),v⟩ := by
  let r : Ray := ⟨(q*h,h),v⟩
  have positiveH : 0<h := height.trans_le aboveNear
  have onlyFar (i : Fin 4) (t : ℝ) (hit : ClosedContact r (ms i) t) : i=3 := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · have signed := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at signed
      have origin : 0<sideValue p r.origin := by
        change 0<q*h-p*h
        exact sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos pNeg positiveH) (mul_pos qPos positiveH))
      have rate : 0<sideValue p v :=
        sub_pos.mpr ((mul_neg_of_neg_of_pos pNeg up).trans eastward)
      exact ((add_pos origin (mul_pos hit.1 rate)).ne' signed).elim
    · have signed := side_at_closed_point geo.right hit.2.1
      rw [sideValue_advance] at signed
      have zero : sideValue q r.origin=0 := by simp [r,sideValue]
      rw [zero,zero_add] at signed
      exact ((mul_neg_of_pos_of_neg hit.1 inward).ne signed).elim
    · have flat := level_at_closed_point geo.near hit.2.1
      change h+t*v.2=H at flat
      linarith only [aboveNear,mul_pos hit.1 up,flat]
    · rfl
  by_cases hits : ∃ t, ClosedContact r (ms 3) t
  · obtain ⟨t,contact⟩ := hits
    have first : ClosedFirst ms r 3 t := by
      refine ⟨contact,?_⟩
      intro i z earlier other
      obtain rfl := onlyFar i z other
      exact earlier.ne (closed_contact_time_unique other contact)
    apply reflect_and_escape first
    have clock := level_at_closed_point geo.far contact.2.1
    change h+t*v.2=K at clock
    have after : afterHit r (ms 3) t=⟨(q*h+t*v.1,K),(v.1,-v.2)⟩ := by
      unfold afterHit
      have turn := reflected_base geo.far v.1 v.2
      rw [Prod.eta] at turn
      change (⟨advance (q*h,h) v t,reflected (ms 3) v⟩ : Ray)=_
      rw [turn,show advance (q*h,h) v t=(q*h+t*v.1,K) from Prod.ext rfl clock]
    rw [after]
    refine ⟨[],_,.nil _,fun stopped => eastward.ne' (congrArg Prod.fst stopped),?_⟩
    intro i s again
    let z := advance (q*h+t*v.1,K) (v.1,-v.2) s
    have altitude : z.2=K-s*v.2 := by dsimp [z,advance]; ring
    have across : z.1=q*h+(t+s)*v.1 := by dsimp [z,advance]; ring
    have belowK : z.2<K := by rw [altitude]; linarith only [mul_pos again.1 up]
    have rightAtU (low : z.2≤U) : q*U<z.1 := by
      have order : 2*K-h-U≤(t+s)*v.2 := by
        rw [altitude] at low
        nlinarith only [clock,low]
      have scaled := mul_le_mul_of_nonneg_right order eastward.le
      change 0<(q*h-q*U)*v.2+(2*K-h-U)*v.1 at aboveRight
      by_contra! opposite
      have upper := mul_le_mul_of_nonneg_right opposite up.le
      rw [across] at upper
      nlinarith only [scaled,aboveRight,upper]
    rcases index_values i with rfl | rfl | rfl | rfl
    · have onLeft := side_at_closed_point geo.left again.2.1
      change z.1-p*z.2=0 at onLeft
      have low := leftLow z again.2.1
      have outLeft : 0<z.1-p*z.2 := by
        by_cases advancing : 0≤v.1+p*v.2
        · rw [altitude,across]
          have initially : 0<q*h-p*K := by
            exact sub_pos.mpr ((mul_neg_of_neg_of_pos pNeg
              (positiveH.trans_le (belowTop.trans topBelowFar.le))).trans (mul_pos qPos positiveH))
          nlinarith only [initially,mul_pos contact.1 eastward,mul_nonneg again.1.le advancing]
        · rw [altitude] at low
          rw [altitude,across]
          have timeBound : s*v.2≤K-L := by linarith only [low]
          have gain := mul_le_mul_of_nonpos_right timeBound (le_of_not_ge advancing)
          have outside : 0<(q*h+(t+s)*v.1-p*(K-s*v.2))*v.2 := by
            change 0<(q*h-p*L)*v.2+(2*K-h-L)*v.1 at outsideLeft
            have clockAcross := congrArg (fun y : ℝ => y*v.1) clock
            nlinarith only [clockAcross,gain,outsideLeft]
          exact pos_of_mul_pos_left outside up.le
      exact outLeft.ne' onLeft
    · have high := rightTop z again.2.1
      have safe := (mul_le_mul_of_nonneg_left high qPos.le).trans_lt (rightAtU high)
      exact safe.ne (sub_eq_zero.mp (side_at_closed_point geo.right again.2.1)).symm
    · have atH : z.2=H := level_at_closed_point geo.near again.2.1
      have nearBelow := aboveNear.trans belowTop
      have safe := (mul_le_mul_of_nonneg_left nearBelow qPos.le).trans_lt
        (rightAtU (atH.symm ▸ nearBelow))
      exact safe.not_ge (nearBound _ again.2.1)
    · exact belowK.ne (level_at_closed_point geo.far again.2.1)
  · exact ⟨[],r,.nil _,fun stopped => up.ne' (congrArg Prod.snd stopped),
      fun i t contact => hits ⟨t,onlyFar i t contact ▸ contact⟩⟩




/-- When the near mirror ends at or before the projection of the upper
right tip, slopes just steeper toward the right clear the near mirror
and reflect just below that tip. Positive rebound margins give a fan. -/
theorem escape_interval_just_below_upper_right_tip {ms : Fin 4 → Mirror}
    {p q H K x y L : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (left : p*y<x) (right : x<q*y)
    (leftLow : ∀ z∈(ms 0).closedSegment, L≤z.2)
    (aboveNear : H<max (ms 1).startPoint.2 (ms 1).endPoint.2)
    (belowFar : max (ms 1).startPoint.2 (ms 1).endPoint.2<K)
    (gap : let U := max (ms 1).startPoint.2 (ms 1).endPoint.2
      max (ms 2).startPoint.1 (ms 2).endPoint.1≤x+(H-y)*((q*U-x)/(U-y)))
    (guards : let U := max (ms 1).startPoint.2 (ms 1).endPoint.2
      let v := reflected (ms 1) ((q*U-x)/(U-y),1)
      0<v.1 ∧ 0<v.2 ∧ 0<reboundMargin (q*U,U) K L p v) :
    EscapeFan ms (x,y) := by
  let U := max (ms 1).startPoint.2 (ms 1).endPoint.2
  let floor := min (ms 1).startPoint.2 (ms 1).endPoint.2
  let M := max H floor
  let D := q*y-x
  let u₀ := (q*U-x)/(U-y)
  let A := ObtuseTwoGlue.image (ms 1) (x,y)
  let f := (⟨(0,1),(1,0)⟩ : AffineDirection).turn (ms 1)
  have eastAt (u : ℝ) : f.eval u=reflected (ms 1) (u,1) := by
    dsimp only [f]
    rw [affine_direction_turn_eval]
    simp [AffineDirection.eval]
  have heightsDiffer : (ms 1).startPoint.2 ≠ (ms 1).endPoint.2 := by
    intro equal
    apply (ms 1).nondegenerate
    exact Prod.ext (geo.right.1.trans ((congrArg (fun h : ℝ => q*h+0) equal).trans
      geo.right.2.symm)) equal
  have floorLess : floor<U := by
    dsimp [floor,U]
    rcases lt_or_gt_of_ne heightsDiffer with order | order
    · simpa only [min_eq_left order.le,max_eq_right order.le]
    · simpa only [min_eq_right order.le,max_eq_left order.le]
  have aboveM : M<U := max_lt aboveNear floorLess
  have tipTime : 0<U-y := sub_pos.mpr (below.trans aboveNear)
  have timeEq : u₀*(U-y)=q*U-x := div_mul_cancel₀ _ tipTime.ne'
  have dPos : 0<D := sub_pos.mpr right
  have clockEq : (U-y)*(u₀-q)=D := by dsimp only [D]; nlinarith only [timeEq]
  have centerQ : q<u₀ := by
    have positive : 0<(U-y)*(u₀-q) := clockEq.symm ▸ dPos
    exact sub_pos.mp (pos_of_mul_pos_right positive tipTime.le)
  have atTop : advance (x,y) (u₀,1) (U-y)=(q*U,U) := by
    apply Prod.ext <;> dsimp [advance] <;> nlinarith only [timeEq]
  have atTopMember : advance (x,y) (u₀,1) (U-y)∈(ms 1).closedSegment :=
    atTop.symm ▸ tilted_closed geo.right floorLess.le le_rfl
  have atImage (B k : ℝ) :
      reboundMargin A K B k (f.eval u₀)=reboundMargin (q*U,U) K B k (f.eval u₀) := by
    rw [eastAt]
    exact rebound_margin_at_right_hit (r := ⟨(x,y),(u₀,1)⟩) atTopMember atTop
  obtain ⟨east,up,leftGuard⟩ := guards
  have positiveEast : 0<(f.eval u₀).1 := by rw [eastAt]; exact east
  have positiveUp : 0<(f.eval u₀).2 := by rw [eastAt]; exact up
  have centerRight : 0<reboundMargin A K U q (f.eval u₀) := by
    rw [atImage,eastAt]
    change 0<(q*U-q*U)*(reflected (ms 1) (u₀,1)).2+
      (2*K-U-U)*(reflected (ms 1) (u₀,1)).1
    rw [sub_self,zero_mul,zero_add]
    exact mul_pos (by linarith only [belowFar]) east
  have centerLeft : 0<reboundMargin A K L p (f.eval u₀) := by
    rw [atImage,eastAt]
    exact leftGuard
  have positiveClock : 0<D-(M-y)*(u₀-q) := by
    nlinarith only [clockEq,mul_pos (sub_pos.mpr aboveM) (sub_pos.mpr centerQ)]
  have stableClock : HoldsNear u₀ (fun u => 0<D-(M-y)*(u-q)) := by
    apply (affine_positive (a := D+(M-y)*q) (b := -(M-y)) ?_).imp
    · intro u positive
      nlinarith only [positive]
    · nlinarith only [positiveClock]
  obtain ⟨ε,εPos,close⟩ := (affine_x_positive_near positiveEast).and
    ((affine_y_positive_near positiveUp).and
    ((affine_margin_near centerRight).and ((affine_margin_near centerLeft).and stableClock)))
  have width : x+(H-y)*u₀<q*H := by
    dsimp only [D] at clockEq
    nlinarith only [clockEq,mul_pos (sub_pos.mpr aboveNear) (sub_pos.mpr centerQ)]
  have nearBound (z : Point) (member : z∈(ms 2).closedSegment) :
      z.1≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    have level := level_at_closed_point geo.near member
    exact ((ObtuseCornerReduction.horizontal_closed geo.near z.1).mp
      ((Prod.ext rfl level : z=(z.1,H)) ▸ member)).2
  refine ⟨(u₀,1),(1,0),ε,εPos,by norm_num [orientedArea],?_⟩
  intro e span
  let u := u₀+e
  let r : Ray := ⟨(x,y),(u,1)⟩
  have within : |u-u₀|<ε := by simpa only [u,add_sub_cancel_left,abs_of_pos span.1] using span.2
  obtain ⟨eastward,rising,clearRight,clearLeft,clockRoom⟩ := close u within
  have uMore : u₀<u := lt_add_of_pos_right _ span.1
  have slope : q<u := centerQ.trans uMore
  have positiveU : 0<u := qPos.trans slope
  let t := D/(u-q)
  let h := y+t
  have timePos : 0<t := div_pos dPos (sub_pos.mpr slope)
  have timeScale : t*(u-q)=D := div_mul_cancel₀ _ (sub_pos.mpr slope).ne'
  have high : M<h := by
    have longer : M-y<t := (lt_div_iff₀ (sub_pos.mpr slope)).mpr (sub_pos.mp clockRoom)
    dsimp only [h]
    linarith only [longer]
  have low : h<U := by
    have short : t<U-y := (div_lt_iff₀ (sub_pos.mpr slope)).mpr (by
      nlinarith only [clockEq,mul_lt_mul_of_pos_left uMore tipTime])
    dsimp only [h]
    linarith only [short]
  have arrives : advance r.origin r.direction t=(q*h,h) := by
    apply Prod.ext
    · dsimp [r,advance,h,D] at *
      nlinarith only [timeScale]
    · simp [r,advance,h]
  have member : advance r.origin r.direction t∈(ms 1).closedSegment :=
    arrives.symm ▸ tilted_closed geo.right ((le_max_right H floor).trans high.le) low.le
  have rightRate : 0<sideValue q r.direction := by simpa [sideValue,r] using sub_pos.mpr slope
  have contact : ClosedContact r (ms 1) t :=
    ⟨timePos,member,transverse_to_tilt geo.right rightRate.ne'⟩
  have first : ClosedFirst ms r 1 t := by
    refine ⟨contact,?_⟩
    intro i a earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have onLeft := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at onLeft
      have origin : 0<sideValue p r.origin := sub_pos.mpr left
      have rate : 0<sideValue p r.direction :=
        sub_pos.mpr ((mul_neg_of_neg_of_pos pNeg (show (0:ℝ)<1 by norm_num)).trans positiveU)
      exact (add_pos origin (mul_pos hit.1 rate)).ne' onLeft
    · exact earlier.ne (closed_contact_time_unique hit contact)
    · have level := level_at_closed_point geo.near hit.2.1
      simp only [r,advance,mul_one] at level
      have reach := nearBound _ hit.2.1
      change x+a*u≤max (ms 2).startPoint.1 (ms 2).endPoint.1 at reach
      change max (ms 2).startPoint.1 (ms 2).endPoint.1≤x+(H-y)*u₀ at gap
      rw [show a=H-y by linarith only [level]] at reach
      linarith only [reach,gap,mul_lt_mul_of_pos_left uMore (sub_pos.mpr below)]
    · have level := level_at_closed_point geo.far hit.2.1
      simp only [r,advance,mul_one] at level
      change y+t<U at low
      linarith only [earlier,level,low,belowFar]
  have before : (⟨(x,y),advance (u₀,1) (1,0) e⟩ : Ray)=r := by
    apply ray_eq
    · rfl
    · simp [r,advance,u,add_comm]
  rw [before]
  apply reflect_and_escape first
  have after : afterHit r (ms 1) t=⟨(q*h,h),f.eval u⟩ := by
    unfold afterHit
    rw [arrives,eastAt]
  rw [after]
  have inward : sideValue q (f.eval u)<0 := by
    rw [eastAt,own_turn geo.right]
    exact neg_neg_of_pos rightRate
  have marginAt (B k : ℝ) :
      reboundMargin A K B k (f.eval u)=reboundMargin (q*h,h) K B k (f.eval u) := by
    rw [eastAt]
    exact rebound_margin_at_right_hit (r := r) member arrives
  exact rising_from_right_then_escape geo pNeg qPos (yPos.trans below)
    ((le_max_left H floor).trans high.le) low.le belowFar leftLow
    (fun _ hmem => (ObtusePairedTipContinuations.closed_point_height_bounds hmem).2)
    (fun z hmem => ((nearBound z hmem).trans gap).trans width.le)
    eastward rising inward (marginAt U q ▸ clearRight) (marginAt L p ▸ clearLeft)

/-- A steeper right tilt and a lower bound for the left mirror's
height give a sufficient condition solely in terms of the geometry. -/
theorem escape_interval_of_upper_tip_projection {ms : Fin 4 → Mirror}
    {p q H K x y L : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qSteep : 1≤q) (yPos : 0<y) (below : y<H)
    (left : p*y<x) (right : x<q*y)
    (leftLow : ∀ z∈(ms 0).closedSegment, L≤z.2)
    (aboveNear : H<max (ms 1).startPoint.2 (ms 1).endPoint.2)
    (belowFar : max (ms 1).startPoint.2 (ms 1).endPoint.2<K)
    (leftBelow : L≤0)
    (leftLimit : p*L≤q*max (ms 1).startPoint.2 (ms 1).endPoint.2)
    (gap : let U := max (ms 1).startPoint.2 (ms 1).endPoint.2
      max (ms 2).startPoint.1 (ms 2).endPoint.1≤x+(H-y)*((q*U-x)/(U-y))) :
    EscapeFan ms (x,y) := by
  have qPos : 0<q := zero_lt_one.trans_le qSteep
  apply escape_interval_just_below_upper_right_tip geo pNeg qPos yPos below
    left right leftLow aboveNear belowFar gap
  let U := max (ms 1).startPoint.2 (ms 1).endPoint.2
  let u := (q*U-x)/(U-y)
  let v := reflected (ms 1) (u,1)
  have timePos : 0<U-y := sub_pos.mpr (below.trans aboveNear)
  have scale : u*(U-y)=q*U-x := div_mul_cancel₀ _ timePos.ne'
  have greater : q<u := by
    by_contra! le
    have product := mul_le_mul_of_nonneg_right le timePos.le
    nlinarith only [product,scale,right]
  have positiveU : 0<u := qPos.trans greater
  obtain ⟨horizontal,vertical⟩ := reflection_coordinates geo.right (u,1)
  change v.1*(1+q*q)=(q*q-1)*u+2*q*1 at horizontal
  change v.2*(1+q*q)=2*q*u+(1-q*q)*1 at vertical
  have den : 0≤1+q*q := (AcuteCapRates.denom_pos q).le
  have east : 0<v.1 := by
    apply pos_of_mul_pos_left _ den
    rw [horizontal]
    have sq : 1≤q*q := by nlinarith only [qSteep,sq_nonneg (q-1)]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr sq) positiveU.le)
      (by linarith only [qPos])
  have up : 0<v.2 := by
    apply pos_of_mul_pos_left _ den
    rw [vertical]
    nlinarith only [mul_pos qPos (sub_pos.mpr greater),sq_nonneg q]
  change 0<v.1 ∧ 0<v.2 ∧ 0<reboundMargin (q*U,U) K L p v
  refine ⟨east,up,?_⟩
  have projection : L<U := leftBelow.trans_lt ((yPos.trans below).trans aboveNear)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr leftLimit) up.le)
    (mul_pos (by linarith only [belowFar,projection]) east)

private noncomputable def exampleLeft : Mirror :=
  ⟨(2,-1),(-5,5/2),by intro h; have e := congrArg Prod.fst h; norm_num at e⟩

private noncomputable def exampleRight : Mirror :=
  ⟨(1,1/2),(6,3),by intro h; have e := congrArg Prod.fst h; norm_num at e⟩

private noncomputable def exampleNear : Mirror :=
  ⟨(0,2),(13/4,2),by intro h; have e := congrArg Prod.fst h; norm_num at e⟩

private noncomputable def exampleFar : Mirror :=
  ⟨(7,4),(9,4),by intro h; have e := congrArg Prod.fst h; norm_num at e⟩

noncomputable def tipProjectionExample (i : Fin 4) : Mirror :=
  if i=0 then exampleLeft else if i=1 then exampleRight else if i=2 then exampleNear else exampleFar

private theorem example_at_left : tipProjectionExample 0=exampleLeft := rfl
private theorem example_at_right : tipProjectionExample 1=exampleRight := rfl
private theorem example_at_near : tipProjectionExample 2=exampleNear := rfl
private theorem example_at_far : tipProjectionExample 3=exampleFar := rfl

private theorem example_layout : Layout tipProjectionExample (-2) 2 2 4 := by
  constructor <;> norm_num [side,base,example_at_left,example_at_right,example_at_near,example_at_far,
    exampleLeft,exampleRight,exampleNear,exampleFar]

theorem tip_projection_example_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (tipProjectionExample i).closedSegment (tipProjectionExample j).closedSegment := by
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
      example_at_far,exampleLeft,exampleRight,exampleNear,exampleFar] at X Y <;> linarith only [loA,hiA,loB,hiB,X,Y]

/-- Projection equality is attained by a disjoint layout whose
right tilt extends strictly above the lower horizontal mirror. -/
theorem tip_projection_equality_example :
    (let U := max (tipProjectionExample 1).startPoint.2 (tipProjectionExample 1).endPoint.2
     max (tipProjectionExample 2).startPoint.1 (tipProjectionExample 2).endPoint.1 =
      1/2 + (2-1)*((2*U-1/2)/(U-1))) ∧
    EscapeFan tipProjectionExample (1/2,1) := by
  have equal : (let U := max (tipProjectionExample 1).startPoint.2 (tipProjectionExample 1).endPoint.2
     max (tipProjectionExample 2).startPoint.1 (tipProjectionExample 2).endPoint.1 =
      1/2 + (2-1)*((2*U-1/2)/(U-1))) := by
    norm_num [example_at_right,example_at_near,exampleRight,exampleNear,max_def]
  refine ⟨equal,?_⟩
  apply escape_interval_of_upper_tip_projection (L := -1) example_layout
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro z member
    have lower := (ObtusePairedTipContinuations.closed_point_height_bounds member).1
    norm_num [example_at_left,exampleLeft,min_def] at lower
    exact lower
  · norm_num [example_at_right,exampleRight,max_def]
  · norm_num [example_at_right,exampleRight,max_def]
  · norm_num
  · norm_num [example_at_right,exampleRight,max_def]
  · norm_num [example_at_right,example_at_near,exampleNear,exampleRight,max_def]

#print axioms rising_from_right_then_escape
#print axioms escape_interval_just_below_upper_right_tip
#print axioms escape_interval_of_upper_tip_projection
#print axioms tip_projection_example_disjoint
#print axioms tip_projection_equality_example

end OMA.S_mo_286155.ObtuseBelowUpperTipFan
