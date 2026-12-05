import ObtuseFixedFourthReflection

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorEndpointPerturbation AdaptiveApex
open MirrorClearPath MirrorEndpointEvents MirrorTipConventions ObtuseDirectTipAim ObtuseNearApexEscape
open ObtuseDirectApexRegion (sourceCutoff)
open ObtuseApexEscapeFan

/-- A denominator must be strictly positive for this one-sided
intersection test to represent a forward crossing. -/
def strictRightMargin (a b : ℝ) : Prop := 0<a ∨ (a=0 ∧ 0<b)

private theorem strict_right_margin_locally_iff (a b : ℝ) :
    HoldsNear 0 (fun e => 0<e → (0<a+b*e ↔ strictRightMargin a b)) := by
  rcases lt_trichotomy a 0 with negative | zero | positive
  · have base : 0< -a+(-b)*0 := by simpa only [mul_zero,add_zero,neg_pos] using negative
    apply (affine_positive base).imp
    intro e sign _
    have below : a+b*e<0 := by linarith only [sign,show (-b)*e= -(b*e) by ring]
    simp only [strictRightMargin,not_lt_of_ge below.le,not_lt_of_ge negative.le,
      negative.ne,false_and,or_self]
  · refine ⟨1,zero_lt_one,?_⟩
    intro e _ ePos
    rw [zero,zero_add,strictRightMargin]
    simp only [lt_irrefl,eq_self,true_and,false_or]
    exact ⟨fun h => pos_of_mul_pos_left h ePos.le, fun h => mul_pos h ePos⟩
  · have base : 0<a+b*0 := by simpa only [mul_zero,add_zero] using positive
    exact (affine_positive base).imp (fun _ sign _ => ⟨fun _ => Or.inl positive,fun _ => sign⟩)

/-- The affine ratio (A+B e)/(C+D e) has positive denominator
and lies between lo and hi for small positive e. -/
def affineReturnWindow (lo hi A B C D : ℝ) : Prop :=
  strictRightMargin C D ∧ rightMargin (A-lo*C) (B-lo*D) ∧
    rightMargin (hi*C-A) (hi*D-B)

private theorem affine_return_window_locally_iff (lo hi A B C D : ℝ) :
    HoldsNear 0 (fun e => 0<e →
      ((0<C+D*e ∧ lo*(C+D*e)≤A+B*e ∧ A+B*e≤hi*(C+D*e)) ↔
        affineReturnWindow lo hi A B C D)) := by
  have positive := strict_right_margin_locally_iff C D
  have lower := right_margin_locally_iff (A-lo*C) (B-lo*D)
  have upper := right_margin_locally_iff (hi*C-A) (hi*D-B)
  apply (positive.and (lower.and upper)).imp
  intro e localBounds ePos
  rw [←sub_nonneg (b := lo*(C+D*e)),←sub_nonneg (a := hi*(C+D*e))]
  have low : A+B*e-lo*(C+D*e)=(A-lo*C)+(B-lo*D)*e := by ring
  have high : hi*(C+D*e)-(A+B*e)=(hi*C-A)+(hi*D-B)*e := by ring
  rw [low,high,localBounds.1 ePos,localBounds.2.1 ePos,localBounds.2.2 ePos]
  rfl

/-- A tilted support bounds a side of the starting wedge. The
orientation chooses the sign of the forward denominator. -/
def downwardTiltWindow (m : Mirror) (p σ P N V : ℝ) (v d : Point) : Prop :=
  affineReturnWindow (min m.startPoint.2 m.endPoint.2) (max m.startPoint.2 m.endPoint.2)
    (σ*(2*P*v.1-N)) (σ*(2*P*d.1-V)) (σ*(v.1+p*v.2)) (σ*(d.1+p*d.2))

private theorem downward_tilt_contact_bounds
    {m : Mirror} {p σ P M : ℝ} {w : Point} (line : side m p 0)
    (up : 0<w.2)
    (approach : σ*sideValue p ((P*w.1-M)/w.2,P)<0)
    {t : ℝ} (hit : ClosedContact ⟨((P*w.1-M)/w.2,P),(w.1,-w.2)⟩ m t) :
    0<σ*(w.1+p*w.2) ∧
      min m.startPoint.2 m.endPoint.2*(σ*(w.1+p*w.2))≤σ*(2*P*w.1-M) ∧
      σ*(2*P*w.1-M)≤max m.startPoint.2 m.endPoint.2*(σ*(w.1+p*w.2)) := by
  let X := (P*w.1-M)/w.2
  let r : Ray := ⟨(X,P),(w.1,-w.2)⟩
  let Y := P-t*w.2
  have land := side_at_closed_point line hit.2.1
  have on : X+t*w.1=p*Y := by
    change X+t*w.1-p*(P+t*(-w.2))=0 at land
    dsimp [Y]
    linarith only [land,show p*(P+t*(-w.2))=p*(P-t*w.2) by ring]
  have start : σ*(X-p*P)<0 := approach
  have rate : 0<σ*(w.1+p*w.2) := by
    have travel : 0<t*(σ*(w.1+p*w.2)) := by
      dsimp [Y] at on
      nlinarith only [start,congrArg (fun z : ℝ => σ*z) on]
    exact pos_of_mul_pos_right travel hit.1.le
  have xEq : X*w.2=P*w.1-M := div_mul_cancel₀ _ up.ne'
  have yEq : Y*(w.1+p*w.2)=2*P*w.1-M := by
    have signed := congrArg (fun z : ℝ => z*w.2) on
    dsimp [Y] at signed ⊢
    nlinarith only [signed,xEq]
  have coordinate : Y*(σ*(w.1+p*w.2))=σ*(2*P*w.1-M) := by
    rw [←yEq]
    ring
  obtain ⟨low,high⟩ := height_range hit.2.1
  change min m.startPoint.2 m.endPoint.2≤P+t*(-w.2) at low
  change P+t*(-w.2)≤max m.startPoint.2 m.endPoint.2 at high
  have lowBound : min m.startPoint.2 m.endPoint.2≤Y := by dsimp [Y]; linarith only [low]
  have highBound : Y≤max m.startPoint.2 m.endPoint.2 := by dsimp [Y]; linarith only [high]
  rw [←coordinate]
  exact ⟨rate,mul_le_mul_of_nonneg_right lowBound rate.le,
    mul_le_mul_of_nonneg_right highBound rate.le⟩

private theorem downward_horizontal_contact_bounds
    {m : Mirror} {H P M : ℝ} {w : Point} (flat : base m H)
    (up : 0<w.2) {t : ℝ}
    (hit : ClosedContact ⟨((P*w.1-M)/w.2,P),(w.1,-w.2)⟩ m t) :
    min m.startPoint.1 m.endPoint.1*w.2≤(2*P-H)*w.1-M ∧
      (2*P-H)*w.1-M≤max m.startPoint.1 m.endPoint.1*w.2 := by
  let X := (P*w.1-M)/w.2
  let r : Ray := ⟨(X,P),(w.1,-w.2)⟩
  let z := advance r.origin r.direction t
  have level : z.2=H := level_at_closed_point flat hit.2.1
  have on : (z.1,H)∈m.closedSegment := by
    rw [←level]
    exact hit.2.1
  obtain ⟨lower,upper⟩ := (ObtuseCornerReduction.horizontal_closed flat _).mp on
  have coordinate : z.1*w.2=(2*P-H)*w.1-M := by
    change P+t*(-w.2)=H at level
    change (X+t*w.1)*w.2=_
    nlinarith only [congrArg (fun z : ℝ => z*w.1) level,
      show X*w.2=P*w.1-M from div_mul_cancel₀ _ up.ne']
  rw [←coordinate]
  exact ⟨mul_le_mul_of_nonneg_right lower up.le,mul_le_mul_of_nonneg_right upper up.le⟩

/-- Tests for the only three supports a downward ray can meet after
the fixed fourth reflection. The first two use heights, while the
near-mirror test uses the unfolded horizontal coordinate. -/
def downwardReturnCoverage (ms : Fin 4 → Mirror) (k q H P N V : ℝ)
    (j : Fin 4) (v d : Point) : Prop :=
  downwardTiltWindow (ms 0) (-k) (-1) P N V v d ∨
    downwardTiltWindow (ms 1) q 1 P N V v d ∨
    (j=3 ∧ affineReturnWindow (min (ms 2).startPoint.1 (ms 2).endPoint.1)
      (max (ms 2).startPoint.1 (ms 2).endPoint.1)
      ((2*P-H)*v.1-N) ((2*P-H)*d.1-V) v.2 d.2)

/-- A layout without an escape interval must meet at least one
downward-contact test on the ray family after its fourth reflection. -/
theorem downward_return_coverage_of_no_fan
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
    let v := shiftedReturnDirection ms b s 0
    let d := reflected (ms 0) (reflected (ms 1) (1,0))
    ∃ (j : Fin 4) (P : ℝ), ((j=2 ∧ P=H) ∨ (j=3 ∧ P=K)) ∧
      (j=2 ↔ horizontalCoversOnRight (ms 2) H N V v d) ∧
      downwardReturnCoverage ms k q H P N V j v d := by
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let b := H-y
  let V := 2*H-y
  let N := b*(x-s*V)
  let c := x-s*b
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  obtain ⟨j,P,chosen,nearIff,δ,δPos,forShift⟩ := fixed_fourth_reflection_of_no_fan
    geo kPos qPos wide xLo yPos below right apex crossesBelow towardHorizontals disjoint noFan
  have tilted (m : Mirror) (p σ : ℝ) := affine_return_window_locally_iff
    (min m.startPoint.2 m.endPoint.2) (max m.startPoint.2 m.endPoint.2)
    (σ*(2*P*v.1-N)) (σ*(2*P*d.1-V)) (σ*(v.1+p*v.2)) (σ*(d.1+p*d.2))
  have near := affine_return_window_locally_iff
    (min (ms 2).startPoint.1 (ms 2).endPoint.1) (max (ms 2).startPoint.1 (ms 2).endPoint.1)
    ((2*P-H)*v.1-N) ((2*P-H)*d.1-V) v.2 d.2
  obtain ⟨ε,εPos,windows⟩ := (tilted (ms 0) (-k) (-1)).and ((tilted (ms 1) q 1).and near)
  let axisRoom := if 0<s*b then s*b else 1
  have axisRoomPos : 0<axisRoom := by dsimp [axisRoom]; split <;> positivity
  let room := min (min δ ε) axisRoom
  have roomPos : 0<room := lt_min (lt_min δPos εPos) axisRoomPos
  let e := room/2
  have ePos : 0<e := half_pos roomPos
  have eRoom : e<room := half_lt_self roomPos
  have eδ : e<δ := eRoom.trans_le ((min_le_left _ _).trans (min_le_left δ ε))
  have eε : |e-0|<ε := by
    rw [sub_zero,abs_of_pos ePos]
    exact eRoom.trans_le ((min_le_left _ _).trans (min_le_right δ ε))
  obtain ⟨leftTest,rightTest,nearTest⟩ := windows e eε
  obtain ⟨wUp,leftAt,rightAt,path⟩ := forShift e ⟨ePos,eδ⟩
  let w := shiftedReturnDirection ms b s e
  let M := N+e*V
  let X := (P*w.1-M)/w.2
  let a : Ray := ⟨(X,P),(w.1,-w.2)⟩
  change 0<w.2 at wUp
  have wEq : w=(v.1+e*d.1,v.2+e*d.2) := shiftedReturnDirection_affine ms b s e
  have axis : c+e-x≠0 := by
    rw [show c+e-x=e-s*b by dsimp [c]; ring]
    by_cases positive : 0<s*b
    · have bound := eRoom.trans_le (min_le_right (min δ ε) axisRoom)
      have axisSmall : e<s*b := by simpa only [axisRoom,if_pos positive] using bound
      exact (sub_neg.mpr axisSmall).ne
    · exact (sub_pos.mpr ((le_of_not_gt positive).trans_lt ePos)).ne'
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans_le xLo
  have path' : ClearPrefix ms ⟨(x,y),(c+e-x,b)⟩ [2,1,0,j] a := path
  obtain ⟨i,t,hit⟩ := contact_after_interior_prefix_of_no_fan axis
    (source_outside_layout geo left right below) disjoint path' noFan
  have downward : 0<t*w.2 := mul_pos hit.1 wUp
  refine ⟨j,P,chosen,nearIff,?_⟩
  rcases index_values i with rfl | rfl | rfl | rfl
  · have approach : (-1:ℝ)*sideValue (-k) (X,P)<0 := by
      linarith only [leftAt]
    obtain ⟨rate,lo,hi⟩ := downward_tilt_contact_bounds (w := w) (M := M) geo.left wUp approach hit
    apply Or.inl
    apply (leftTest ePos).mp
    rw [wEq] at rate lo hi
    dsimp [M] at lo hi
    exact ⟨by nlinarith only [rate],by nlinarith only [lo],by nlinarith only [hi]⟩
  · have approach : (1:ℝ)*sideValue q (X,P)<0 := by simpa only [one_mul] using rightAt
    obtain ⟨rate,lo,hi⟩ := downward_tilt_contact_bounds (w := w) (M := M) geo.right wUp approach hit
    apply Or.inr
    apply Or.inl
    apply (rightTest ePos).mp
    rw [wEq] at rate lo hi
    dsimp [M] at lo hi
    exact ⟨by nlinarith only [rate],by nlinarith only [lo],by nlinarith only [hi]⟩
  · have atH := level_at_closed_point geo.near hit.2.1
    change P+t*(-w.2)=H at atH
    have farIndex : j=3 := by
      rcases chosen with ⟨_,level⟩ | ⟨index,_⟩
      · exfalso
        nlinarith only [atH,level,downward]
      · exact index
    obtain ⟨lo,hi⟩ := downward_horizontal_contact_bounds (w := w) (M := M) geo.near wUp hit
    apply Or.inr
    apply Or.inr
    refine ⟨farIndex,(nearTest ePos).mp ?_⟩
    rw [wEq] at wUp lo hi
    dsimp [M] at lo hi
    exact ⟨by simpa only [mul_comm e d.2] using wUp,by nlinarith only [lo],by nlinarith only [hi]⟩
  · have atK := level_at_closed_point geo.far hit.2.1
    change P+t*(-w.2)=K at atK
    rcases chosen with ⟨_,level⟩ | ⟨_,level⟩
    · nlinarith only [atK,level,downward,geo.heights]
    · nlinarith only [atK,level,downward]

#print axioms downward_return_coverage_of_no_fan

private theorem right_margin_nonnegative {a b : ℝ} (h : rightMargin a b) : 0≤a := by
  rcases h with strictly | ⟨zero,_⟩
  · exact strictly.le
  · exact zero.ge

private theorem strict_right_margin_nonnegative {a b : ℝ} (h : strictRightMargin a b) : 0≤a := by
  rcases h with strictly | ⟨zero,_⟩
  · exact strictly.le
  · exact zero.ge

private theorem height_ten_downward_tests_of_no_fan
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (7/5,9/10)) :
    let v : Point := (478823/6017830,305101/3008915)
    let d := reflected (ms 0) (reflected (ms 1) (1,0))
    max (ms 2).startPoint.1 (ms 2).endPoint.1<(17/10:ℝ) ∧
    ∃ (j : Fin 4) (P : ℝ), ((j=2 ∧ P=1) ∨ (j=3 ∧ P=10)) ∧
      (j=2 ↔ horizontalCoversOnRight (ms 2) 1 (23/455) (11/10) v d) ∧
      downwardReturnCoverage ms (3/5) (17/10) 1 P (23/455) (11/10) j v d := by
  have mapped : Layout ms (-(3/5)) (17/10) 1 10 := by
    convert geo using 2
    ring
  have picked : min (sourceCutoff (3/5) (17/10))
      (((3/5:ℝ)*10+7/5)/(10-9/10)) = (74/91:ℝ) := by
    rw [min_eq_right (by norm_num [sourceCutoff])]
    norm_num
  have finished := shifted_return_direction_for_far_height_ten mapped
  have nearExtent : max (ms 2).startPoint.1 (ms 2).endPoint.1<(17/10:ℝ) := by
    simpa only [mul_one] using (ObtuseApexDeparture.near_right_extent_of_no_fan
      (x := 7/5) (y := 9/10) mapped (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) disjoint noFan)
  have conditions := downward_return_coverage_of_no_fan (x := 7/5) (y := 9/10)
    mapped (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) apex (by rw [picked]; norm_num)
    (by simp only [picked,finished]; norm_num [sideValue]) disjoint noFan
  have virtual : (2*1-(9/10:ℝ))=11/10 := by norm_num
  have numerator : (1-(9/10:ℝ))*(7/5-(74/91)*(11/10))=23/455 := by norm_num
  refine ⟨nearExtent,?_⟩
  simpa only [picked,finished,virtual,numerator] using conditions

private theorem height_ten_right_contact_after_four_of_no_fan
    {ms : Fin 4 → Mirror} {j : Fin 4} {P : ℝ}
    (nearExtent : max (ms 2).startPoint.1 (ms 2).endPoint.1<(17/10:ℝ))
    (chosen : (j=2 ∧ P=1) ∨ (j=3 ∧ P=10))
    (coverage : downwardReturnCoverage ms (3/5) (17/10) 1 P (23/455) (11/10) j
      (478823/6017830,305101/3008915) (reflected (ms 0) (reflected (ms 1) (1,0)))) :
    downwardTiltWindow (ms 1) (17/10) 1 P (23/455) (11/10)
      (478823/6017830,305101/3008915) (reflected (ms 0) (reflected (ms 1) (1,0))) := by
  rcases coverage with left | right | ⟨farIndex,near⟩
  · obtain ⟨mayApproach,_,_⟩ := left
    have nonnegative := strict_right_margin_nonnegative mayApproach
    norm_num at nonnegative
  · exact right
  · have level : P=10 := by
      rcases chosen with ⟨nearIndex,_⟩ | ⟨_,h⟩
      · exact ((by decide : (2:Fin 4)≠3) (nearIndex.symm.trans farIndex)).elim
      · exact h
    subst P
    obtain ⟨_,_,upper⟩ := near
    have bound := right_margin_nonnegative upper
    nlinarith only [bound,nearExtent]

/-- In the height-ten example, a far return escapes when the right
tilted mirror ends below its predicted support crossing. -/
theorem open_fan_after_far_return_when_right_mirror_is_short
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (nearUpMiss : (174625/610202:ℝ)<min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightShort : max (ms 1).startPoint.2 (ms 1).endPoint.2<(7726885/1263472:ℝ))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (7/5,9/10) := by
  by_contra noFan
  obtain ⟨nearExtent,j,P,chosen,nearIff,coverage⟩ :=
    height_ten_downward_tests_of_no_fan geo apex disjoint noFan
  have level : P=10 := by
    rcases chosen with ⟨index,_⟩ | ⟨_,h⟩
    · obtain ⟨lower,_⟩ := nearIff.mp index
      have bound := right_margin_nonnegative lower
      exfalso
      nlinarith only [bound,nearUpMiss]
    · exact h
  subst P
  obtain ⟨_,_,upper⟩ := height_ten_right_contact_after_four_of_no_fan nearExtent chosen coverage
  have bound := right_margin_nonnegative upper
  nlinarith only [bound,rightShort]

/-- The two possible fourth mirrors give different required
heights on the opposing tilted segment, regardless of either
horizontal segment's length or exact placement. -/
theorem opposing_extent_for_height_ten_after_four_of_no_fan
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (7/5,9/10)) :
    min (ms 1).startPoint.2 (ms 1).endPoint.2≤(136135/315868:ℝ) ∨
      (7726885/1263472:ℝ)≤max (ms 1).startPoint.2 (ms 1).endPoint.2 := by
  obtain ⟨nearExtent,j,P,chosen,_,coverage⟩ :=
    height_ten_downward_tests_of_no_fan geo apex disjoint noFan
  obtain ⟨_,lower,upper⟩ := height_ten_right_contact_after_four_of_no_fan nearExtent chosen coverage
  rcases chosen with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · left
    have bound := right_margin_nonnegative lower
    nlinarith only [bound]
  · right
    have bound := right_margin_nonnegative upper
    nlinarith only [bound]

#print axioms open_fan_after_far_return_when_right_mirror_is_short
#print axioms opposing_extent_for_height_ten_after_four_of_no_fan

/-- Shortening the right segment from both ends in the height-ten
example gives an open escape interval for either horizontal layout. -/
theorem open_fan_when_opposing_mirror_between_return_heights
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (rightLower : (136135/315868:ℝ)<min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (rightUpper : max (ms 1).startPoint.2 (ms 1).endPoint.2<(7726885/1263472:ℝ))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (7/5,9/10) := by
  by_contra noFan
  exact (opposing_extent_for_height_ten_after_four_of_no_fan geo apex disjoint noFan).elim
    (not_le_of_gt rightLower) (not_le_of_gt rightUpper)

#print axioms open_fan_when_opposing_mirror_between_return_heights

end OMA.S_mo_286155.FixedApex
