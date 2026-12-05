import ObtuseUnderTipRightReturn

namespace OMA.S_mo_286155.ObtuseUnderTipSecondCapSplit

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseThreeReflectionExit
open ObtuseThreeBounceWindow ObtuseLeftNearLeftEscape ObtuseUnderTipRightReturn
open MirrorEndpointPerturbation ObtuseNearTipEscapeInterval

/-- If the right support is crossed below its lower tip, the left
crossing is first whenever it is forward and on the left mirror. -/
theorem first_left_from_cap_with_other_miss {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H X u d B : ℝ} (down : 0<d)
    (gapEq : X*d+H*u=B) (leftRate : 0< -(p*d+u))
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(-(p*d+u))≤ -B ∧
      -B≤max (ms P).startPoint.2 (ms P).endPoint.2*(-(p*d+u)))
    (leftBelow : -B<H*(-(p*d+u)))
    (clearsRight : (0<q*d+u ∧ B<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u)) ∨
      (p<q ∧ X<q*H ∧ B≤0))
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H)
    (avoidOther : ∀ t<(H-(-B/(-(p*d+u))))/d, ¬ClosedContact ⟨(X,H),(u,-d)⟩ (ms D) t) :
    let Y := -B/(-(p*d+u))
    let t := (H-Y)/d
    let r : Ray := ⟨(X,H),(u,-d)⟩
    ClosedFirst ms r P t ∧ advance r.origin r.direction t=(p*Y,Y) := by
  let Y := -B/(-(p*d+u))
  let t := (H-Y)/d
  let r : Ray := ⟨(X,H),(u,-d)⟩
  have yEq : Y*(-(p*d+u))= -B := div_mul_cancel₀ _ leftRate.ne'
  have below : Y<H := (div_lt_iff₀ leftRate).mpr leftBelow
  have tEq : t*d=H-Y := div_mul_cancel₀ _ down.ne'
  have tPos : 0<t := div_pos (sub_pos.mpr below) down
  have invariant (s : ℝ) : (X+s*u)*d+(H+s*(-d))*u=B := by nlinarith only [gapEq]
  have point : advance r.origin r.direction t=(p*Y,Y) := by
    have height : H+t*(-d)=Y := by linarith only [tEq]
    refine Prod.ext ?_ height
    change X+t*u=p*Y
    apply mul_right_cancel₀ down.ne'
    have carried := invariant t
    rw [height] at carried
    nlinarith only [carried,yEq]
  have onP : (p*Y,Y)∈(ms P).closedSegment := tilted_closed left
    ((le_div_iff₀ leftRate).mpr leftEnds.1) ((div_le_iff₀ leftRate).mpr leftEnds.2)
  have contact : ClosedContact r (ms P) t := ⟨tPos,point.symm ▸ onP,
    transverse_to_tilt left (by
      change u-p*(-d)≠0
      exact (show u-p*(-d)<0 by linarith only [leftRate]).ne)⟩
  refine ⟨⟨contact,?_⟩,point⟩
  intro i s early hit
  rcases complete i with same | same | same | same
  · subst i
    exact early.ne (closed_contact_time_unique hit contact)
  · subst i
    rcases clearsRight with ⟨rightRate,miss⟩ | ⟨ordered,inside,gap⟩
    · have onQ := side_at_closed_point right hit.2.1
      change X+s*u-q*(H+s*(-d))=0 at onQ
      have carried := invariant s
      rw [sub_eq_zero.mp onQ] at carried
      have height := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).1
      change min (ms Q).startPoint.2 (ms Q).endPoint.2≤H+s*(-d) at height
      have bound := mul_le_mul_of_nonneg_right height rightRate.le
      nlinarith only [carried,bound,miss]
    · have initial : sideValue q r.origin<0 := sub_neg.mpr inside
      have yNonnegative : 0≤Y := div_nonneg (neg_nonneg.mpr gap) leftRate.le
      have endSide : sideValue q (advance r.origin r.direction t)≤0 := by
        rw [point]
        change p*Y-q*Y≤0
        rw [←sub_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ordered.le) yNonnegative
      have onRight := side_at_closed_point right hit.2.1
      have interpolate : t*sideValue q (advance r.origin r.direction s)=
          (t-s)*sideValue q r.origin+s*sideValue q (advance r.origin r.direction t) := by
        rw [sideValue_advance,sideValue_advance]
        ring
      have interior := add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (sub_pos.mpr early) initial)
        (mul_nonpos_of_nonneg_of_nonpos hit.1.le endSide)
      rw [onRight,mul_zero] at interpolate
      exact interior.ne interpolate.symm
  · subst i
    have level := level_at_closed_point near hit.2.1
    change H+s*(-d)=H at level
    linarith only [level,mul_pos hit.1 down]
  · subst i
    exact avoidOther s early hit

/-- If the right support is crossed below its lower tip, the left
crossing is first whenever it is forward and on the left mirror. -/
theorem first_left_after_cap_with_clearance {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K X u d B : ℝ} (levels : H<K) (down : 0<d)
    (gapEq : X*d+H*u=B) (leftRate : 0< -(p*d+u))
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(-(p*d+u))≤ -B ∧
      -B≤max (ms P).startPoint.2 (ms P).endPoint.2*(-(p*d+u)))
    (leftBelow : -B<H*(-(p*d+u)))
    (clearsRight : (0<q*d+u ∧ B<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u)) ∨
      (p<q ∧ X<q*H ∧ B≤0))
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) :
    let Y := -B/(-(p*d+u))
    let t := (H-Y)/d
    let r : Ray := ⟨(X,H),(u,-d)⟩
    ClosedFirst ms r P t ∧ advance r.origin r.direction t=(p*Y,Y) := by
  apply first_left_from_cap_with_other_miss ms P Q C D down gapEq leftRate leftEnds leftBelow clearsRight
    complete left right near
  intro t _ hit
  have level := level_at_closed_point far hit.2.1
  change H+t*(-d)=K at level
  linarith only [level,levels,mul_pos hit.1 down]

theorem first_left_after_cap_of_below_right_tip {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K X u d B : ℝ} (levels : H<K) (down : 0<d)
    (gapEq : X*d+H*u=B) (leftRate : 0< -(p*d+u)) (rightRate : 0<q*d+u)
    (leftEnds :
      min (ms P).startPoint.2 (ms P).endPoint.2*(-(p*d+u))≤ -B ∧
      -B≤max (ms P).startPoint.2 (ms P).endPoint.2*(-(p*d+u)))
    (leftBelow : -B<H*(-(p*d+u)))
    (miss : B<min (ms Q).startPoint.2 (ms Q).endPoint.2*(q*d+u))
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) :
    let Y := -B/(-(p*d+u))
    let t := (H-Y)/d
    let r : Ray := ⟨(X,H),(u,-d)⟩
    ClosedFirst ms r P t ∧ advance r.origin r.direction t=(p*Y,Y) :=
  first_left_after_cap_with_clearance ms P Q C D levels down gapEq leftRate leftEnds leftBelow
    (.inl ⟨rightRate,miss⟩) complete left right near far

noncomputable def secondCapGap (source : Point) (p q H α : ℝ) : ℝ :=
  gapAtApex (capCoordinate source H α) H α +
    2*H*((returnVelocity p α).1+(rightReturnVelocity p q α).1)

noncomputable def secondCapTipTest (source : Point) (p q H L α : ℝ) : ℝ :=
  let w := rightReturnVelocity p q α
  secondCapGap source p q H α-L*(q*w.2+w.1)

theorem second_cap_tip_test_affine (source : Point) (p q H L α : ℝ) :
    secondCapTipTest source p q H L α=secondCapTipTest source p q H L 0+
      (secondCapTipTest source p q H L 1-secondCapTipTest source p q H L 0)*α := by
  dsimp [secondCapTipTest,secondCapGap,capCoordinate,gapAtApex,rightReturnVelocity,
    returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
  simp only [div_eq_mul_inv]
  ring

private theorem snoc_first {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} {i : Fin n} {t : ℝ}
    (path : ClosedFollows ms word r a) (first : ClosedFirst ms a i t) :
    ClosedFollows ms (word++[i]) r (afterHit a (ms i) t) := by
  induction path with
  | nil => exact .hit first (.nil _)
  | hit prior _ ih => exact .hit prior (ih first)

/-- The conditions that remain strict at the dividing slope.
The test for crossing below or above the right tip is kept separate. -/
noncomputable def splitTests {n : ℕ} (ms : Fin n → Mirror) (P Q : Fin n)
    (source : Point) (p q H : ℝ) : List (ℝ → ℝ) :=
  let w := rightReturnVelocity p q
  let B := secondCapGap source p q H
  let EL := fun α => -(p*(w α).2+(w α).1)
  let ER := fun α => q*(w α).2+(w α).1
  [ (fun α => (w α).2), EL, ER,
    (fun α => -B α-min (ms P).startPoint.2 (ms P).endPoint.2*EL α),
    (fun α => max (ms P).startPoint.2 (ms P).endPoint.2*EL α+B α),
    (fun α => H*EL α+B α),
    (fun α => max (ms Q).startPoint.2 (ms Q).endPoint.2*ER α-B α),
    (fun α => H*ER α-B α) ]

private theorem each_split_test_affine {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {source : Point} {p q H : ℝ} {f : ℝ → ℝ}
    (member : f∈splitTests ms P Q source p q H) (α : ℝ) :
    f α=f 0+(f 1-f 0)*α := by
  simp only [splitTests,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp [secondCapGap,capCoordinate,gapAtApex,rightReturnVelocity,returnVelocity,
      AcuteCapRates.turn,AcuteCapRates.kick] <;>
    simp only [div_eq_mul_inv] <;> ring

private theorem finite_split_tests_near {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
    {source : Point} {p q H a : ℝ}
    (strict : ∀ f∈splitTests ms P Q source p q H, 0<f a) :
    HoldsNear a (fun α => ∀ f∈splitTests ms P Q source p q H, 0<f α) := by
  let all := splitTests ms P Q source p q H
  have enough (tests : List (ℝ → ℝ)) (subset : ∀ f∈tests, f∈all) :
      HoldsNear a (fun α => ∀ f∈tests, 0<f α) := by
    induction tests with
    | nil => exact ⟨1,zero_lt_one,by simp⟩
    | cons head tail ih =>
      have member : head∈all := subset head (by simp)
      have eq := each_split_test_affine member a
      have positive : 0<head 0+(head 1-head 0)*a := eq ▸ strict head member
      have near := (affine_positive positive).imp (fun α sign =>
        (each_split_test_affine member α).symm ▸ sign)
      have tailNear := ih (fun f belongs => subset f (List.mem_cons_of_mem _ belongs))
      exact (near.and tailNear).imp (fun α signs f found => by
        rcases List.mem_cons.mp found with rfl | inTail
        · exact signs.1
        · exact signs.2 f inTail)
  exact enough all (fun _ member => member)

/-- Near a direction aimed at the right tip on the third descent,
one side visits the left mirror and the other visits the right.
The dividing direction itself reflects at the right tip. -/
theorem under_tip_second_cap_split {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (tipPositive : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (trip : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a)
    (strict : ∀ f∈splitTests ms P Q source p q H, 0<f a)
    (atTip : secondCapTipTest source p q H (min (ms Q).startPoint.2 (ms Q).endPoint.2) a=0) :
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    let σ := secondCapTipTest source p q H L 1-secondCapTipTest source p q H L 0
    HoldsNear a (fun α => ∃ out : Ray,
      ClosedFollows ms ([P,C,Q,C]++[if σ*(α-a)<0 then P else Q])
        ⟨(capCoordinate source H α,H),(-α,-1)⟩ out ∧
      (α=a → out.origin=(q*L,L))) := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let S := secondCapTipTest source p q H L
  let σ := S 1-S 0
  have sign (α : ℝ) : S α=σ*(α-a) := by
    have here := second_cap_tip_test_affine source p q H L α
    have center := second_cap_tip_test_affine source p q H L a
    change S α=S 0+σ*α at here
    change S a=S 0+σ*a at center
    change S a=0 at atTip
    nlinarith only [here,center,atTip]
  have prefixNear := under_tip_round_trip_interval ms P Q C D positive ordered levels
    complete left right near far trip
  apply (prefixNear.and (finite_split_tests_near strict)).imp
  intro α shared
  obtain ⟨path,tests⟩ := shared
  simp only [splitTests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at tests
  obtain ⟨up,leftRate,rightRate,leftLo,leftHi,leftH,rightHi,rightH,_⟩ := tests
  let X := capCoordinate source H α
  let v := returnVelocity p α
  let w := rightReturnVelocity p q α
  let W := (H*w.1+(2*H*v.1+gapAtApex X H α))/w.2
  let B := secondCapGap source p q H α
  let r : Ray := ⟨(W,H),(w.1,-w.2)⟩
  have gapEq : W*w.2+H*w.1=B := by
    dsimp only [W]
    rw [div_mul_cancel₀ _ up.ne']
    dsimp [B,secondCapGap,X,v,w]
    ring
  have testEq : B-L*(q*w.2+w.1)=σ*(α-a) := sign α
  by_cases choosesLeft : σ*(α-a)<0
  · have miss : B<L*(q*w.2+w.1) := sub_neg.mp (testEq.symm ▸ choosesLeft)
    have bounds : min (ms P).startPoint.2 (ms P).endPoint.2*(-(p*w.2+w.1))≤ -B ∧
        -B≤max (ms P).startPoint.2 (ms P).endPoint.2*(-(p*w.2+w.1)) :=
      ⟨(sub_pos.mp leftLo).le,by linarith only [leftHi]⟩
    obtain ⟨first,_⟩ := first_left_after_cap_of_below_right_tip ms P Q C D levels up gapEq
      leftRate rightRate bounds (by linarith only [leftH]) miss complete left right near far
    refine ⟨afterHit r (ms P) ((H-(-B/(-(p*w.2+w.1))))/w.2),?_,?_⟩
    · rw [if_pos choosesLeft]
      exact snoc_first path first
    · intro equal
      rw [equal,sub_self,mul_zero] at choosesLeft
      exact (lt_irrefl 0 choosesLeft).elim
  · have lower : L*(q*w.2+w.1)≤B := sub_nonneg.mp (testEq.symm ▸ le_of_not_gt choosesLeft)
    have gap : 0<B := (mul_pos tipPositive rightRate).trans_le lower
    obtain ⟨first,atPoint⟩ := first_right_of_positive_gap ms P Q C D levels up gapEq gap
      (neg_nonneg.mp leftRate.le) rightRate ⟨lower,(sub_pos.mp rightHi).le⟩
      (sub_pos.mp rightH) complete left right near far
    refine ⟨afterHit r (ms Q) ((H-B/(q*w.2+w.1))/w.2),?_,?_⟩
    · rw [if_neg choosesLeft]
      exact snoc_first path first
    · intro equal
      have atZero : B-L*(q*w.2+w.1)=0 := by
        rw [testEq,equal,sub_self,mul_zero]
      have height : B/(q*w.2+w.1)=L := (div_eq_iff rightRate.ne').mpr (sub_eq_zero.mp atZero)
      change advance _ _ _=(q*L,L)
      rw [atPoint,height]

open ObtuseFullCapInterval ObtuseHorizontalFrequency ObtuseMixedProjection

/-- The same split holds for rays from the source when the first
horizontal aim lies in the interior of the lower mirror and the wedge. -/
theorem under_tip_second_cap_split_from_source {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ} (positive : 0<H) (ordered : p<q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (aimLo : max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)<capCoordinate source H a)
    (aimHi : capCoordinate source H a<min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1))
    (tipPositive : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (trip : ∀ f∈roundTripTests ms P Q C source p q H, 0<f a)
    (strict : ∀ f∈splitTests ms P Q source p q H, 0<f a)
    (atTip : secondCapTipTest source p q H (min (ms Q).startPoint.2 (ms Q).endPoint.2) a=0) :
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    let σ := secondCapTipTest source p q H L 1-secondCapTipTest source p q H L 0
    HoldsNear a (fun α => ∃ out : Ray,
      ClosedFollows ms (C::([P,C,Q,C]++[if σ*(α-a)<0 then P else Q]))
        (capAim source (capCoordinate source H α) H) out ∧
      (α=a → out.origin=(q*L,L))) := by
  let low := max (p*H) (min (ms C).startPoint.1 (ms C).endPoint.1)
  let high := min (q*H) (max (ms C).startPoint.1 (ms C).endPoint.1)
  have lowerEq (α : ℝ) : capCoordinate source H α-low=
      (source.1-low)+(source.2-H)*α := by dsimp [capCoordinate]; ring
  have upperEq (α : ℝ) : high-capCoordinate source H α=
      (high-source.1)+(H-source.2)*α := by dsimp [capCoordinate]; ring
  have nearLow : HoldsNear a (fun α => low<capCoordinate source H α) :=
    (affine_positive (lowerEq a ▸ sub_pos.mpr aimLo)).imp
      (fun α h => sub_pos.mp (lowerEq α ▸ h))
  have nearHigh : HoldsNear a (fun α => capCoordinate source H α<high) :=
    (affine_positive (upperEq a ▸ sub_pos.mpr aimHi)).imp
      (fun α h => sub_pos.mp (upperEq α ▸ h))
  have split := under_tip_second_cap_split ms P Q C D positive ordered levels complete
    left right near far tipPositive trip strict atTip
  apply ((nearLow.and nearHigh).and split).imp
  intro α shared
  obtain ⟨⟨aimLeft,aimRight⟩,out,path,endpoint⟩ := shared
  let X := capCoordinate source H α
  let c := H-source.2
  have onCap : (X,H)∈(ms C).closedSegment :=
    (ObtuseCornerReduction.horizontal_closed near X).mpr
      ⟨(le_max_right _ _).trans aimLeft.le,aimRight.le.trans (min_le_right _ _)⟩
  have first := cap_aim_first ms P Q C D complete left right near far below levels sourceLeft sourceRight
    ((le_max_left _ _).trans_lt aimLeft) (aimRight.trans_le (min_le_left _ _)) onCap
  have scaled := ObtuseNearApexEscape.rescale_tip_follows (sub_pos.mpr below) path
  have scaledStart : rescale c ⟨(X,H),(-α,-1)⟩=afterHit (capAim source X H) (ms C) 1 := by
    have same : afterHit (capAim source X H) (ms C) 1=departure source X H := by
      change (⟨advance source (X-source.1,H-source.2) 1,
        reflected (ms C) (X-source.1,H-source.2)⟩ : Ray)=_
      rw [reflected_base near]
      unfold departure
      congr 1 <;> apply Prod.ext <;> dsimp [advance] <;> ring
    rw [same]
    dsimp [rescale,departure,X,c,capCoordinate]
    congr 1
    apply Prod.ext <;> dsimp <;> ring
  exact ⟨rescale c out,.hit first (scaledStart ▸ scaled),endpoint⟩

private theorem scene_index_0 : (0 : Fin 4).val=0 := rfl
private theorem scene_index_1 : (1 : Fin 4).val=1 := rfl
private theorem scene_index_2 : (2 : Fin 4).val=2 := rfl
private theorem scene_index_3 : (3 : Fin 4).val=3 := rfl

theorem second_cap_split_example :
    HoldsNear (9/20) (fun α => ∃ out : Ray,
      ClosedFollows roundTripScene [2,0,2,1,2,if (9/20)<α then 0 else 1]
        (capAim ((129/200),(9/10)) (capCoordinate ((129/200),(9/10)) 1 α) 1) out ∧
      (α=(9/20) → out.origin=((2/5),(1/5)))) := by
  let O : Point := ((129/200),(9/10))
  let S := secondCapTipTest O (-2) 2 1 (1/5)
  have index (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have bound := i.isLt
    have choices : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases choices with equal | equal | equal | equal
    · exact .inl (Fin.ext equal)
    · exact .inr (.inl (Fin.ext equal))
    · exact .inr (.inr (.inl (Fin.ext equal)))
    · exact .inr (.inr (.inr (Fin.ext equal)))
  have sign : S 1-S 0<0 := by
    norm_num [S,O,secondCapTipTest,secondCapGap,capCoordinate,gapAtApex,rightReturnVelocity,
      returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
  have split : HoldsNear (9/20) (fun α => ∃ out : Ray,
      ClosedFollows roundTripScene (2::([0,2,1,2]++[if (S 1-S 0)*(α-9/20)<0 then 0 else 1]))
        (capAim O (capCoordinate O 1 α) 1) out ∧ (α=9/20 → out.origin=(2/5,1/5))) := by
    have result := under_tip_second_cap_split_from_source roundTripScene 0 1 2 3
      (source := O) (a := (9/20)) (p := -2) (q := 2) (H := 1) (K := 5)
    simp only [roundTripScene,scene_index_1] at result
    norm_num only [min_def,show ¬ (6:ℝ)<1/5 by norm_num,show (1:ℝ)/5≤6 by norm_num,
      if_true,show (2:ℝ)*(1/5)=2/5 by ring] at result
    apply result _ _ _ index
    all_goals
      norm_num [roundTripScene,scene_index_0,scene_index_1,scene_index_2,scene_index_3,O,side,base,
        sideValue,roundTripTests,splitTests,secondCapGap,secondCapTipTest,
        capCoordinate,gapAtApex,rightApproach,rightReturnVelocity,returnVelocity,
        AcuteCapRates.turn,AcuteCapRates.kick,List.forall_mem_cons]
  apply split.imp
  intro α shared
  obtain ⟨out,path,endpoint⟩ := shared
  by_cases later : (9/20:ℝ)<α
  · have check := mul_neg_of_neg_of_pos sign (sub_pos.mpr later)
    rw [if_pos check] at path
    rw [if_pos later]
    exact ⟨out,path,endpoint⟩
  · have check := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos sign.le (sub_nonpos.mpr (le_of_not_gt later)))
    rw [if_neg check] at path
    rw [if_neg later]
    exact ⟨out,path,endpoint⟩

#print axioms first_left_after_cap_of_below_right_tip
#print axioms first_left_after_cap_with_clearance
#print axioms first_left_from_cap_with_other_miss
#print axioms second_cap_tip_test_affine
#print axioms under_tip_second_cap_split
#print axioms under_tip_second_cap_split_from_source
#print axioms second_cap_split_example

end OMA.S_mo_286155.ObtuseUnderTipSecondCapSplit
