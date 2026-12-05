import ObtuseCapFanSplit
import ObtuseNearApexOutwardFan

namespace OMA.S_mo_286155.ObtuseNearTipEscapeInterval

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseThreeBounceWindow ObtuseMixedProjection ObtuseFullCapInterval MirrorEndpointPerturbation
open ObtuseHorizontalFrequency

noncomputable def capCoordinate (source : Point) (H α : ℝ) : ℝ :=
  source.1-α*(H-source.2)

/-- The signed margins for the cap, the first tilted contact,
and the later return to the right mirror. At the dividing
aim the first flight may still touch the lower right tip. -/
noncomputable def capTests (source : Point) (p q H cLo cHi pLo pHi qLo qHi : ℝ) :
    List (ℝ → ℝ) :=
  let X := capCoordinate source H
  let G := fun α => gapAtApex (X α) H α
  let E := rightApproach p q
  [ (fun α => X α-cLo), (fun α => cHi-X α),
    (fun α => α-p), (fun α => q-α), G,
    (fun α => (returnVelocity p α).2), E,
    (fun α => -G α-pLo*(α-p)), (fun α => pHi*(α-p)+G α),
    (fun α => G α-qLo*E α), (fun α => qHi*E α-G α), (fun α => H*E α-G α) ]

private theorem each_cap_test_affine {source : Point} {p q H cLo cHi pLo pHi qLo qHi : ℝ}
    {f : ℝ → ℝ} (inList : f∈capTests source p q H cLo cHi pLo pHi qLo qHi) :
    ∀ α, f α=f 0+(f 1-f 0)*α := by
  intro α
  simp only [capTests,List.mem_cons,List.not_mem_nil,or_false] at inList
  rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp [capCoordinate,gapAtApex,rightApproach,returnVelocity,sideValue,AcuteCapRates.turn,AcuteCapRates.kick] <;>
    (try simp only [div_eq_mul_inv]) <;> ring

private theorem exit_affine (p q : ℝ) (coordinate : Point → ℝ)
    (affine : ∀ a : Point, coordinate a= a.1*coordinate (1,0)+a.2*coordinate (0,1))
    (α : ℝ) :
    coordinate (exitVelocity p q α)=coordinate (exitVelocity p q 0)+
      (coordinate (exitVelocity p q 1)-coordinate (exitVelocity p q 0))*α := by
  rw [affine (exitVelocity p q α),affine (exitVelocity p q 0),
    affine (exitVelocity p q 1)]
  dsimp [exitVelocity,returnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
  simp only [div_eq_mul_inv]
  ring

private theorem positive_near_of_affine {f : ℝ → ℝ} {u : ℝ}
    (affine : ∀ α, f α=f 0+(f 1-f 0)*α) (positive : 0<f u) :
    HoldsNear u (fun α => 0<f α) := by
  have center : 0<f 0+(f 1-f 0)*u := (affine u) ▸ positive
  exact (affine_positive center).imp (fun α prior => (affine α).symm ▸ prior)

/-- Strict affine tests remain positive on a common neighborhood. -/
theorem list_positive_near_of_affine {a : ℝ} (all : List (ℝ → ℝ))
    (affine : ∀ f∈all, ∀ α, f α=f 0+(f 1-f 0)*α)
    (strict : ∀ f∈all, 0<f a) :
    HoldsNear a (fun α => ∀ f∈all, 0<f α) := by
  have list_near (tests : List (ℝ → ℝ)) :
      (∀ f∈tests, f∈all) →
      HoldsNear a (fun α => ∀ f∈tests, 0<f α) := by
    induction tests with
    | nil => exact fun _ => ⟨1,zero_lt_one,by simp⟩
    | cons head tail ih =>
      intro subset
      have mem := subset head (by simp)
      have headNear := positive_near_of_affine (affine head mem) (strict head mem)
      have tailNear := ih (fun f belongs => subset f (List.mem_cons_of_mem _ belongs))
      exact (headNear.and tailNear).imp (fun α ok f member => by
        rcases List.mem_cons.mp member with rfl | mem
        · exact ok.1
        · exact ok.2 f mem)
  exact list_near all (fun _ member => member)

private theorem finite_cap_tests_near {source : Point} {p q H cLo cHi pLo pHi qLo qHi a : ℝ}
    (strict : ∀ f∈capTests source p q H cLo cHi pLo pHi qLo qHi, 0<f a) :
    HoldsNear a (fun α => ∀ f∈capTests source p q H cLo cHi pLo pHi qLo qHi, 0<f α) :=
  list_positive_near_of_affine _ (fun _ member => each_cap_test_affine member) strict

theorem escape_through_cap_of_normalized_departure {n : ℕ} {ms : Fin n → Mirror}
    {C : Fin n} {source : Point} {H α : ℝ} (near : base (ms C) H) (below : source.2<H)
    (first : ClosedFirst ms (capAim source (capCoordinate source H α) H) C 1)
    (rest : EscapesWithReflectingTips ms ⟨(capCoordinate source H α,H),(-α,-1)⟩) :
    EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H) := by
  have physical := ObtuseNearApexEscape.rescale_tip_escape (sub_pos.mpr below) rest
  have scaled : rescale (H-source.2) ⟨(capCoordinate source H α,H),(-α,-1)⟩=
      departure source (capCoordinate source H α) H := by
    dsimp [rescale,departure,capCoordinate]
    congr 1
    apply Prod.ext <;> dsimp <;> ring
  rw [scaled] at physical
  exact ObtuseCapTipHandoff.prepend_closed_prefix (departure_after_cap near first) physical

private theorem tip_miss_past_divide {source : Point} {q H L a α : ℝ}
    (before : L<2*H-source.2)
    (tie : gapAtApex (capCoordinate source H a) H a=L*(q-a))
    (after : a<α) :
    gapAtApex (capCoordinate source H α) H α<L*(q-α) := by
  have margin := mul_pos (sub_pos.mpr before) (sub_pos.mpr after)
  dsimp [capCoordinate,gapAtApex] at tie ⊢
  nlinarith only [tie,margin]

/-- The dividing aim from the geometric projection is exactly
the equality case of the first right-tip inequality. -/
theorem dividing_aim_matches_right_tip {source : Point} {q H L : ℝ}
    (before : L<2*H-source.2) :
    let a := (source.1-q*L)/(2*H-source.2-L)
    capCoordinate source H a=ObtuseCapTipHandoff.tipAimCoordinate source q H L ∧
      gapAtApex (capCoordinate source H a) H a=L*(q-a) := by
  let a := (source.1-q*L)/(2*H-source.2-L)
  have denominator := sub_pos.mpr before
  have scale : a*(2*H-source.2-L)=source.1-q*L := div_mul_cancel₀ _ denominator.ne'
  constructor
  · dsimp [capCoordinate,ObtuseCapTipHandoff.tipAimCoordinate,a]
    simp only [div_eq_mul_inv]
    ring
  · change gapAtApex (capCoordinate source H a) H a=L*(q-a)
    dsimp [capCoordinate,gapAtApex]
    nlinarith only [scale]

#print axioms dividing_aim_matches_right_tip

/-- If the tilted landing and exit tests have strict margins at the
dividing aim, there is a full one-sided interval of three-reflection
escapes. The first crossing of the right support falls below its
lower tip for every slope in this interval. -/
theorem escape_interval_below_right_tip {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K a : ℝ}
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (positive : 0<H) (levels : H<K) (ordered : p<q)
    (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (capLeft : p*H<min (ms C).startPoint.1 (ms C).endPoint.1)
    (capRight : max (ms C).startPoint.1 (ms C).endPoint.1<q*H)
    (earlyTip : min (ms Q).startPoint.2 (ms Q).endPoint.2<2*H-source.2)
    (tie : gapAtApex (capCoordinate source H a) H a=
      min (ms Q).startPoint.2 (ms Q).endPoint.2*(q-a))
    (strict : ∀ f∈capTests source p q H
      (min (ms C).startPoint.1 (ms C).endPoint.1) (max (ms C).startPoint.1 (ms C).endPoint.1)
      (min (ms P).startPoint.2 (ms P).endPoint.2) (max (ms P).startPoint.2 (ms P).endPoint.2)
      (min (ms Q).startPoint.2 (ms Q).endPoint.2) (max (ms Q).startPoint.2 (ms Q).endPoint.2),
      0<f a)
    (exit : (0<(exitVelocity p q a).2 ∧
       max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
       max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∨
      ((exitVelocity p q a).2<0 ∧ 0<sideValue p (exitVelocity p q a))) :
    ∃ ε>0, ∀ α, a<α → α<a+ε →
      EscapesWithReflectingTips ms (capAim source (capCoordinate source H α) H) := by
  have common := finite_cap_tests_near strict
  have upAffine (α : ℝ) : (exitVelocity p q α).2=(exitVelocity p q 0).2+
      ((exitVelocity p q 1).2-(exitVelocity p q 0).2)*α :=
    exit_affine p q Prod.snd (fun a => by dsimp; ring) α
  have downAffine (α : ℝ) : -(exitVelocity p q α).2= -(exitVelocity p q 0).2+
      (-(exitVelocity p q 1).2- -(exitVelocity p q 0).2)*α :=
    exit_affine p q (fun z => -z.2) (fun a => by dsimp; ring) α
  have sideAffine (α : ℝ) : sideValue p (exitVelocity p q α)=sideValue p (exitVelocity p q 0)+
      (sideValue p (exitVelocity p q 1)-sideValue p (exitVelocity p q 0))*α :=
    exit_affine p q (sideValue p) (fun a => by dsimp [sideValue]; ring) α
  have exits : HoldsNear a (fun α =>
      (0<(exitVelocity p q α).2 ∧ max (ms C).startPoint.1 (ms C).endPoint.1≤q*H ∧
       max (ms D).startPoint.1 (ms D).endPoint.1≤q*K) ∨
      ((exitVelocity p q α).2≤0 ∧ 0≤sideValue p (exitVelocity p q α))) := by
    rcases exit with ⟨up,nearEnd,farEnd⟩ | ⟨down,away⟩
    · exact (positive_near_of_affine upAffine up).imp (fun _ rising => .inl ⟨rising,nearEnd,farEnd⟩)
    · have desc := positive_near_of_affine downAffine (neg_pos.mpr down)
      have side := positive_near_of_affine sideAffine away
      exact (desc.and side).imp (fun _ both => .inr ⟨(neg_pos.mp both.1).le,both.2.le⟩)
  obtain ⟨ε,room,nearby⟩ := common.and exits
  refine ⟨ε,room,fun α greater upper => ?_⟩
  have close : |α-a|<ε := by
    rw [abs_of_pos (sub_pos.mpr greater)]
    linarith only [upper]
  obtain ⟨margins,exitTest⟩ := nearby α close
  simp only [capTests,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at margins
  obtain ⟨arrivalLeft,arrivalRight,leftRate,rightRate,apexGap,upward,approaches,
    leftLower,leftUpper,rightLower,rightUpper,returnTest⟩ := margins
  have returnBelow := returnTest _ rfl
  let X := capCoordinate source H α
  have nearMin : min (ms C).startPoint.1 (ms C).endPoint.1<X := sub_pos.mp arrivalLeft
  have nearMax : X<max (ms C).startPoint.1 (ms C).endPoint.1 := sub_pos.mp arrivalRight
  have first := cap_aim_first ms P Q C D complete left right near far below levels sourceLeft sourceRight
    (capLeft.trans nearMin) (nearMax.trans capRight)
    ((ObtuseCornerReduction.horizontal_closed near X).mpr ⟨nearMin.le,nearMax.le⟩)
  apply escape_through_cap_of_normalized_departure near below first
  have miss := tip_miss_past_divide earlyTip tie greater
  have rightEnds : min (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α≤gapAtApex X H α ∧
      gapAtApex X H α≤max (ms Q).startPoint.2 (ms Q).endPoint.2*rightApproach p q α :=
    ⟨(sub_pos.mp rightLower).le,(sub_pos.mp rightUpper).le⟩
  have lowerEnd :
      -gapAtApex X H α≤max (ms P).startPoint.2 (ms P).endPoint.2*(α-p) := by
    linarith only [leftUpper]
  rcases exitTest with ⟨up,nearEnd,farEnd⟩ | ⟨down,away⟩
  · exact escape_rising_of_right_tip_window ms P Q C D positive le_rfl levels ordered
      leftRate rightRate apexGap upward approaches complete left right near far
      ⟨(sub_pos.mp leftLower).le,lowerEnd⟩ miss rightEnds (sub_pos.mp returnBelow)
      up nearEnd farEnd
  · exact escape_of_right_tip_window_below_near ms P Q C D positive le_rfl levels ordered
      leftRate rightRate apexGap upward approaches complete left right near far
      ⟨(sub_pos.mp leftLower).le,lowerEnd⟩ miss rightEnds (sub_pos.mp returnBelow) down away

/-- A layout with a strict three-reflection escape window
on the left side of the cap-to-right-tip aim. -/
noncomputable def strictWindowScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨((828/625), (-16/25)), ((-34983/5000), (169/50)), by intro equal; norm_num at equal⟩
  | 1 => ⟨((1647/2000), (9/20)), ((549/50), 6), by intro equal; norm_num at equal⟩
  | 2 => ⟨((-19/10), 1), ((38/25), 1), by intro equal; norm_num at equal⟩
  | _ => ⟨((-1147/100), 5), ((216/25), 5), by intro equal; norm_num at equal⟩

private theorem val_zero : (0 : Fin 4).val=0 := rfl
private theorem val_one : (1 : Fin 4).val=1 := rfl
private theorem val_two : (2 : Fin 4).val=2 := rfl
private theorem val_three : (3 : Fin 4).val=3 := rfl

private theorem complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have bound := i.isLt
  have choices : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases choices with h | h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (Fin.ext h)))

/-- An entire left-side interval escapes in the same example
where the prescribed right-tip ray had a long itinerary in
the rational experiment. -/
theorem strict_window_example :
    ∃ ε>0, ∀ α, (273/1420)<α → α<(273/1420)+ε →
      EscapesWithReflectingTips strictWindowScene
        (capAim ((24/25), (21/25)) (capCoordinate ((24/25), (21/25)) 1 α) 1) := by
  apply escape_interval_below_right_tip strictWindowScene 0 1 2 3
    (p := (-207/100)) (q := (183/100)) (K := 5) complete
  all_goals try norm_num [strictWindowScene,val_zero,val_one,val_two,val_three,base,side,sideValue,
    capCoordinate,gapAtApex,rightApproach,returnVelocity,exitVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
  simp only [capTests,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  norm_num [capCoordinate,gapAtApex,rightApproach,returnVelocity,sideValue,AcuteCapRates.turn,
    AcuteCapRates.kick]

#print axioms strict_window_example

/-- A second layout with an open escape interval, in which the
last outgoing ray descends past the lower cap. -/
noncomputable def descendingWindowScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨((1677/2000), (-43/100)), ((-12363/2000), (317/100)), by intro equal; norm_num at equal⟩
  | 1 => ⟨((312/625), (6/25)), ((7696/625), (148/25)), by intro equal; norm_num at equal⟩
  | 2 => ⟨((-33/20), 1), ((47/25), 1), by intro equal; norm_num at equal⟩
  | _ => ⟨((-5357/500), (123/25)), ((24309/2500), (123/25)), by intro equal; norm_num at equal⟩

theorem descending_window_example :
    ∃ ε>0, ∀ α, (1102/2225)<α → α<(1102/2225)+ε →
      EscapesWithReflectingTips descendingWindowScene
        (capAim ((47/50), (87/100)) (capCoordinate ((47/50), (87/100)) 1 α) 1) := by
  apply escape_interval_below_right_tip descendingWindowScene 0 1 2 3
    (p := (-39/20)) (q := (52/25)) (K := (123/25)) complete
  all_goals try norm_num [descendingWindowScene,val_zero,val_one,val_two,val_three,base,side,sideValue,
    capCoordinate,gapAtApex,rightApproach,returnVelocity,exitVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
  simp only [capTests,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  norm_num [capCoordinate,gapAtApex,rightApproach,returnVelocity,sideValue,AcuteCapRates.turn,
    AcuteCapRates.kick]

#print axioms descending_window_example

/-- The outgoing crossing of a horizontal support after the two
tilted reflections depends on the launch data through the same
apex displacement. This permits an affine clearance test even
when a horizontal segment extends beyond the tilted support. -/
theorem final_cap_crossing_formula {p q X H α height : ℝ}
    (approaches : 0<rightApproach p q α) (up : 0<(exitVelocity p q α).2) :
    let G := gapAtApex X H α
    let Z := G/rightApproach p q α
    let w := exitVelocity p q α
    let r : Ray := ⟨(q*Z,Z),w⟩
    ObtuseLeftNearLeftEscape.xAtHeight r height=(height*w.1-G)/w.2 := by
  let G := gapAtApex X H α
  let Z := G/rightApproach p q α
  let v := returnVelocity p α
  let w := exitVelocity p q α
  have reflection := AcuteCapRates.kick_eq q v.1 v.2
  have transverse : sideValue q w=rightApproach p q α := by
    change sideValue q (AcuteCapRates.turn q v.1 v.2)= -sideValue q v
    dsimp [sideValue,AcuteCapRates.turn]
    nlinarith only [reflection]
  have atZ : Z*rightApproach p q α=G := div_mul_cancel₀ _ approaches.ne'
  have rate : Z*(w.1-q*w.2)=G := by
    change Z*sideValue q w=G
    rwa [transverse]
  change q*Z+((height-Z)/w.2)*w.1=(height*w.1-G)/w.2
  apply (eq_div_iff up.ne').mpr
  have scaled : (height-Z)/w.2*w.2=height-Z := div_mul_cancel₀ _ up.ne'
  calc
    _ = q*Z*w.2+(((height-Z)/w.2)*w.2)*w.1 := by ring
    _ = q*Z*w.2+(height-Z)*w.1 := by rw [scaled]
    _ = _ := by nlinarith only [rate]

theorem final_cap_clearance_right_iff {p q X H α height endpoint : ℝ}
    (approaches : 0<rightApproach p q α) (up : 0<(exitVelocity p q α).2) :
    let G := gapAtApex X H α
    let Z := G/rightApproach p q α
    let w := exitVelocity p q α
    let r : Ray := ⟨(q*Z,Z),w⟩
    endpoint<ObtuseLeftNearLeftEscape.xAtHeight r height ↔ endpoint*w.2+G<height*w.1 := by
  dsimp only
  rw [final_cap_crossing_formula approaches up,lt_div_iff₀ up]
  exact lt_sub_iff_add_lt

#print axioms final_cap_crossing_formula
#print axioms final_cap_clearance_right_iff

#print axioms escape_interval_below_right_tip

#print axioms list_positive_near_of_affine
#print axioms escape_through_cap_of_normalized_departure

end OMA.S_mo_286155.ObtuseNearTipEscapeInterval
