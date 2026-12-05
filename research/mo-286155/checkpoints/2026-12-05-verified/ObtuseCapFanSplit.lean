import ObtuseCapTipHandoff

namespace OMA.S_mo_286155.ObtuseCapFanSplit

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseReflectingHorizontalAlignment ObtuseMixedProjection ObtuseTwoTiltOverlap
open ObtuseEscapeBands ObtuseFullCapInterval ObtuseCapTipHandoff ObtuseReflectingEndpointNeighborhood

private theorem departure_first_tilt {n : ℕ} {ms : Fin n → Mirror} {I J C D : Fin n}
    {source : Point} {X H K t : ℝ}
    (complete : ∀ i, i=I ∨ i=J ∨ i=C ∨ i=D)
    (near : base (ms C) H) (far : base (ms D) K) (levels : H<K) (below : source.2<H)
    (hit : ClosedContact (departure source X H) (ms I) t)
    (missOther : ∀ u, ¬ClosedContact (departure source X H) (ms J) u) :
    ClosedFirst ms (departure source X H) I t := by
  refine ⟨hit,fun i u earlier other => ?_⟩
  have low : (advance (departure source X H).origin (departure source X H).direction u).2<H := by
    change H+u*(source.2-H)<H
    linarith only [mul_neg_of_pos_of_neg other.1 (sub_neg.mpr below)]
  rcases complete i with same | same | same | same
  · subst i
    exact earlier.ne (closed_contact_time_unique other hit)
  · subst i
    exact missOther u other
  · subst i
    exact low.ne (level_at_closed_point near other.2.1)
  · subst i
    exact (low.trans levels).ne (level_at_closed_point far other.2.1)

/-- With no one-reflection escape in the full cap fan, its second
reflection is determined by a single dividing aim. Strictly
to the left the second mirror is the left tilt. At the right
lower-tip aim and all the way to the right cap endpoint it is
the right tilt. Both cap endpoints are included. -/
theorem full_cap_fan_splits_at_right_tip {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K : ℝ}
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (pNegative : p<0) (qPositive : 0<q) (below : source.2<H) (levels : H<K)
    (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (capLeft : p*H<min (ms C).startPoint.1 (ms C).endPoint.1)
    (capRight : max (ms C).startPoint.1 (ms C).endPoint.1<q*H)
    (nontrivial : min (ms C).startPoint.1 (ms C).endPoint.1<max (ms C).startPoint.1 (ms C).endPoint.1)
    (leftAim : min (ms C).startPoint.1 (ms C).endPoint.1≤source.1-q*(H-source.2))
    (rightAim : source.1-p*(H-source.2)≤max (ms C).startPoint.1 (ms C).endPoint.1)
    (rightLow : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (noEscape : ¬∃ X, min (ms C).startPoint.1 (ms C).endPoint.1<X ∧
      X<max (ms C).startPoint.1 (ms C).endPoint.1 ∧
      ClosedFollows ms [C] (capAim source X H) (departure source X H) ∧
      ∀ i t, ¬ClosedContact (departure source X H) (ms i) t) :
    let cut := tipAimCoordinate source q H (min (ms Q).startPoint.2 (ms Q).endPoint.2)
    min (ms C).startPoint.1 (ms C).endPoint.1<cut ∧
    cut<max (ms C).startPoint.1 (ms C).endPoint.1 ∧
    ∀ X, min (ms C).startPoint.1 (ms C).endPoint.1≤X →
      X≤max (ms C).startPoint.1 (ms C).endPoint.1 →
      ∃ a, ClosedFollows ms [C,if X<cut then P else Q] (capAim source X H) a := by
  classical
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let cut := tipAimCoordinate source q H L
  let lo := min (ms C).startPoint.1 (ms C).endPoint.1
  let hi := max (ms C).startPoint.1 (ms C).endPoint.1
  let chart : Band := (lo,hi)
  let pBand := departureBand (ms P) chart source p H 1
  let qBand := departureBand (ms Q) chart source q H (-1)
  obtain ⟨leftAtLo,rightAtHi,Y,lowerY,upperY,_,t,u,leftAtY,rightAtY⟩ :=
    shared_contacts_if_no_one_cap_escape ms P Q C D complete left right near far below levels
      sourceLeft sourceRight capLeft capRight nontrivial leftAim rightAim noEscape
  obtain ⟨lowTip,tipBeforeY⟩ :=
    right_contact_after_cap_is_after_lower_tip_aim right below (upperY.trans capRight) rightAtY
  obtain ⟨aboveLeft,tipHit,_⟩ := tip_coordinate_hits_right right qPositive below sourceRight lowTip
  have cutLow : lo<cut := leftAim.trans_lt aboveLeft
  have cutHigh : cut<hi := tipBeforeY.trans_lt upperY
  have pTests {X : ℝ} (inside : chart.contains X) :
      pBand.contains X ↔ chart.contains X ∧ ∃ t, ClosedContact (departure source X H) (ms P) t :=
    in_departureBand left below (by
      rw [one_mul]
      exact sub_pos.mpr (capLeft.trans_le inside.1))
  have qTests {X : ℝ} (inside : chart.contains X) :
      qBand.contains X ↔ chart.contains X ∧ ∃ t, ClosedContact (departure source X H) (ms Q) t :=
    in_departureBand right below (by
      rw [neg_one_mul]
      exact neg_pos.mpr (sub_neg.mpr (inside.2.trans_lt capRight)))
  have leftBandLo := (pTests ⟨le_rfl,nontrivial.le⟩).mpr ⟨⟨le_rfl,nontrivial.le⟩,leftAtLo⟩
  have leftBandY := (pTests ⟨lowerY.le,upperY.le⟩).mpr ⟨⟨lowerY.le,upperY.le⟩,t,leftAtY⟩
  have rightBandTip := (qTests ⟨cutLow.le,cutHigh.le⟩).mpr ⟨⟨cutLow.le,cutHigh.le⟩,_,tipHit⟩
  have rightBandHi := (qTests ⟨nontrivial.le,le_rfl⟩).mpr ⟨⟨nontrivial.le,le_rfl⟩,rightAtHi⟩
  refine ⟨cutLow,cutHigh,fun X xLo xHi => ?_⟩
  have inside : chart.contains X := ⟨xLo,xHi⟩
  have capPath := departure_after_cap near (cap_aim_first ms P Q C D complete left right
    near far below levels sourceLeft sourceRight (capLeft.trans_le xLo) (xHi.trans_lt capRight)
    ((ObtuseCornerReduction.horizontal_closed near _).mpr inside))
  by_cases branch : X<cut
  · have member : pBand.contains X :=
      ⟨leftBandLo.1.trans xLo,((branch.le.trans tipBeforeY).trans leftBandY.2)⟩
    obtain ⟨v,leftHit⟩ := ((pTests inside).mp member).2
    have miss : ∀ s, ¬ClosedContact (departure source X H) (ms Q) s := by
      intro s h
      exact branch.not_ge (right_contact_after_cap_is_after_lower_tip_aim right below
        (xHi.trans_lt capRight) h).2
    have first := departure_first_tilt complete near far levels below leftHit miss
    change ∃ a, ClosedFollows ms [C,if X<cut then P else Q] (capAim source X H) a
    rw [if_pos branch]
    exact ⟨_,append_first capPath first⟩
  · have member : qBand.contains X :=
      ⟨rightBandTip.1.trans (le_of_not_gt branch),xHi.trans rightBandHi.2⟩
    obtain ⟨v,rightHit⟩ := ((qTests inside).mp member).2
    have first : ClosedFirst ms (departure source X H) Q v := by
      by_cases leftPresent : ∃ s, ClosedContact (departure source X H) (ms P) s
      · obtain ⟨s,leftHit⟩ := leftPresent
        exact two_tilt_right_first_after_cap ms P Q C D capPath complete near far levels
          below pNegative qPositive sourceLeft sourceRight left right leftHit rightHit rightLow
      · have reordered (i : Fin n) : i=Q ∨ i=P ∨ i=C ∨ i=D := by
          rcases complete i with rfl | rfl | rfl | rfl <;> simp
        exact departure_first_tilt reordered near far levels below rightHit
          (fun s hit => leftPresent ⟨s,hit⟩)
    change ∃ a, ClosedFollows ms [C,if X<cut then P else Q] (capAim source X H) a
    rw [if_neg branch]
    exact ⟨_,append_first capPath first⟩

private theorem cap_departure_height_identity {source : Point} {m : Mirror} {H X k t : ℝ}
    (line : side m k 0) (hit : ClosedContact (departure source X H) m t) :
    (H-(advance (departure source X H).origin (departure source X H).direction t).2)*
        (source.1-X-k*(H-source.2))=(H-source.2)*(X-k*H) := by
  have support := side_at_closed_point line hit.2.1
  rw [sideValue_advance] at support
  dsimp [departure,sideValue,advance] at support ⊢
  have scaled := congrArg (fun u : ℝ => (H-source.2)*u) support
  nlinarith only [scaled]

/-- Contact height along the cap fan moves strictly down the left
tilt and strictly up the right tilt as the cap coordinate
increases. The assertion compares actual contacts, including tips. -/
theorem cap_departure_height_orders {source : Point} {m : Mirror} {H X Y k t u : ℝ}
    (line : side m k 0) (below : source.2<H) (ordered : X<Y)
    (first : ClosedContact (departure source X H) m t)
    (second : ClosedContact (departure source Y H) m u) :
    let A := sideValue k (source.1,2*H-source.2)
    let hX := (advance (departure source X H).origin (departure source X H).direction t).2
    let hY := (advance (departure source Y H).origin (departure source Y H).direction u).2
    (k*H<X → k*H<Y → 0<A → hY<hX) ∧
    (X<k*H → Y<k*H → A<0 → hX<hY) := by
  let vX := source.1-X-k*(H-source.2)
  let vY := source.1-Y-k*(H-source.2)
  let hX := (advance (departure source X H).origin (departure source X H).direction t).2
  let hY := (advance (departure source Y H).origin (departure source Y H).direction u).2
  let A := sideValue k (source.1,2*H-source.2)
  have firstEq : (H-hX)*vX=(H-source.2)*(X-k*H) := cap_departure_height_identity line first
  have secondEq : (H-hY)*vY=(H-source.2)*(Y-k*H) := cap_departure_height_identity line second
  have firstDown : 0<H-hX := by
    change 0<H-(H+t*(source.2-H))
    linarith only [mul_neg_of_pos_of_neg first.1 (sub_neg.mpr below)]
  have secondDown : 0<H-hY := by
    change 0<H-(H+u*(source.2-H))
    linarith only [mul_neg_of_pos_of_neg second.1 (sub_neg.mpr below)]
  have relation : (hX-hY)*(vX*vY)=(H-source.2)*(Y-X)*A := by
    have scaledFirst := congrArg (fun z : ℝ => z*vY) firstEq
    have scaledSecond := congrArg (fun z : ℝ => z*vX) secondEq
    change (hX-hY)*(vX*vY)=(H-source.2)*(Y-X)*A
    calc
      _ = ((H-hY)*vY)*vX-((H-hX)*vX)*vY := by ring
      _ = _ := by
        rw [scaledFirst,scaledSecond]
        dsimp [A,sideValue,vX,vY]
        ring
  refine ⟨fun xLeft yLeft positive => ?_,fun xRight yRight negative => ?_⟩
  · have sx : 0<vX := pos_of_mul_pos_right
      (firstEq.symm ▸ mul_pos (sub_pos.mpr below) (sub_pos.mpr xLeft)) firstDown.le
    have sy : 0<vY := pos_of_mul_pos_right
      (secondEq.symm ▸ mul_pos (sub_pos.mpr below) (sub_pos.mpr yLeft)) secondDown.le
    have increase : 0<(hX-hY)*(vX*vY) :=
      relation.symm ▸ mul_pos (mul_pos (sub_pos.mpr below) (sub_pos.mpr ordered)) positive
    exact sub_pos.mp (pos_of_mul_pos_left increase (mul_nonneg sx.le sy.le))
  · have sx : vX<0 := neg_of_mul_neg_right
      (firstEq.symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr below) (sub_neg.mpr xRight)) firstDown.le
    have sy : vY<0 := neg_of_mul_neg_right
      (secondEq.symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr below) (sub_neg.mpr yRight)) secondDown.le
    have decrease : (hX-hY)*(vX*vY)<0 :=
      relation.symm ▸ mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr below) (sub_pos.mpr ordered)) negative
    exact sub_neg.mp (neg_of_mul_neg_left decrease (mul_nonneg_of_nonpos_of_nonpos sx.le sy.le))

#print axioms cap_departure_height_orders

open ObtusePrefixSlopeCells MirrorSlopeSigns RaySegmentTest

/-- An exact layout where an aim left of the dividing tip escapes
after reflecting on the cap and then on the left tilt. -/
noncomputable def leftExitScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨((89/40), (-5/4)), ((-29103/5000), (327/100)), by intro equal; norm_num at equal⟩
  | 1 => ⟨((1887/2000), (37/100)), ((3111/200), (61/10)), by intro equal; norm_num at equal⟩
  | 2 => ⟨((-139/100), 1), ((59/25), 1), by intro equal; norm_num at equal⟩
  | _ => ⟨((-5099/500), (51/10)), ((2499/200), (51/10)), by intro equal; norm_num at equal⟩

private theorem val_zero : (0 : Fin 4).val=0 := rfl
private theorem val_one : (1 : Fin 4).val=1 := rfl
private theorem val_two : (2 : Fin 4).val=2 := rfl
private theorem val_three : (3 : Fin 4).val=3 := rfl

private theorem complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have bound := i.isLt
  have possibilities : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases possibilities with h | h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (Fin.ext h)))

private noncomputable def leftExitSource : Point := ((33/50), (41/50))

private noncomputable def leftExitAim : ℝ := (44159/64000)

private noncomputable def leftExit : Ray := ⟨((43910909/46466500), (-493381/929330)), ((112930899/666944000), (2268541/33347200))⟩

theorem neighboring_left_aim_precedes_tip :
    leftExitAim<tipAimCoordinate leftExitSource (51/20) 1 (37/100) := by
  norm_num [leftExitAim,leftExitSource,tipAimCoordinate]

private theorem leftExitContact :
    ClosedContact (departure leftExitSource leftExitAim 1) (leftExitScene 0) (790395/92933) := by
  norm_num [closed_contact_determinants,departure,leftExitSource,leftExitAim,
    leftExitScene,val_zero,rayDenominator,rayDeterminant,rayHitTime,numerator,orient]

private theorem leftExitTurn :
    leftExit=afterHit (departure leftExitSource leftExitAim 1) (leftExitScene 0) (790395/92933) := by
  unfold leftExit departure leftExitSource leftExitAim afterHit
  congr 1 <;> apply Prod.ext <;> norm_num [advance,leftExitScene,val_zero,reflected,dot,Mirror.tangent]

theorem neighboring_left_aim_escapes :
    ClosedFollows leftExitScene [2,0] (capAim leftExitSource leftExitAim 1) leftExit ∧
      EscapesWithReflectingTips leftExitScene (capAim leftExitSource leftExitAim 1) := by
  have near : base (leftExitScene 2) 1 := by norm_num [base,leftExitScene,val_two]
  have far : base (leftExitScene 3) (51/10) := by norm_num [base,leftExitScene,val_three]
  have first : ClosedFirst leftExitScene (capAim leftExitSource leftExitAim 1) 2 1 := by
    refine cap_aim_first leftExitScene 0 1 2 3 (p := (-89/50)) (q := (51/20))
      (K := (51/10)) complete ?_ ?_ near far ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · norm_num [side,leftExitScene,val_zero]
    · norm_num [side,leftExitScene,val_one]
    · norm_num [leftExitSource]
    · norm_num
    · norm_num [leftExitSource,sideValue]
    · norm_num [leftExitSource,sideValue]
    · norm_num [leftExitAim]
    · norm_num [leftExitAim]
    · apply (ObtuseCornerReduction.horizontal_closed near _).mpr
      norm_num [leftExitScene,leftExitAim,val_two]
  have missQ (u : ℝ) : ¬ClosedContact (departure leftExitSource leftExitAim 1) (leftExitScene 1) u := by
    intro hit
    have lowerTip : min (leftExitScene 1).startPoint.2 (leftExitScene 1).endPoint.2=37/100 := by
      norm_num [leftExitScene,val_one]
    have bound := (right_contact_after_cap_is_after_lower_tip_aim
      (by norm_num [side,leftExitScene,val_one] : side (leftExitScene 1) (51/20) 0)
      (by norm_num [leftExitSource]) (by norm_num [leftExitAim]) hit).2
    rw [lowerTip] at bound
    exact neighboring_left_aim_precedes_tip.not_ge bound
  have second := departure_first_tilt complete near far (by norm_num)
    (by norm_num [leftExitSource]) leftExitContact missQ
  have path : ClosedFollows leftExitScene [2,0] (capAim leftExitSource leftExitAim 1) leftExit :=
    leftExitTurn.symm ▸ append_first (departure_after_cap near first) second
  refine ⟨path,[2,0],leftExit,path,?_,?_⟩
  · intro still
    have horizontal := congrArg Prod.fst still
    norm_num [leftExit] at horizontal
  · intro i u hit
    have checked := closed_contact_determinants.mp hit
    rcases complete i with rfl | rfl | rfl | rfl <;>
      norm_num [leftExitScene,leftExit,val_zero,val_one,val_two,val_three,rayDenominator,
        rayDeterminant,rayHitTime,numerator,orient] at checked
    all_goals linarith only [checked.1,checked.2]

#print axioms neighboring_left_aim_precedes_tip
#print axioms neighboring_left_aim_escapes

#print axioms full_cap_fan_splits_at_right_tip

end OMA.S_mo_286155.ObtuseCapFanSplit
