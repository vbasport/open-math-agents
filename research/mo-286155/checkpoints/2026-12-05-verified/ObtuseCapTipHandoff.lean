import ObtuseFullCapInterval

namespace OMA.S_mo_286155.ObtuseCapTipHandoff

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseReflectingHorizontalAlignment ObtuseMixedProjection ObtuseTwoTiltOverlap
open ObtuseEscapeBands ObtuseFullCapInterval ObtuseReflectingEndpointNeighborhood

/-- Cap coordinate of the ray whose reflected line goes through
height `L` on the right support. -/
noncomputable def tipAimCoordinate (source : Point) (q H L : ℝ) : ℝ :=
  source.1+(H-source.2)*(q*L-source.1)/(2*H-source.2-L)

private theorem tip_coordinate_law (source : Point) (q H L : ℝ)
    (below : source.2<H) (lowTip : L<H) :
    tipAimCoordinate source q H L*(2*H-source.2-L)=
      (H-L)*source.1+(H-source.2)*q*L := by
  have positive : 0<2*H-source.2-L := by linarith only [below,lowTip]
  unfold tipAimCoordinate
  rw [add_mul,div_mul_cancel₀ _ positive.ne']
  ring

/-- The prescribed cap aim reaches the lower endpoint of the right
tilt at positive time when the source is below the cap and the
tip is itself below that cap. -/
theorem tip_coordinate_hits_right {source : Point} {m : Mirror} {q H : ℝ}
    (support : side m q 0) (qPositive : 0<q) (below : source.2<H)
    (insideRight : sideValue q source<0) (lowerThanCap : min m.startPoint.2 m.endPoint.2<H) :
    let L := min m.startPoint.2 m.endPoint.2
    let X := tipAimCoordinate source q H L
    let t := (H-L)/(H-source.2)
    source.1-q*(H-source.2)<X ∧ ClosedContact (departure source X H) m t ∧
      advance (departure source X H).origin (departure source X H).direction t=(q*L,L) := by
  let L := min m.startPoint.2 m.endPoint.2
  let X := tipAimCoordinate source q H L
  let δ := H-source.2
  let t := (H-L)/δ
  have dPos : 0<δ := sub_pos.mpr below
  have difference : 2*H-source.2-L=δ+(H-L) := by dsimp [δ]; ring
  have positive : 0<2*H-source.2-L := by linarith only [below,lowerThanCap]
  have cross := tip_coordinate_law source q H L below lowerThanCap
  change X*(2*H-source.2-L)=(H-L)*source.1+δ*q*L at cross
  have rightVirtual : 0<q*(2*H-source.2)-source.1 := by
    have up := mul_pos qPositive dPos
    dsimp [sideValue] at insideRight
    dsimp [δ] at up
    nlinarith only [insideRight,up]
  have speed : 0<X-source.1+q*δ := by
    have gain : (X-source.1+q*δ)*(2*H-source.2-L)=δ*(q*(2*H-source.2)-source.1) := by
      dsimp [δ] at cross ⊢
      nlinarith only [cross]
    exact pos_of_mul_pos_left (gain ▸ mul_pos dPos rightVirtual) positive.le
  have position : advance (departure source X H).origin (departure source X H).direction t=(q*L,L) := by
    apply Prod.ext
    · change X+t*(X-source.1)=q*L
      apply mul_right_cancel₀ dPos.ne'
      have scale : t*δ=H-L := div_mul_cancel₀ _ dPos.ne'
      dsimp [δ] at scale cross ⊢
      have gain := congrArg (fun y : ℝ => y*(X-source.1)) scale
      nlinarith only [cross,gain]
    · change H+t*(source.2-H)=L
      have scale : t*δ=H-L := div_mul_cancel₀ _ dPos.ne'
      dsimp [δ] at scale
      linarith only [scale,show t*(source.2-H)= -(t*(H-source.2)) by ring]
  have onMirror : (q*L,L)∈m.closedSegment :=
    ObtuseDirectTipEscape.tilted_closed support le_rfl
      ((min_le_left _ _).trans (le_max_left _ _))
  have sideRate : sideValue q (departure source X H).direction=X-source.1+q*δ := by
    dsimp [sideValue,departure,δ]
    ring
  exact ⟨by linarith only [speed],
    ⟨div_pos (sub_pos.mpr lowerThanCap) dPos,position.symm ▸ onMirror,
      transverse_to_tilt support (sideRate.symm ▸ speed.ne')⟩,position⟩

/-- Every cap aim that can reach the right tilt is at or to the
right of the cap coordinate for its lower tip. -/
theorem right_contact_after_cap_is_after_lower_tip_aim {source : Point} {m : Mirror} {q H X t : ℝ}
    (support : side m q 0) (below : source.2<H) (inside : X<q*H)
    (hit : ClosedContact (departure source X H) m t) :
    let L := min m.startPoint.2 m.endPoint.2
    L<H ∧ tipAimCoordinate source q H L≤X := by
  let L := min m.startPoint.2 m.endPoint.2
  let δ := H-source.2
  have landed := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).1
  change L≤H+t*(source.2-H) at landed
  have falling := mul_neg_of_pos_of_neg hit.1 (sub_neg.mpr below)
  have lower : L<H := landed.trans_lt (by linarith only [falling])
  have onLine := side_at_closed_point support hit.2.1
  rw [sideValue_advance] at onLine
  change X-q*H+t*(X-source.1-q*(source.2-H))=0 at onLine
  let speed := X-source.1+q*δ
  have timeLaw : t*speed=q*H-X := by
    dsimp [speed,δ]
    nlinarith only [onLine]
  have rate : 0<speed := pos_of_mul_pos_right (timeLaw.symm ▸ sub_pos.mpr inside) hit.1.le
  have flight : t*δ≤H-L := by
    dsimp [δ]
    linarith only [landed,show t*(H-source.2)= -(t*(source.2-H)) by ring]
  have scaled := mul_le_mul_of_nonneg_right flight rate.le
  have required : δ*(q*H-X)≤(H-L)*speed := by
    rw [show t*δ*speed=δ*(t*speed) by ring,timeLaw] at scaled
    exact scaled
  have projection := tip_coordinate_law source q H L below lower
  refine ⟨lower,?_⟩
  apply le_of_mul_le_mul_right _ (by linarith only [below,lower] : 0<2*H-source.2-L)
  rw [projection]
  dsimp [δ,speed] at required
  nlinarith only [required]

/-- If the full lower-cap fan contains no one-reflection escape,
the aim at the lower right tip is in that fan. It reaches the
cap, then hits the right tip as its actual next reflection. -/
theorem forced_right_tip_after_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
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
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    let X := tipAimCoordinate source q H L
    let u := (H-L)/(H-source.2)
    min (ms C).startPoint.1 (ms C).endPoint.1<X ∧ X<max (ms C).startPoint.1 (ms C).endPoint.1 ∧
    ClosedFirst ms (departure source X H) Q u ∧
      ClosedFollows ms [C,Q] (capAim source X H) (afterHit (departure source X H) (ms Q) u) ∧
      (afterHit (departure source X H) (ms Q) u).origin=(q*L,L) := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let X := tipAimCoordinate source q H L
  let lo := min (ms C).startPoint.1 (ms C).endPoint.1
  let hi := max (ms C).startPoint.1 (ms C).endPoint.1
  let chart : Band := (lo,hi)
  let leftBand := departureBand (ms P) chart source p H 1
  obtain ⟨leftAtLo,_,Y,lowerY,upperY,_,t,u,leftAtY,rightAtY⟩ :=
    shared_contacts_if_no_one_cap_escape ms P Q C D complete left right near far below levels
      sourceLeft sourceRight capLeft capRight nontrivial leftAim rightAim noEscape
  obtain ⟨lowTip,ordered⟩ :=
    right_contact_after_cap_is_after_lower_tip_aim right below (upperY.trans capRight) rightAtY
  obtain ⟨aboveLo,tipHit,position⟩ := tip_coordinate_hits_right right qPositive below sourceRight lowTip
  have lower : lo<X := leftAim.trans_lt aboveLo
  have upper : X<hi := ordered.trans_lt upperY
  have chartBand {Z : ℝ} (loZ : lo≤Z) (zHi : Z≤hi) :
      leftBand.contains Z ↔ chart.contains Z ∧ ∃ t, ClosedContact (departure source Z H) (ms P) t :=
    in_departureBand left below (by
      rw [one_mul]
      exact sub_pos.mpr (capLeft.trans_le loZ))
  have firstBand := (chartBand le_rfl nontrivial.le).mpr ⟨⟨le_rfl,nontrivial.le⟩,leftAtLo⟩
  have lastBand := (chartBand lowerY.le upperY.le).mpr ⟨⟨lowerY.le,upperY.le⟩,t,leftAtY⟩
  have onBand : leftBand.contains X := ⟨firstBand.1.trans lower.le,ordered.trans lastBand.2⟩
  obtain ⟨s,leftAtTip⟩ := ((chartBand lower.le upper.le).mp onBand).2
  have onCap : (X,H)∈(ms C).closedSegment :=
    (ObtuseCornerReduction.horizontal_closed near _).mpr ⟨lower.le,upper.le⟩
  have capPath := departure_after_cap near
    (cap_aim_first ms P Q C D complete left right near far below levels sourceLeft sourceRight
      (capLeft.trans lower) (upper.trans capRight) onCap)
  have first := two_tilt_right_first_after_cap ms P Q C D capPath complete near far levels
    below pNegative qPositive sourceLeft sourceRight left right leftAtTip tipHit rightLow
  exact ⟨lower,upper,first,append_first capPath first,position⟩

#print axioms forced_right_tip_after_cap

theorem prepend_closed_prefix {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} (prefixPath : ClosedFollows ms word r a)
    (escape : EscapesWithReflectingTips ms a) : EscapesWithReflectingTips ms r := by
  obtain ⟨tail,z,followed,moving,clear⟩ := escape
  refine ⟨word++tail,z,?_,moving,clear⟩
  induction prefixPath with
  | nil => exact followed
  | hit first rest ih => exact .hit first (ih followed)

/-- The lower cap either supplies an immediate one-reflection
escape or makes the prescribed right-tip continuation reachable.
In particular a certified escape from that tip proves escape
from the original source. -/
theorem escape_of_cap_tip_continuation {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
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
    (continuation : let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      let X := tipAimCoordinate source q H L
      let u := (H-L)/(H-source.2)
      EscapesWithReflectingTips ms (afterHit (departure source X H) (ms Q) u)) :
    ∃ X, min (ms C).startPoint.1 (ms C).endPoint.1<X ∧
      X<max (ms C).startPoint.1 (ms C).endPoint.1 ∧
      EscapesWithReflectingTips ms (capAim source X H) := by
  by_cases clear : ∃ X, min (ms C).startPoint.1 (ms C).endPoint.1<X ∧
      X<max (ms C).startPoint.1 (ms C).endPoint.1 ∧
      ClosedFollows ms [C] (capAim source X H) (departure source X H) ∧
      ∀ i t, ¬ClosedContact (departure source X H) (ms i) t
  · obtain ⟨X,lower,upper,path,miss⟩ := clear
    refine ⟨X,lower,upper,[C],departure source X H,path,?_,miss⟩
    intro still
    have vertical : source.2-H=0 := congrArg Prod.snd still
    exact (sub_neg.mpr below).ne vertical
  · obtain ⟨lower,upper,_,path,_⟩ :=
      forced_right_tip_after_cap ms P Q C D complete left right near far pNegative qPositive below levels
        sourceLeft sourceRight capLeft capRight nontrivial leftAim rightAim rightLow clear
    exact ⟨_,lower,upper,prepend_closed_prefix path continuation⟩

#print axioms escape_of_cap_tip_continuation

open ObtuseLeftNearLeftEscape ObtusePrefixSlopeCells MirrorSlopeSigns RaySegmentTest

/-- A layout whose cap-to-right-tip aim escapes after
subsequent reflections on the left tilt and far cap. -/
noncomputable def fourReflectionScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨((1157/1000), (-89/100)), ((-351/250), (27/25)), by intro equal; norm_num at equal⟩
  | 1 => ⟨((3129/5000), (21/50)), ((100277/10000), (673/100)), by intro equal; norm_num at equal⟩
  | 2 => ⟨((-97/100), 1), ((33/25), 1), by intro equal; norm_num at equal⟩
  | _ => ⟨((-8569/1000), (573/100)), ((80277/10000), (573/100)), by intro equal; norm_num at equal⟩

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

private noncomputable def tipDeparture : Ray :=
  ⟨((3129/5000), (21/50)), ((-690013119/4025125000), (7237903/241507500))⟩

private noncomputable def leftDeparture : Ray :=
  ⟨((-83803392309/94092686000), (6446414793/9409268600)), ((-236925454633/3248275875000), (17107982249/108275862500))⟩

private noncomputable def farDeparture : Ray :=
  ⟨((-1619977846599/503175948500), (573/100)), ((-236925454633/3248275875000), (-17107982249/108275862500))⟩

private theorem leftContact : ClosedContact tipDeparture (fourReflectionScene 0) (14149924425/1599575662) := by
  norm_num [closed_contact_determinants,tipDeparture,fourReflectionScene,val_zero,rayDenominator,
    rayDeterminant,rayHitTime,numerator,orient]

private theorem farContact : ClosedContact leftDeparture (fourReflectionScene 3) (51397138154571958125/1609736001848730814) := by
  norm_num [closed_contact_determinants,leftDeparture,fourReflectionScene,val_three,rayDenominator,
    rayDeterminant,rayHitTime,numerator,orient]

private theorem leftTurn : leftDeparture=afterHit tipDeparture (fourReflectionScene 0) (14149924425/1599575662) := by
  unfold leftDeparture tipDeparture afterHit
  congr 1 <;> apply Prod.ext <;> norm_num [advance,fourReflectionScene,val_zero,reflected,dot,Mirror.tangent]

private theorem farTurn : farDeparture=afterHit leftDeparture (fourReflectionScene 3) (51397138154571958125/1609736001848730814) := by
  unfold farDeparture leftDeparture afterHit
  congr 1 <;> apply Prod.ext <;> norm_num [advance,fourReflectionScene,val_three,reflected,dot,Mirror.tangent]

private theorem tipContinuation : EscapesWithReflectingTips fourReflectionScene tipDeparture := by
  refine escape_left_far fourReflectionScene 0 1 2 3 (p := (-13/10)) (q := (149/100))
    (H := 1) (K := (573/100)) complete ?_ ?_ ?_ ?_
    leftContact leftTurn farContact farTurn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [fourReflectionScene,base,side,val_zero,val_one,val_two,val_three,
    tipDeparture,leftDeparture,farDeparture,sideValue,tiltTime,tiltHeight,TiltMiss,TiltMissBefore,
    HorizontalMiss,HorizontalMissBefore,horizontalTime,xAtHeight]

theorem cap_tip_example_escape :
    ∃ X, EscapesWithReflectingTips fourReflectionScene (capAim ((79/100), (83/100)) X 1) := by
  have turn : afterHit (departure ((79/100), (83/100))
      (tipAimCoordinate ((79/100), (83/100)) (149/100) 1 (21/50)) 1)
      (fourReflectionScene 1) ((1-(21/50))/(1-((83/100))))=tipDeparture := by
    unfold afterHit tipDeparture departure tipAimCoordinate
    congr 1 <;> apply Prod.ext <;>
      norm_num [advance,fourReflectionScene,val_one,reflected,dot,Mirror.tangent]
  have result :
      ∃ X, min (fourReflectionScene 2).startPoint.1 (fourReflectionScene 2).endPoint.1<X ∧
        X<max (fourReflectionScene 2).startPoint.1 (fourReflectionScene 2).endPoint.1 ∧
        EscapesWithReflectingTips fourReflectionScene (capAim ((79/100), (83/100)) X 1) := by
    apply escape_of_cap_tip_continuation fourReflectionScene 0 1 2 3
      (p := (-13/10)) (q := (149/100)) (K := (573/100)) complete
    case continuation =>
      have lowerTip : min (fourReflectionScene 1).startPoint.2 (fourReflectionScene 1).endPoint.2=(21/50) := by
        norm_num [fourReflectionScene,val_one]
      dsimp only
      rw [lowerTip]
      exact turn.symm ▸ tipContinuation
    all_goals norm_num [fourReflectionScene,base,side,sideValue,val_zero,val_one,val_two,val_three]
  obtain ⟨X,_,_,escape⟩ := result
  exact ⟨X,escape⟩

#print axioms cap_tip_example_escape

#print axioms tip_coordinate_hits_right
#print axioms right_contact_after_cap_is_after_lower_tip_aim

end OMA.S_mo_286155.ObtuseCapTipHandoff
