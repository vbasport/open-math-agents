import ObtuseCombinedTipBounds

namespace OMA.S_mo_286155.ObtuseFullCapInterval

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseReflectingHorizontalAlignment ObtuseMixedProjection ObtuseTwoTiltOverlap
open ObtuseEscapeBands

/-- Ray departing the lower cap after a launch from the source
through the cap point `(X,H)`. -/
noncomputable def departure (source : Point) (X H : ℝ) : Ray :=
  ⟨(X,H),(X-source.1,source.2-H)⟩

/-- The exact interval of cap aims whose reflected rays reach the
tilted segment. The orientation gives the sign of the side of the
support containing the cap points. -/
noncomputable def departureBand (m : Mirror) (chart : Band) (source : Point) (k H σ : ℝ) : Band :=
  let δ := H-source.2
  let lower := H-min m.startPoint.2 m.endPoint.2
  let upper := H-max m.startPoint.2 m.endPoint.2
  let v := σ*(source.1-k*δ)
  if 0<lower then
    affineBand chart (lower*v+δ*σ*(k*H)) (-(lower*σ)-δ*σ)
      (-(δ*σ*(k*H))-upper*v) (δ*σ+upper*σ)
  else (1,0)

/-- A cap aim reaches the tilt exactly when its horizontal cap
coordinate belongs to the projected interval. The weak bounds
retain contacts at both physical tips. -/
theorem in_departureBand {m : Mirror} {chart : Band} {source : Point} {k H σ X : ℝ}
    (line : side m k 0) (below : source.2<H)
    (inside : 0<σ*(X-k*H)) :
    (departureBand m chart source k H σ).contains X ↔
      chart.contains X ∧ ∃ t, ClosedContact (departure source X H) m t := by
  let δ := H-source.2
  let lower := H-min m.startPoint.2 m.endPoint.2
  let upper := H-max m.startPoint.2 m.endPoint.2
  let v := σ*(source.1-k*δ)
  let ray := departure source X H
  let approach := σ*(source.1-X-k*δ)
  let gap := σ*(X-k*H)
  have fall : 0<δ := sub_pos.mpr below
  have rate : -σ*sideValue k ray.direction=approach := by
    dsimp [ray,departure,approach,δ,sideValue]
    ring
  have start : σ*sideValue k ray.origin=gap := rfl
  have timeValue (positive : 0<approach) :
      ObtuseLeftNearLeftEscape.tiltTime k ray=gap/approach := by
    have trans : sideValue k ray.direction≠0 := by
      intro zero
      rw [zero,mul_zero] at rate
      exact positive.ne' rate.symm
    unfold ObtuseLeftNearLeftEscape.tiltTime
    apply (div_eq_div_iff trans positive.ne').mpr
    rw [←rate,←start]
    ring
  have heightValue (positive : 0<approach) :
      ObtuseLeftNearLeftEscape.tiltHeight k ray=H-δ*gap/approach := by
    unfold ObtuseLeftNearLeftEscape.tiltHeight
    rw [timeValue positive]
    change H+gap/approach*(source.2-H)=H-δ*gap/approach
    dsimp [δ]
    simp only [div_eq_mul_inv]
    ring
  by_cases low : 0<lower
  · have formula : (departureBand m chart source k H σ).contains X ↔
        chart.contains X ∧ δ*gap≤lower*approach ∧ upper*approach≤δ*gap := by
      change (if 0<lower then
        affineBand chart (lower*v+δ*σ*(k*H)) (-(lower*σ)-δ*σ)
          (-(δ*σ*(k*H))-upper*v) (δ*σ+upper*σ) else (1,0)).contains X ↔ _
      rw [if_pos low,in_affineBand]
      have lowerTest : lower*v+δ*σ*(k*H)+ (-(lower*σ)-δ*σ)*X=lower*approach-δ*gap := by
        dsimp [v,approach,gap]
        ring
      have upperTest : -(δ*σ*(k*H))-upper*v+(δ*σ+upper*σ)*X=δ*gap-upper*approach := by
        dsimp [v,approach,gap]
        ring
      rw [lowerTest,upperTest,sub_nonneg,sub_nonneg]
    rw [formula]
    constructor
    · rintro ⟨onChart,first,last⟩
      have positive : 0<approach :=
        pos_of_mul_pos_right ((mul_pos fall inside).trans_le first) low.le
      have timePos : 0<ObtuseLeftNearLeftEscape.tiltTime k ray := by
        rw [timeValue positive]
        exact div_pos inside positive
      refine ⟨onChart,_,(ObtuseLeftNearLeftEscape.tilted_contact_exact line).mpr
        ⟨?_,rfl,timePos,?_,?_⟩⟩
      · intro zero
        rw [zero,mul_zero] at rate
        exact positive.ne' rate.symm
      · rw [heightValue positive]
        have bound := (div_le_iff₀ positive).mpr first
        dsimp only [lower] at bound
        linarith only [bound]
      · rw [heightValue positive]
        have bound := (le_div_iff₀ positive).mpr last
        dsimp only [upper] at bound
        linarith only [bound]
    · rintro ⟨onChart,t,hit⟩
      have onLine := side_at_closed_point line hit.2.1
      change sideValue k (advance ray.origin ray.direction t)=0 at onLine
      rw [sideValue_advance] at onLine
      have elapsed : t*approach=gap := by
        rw [←rate,←start]
        have scaled := congrArg (fun z : ℝ => σ*z) onLine
        nlinarith only [scaled]
      have positive : 0<approach := pos_of_mul_pos_right (elapsed.symm ▸ inside) hit.1.le
      obtain ⟨_,_,_,first,last⟩ := (ObtuseLeftNearLeftEscape.tilted_contact_exact line).mp hit
      rw [heightValue positive] at first last
      refine ⟨onChart,(div_le_iff₀ positive).mp ?_,(le_div_iff₀ positive).mp ?_⟩
      · dsimp only [lower]
        linarith only [first]
      · dsimp only [upper]
        linarith only [last]
  · change Band.contains (if 0<lower then _ else (1,0)) X ↔ _
    rw [if_neg low]
    constructor
    · intro falseBand
      exact ((not_le_of_gt zero_lt_one) (falseBand.1.trans falseBand.2)).elim
    · rintro ⟨_,t,hit⟩
      have landed := (ObtuseBelowTipMargin.closed_height_bounds hit.2.1).1
      change min m.startPoint.2 m.endPoint.2≤H+t*(source.2-H) at landed
      have down := mul_neg_of_pos_of_neg hit.1 (sub_neg.mpr below)
      exact (low (by dsimp [lower]; linarith only [landed,down])).elim

/-- Every strictly interior cap aim reaches the lower cap first:
the incoming flight is between the tilted supports and stays
below both horizontal supports until it reaches this cap. -/
theorem cap_aim_first {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {X p q H K : ℝ}
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (levels : H<K)
    (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (aimLeft : p*H<X) (aimRight : X<q*H)
    (onCap : (X,H)∈(ms C).closedSegment) :
    ClosedFirst ms (capAim source X H) C 1 := by
  let r := capAim source X H
  have capHit := cap_aim_contacts_cap near below onCap
  refine ⟨capHit,fun i t earlier hit => ?_⟩
  have line (k : ℝ) :
      sideValue k (advance r.origin r.direction t)=
        (1-t)*sideValue k source+t*(X-k*H) := by
    dsimp [r,capAim,advance,sideValue]
    ring
  rcases complete i with same | same | same | same
  · subst i
    have there := side_at_closed_point left hit.2.1
    change sideValue p (advance r.origin r.direction t)=0 at there
    rw [line] at there
    exact (add_pos (mul_pos (sub_pos.mpr earlier) sourceLeft)
      (mul_pos hit.1 (sub_pos.mpr aimLeft))).ne' there
  · subst i
    have there := side_at_closed_point right hit.2.1
    change sideValue q (advance r.origin r.direction t)=0 at there
    rw [line] at there
    exact (add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr earlier) sourceRight)
      (mul_neg_of_pos_of_neg hit.1 (sub_neg.mpr aimRight))).ne there
  · subst i
    exact earlier.ne (closed_contact_time_unique hit capHit)
  · subst i
    have level := level_at_closed_point far hit.2.1
    change source.2+t*(H-source.2)=K at level
    have low : source.2+t*(H-source.2)<H := by
      have time := mul_lt_mul_of_pos_right earlier (sub_pos.mpr below)
      linarith only [time]
    exact (low.trans levels).ne level

theorem departure_after_cap {n : ℕ} {ms : Fin n → Mirror} {C : Fin n} {source : Point} {X H : ℝ}
    (flat : base (ms C) H) (first : ClosedFirst ms (capAim source X H) C 1) :
    ClosedFollows ms [C] (capAim source X H) (departure source X H) := by
  have state : afterHit (capAim source X H) (ms C) 1=departure source X H := by
    change (⟨advance source (X-source.1,H-source.2) 1,
      reflected (ms C) (X-source.1,H-source.2)⟩ : Ray)=_
    rw [reflected_base flat]
    unfold departure
    congr 1 <;> apply Prod.ext <;> dsimp [advance] <;> ring
  exact .hit first (state.symm ▸ .nil _)

private theorem departure_misses_of_away {m : Mirror} {source : Point} {X k H σ : ℝ}
    (line : side m k 0) (inside : 0<σ*(X-k*H))
    (away : 0≤σ*(X-source.1+k*(H-source.2))) :
    ∀ t, ¬ClosedContact (departure source X H) m t := by
  intro t hit
  have signed := side_at_closed_point line hit.2.1
  rw [sideValue_advance] at signed
  have scaled := congrArg (fun z : ℝ => σ*z) signed
  dsimp [departure,sideValue] at scaled
  have positive := mul_nonneg hit.1.le away
  nlinarith only [inside,positive,scaled]

private theorem overlapping_of_two_band_cover {left right : Band} {lo hi : ℝ}
    (wide : lo<hi) (leftMiss : ¬left.contains hi) (rightMiss : ¬right.contains lo)
    (cover : ∀ u, lo<u → u<hi → left.contains u ∨ right.contains u) :
    left.contains lo ∧ right.contains hi ∧ ∃ u, lo<u ∧ u<hi ∧ left.contains u ∧ right.contains u := by
  let band (isRight : Bool) := if isRight then right else left
  have covered (u : ℝ) (lower : lo<u) (upper : u<hi) :
      ∃ i∈([false,true] : List Bool), (band i).contains u := by
    rcases cover u lower upper with first | second
    · exact ⟨false,by simp,first⟩
    · exact ⟨true,by simp,second⟩
  obtain ⟨chain,_,witness⟩ := (covering_chain_iff band _ wide).mp covered
  have rightAtHi : right.contains hi := by
    obtain ⟨i,_,atHi⟩ := witness.covers wide.le le_rfl
    cases i with
    | false => exact (leftMiss atHi).elim
    | true => exact atHi
  cases witness with
  | @finish _ _ i starts _ ends =>
    cases i with
    | false => exact (leftMiss ⟨starts.1.trans wide.le,ends⟩).elim
    | true => exact (rightMiss starts).elim
  | @extend _ _ i tail starts advances rest =>
    cases i with
    | true => exact (rightMiss starts).elim
    | false =>
      have hiLeft : left.2<hi := by
        by_contra! later
        exact leftMiss ⟨starts.1.trans wide.le,later⟩
      refine ⟨starts,rightAtHi,?_⟩
      have next (j : Bool) (overlap : (band j).contains left.2) (further : left.2<(band j).2) :
          ∃ u, lo<u ∧ u<hi ∧ left.contains u ∧ right.contains u := by
        cases j with
        | false => exact ((lt_irrefl _) further).elim
        | true => exact ⟨left.2,advances,hiLeft,⟨starts.1.trans starts.2,le_rfl⟩,overlap⟩
      cases rest with
      | finish starts further _ => exact next _ starts further
      | extend starts further _ => exact next _ starts further

#print axioms cap_aim_first
#print axioms departure_after_cap

/-- If no ray in the full lower cap interval escapes immediately
after that reflection, its left edge can reach the left tilt
and some interior aim can reach both tilted segments. -/
theorem shared_contacts_if_no_one_cap_escape {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {source : Point} {p q H K : ℝ}
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (below : source.2<H) (levels : H<K)
    (sourceLeft : 0<sideValue p source) (sourceRight : sideValue q source<0)
    (capLeft : p*H<min (ms C).startPoint.1 (ms C).endPoint.1)
    (capRight : max (ms C).startPoint.1 (ms C).endPoint.1<q*H)
    (nontrivial : min (ms C).startPoint.1 (ms C).endPoint.1<max (ms C).startPoint.1 (ms C).endPoint.1)
    (leftAim : min (ms C).startPoint.1 (ms C).endPoint.1≤source.1-q*(H-source.2))
    (rightAim : source.1-p*(H-source.2)≤max (ms C).startPoint.1 (ms C).endPoint.1)
    (noEscape : ¬∃ X, min (ms C).startPoint.1 (ms C).endPoint.1<X ∧
      X<max (ms C).startPoint.1 (ms C).endPoint.1 ∧
      ClosedFollows ms [C] (capAim source X H) (departure source X H) ∧
      ∀ i t, ¬ClosedContact (departure source X H) (ms i) t) :
    (∃ t, ClosedContact
      (departure source (min (ms C).startPoint.1 (ms C).endPoint.1) H) (ms P) t) ∧
    (∃ u, ClosedContact
      (departure source (max (ms C).startPoint.1 (ms C).endPoint.1) H) (ms Q) u) ∧
    ∃ X, min (ms C).startPoint.1 (ms C).endPoint.1<X ∧
      X<max (ms C).startPoint.1 (ms C).endPoint.1 ∧
      ClosedFollows ms [C] (capAim source X H) (departure source X H) ∧
      ∃ t u, ClosedContact (departure source X H) (ms P) t ∧
        ClosedContact (departure source X H) (ms Q) u := by
  let lo := min (ms C).startPoint.1 (ms C).endPoint.1
  let hi := max (ms C).startPoint.1 (ms C).endPoint.1
  let chart : Band := (lo,hi)
  let pBand := departureBand (ms P) chart source p H 1
  let qBand := departureBand (ms Q) chart source q H (-1)
  have rayPath {X : ℝ} (inside : chart.contains X) :
      ClosedFollows ms [C] (capAim source X H) (departure source X H) :=
    departure_after_cap near (cap_aim_first ms P Q C D complete left right near far
      below levels sourceLeft sourceRight (capLeft.trans_le inside.1) (inside.2.trans_lt capRight)
      ((ObtuseCornerReduction.horizontal_closed near _).mpr inside))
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
  have missP : ¬pBand.contains hi := by
    intro covered
    obtain ⟨t,hit⟩ := ((pTests ⟨nontrivial.le,le_rfl⟩).mp covered).2
    have inside : 0<1*(hi-p*H) := by
      rw [one_mul]
      exact sub_pos.mpr (capLeft.trans nontrivial)
    apply departure_misses_of_away left inside _ t hit
    rw [one_mul]
    dsimp [hi] at rightAim ⊢
    linarith only [rightAim]
  have missQ : ¬qBand.contains lo := by
    intro covered
    obtain ⟨t,hit⟩ := ((qTests ⟨le_rfl,nontrivial.le⟩).mp covered).2
    have inside : 0<(-1)*(lo-q*H) := by
      rw [neg_one_mul]
      exact neg_pos.mpr (sub_neg.mpr (nontrivial.trans capRight))
    apply departure_misses_of_away right inside _ t hit
    rw [neg_one_mul]
    dsimp [lo] at leftAim ⊢
    linarith only [leftAim]
  have covered (X : ℝ) (lower : lo<X) (upper : X<hi) :
      pBand.contains X ∨ qBand.contains X := by
    by_contra! missing
    have inside : chart.contains X := ⟨lower.le,upper.le⟩
    refine noEscape ⟨X,lower,upper,rayPath inside,fun i t hit => ?_⟩
    have lowHeight : (advance (departure source X H).origin (departure source X H).direction t).2<H := by
      change H+t*(source.2-H)<H
      linarith only [mul_neg_of_pos_of_neg hit.1 (sub_neg.mpr below)]
    rcases complete i with same | same | same | same
    · subst i
      exact missing.1 ((pTests inside).mpr ⟨inside,t,hit⟩)
    · subst i
      exact missing.2 ((qTests inside).mpr ⟨inside,t,hit⟩)
    · subst i
      exact lowHeight.ne (level_at_closed_point near hit.2.1)
    · subst i
      exact (lowHeight.trans levels).ne (level_at_closed_point far hit.2.1)
  obtain ⟨pAtLo,qAtHi,X,lower,upper,pPresent,qPresent⟩ :=
    overlapping_of_two_band_cover nontrivial missP missQ covered
  have inside : chart.contains X := ⟨lower.le,upper.le⟩
  obtain ⟨t,pHit⟩ := ((pTests inside).mp pPresent).2
  obtain ⟨u,qHit⟩ := ((qTests inside).mp qPresent).2
  exact ⟨((pTests ⟨le_rfl,nontrivial.le⟩).mp pAtLo).2,
    ((qTests ⟨nontrivial.le,le_rfl⟩).mp qAtHi).2,X,lower,upper,rayPath inside,t,u,pHit,qHit⟩

#print axioms shared_contacts_if_no_one_cap_escape

/-- A lower cap lying inside the tilted supports supplies a full
interval of first reflections. If its opposite edge aims clear
the opposite tilts and the two tilt bands cannot overlap, some
interior aim escapes after exactly this reflection. -/
theorem escape_from_full_lower_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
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
    (shortfall : let virtual := virtualSource ([C].map ms) source
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      let room := sideValue p virtual-(q-p)*L
      room≤0 ∨ (-min (ms P).startPoint.2 (ms P).endPoint.2)*room<L*(-sideValue q virtual)) :
    ∃ X, min (ms C).startPoint.1 (ms C).endPoint.1<X ∧
      X<max (ms C).startPoint.1 (ms C).endPoint.1 ∧
      ClosedFollows ms [C] (capAim source X H) (departure source X H) ∧
      ∀ i t, ¬ClosedContact (departure source X H) (ms i) t := by
  by_contra noEscape
  obtain ⟨_,_,X,_,_,path,t,u,pHit,qHit⟩ :=
    shared_contacts_if_no_one_cap_escape ms P Q C D complete left right near far below levels
      sourceLeft sourceRight capLeft capRight nontrivial leftAim rightAim noEscape
  obtain ⟨_,insideL,insideR⟩ :=
    virtual_source_after_cap near below pNegative qPositive sourceLeft sourceRight
  exact two_tilt_contacts_impossible_of_shortfall path (pNegative.trans qPositive)
    left right insideL insideR rightLow shortfall pHit qHit

#print axioms escape_from_full_lower_cap

open ObtuseCombinedTipBounds (shortLeftScene short_left_depth_shortfall)

/-- The full-cap criterion applies to the short-left layout,
independently of the direct calculation for its particular ray. -/
theorem short_left_full_cap_escape :
    ∃ X, -(117/100:ℝ)<X ∧ X<187/100 ∧
      ClosedFollows shortLeftScene [2] (capAim (101/100,91/100) X 1)
        (departure (101/100,91/100) X 1) ∧
      ∀ i t, ¬ClosedContact (departure (101/100,91/100) X 1) (shortLeftScene i) t := by
  have v0 : (0 : Fin 4).val=0 := rfl
  have v1 : (1 : Fin 4).val=1 := rfl
  have v2 : (2 : Fin 4).val=2 := rfl
  have v3 : (3 : Fin 4).val=3 := rfl
  have complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have bound := i.isLt
    have possibilities : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases possibilities with h | h | h | h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · exact .inr (.inr (.inr (Fin.ext h)))
  have cap : base (shortLeftScene 2) 1 := by norm_num [base,shortLeftScene,v2]
  have virtual : virtualSource ([2].map shortLeftScene) (101/100,91/100)=(101/100,109/100) := by
    rw [(virtual_source_after_cap (p := -3/2) (q := 221/100) cap (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [sideValue]) (by norm_num [sideValue])).1]
    norm_num
  have witness :
      ∃ X, min (shortLeftScene 2).startPoint.1 (shortLeftScene 2).endPoint.1<X ∧
        X<max (shortLeftScene 2).startPoint.1 (shortLeftScene 2).endPoint.1 ∧
        ClosedFollows shortLeftScene [2] (capAim (101/100,91/100) X 1)
          (departure (101/100,91/100) X 1) ∧
        ∀ i t, ¬ClosedContact (departure (101/100,91/100) X 1) (shortLeftScene i) t := by
    apply escape_from_full_lower_cap shortLeftScene 0 1 2 3
      (p := -3/2) (q := 221/100) (K := 553/100) complete
    case shortfall =>
      dsimp only
      rw [virtual]
      exact .inr short_left_depth_shortfall
    all_goals norm_num [shortLeftScene,v0,v1,v2,v3,base,side,sideValue]
  have low : min (shortLeftScene 2).startPoint.1 (shortLeftScene 2).endPoint.1= -(117/100) := by
    norm_num [shortLeftScene,v2]
  have high : max (shortLeftScene 2).startPoint.1 (shortLeftScene 2).endPoint.1=187/100 := by
    norm_num [shortLeftScene,v2]
  rwa [low,high] at witness

#print axioms short_left_full_cap_escape

#print axioms in_departureBand

end OMA.S_mo_286155.ObtuseFullCapInterval
