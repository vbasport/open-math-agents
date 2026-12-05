import MirrorInteriorLeg

namespace OMA.S_mo_286155.ReflectingApexDrift

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim MirrorInteriorLeg

private theorem index_values (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases values with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem contact_misses_origin_support {r : Ray} {m : Mirror} {t : ℝ}
    (on : m.signedSide r.origin=0) : ¬ClosedContact r m t := by
  intro hit
  have landed := MirrorSeparation.on_support hit.2.1
  rw [Mirror.signedSide_advance,on,zero_add] at landed
  exact (mul_ne_zero hit.1.ne' hit.2.2) landed

private theorem clear_tilt {r : Ray} {m : Mirror} {p t : ℝ}
    (line : side m p 0) (origin : sideValue p r.origin=0) : ¬ClosedContact r m t := by
  intro hit
  obtain ⟨candidate,_,_⟩ := (ObtuseRightExtentCertificate.contact_iff line rfl rfl).mp hit
  have landed := candidate.2.1
  rw [sideValue_advance,origin,zero_add] at landed
  exact (mul_ne_zero hit.1.ne' candidate.2.2) landed

private theorem clear_horizontal {r : Ray} {m : Mirror} {K t : ℝ}
    (line : base m K) (origin : r.origin.2=K) : ¬ClosedContact r m t := by
  intro hit
  have landed := level_at_closed_point line hit.2.1
  change r.origin.2+t*r.direction.2=K at landed
  have stops : r.direction.2=0 :=
    (mul_eq_zero.mp (by linarith only [origin,landed] : t*r.direction.2=0)).resolve_left hit.1.ne'
  exact ((ObtuseFarClip.horizontal_rate line _).mp (sub_ne_zero.mp hit.2.2)) stops

private theorem left_speed {r : Ray} {m : Mirror} {p t : ℝ}
    (line : side m p 0) (origin : 0≤sideValue p r.origin) (hit : ClosedContact r m t) :
    r.direction.1≤(reflected m r.direction).1 := by
  have landed := side_at_closed_point line hit.2.1
  rw [sideValue_advance] at landed
  have rate : sideValue p r.direction≤0 := by
    by_contra! bad
    linarith only [origin,landed,mul_pos hit.1 bad]
  have form := AcuteCapRates.reflection line r.direction.1 r.direction.2
  rw [Prod.eta] at form
  rw [form]
  have kick : 0≤AcuteCapRates.kick p r.direction.1 r.direction.2 := by
    unfold AcuteCapRates.kick
    apply div_nonneg _ (AcuteCapRates.denom_pos p).le
    unfold sideValue at rate
    linarith only [rate]
  change r.direction.1≤r.direction.1+AcuteCapRates.kick p r.direction.1 r.direction.2
  linarith only [kick]

private theorem speed_bounds {v w : Point} {A B : ℝ} (aPos : 0<A) (bPos : 0<B)
    (oldX : A≤v.1) (oldY : |v.2|≤B)
    (more : v.1≤w.1) (energy : dot w w=dot v v) :
    A≤w.1 ∧ |w.2|≤B := by
  have xPos := aPos.trans_le oldX
  have xs : v.1*v.1≤w.1*w.1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr more) (show 0≤w.1+v.1 by linarith only [xPos,more])]
  have ys : v.2*v.2≤B*B := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp oldY).2)
      (show 0≤B+v.2 by linarith only [(abs_le.mp oldY).1])]
  unfold dot at energy
  have bound : w.2*w.2≤B*B := by linarith only [energy,xs,ys]
  refine ⟨oldX.trans more,abs_le.mpr ⟨?_,?_⟩⟩
  · by_contra! small
    have factor := mul_pos_of_neg_of_neg (show w.2+B<0 by linarith only [small])
      (show w.2-B<0 by linarith only [small,bPos])
    nlinarith only [factor,bound]
  · by_contra! large
    have factor := mul_pos (show 0<w.2+B by linarith only [large,bPos])
      (sub_pos.mpr large)
    nlinarith only [factor,bound]

/-- The ray is on the right side of the wedge and leaves a horizontal
support or the left support at nonpositive height. -/
structure State (p q H K A B : ℝ) (r : Ray) : Prop where
  nonnegativeX : 0≤r.origin.1
  insideLeft : 0≤sideValue p r.origin
  outsideRight : 0≤sideValue q r.origin
  located : r.origin.2=H ∨ r.origin.2=K ∨ (sideValue p r.origin=0 ∧ r.origin.2≤0)
  horizontal : A≤r.direction.1
  vertical : |r.direction.2|≤B

theorem state_after {ms : Fin 4 → Mirror} {p q H K A B : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (hPos : 0<H)
    (aPos : 0<A) (bPos : 0<B) (dominance : q*B≤A)
    {r : Ray} (state : State p q H K A B r) {i : Fin 4} {t : ℝ} (hit : ClosedContact r (ms i) t) :
    State p q H K A B (afterHit r (ms i) t) ∧
      r.origin.1+(min H (K-H)/B)*A≤(afterHit r (ms i) t).origin.1 := by
  let z := advance r.origin r.direction t
  let gap := min H (K-H)
  have gapNear : gap≤H := min_le_left _ _
  have gapBetween : gap≤K-H := min_le_right _ _
  have upK := hPos.trans geo.heights
  have vx := aPos.trans_le state.horizontal
  have xPos : 0<z.1 := by
    change 0<r.origin.1+t*r.direction.1
    exact add_pos_of_nonneg_of_pos state.nonnegativeX (mul_pos hit.1 vx)
  have rightRate : 0≤sideValue q r.direction := by
    have upper := mul_le_mul_of_nonneg_left (abs_le.mp state.vertical).2 qPos.le
    exact sub_nonneg.mpr ((upper.trans dominance).trans state.horizontal)
  have right : 0≤sideValue q z := by
    dsimp only [z]
    rw [sideValue_advance]
    exact add_nonneg state.outsideRight (mul_nonneg hit.1.le rightRate)
  have progress (d : gap≤t*B) : r.origin.1+(gap/B)*A≤z.1 := by
    have elapsed : gap/B≤t := (div_le_iff₀ bPos).mpr d
    change r.origin.1+(gap/B)*A≤r.origin.1+t*r.direction.1
    exact add_le_add_right ((mul_le_mul_of_nonneg_right elapsed aPos.le).trans
      (mul_le_mul_of_nonneg_left state.horizontal hit.1.le)) _
  have upBound := mul_le_mul_of_nonneg_left (abs_le.mp state.vertical).2 hit.1.le
  have downBound := mul_le_mul_of_nonneg_left
    (by linarith only [(abs_le.mp state.vertical).1] : -r.direction.2≤B) hit.1.le
  have horizontal {level : ℝ} (onCap : base (ms i) level) (levelPos : 0<level)
      (newLoc : level=H ∨ level=K) :
      State p q H K A B (afterHit r (ms i) t) ∧ r.origin.1+(gap/B)*A≤z.1 := by
    have atLevel := level_at_closed_point onCap hit.2.1
    have oldDiff : r.origin.2≠level := fun eq => clear_horizontal onCap eq hit
    have displacement : level=r.origin.2+t*r.direction.2 := atLevel.symm
    have enough : gap≤t*B := by
      rcases state.located with atNear | atFar | ⟨atLeft,below⟩
      · have eq : level=K := newLoc.resolve_left (fun h => oldDiff (atNear.trans h.symm))
        linarith only [gapBetween,upBound,atNear,eq,displacement]
      · have eq : level=H := newLoc.resolve_right (fun h => oldDiff (atFar.trans h.symm))
        linarith only [gapBetween,downBound,atFar,eq,displacement]
      · have high : H≤level := newLoc.elim (fun h => h.symm.le) (fun h => h.symm ▸ geo.heights.le)
        linarith only [below,gapNear,high,upBound,displacement]
    have left : 0≤sideValue p z := by
      unfold sideValue
      rw [atLevel]
      linarith only [xPos,mul_neg_of_neg_of_pos pNeg levelPos]
    have form := TrapezoidBase.reflected_base onCap r.direction.1 r.direction.2
    rw [Prod.eta] at form
    refine ⟨⟨xPos.le,left,right,?_,?_,?_⟩,progress enough⟩
    · rcases newLoc with near | far
      · exact Or.inl (atLevel.trans near)
      · exact Or.inr (Or.inl (atLevel.trans far))
    · change A≤(reflected (ms i) r.direction).1
      rw [form]
      exact state.horizontal
    · change |(reflected (ms i) r.direction).2|≤B
      rw [form]
      simpa only [abs_neg] using state.vertical
  rcases index_values i with rfl | rfl | rfl | rfl
  · have on := side_at_closed_point geo.left hit.2.1
    have yNeg : z.2<0 := by
      by_contra! no
      have bound := mul_nonpos_of_nonpos_of_nonneg pNeg.le no
      unfold sideValue at on
      linarith only [bound,xPos,on]
    have wasCap : r.origin.2=H ∨ r.origin.2=K :=
      state.located.elim Or.inl (fun h => Or.inr (h.resolve_right (fun left => clear_tilt geo.left left.1 hit)))
    have oldHeight : H≤r.origin.2 := wasCap.elim (fun h => h.symm.le)
      (fun h => h.symm ▸ geo.heights.le)
    have drop : z.2=r.origin.2+t*r.direction.2 := rfl
    have enough : gap≤t*B := by linarith only [gapNear,oldHeight,yNeg,drop,downBound]
    have speed := speed_bounds aPos bPos state.horizontal state.vertical
      (left_speed geo.left state.insideLeft hit) (ObtuseReturnPressure.conserve_motion _ _)
    exact ⟨⟨xPos.le,on.ge,right,Or.inr (Or.inr ⟨on,yNeg.le⟩),speed.1,speed.2⟩,progress enough⟩
  · obtain ⟨candidate,_,_⟩ := (ObtuseRightExtentCertificate.contact_iff geo.right rfl rfl).mp hit
    have positive : 0<sideValue q r.direction := lt_of_le_of_ne rightRate candidate.2.2.symm
    have landed : 0<sideValue q z := by
      dsimp only [z]
      rw [sideValue_advance]
      exact add_pos_of_nonneg_of_pos state.outsideRight (mul_pos hit.1 positive)
    exact (landed.ne' (side_at_closed_point geo.right hit.2.1)).elim
  · exact horizontal geo.near hPos (Or.inl rfl)
  · exact horizontal geo.far upK (Or.inr rfl)

/-- In the exterior to the right, horizontal motion has a positive
lower bound and each pair of successive contacts has a positive
vertical separation. The ray therefore escapes finite mirrors. -/
theorem escape_from_state_weak {ms : Fin 4 → Mirror} {p q H K A B : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (hPos : 0<H)
    (aPos : 0<A) (bPos : 0<B) (faster : q*B≤A)
    {r : Ray} (st : State p q H K A B r) :
    EscapesWithReflectingTips ms r := by
  let gap := min H (K-H)
  let step := (gap/B)*A
  have gapPos : 0<gap := lt_min hPos (sub_pos.mpr geo.heights)
  have stepPos : 0<step := mul_pos (div_pos gapPos bPos) aPos
  obtain ⟨R,_,box⟩ := UnboundedCell.closed_mirror_box ms (0,0)
  have finish (N : ℕ) (r : Ray) (state : State p q H K A B r)
      (budget : R<r.origin.1+(N:ℝ)*step) : EscapesWithReflectingTips ms r := by
    induction N generalizing r with
    | zero =>
      refine ⟨[],r,.nil _,fun zero => (aPos.trans_le state.horizontal).ne'
        (congrArg Prod.fst zero),?_⟩
      intro i t contact
      have upper := (abs_le.mp (box i _ contact.2.1).1).2
      change r.origin.1+t*r.direction.1-0≤R at upper
      simp only [Nat.cast_zero,zero_mul,add_zero] at budget
      linarith only [budget,upper,mul_pos contact.1 (aPos.trans_le state.horizontal)]
    | succ N ih =>
      by_cases hasContact : ∃ i t, ClosedContact r (ms i) t
      · obtain ⟨i,t,hit⟩ := hasContact
        obtain ⟨j,u,actual,_,early⟩ := ObtuseTwoCross.earliest_of_unique_time
          (fun j s => ClosedContact r (ms j) s) (fun _ _ _ => closed_contact_time_unique) hit
        obtain ⟨moving,progress⟩ := state_after geo pNeg qPos hPos aPos bPos faster state actual
        apply ObtuseDirectTipEscape.reflect_and_escape ⟨actual,early⟩
        apply ih _ moving
        have inc : (N.succ:ℝ)*step=(N:ℝ)*step+step := by
          rw [Nat.cast_succ]
          ring
        rw [inc] at budget
        dsimp only [step,gap] at budget ⊢
        linarith only [budget,progress]
      · exact ⟨[],r,.nil _,fun zero => (aPos.trans_le state.horizontal).ne'
          (congrArg Prod.fst zero),fun i t hit => hasContact ⟨i,t,hit⟩⟩
  obtain ⟨N,large⟩ := exists_nat_gt ((R-r.origin.1)/step)
  have passes : R-r.origin.1<(N:ℝ)*step := (div_lt_iff₀ stepPos).mp large
  exact finish N r st (by linarith only [passes])

theorem escape_from_state {ms : Fin 4 → Mirror} {p q H K A B : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (hPos : 0<H)
    (aPos : 0<A) (bPos : 0<B) (faster : q*B<A)
    {r : Ray} (st : State p q H K A B r) : EscapesWithReflectingTips ms r :=
  escape_from_state_weak geo pNeg qPos hPos aPos bPos faster.le st

/-- A rightward ray at least as fast as the right support escapes from
the apex or an exterior point of a horizontal support. -/
theorem escape_weak {ms : Fin 4 → Mirror} {p q H K : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (hPos : 0<H) {r : Ray}
    (start : r.origin=(0,0) ∨
      ((r.origin.2=H ∨ r.origin.2=K) ∧ q*r.origin.2≤r.origin.1))
    (aPos : 0<r.direction.1) (dominance : q*|r.direction.2|≤r.direction.1) :
    EscapesWithReflectingTips ms r := by
  let A := r.direction.1
  let B := A/q
  have bPos : 0<B := div_pos aPos qPos
  have bound : |r.direction.2|≤B := (le_div_iff₀ qPos).mpr (by simpa only [mul_comm] using dominance)
  have faster : q*B≤A := by dsimp [B]; rw [mul_div_cancel₀ _ qPos.ne']
  apply escape_from_state_weak geo pNeg qPos hPos aPos bPos faster
  rcases start with apex | ⟨onCap,right⟩
  · refine ⟨?_,?_,?_,?_,le_rfl,bound⟩
    · simp [apex]
    · simp [apex,sideValue]
    · simp [apex,sideValue]
    · exact Or.inr (Or.inr ⟨by simp [apex,sideValue],by simp [apex]⟩)
  · have up : 0<r.origin.2 := onCap.elim (fun h => h.symm ▸ hPos)
      (fun h => h.symm ▸ hPos.trans geo.heights)
    have hx := (mul_pos qPos up).le.trans right
    have left : 0≤sideValue p r.origin := by
      unfold sideValue
      linarith only [hx,mul_neg_of_neg_of_pos pNeg up]
    exact ⟨hx,left,sub_nonneg.mpr right,onCap.elim Or.inl (fun h => Or.inr (Or.inl h)),le_rfl,bound⟩

/-- Strict outward motion is a special case of the weak drift result. -/
theorem escape {ms : Fin 4 → Mirror} {p q H K : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (hPos : 0<H) {r : Ray}
    (start : r.origin=(0,0) ∨
      ((r.origin.2=H ∨ r.origin.2=K) ∧ q*r.origin.2≤r.origin.1))
    (dominance : q*|r.direction.2|<r.direction.1) : EscapesWithReflectingTips ms r :=
  escape_weak geo pNeg qPos hPos start
    ((mul_nonneg qPos.le (abs_nonneg r.direction.2)).trans_lt dominance) dominance.le

/-- A downward departure from the apex never reaches any of the four
segments in a transverse contact. -/
theorem clear_downward_from_apex {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (hPos : 0<H) {w : Point} (down : w.2≤0) :
    ∀ j t, ¬ClosedContact (⟨(0,0),w⟩ : Ray) (ms j) t := by
  intro j t contact
  have below : (advance (0,0) w t).2≤0 := by
    change 0+t*w.2≤0
    simpa only [zero_add] using mul_nonpos_of_nonneg_of_nonpos contact.1.le down
  rcases index_values j with rfl | rfl | rfl | rfl
  · exact clear_tilt geo.left (by simp [sideValue]) contact
  · exact clear_tilt geo.right (by simp [sideValue]) contact
  · exact hPos.not_ge ((level_at_closed_point geo.near contact.2.1).symm ▸ below)
  · exact (hPos.trans geo.heights).not_ge
      ((level_at_closed_point geo.far contact.2.1).symm ▸ below)

theorem escape_downward_from_apex {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (hPos : 0<H) {w : Point}
    (moving : w≠(0,0)) (down : w.2≤0) :
    EscapesWithReflectingTips ms ⟨(0,0),w⟩ := by
  exact ⟨[],_,.nil _,moving,clear_downward_from_apex geo hPos down⟩

/-- A departure from the left support below the apex escapes when its
direction points strictly away from both tilted supports. -/
theorem escape_from_lower_left {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (hPos : 0<H) {r : Ray}
    (onLeft : sideValue p r.origin=0) (below : r.origin.2<0)
    (awayLeft : 0<sideValue p r.direction) (awayRight : 0<sideValue q r.direction) :
    EscapesWithReflectingTips ms r := by
  have xEq := sub_eq_zero.mp onLeft
  have xPos : 0<r.origin.1 := xEq.symm ▸ mul_pos_of_neg_of_neg pNeg below
  have right : 0<sideValue q r.origin :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg qPos below).trans xPos)
  by_cases down : r.direction.2≤0
  · have forward : 0<r.direction.1 :=
      (mul_nonneg_of_nonpos_of_nonpos pNeg.le down).trans_lt (sub_pos.mp awayLeft)
    refine ⟨[],_,.nil _,fun stop => forward.ne' (congrArg Prod.fst stop),?_⟩
    intro i t hit
    let z := advance r.origin r.direction t
    have low : z.2<0 := by
      change r.origin.2+t*r.direction.2<0
      exact add_neg_of_neg_of_nonpos below (mul_nonpos_of_nonneg_of_nonpos hit.1.le down)
    have outside : 0<sideValue q z := by
      dsimp only [z]
      rw [sideValue_advance]
      exact add_pos right (mul_pos hit.1 awayRight)
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact clear_tilt geo.left onLeft hit
    · exact outside.ne' (side_at_closed_point geo.right hit.2.1)
    · exact (low.trans hPos).ne (level_at_closed_point geo.near hit.2.1)
    · exact (low.trans (hPos.trans geo.heights)).ne (level_at_closed_point geo.far hit.2.1)
  · have up := lt_of_not_ge down
    have forward : 0<r.direction.1 := (mul_pos qPos up).trans (sub_pos.mp awayRight)
    exact escape_from_state geo pNeg qPos hPos forward up (sub_pos.mp awayRight)
      ⟨xPos.le,onLeft.ge,right.le,Or.inr (Or.inr ⟨onLeft,below.le⟩),le_rfl,(abs_of_pos up).le⟩

#print axioms escape
#print axioms escape_weak
#print axioms escape_downward_from_apex
#print axioms escape_from_lower_left

end OMA.S_mo_286155.ReflectingApexDrift
