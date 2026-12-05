import ObtuseRationalSymmetricReturns

namespace OMA.S_mo_286155.ObtuseClosedTiltBridge

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseLeftNearLeftEscape
open ObtuseSignedCapRecurrence ObtuseClosedCapTransport

private theorem cross_reflection_rate {m : Mirror} {k j : ℝ}
    (line : side m k 0) (v : Point) :
    sideValue j (reflected m v)=sideValue j v+AcuteCapRates.kick k v.1 v.2*(1+j*k) := by
  have turn := AcuteCapRates.reflection line v.1 v.2
  rw [Prod.eta] at turn
  rw [turn]
  dsimp [sideValue,AcuteCapRates.turn]
  ring

/-- A ray moving strictly into the positive wedge clears both
of its tilted supports throughout the next flight. -/
def MovesInsideWedge (p q : ℝ) (r : Ray) : Prop :=
  0≤sideValue p r.origin ∧ sideValue q r.origin≤0 ∧
    0<sideValue p r.direction ∧ sideValue q r.direction<0

theorem moves_inside_wedge_rises {p q : ℝ} {r : Ray} (ordered : p<q)
    (inside : MovesInsideWedge p q r) : 0<r.direction.2 := by
  obtain ⟨_,_,left,right⟩ := inside
  change 0<r.direction.1-p*r.direction.2 at left
  change r.direction.1-q*r.direction.2<0 at right
  by_contra! down
  have cmp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ordered.le) down
  nlinarith only [left,right,cmp]

theorem moves_inside_wedge_clears_tilts {m₁ m₂ : Mirror} {p q : ℝ} {r : Ray}
    (left : side m₁ p 0) (right : side m₂ q 0) (inside : MovesInsideWedge p q r) :
    (∀ t, ¬ClosedContact r m₁ t) ∧ (∀ t, ¬ClosedContact r m₂ t) := by
  obtain ⟨leftOrigin,rightOrigin,leftRate,rightRate⟩ := inside
  constructor
  · intro t hit
    have contact := side_at_closed_point left hit.2.1
    rw [sideValue_advance] at contact
    exact (add_pos_of_nonneg_of_pos leftOrigin (mul_pos hit.1 leftRate)).ne' contact
  · intro t hit
    have contact := side_at_closed_point right hit.2.1
    rw [sideValue_advance] at contact
    exact (add_neg_of_nonpos_of_neg rightOrigin (mul_neg_of_pos_of_neg hit.1 rightRate)).ne contact

/-- A flight from the positive left tilt to the positive right tilt
reflects into the wedge when its two lines form the obtuse sector. -/
theorem positive_left_to_right_turn {m : Mirror} {p q t : ℝ} {r : Ray}
    (ordered : p<q) (wide : 1+p*q≤0)
    (right : side m q 0) (fromLeft : sideValue p r.origin=0)
    (firstHeight : 0<r.origin.2) (hit : ClosedContact r m t)
    (nextHeight : 0<(advance r.origin r.direction t).2) :
    MovesInsideWedge p q (afterHit r m t) := by
  let z := advance r.origin r.direction t
  have onRight : sideValue q z=0 := side_at_closed_point right hit.2.1
  have xRight : z.1=q*z.2 := sub_eq_zero.mp onRight
  have nearLeft : 0<sideValue p z := by
    dsimp [sideValue]
    rw [xRight,←sub_mul]
    exact mul_pos (sub_pos.mpr ordered) nextHeight
  have xLeft : r.origin.1=p*r.origin.2 := sub_eq_zero.mp fromLeft
  have startsInside : sideValue q r.origin<0 := by
    dsimp [sideValue]
    rw [xLeft,←sub_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ordered) firstHeight
  have crossesP := nearLeft
  have crossesQ := onRight
  change 0<sideValue p (advance r.origin r.direction t) at crossesP
  change sideValue q (advance r.origin r.direction t)=0 at crossesQ
  rw [sideValue_advance,fromLeft,zero_add] at crossesP
  rw [sideValue_advance] at crossesQ
  have pRate := pos_of_mul_pos_right crossesP hit.1.le
  have qRate : 0<sideValue q r.direction :=
    pos_of_mul_pos_right (show 0<t*sideValue q r.direction by linarith only [crossesQ,startsInside]) hit.1.le
  have kick : AcuteCapRates.kick q r.direction.1 r.direction.2≤0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (AcuteCapRates.denom_pos q).le
    dsimp [sideValue] at qRate
    linarith only [qRate]
  refine ⟨nearLeft.le,onRight.le,?_,?_⟩
  · change 0<sideValue p (reflected m r.direction)
    rw [cross_reflection_rate right]
    exact add_pos_of_pos_of_nonneg pRate (mul_nonneg_of_nonpos_of_nonpos kick wide)
  · change sideValue q (reflected m r.direction)<0
    rw [own_turn right]
    exact neg_lt_zero.mpr qRate

/-- The corresponding positive-height flight in the other order
also reflects into the wedge. -/
theorem positive_right_to_left_turn {m : Mirror} {p q t : ℝ} {r : Ray}
    (ordered : p<q) (wide : 1+p*q≤0)
    (left : side m p 0) (fromRight : sideValue q r.origin=0)
    (firstHeight : 0<r.origin.2) (hit : ClosedContact r m t)
    (nextHeight : 0<(advance r.origin r.direction t).2) :
    MovesInsideWedge p q (afterHit r m t) := by
  let z := advance r.origin r.direction t
  have onLeft : sideValue p z=0 := side_at_closed_point left hit.2.1
  have xLeft : z.1=p*z.2 := sub_eq_zero.mp onLeft
  have nearRight : sideValue q z<0 := by
    dsimp [sideValue]
    rw [xLeft,←sub_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ordered) nextHeight
  have xRight : r.origin.1=q*r.origin.2 := sub_eq_zero.mp fromRight
  have startsInside : 0<sideValue p r.origin := by
    dsimp [sideValue]
    rw [xRight,←sub_mul]
    exact mul_pos (sub_pos.mpr ordered) firstHeight
  have crossesP := onLeft
  have crossesQ := nearRight
  change sideValue p (advance r.origin r.direction t)=0 at crossesP
  change sideValue q (advance r.origin r.direction t)<0 at crossesQ
  rw [sideValue_advance] at crossesP
  rw [sideValue_advance,fromRight,zero_add] at crossesQ
  have pRate : sideValue p r.direction<0 :=
    neg_of_mul_neg_right (show t*sideValue p r.direction<0 by linarith only [crossesP,startsInside]) hit.1.le
  have qRate := neg_of_mul_neg_right crossesQ hit.1.le
  have kick : 0≤AcuteCapRates.kick p r.direction.1 r.direction.2 := by
    apply div_nonneg _ (AcuteCapRates.denom_pos p).le
    dsimp [sideValue] at pRate
    linarith only [pRate]
  refine ⟨onLeft.ge,nearRight.le,?_,?_⟩
  · change 0<sideValue p (reflected m r.direction)
    rw [own_turn left]
    exact neg_pos.mpr pRate
  · change sideValue q (reflected m r.direction)<0
    rw [cross_reflection_rate left]
    have wide' : 1+q*p≤0 := by simpa only [mul_comm q p] using wide
    exact add_neg_of_neg_of_nonpos qRate (mul_nonpos_of_nonneg_of_nonpos kick wide')

/-- For an ascending ray that clears both tilts, the next hit is
on the first horizontal segment met, if either segment is met. -/
theorem ascending_ray_next_cap_or_escape {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {H K : ℝ} {r : Ray} (levels : H<K)
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (near : base (ms C) H) (far : base (ms D) K) (up : 0<r.direction.2)
    (missP : ∀ t, ¬ClosedContact r (ms P) t) (missQ : ∀ t, ¬ClosedContact r (ms Q) t) :
    (∃ t, ClosedFirst ms r C t) ∨
      (HorizontalMiss (ms C) H r ∧ ((∃ t, ClosedFirst ms r D t) ∨ EscapesWithReflectingTips ms r)) := by
  by_cases lower : ∃ t, ClosedContact r (ms C) t
  · obtain ⟨t,hit⟩ := lower
    refine .inl ⟨t,hit,fun j u earlier before => ?_⟩
    rcases complete j with rfl | rfl | rfl | rfl
    · exact missP u before
    · exact missQ u before
    · exact earlier.ne (closed_contact_time_unique before hit)
    · have h := level_at_closed_point near hit.2.1
      have k := level_at_closed_point far before.2.1
      change r.origin.2+t*r.direction.2=H at h
      change r.origin.2+u*r.direction.2=K at k
      linarith only [h,k,levels,mul_lt_mul_of_pos_right earlier up]
  · have missC (t : ℝ) := fun hit : ClosedContact r (ms C) t => lower ⟨t,hit⟩
    refine .inr ⟨(horizontal_miss_iff near).mpr missC,?_⟩
    by_cases upper : ∃ t, ClosedContact r (ms D) t
    · obtain ⟨t,hit⟩ := upper
      refine .inl ⟨t,hit,fun j u earlier before => ?_⟩
      rcases complete j with rfl | rfl | rfl | rfl
      · exact missP u before
      · exact missQ u before
      · exact missC u before
      · exact earlier.ne (closed_contact_time_unique before hit)
    · refine .inr ⟨[],r,.nil _,fun zero => up.ne' (congrArg Prod.snd zero),?_⟩
      intro j t hit
      rcases complete j with rfl | rfl | rfl | rfl
      · exact missP t hit
      · exact missQ t hit
      · exact missC t hit
      · exact upper ⟨t,hit⟩

/-- The next reflection after a positive two-tilt bridge is on
the first horizontal span crossed, or both spans clear and the ray
escapes. The lower cap has priority whenever it is hit. -/
theorem inward_bridge_next_cap_or_escape {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {p q H K : ℝ} {r : Ray} (ordered : p<q) (levels : H<K)
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (inside : MovesInsideWedge p q r) :
    (∃ t, ClosedFirst ms r C t) ∨
      (HorizontalMiss (ms C) H r ∧ ((∃ t, ClosedFirst ms r D t) ∨ EscapesWithReflectingTips ms r)) := by
  have up := moves_inside_wedge_rises ordered inside
  obtain ⟨missP,missQ⟩ := moves_inside_wedge_clears_tilts left right inside
  exact ascending_ray_next_cap_or_escape levels complete near far up missP missQ

/-- Crossing from the negative left support to the positive right
support is different from a positive-height bridge. An upward right
reflection then clears both tilts and every cap ending in the wedge. -/
theorem negative_left_positive_right_rising_escapes {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K t : ℝ} {r : Ray} (ordered : p<q)
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (endNear : max (ms C).startPoint.1 (ms C).endPoint.1≤q*H)
    (endFar : max (ms D).startPoint.1 (ms D).endPoint.1≤q*K)
    (fromLeft : sideValue p r.origin=0) (firstHeight : r.origin.2<0)
    (hit : ClosedContact r (ms Q) t) (nextHeight : 0<(advance r.origin r.direction t).2)
    (rises : 0<(afterHit r (ms Q) t).direction.2) :
    EscapesWithReflectingTips ms (afterHit r (ms Q) t) := by
  let a := afterHit r (ms Q) t
  have qOrigin : sideValue q a.origin=0 := side_at_closed_point right hit.2.1
  have firstX : r.origin.1=p*r.origin.2 := sub_eq_zero.mp fromLeft
  have outside : 0<sideValue q r.origin := by
    dsimp [sideValue]
    rw [firstX,←sub_mul]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ordered) firstHeight
  have crossing := qOrigin
  change sideValue q (advance r.origin r.direction t)=0 at crossing
  rw [sideValue_advance] at crossing
  have qIn : sideValue q r.direction<0 :=
    neg_of_mul_neg_right (show t*sideValue q r.direction<0 by linarith only [crossing,outside]) hit.1.le
  have qOut : 0<sideValue q a.direction := by
    change 0<sideValue q (reflected (ms Q) r.direction)
    rw [own_turn right]
    exact neg_pos.mpr qIn
  have pOrigin : 0<sideValue p a.origin := by
    have horizontal : a.origin.1=q*a.origin.2 := sub_eq_zero.mp qOrigin
    change 0<a.origin.1-p*a.origin.2
    rw [horizontal,←sub_mul]
    exact mul_pos (sub_pos.mpr ordered) nextHeight
  have pOut : 0<sideValue p a.direction := by
    dsimp [sideValue] at qOut ⊢
    nlinarith only [qOut,mul_pos (sub_pos.mpr ordered) rises]
  have rightOf (u : ℝ) (positive : 0<u) :
      0<sideValue q (advance a.origin a.direction u) := by
    rw [sideValue_advance,qOrigin,zero_add]
    exact mul_pos positive qOut
  have missesCap {m : Mirror} {level : ℝ} (line : base m level)
      (endAt : max m.startPoint.1 m.endPoint.1≤q*level)
      (u : ℝ) : ¬ClosedContact a m u := by
    intro contact
    let z := advance a.origin a.direction u
    have atLevel : z.2=level := level_at_closed_point line contact.2.1
    have member : (z.1,level)∈m.closedSegment := by
      rw [←atLevel,Prod.eta]
      exact contact.2.1
    have limit := ((ObtuseCornerReduction.horizontal_closed line z.1).mp member).2.trans endAt
    have separation := rightOf u contact.1
    change 0<z.1-q*z.2 at separation
    rw [atLevel] at separation
    linarith only [separation,limit]
  refine ⟨[],a,.nil _,fun zero => rises.ne' (congrArg Prod.snd zero),?_⟩
  intro j u contact
  rcases complete j with rfl | rfl | rfl | rfl
  · have onLeft := side_at_closed_point left contact.2.1
    rw [sideValue_advance] at onLeft
    exact (add_pos pOrigin (mul_pos contact.1 pOut)).ne' onLeft
  · exact (rightOf u contact.1).ne' (side_at_closed_point right contact.2.1)
  · exact missesCap near endNear u contact
  · exact missesCap far endFar u contact

/-- A falling reflection below the apex after crossing from the
positive right tilt clears both supports and the two positive cap levels. -/
theorem positive_right_negative_left_falling_escapes {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K t : ℝ} {r : Ray}
    (ordered : p<q) (positive : 0<H) (levels : H<K)
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (fromRight : sideValue q r.origin=0) (firstHeight : 0<r.origin.2)
    (hit : ClosedContact r (ms P) t) (nextHeight : (advance r.origin r.direction t).2<0)
    (falls : (afterHit r (ms P) t).direction.2≤0) :
    EscapesWithReflectingTips ms (afterHit r (ms P) t) := by
  let a := afterHit r (ms P) t
  have pOrigin : sideValue p a.origin=0 := side_at_closed_point left hit.2.1
  have firstX : r.origin.1=q*r.origin.2 := sub_eq_zero.mp fromRight
  have startP : 0<sideValue p r.origin := by
    dsimp [sideValue]
    rw [firstX,←sub_mul]
    exact mul_pos (sub_pos.mpr ordered) firstHeight
  have crossing := pOrigin
  change sideValue p (advance r.origin r.direction t)=0 at crossing
  rw [sideValue_advance] at crossing
  have pIn : sideValue p r.direction<0 :=
    neg_of_mul_neg_right (show t*sideValue p r.direction<0 by linarith only [crossing,startP]) hit.1.le
  have pOut : 0<sideValue p a.direction := by
    change 0<sideValue p (reflected (ms P) r.direction)
    rw [own_turn left]
    exact neg_pos.mpr pIn
  have qOrigin : 0<sideValue q a.origin := by
    have horizontal : a.origin.1=p*a.origin.2 := sub_eq_zero.mp pOrigin
    change 0<a.origin.1-q*a.origin.2
    rw [horizontal,←sub_mul]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ordered) nextHeight
  have qOut : 0<sideValue q a.direction := by
    dsimp [sideValue] at pOut ⊢
    nlinarith only [pOut,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ordered.le) falls]
  have clearsCap {m : Mirror} {level : ℝ} (line : base m level) (high : 0<level) (u : ℝ) :
      ¬ClosedContact a m u := by
    intro contact
    have y := level_at_closed_point line contact.2.1
    change a.origin.2+u*a.direction.2=level at y
    exact high.not_ge (y ▸ (show a.origin.2+u*a.direction.2≤0 from
      add_nonpos nextHeight.le (mul_nonpos_of_nonneg_of_nonpos contact.1.le falls)))
  refine ⟨[],a,.nil _,?_,?_⟩
  · intro zero
    have impossible := pOut
    rw [zero] at impossible
    simp [sideValue] at impossible
  · intro j u contact
    rcases complete j with rfl | rfl | rfl | rfl
    · have onP := side_at_closed_point left contact.2.1
      rw [sideValue_advance,pOrigin,zero_add] at onP
      exact (mul_pos contact.1 pOut).ne' onP
    · have onQ := side_at_closed_point right contact.2.1
      rw [sideValue_advance] at onQ
      exact (add_pos qOrigin (mul_pos contact.1 qOut)).ne' onQ
    · exact clearsCap near positive u contact
    · exact clearsCap far (positive.trans levels) u contact

/-- Two tilted reflections followed by a horizontal reflection act
as an involution on the signed velocity. -/
noncomputable def bridgeVelocity (p q : ℝ) (v : Point) : Point :=
  let w := AcuteCapRates.turn p v.1 (-v.2)
  AcuteCapRates.turn q w.1 w.2

theorem bridge_velocity_involutive (p q : ℝ) : Function.Involutive (bridgeVelocity p q) := by
  intro v
  apply Prod.ext <;>
    (dsimp [bridgeVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
     field_simp [(AcuteCapRates.denom_pos p).ne',(AcuteCapRates.denom_pos q).ne']
     ring)

noncomputable def bridgeState (p q H : ℝ) (s : CapState) : CapState :=
  let v := bridgeVelocity p q s.velocity
  ⟨2*H*v.1-s.gap,v⟩

/-- After two copies of a two-tilt return the velocity is restored,
and the signed gap has an explicit translation. -/
theorem two_bridge_gap_drift (p q H K : ℝ) (s : CapState) :
    bridgeState p q K (bridgeState p q H s)=
      ⟨s.gap+2*K*s.velocity.1-2*H*(bridgeVelocity p q s.velocity).1,s.velocity⟩ := by
  have restores : bridgeVelocity p q (bridgeVelocity p q s.velocity)=s.velocity :=
    bridge_velocity_involutive p q s.velocity
  dsimp [bridgeState]
  rw [restores]
  congr 1
  ring

/-- The state map is exact when the tilted word and the
following cap contact are physically realized. -/
theorem bridge_state_of_closed_cap_hit {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H K t : ℝ} {s : CapState} {a : Ray}
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) K)
    (moving : s.velocity.2≠0)
    (path : ClosedFollows ms [P,Q] (s.ray H) a) (last : ClosedContact a (ms C) t) :
    (bridgeState p q K s).velocity.2≠0 ∧
      afterHit a (ms C) t=(bridgeState p q K s).ray K := by
  have tilted : ∀ j∈[P,Q], ∃ k, side (ms j) k 0 := by
    intro j member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨p,left⟩
    · exact ⟨q,right⟩
  have shape : tiltedCapTransfer ms [P,Q] K s=bridgeState p q K s := by
    have angle :
        [P,Q].foldl (fun v j => reflected (ms j) v) (s.velocity.1,-s.velocity.2)=
          bridgeVelocity p q s.velocity := by
      simp only [List.foldl_cons,List.foldl_nil,AcuteCapRates.reflection left,bridgeVelocity]
      let w := AcuteCapRates.turn p s.velocity.1 (-s.velocity.2)
      have turn := AcuteCapRates.reflection right w.1 w.2
      rw [Prod.eta] at turn
      exact turn
    unfold tiltedCapTransfer bridgeState
    rw [angle]
    norm_num
  have complete := tilted_cap_transfer_exact moving path tilted last cap
  dsimp only at complete
  rwa [shape] at complete

/-- A horizontal landing after an inward bridge is strictly between
the two tilt lines and has a bounded normalized departure slope. -/
theorem inward_bridge_lands_inside {m : Mirror} {p q H t : ℝ} {r : Ray}
    (ordered : p<q) (line : base m H) (inside : MovesInsideWedge p q r)
    (hit : ClosedContact r m t) :
    let a := afterHit r m t
    p*H<a.origin.1 ∧ a.origin.1<q*H ∧
      -q<a.direction.1/a.direction.2 ∧ a.direction.1/a.direction.2< -p := by
  let a := afterHit r m t
  have positive := moves_inside_wedge_rises ordered inside
  have atLevel := level_at_closed_point line hit.2.1
  have startLeft := inside.1
  have startRight := inside.2.1
  have velocityLeft := inside.2.2.1
  have velocityRight := inside.2.2.2
  have staysLeft := add_pos_of_nonneg_of_pos startLeft (mul_pos hit.1 velocityLeft)
  have staysRight := add_neg_of_nonpos_of_neg startRight (mul_neg_of_pos_of_neg hit.1 velocityRight)
  rw [←sideValue_advance] at staysLeft staysRight
  change 0<a.origin.1-p*a.origin.2 at staysLeft
  change a.origin.1-q*a.origin.2<0 at staysRight
  change a.origin.2=H at atLevel
  rw [atLevel] at staysLeft staysRight
  refine ⟨by linarith only [staysLeft],by linarith only [staysRight],?_⟩
  have turned := reflected_base line r.direction.1 r.direction.2
  rw [Prod.eta] at turned
  change -q<(reflected m r.direction).1/(reflected m r.direction).2 ∧ _
  have ratio : (reflected m r.direction).1/(reflected m r.direction).2=
      -r.direction.1/r.direction.2 := by rw [turned]; simp only [div_neg,neg_div]
  change -q<(reflected m r.direction).1/(reflected m r.direction).2 ∧
    (reflected m r.direction).1/(reflected m r.direction).2< -p
  rw [ratio]
  dsimp [sideValue] at velocityLeft velocityRight
  exact ⟨(lt_div_iff₀ positive).mpr (by linarith only [velocityRight]),
    (div_lt_iff₀ positive).mpr (by linarith only [velocityLeft])⟩

#print axioms moves_inside_wedge_rises
#print axioms moves_inside_wedge_clears_tilts
#print axioms positive_left_to_right_turn
#print axioms positive_right_to_left_turn
#print axioms ascending_ray_next_cap_or_escape
#print axioms inward_bridge_next_cap_or_escape
#print axioms negative_left_positive_right_rising_escapes
#print axioms positive_right_negative_left_falling_escapes
#print axioms bridge_velocity_involutive
#print axioms two_bridge_gap_drift
#print axioms bridge_state_of_closed_cap_hit
#print axioms inward_bridge_lands_inside

end OMA.S_mo_286155.ObtuseClosedTiltBridge
