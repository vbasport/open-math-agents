import ObtuseThreeBounceWindow

namespace OMA.S_mo_286155.ObtuseLeftNearLeftEscape

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim


/-- The unique possible crossing time of the line supporting a tilt. -/
noncomputable def tiltTime (q : ℝ) (r : Ray) : ℝ :=
  -sideValue q r.origin / sideValue q r.direction

noncomputable def tiltHeight (q : ℝ) (r : Ray) : ℝ :=
  r.origin.2+(tiltTime q r)*r.direction.2

/-- Transverse contacts on a tilted segment are exactly the forward
line crossings whose height belongs to the closed endpoint interval. -/
theorem tilted_contact_exact {m : Mirror} {q t : ℝ} {r : Ray}
    (line : side m q 0) :
    ClosedContact r m t ↔ sideValue q r.direction≠0 ∧ t=tiltTime q r ∧ 0<t ∧
      min m.startPoint.2 m.endPoint.2≤tiltHeight q r ∧
      tiltHeight q r≤max m.startPoint.2 m.endPoint.2 := by
  constructor
  · intro hit
    have rate : sideValue q r.direction≠0 := by
      intro zero
      apply hit.2.2
      have tangent : m.tangent.1=q*m.tangent.2 := by
        dsimp [Mirror.tangent]
        rw [line.1,line.2]
        ring
      rw [Mirror.sideRate,tangent,show r.direction.1*m.tangent.2-
        r.direction.2*(q*m.tangent.2)=sideValue q r.direction*m.tangent.2 by
          dsimp [sideValue]; ring,zero,zero_mul]
    have support := side_at_closed_point line hit.2.1
    rw [sideValue_advance] at support
    have time : t=tiltTime q r := (eq_div_iff rate).mpr (by linarith only [support])
    have height := ObtuseBelowTipMargin.closed_height_bounds hit.2.1
    rw [time] at height
    exact ⟨rate,time,hit.1,height.1,height.2⟩
  · rintro ⟨rate,rfl,positive,lower,upper⟩
    have support : sideValue q (advance r.origin r.direction (tiltTime q r))=0 := by
      rw [sideValue_advance,tiltTime,div_mul_cancel₀ _ rate]
      exact add_neg_cancel _
    have point : advance r.origin r.direction (tiltTime q r)=(q*tiltHeight q r,tiltHeight q r) :=
      Prod.ext (sub_eq_zero.mp support) rfl
    refine ⟨positive,?_,transverse_to_tilt line rate⟩
    rw [point]
    exact ObtuseDirectTipEscape.tilted_closed line lower upper

/-- A line crossing misses the segment, or lies outside the forward ray. -/
def TiltMiss (m : Mirror) (q : ℝ) (r : Ray) : Prop :=
  sideValue q r.direction=0 ∨ tiltTime q r≤0 ∨
    tiltHeight q r<min m.startPoint.2 m.endPoint.2 ∨
    max m.startPoint.2 m.endPoint.2<tiltHeight q r

/-- A ray avoids the segment strictly before the proposed next reflection. -/
def TiltMissBefore (m : Mirror) (q : ℝ) (r : Ray) (limit : ℝ) : Prop :=
  TiltMiss m q r ∨ limit≤tiltTime q r

theorem tilt_miss_iff {m : Mirror} {r : Ray} {q : ℝ} (line : side m q 0) :
    TiltMiss m q r ↔ ∀ t, ¬ClosedContact r m t := by
  constructor
  · intro miss t hit
    obtain ⟨rate,time,positive,lower,upper⟩ := (tilted_contact_exact line).mp hit
    rcases miss with zero | past | below | above
    · exact rate zero
    · exact (time ▸ positive).not_ge past
    · exact below.not_ge lower
    · exact above.not_ge upper
  · intro clear
    unfold TiltMiss
    by_contra! live
    exact clear _ ((tilted_contact_exact line).mpr ⟨live.1,rfl,live.2.1,live.2.2.1,live.2.2.2⟩)

theorem tilt_miss_before_iff {m : Mirror} {r : Ray} {q limit : ℝ} (line : side m q 0) :
    TiltMissBefore m q r limit ↔ ∀ t, t<limit → ¬ClosedContact r m t := by
  constructor
  · rintro (miss | later) t earlier hit
    · exact (tilt_miss_iff line).mp miss t hit
    · exact earlier.not_ge (((tilted_contact_exact line).mp hit).2.1 ▸ later)
  · intro clear
    by_cases miss : TiltMiss m q r
    · exact .inl miss
    · right
      by_contra! earlier
      have hit := not_forall.mp (mt (tilt_miss_iff line).mpr miss)
      obtain ⟨t,hit⟩ := hit
      have contact : ClosedContact r m t := not_not.mp hit
      exact clear t (by rwa [((tilted_contact_exact line).mp contact).2.1]) contact

/-- The horizontal coordinate where an upward continuation reaches
the specified height. -/
noncomputable def xAtHeight (r : Ray) (height : ℝ) : ℝ :=
  r.origin.1+((height-r.origin.2)/r.direction.2)*r.direction.1

private theorem clears_horizontal_of_crossing_right {m : Mirror} {r : Ray} {height : ℝ}
    (support : base m height) (upward : 0<r.direction.2)
    (rightOfEnd : max m.startPoint.1 m.endPoint.1<xAtHeight r height) :
    ∀ t, ¬ClosedContact r m t := by
  intro t hit
  have level := level_at_closed_point support hit.2.1
  change r.origin.2+t*r.direction.2=height at level
  have time : t=(height-r.origin.2)/r.direction.2 := (eq_div_iff upward.ne').mpr (by linarith only [level])
  have position : (r.origin.1+t*r.direction.1,height)∈m.closedSegment := by
    have landed := hit.2.1
    change (r.origin.1+t*r.direction.1,r.origin.2+t*r.direction.2)∈m.closedSegment at landed
    rwa [level] at landed
  have bound := ((ObtuseCornerReduction.horizontal_closed support _).mp position).2
  rw [time] at bound
  exact rightOfEnd.not_ge bound

private theorem stays_left_till_landing {q t s : ℝ} {r : Ray}
    (before : 0≤s) (inside : s≤t)
    (start : sideValue q r.origin<0)
    (finish : sideValue q (advance r.origin r.direction t)<0) :
    sideValue q (advance r.origin r.direction s)<0 := by
  rw [sideValue_advance] at finish ⊢
  by_cases leftward : sideValue q r.direction≤0
  · exact add_neg_of_neg_of_nonpos start (mul_nonpos_of_nonneg_of_nonpos before leftward)
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right inside (le_of_not_ge leftward)) _).trans_lt finish

/-- A second reflection on the left tilt can send the ray past both
horizontal mirrors. The right-tilt conditions check the actual segment
on all four flights, including crossings of its line outside its tips. -/
theorem escape_left_near_left_of_tilt_misses {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {q H K t u s : ℝ} {r a b z : Ray} (higher : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (initialBelow : r.origin.2<H) (initialDown : r.direction.2≤0)
    (firstHit : ClosedContact r (ms P) t) (firstTurn : a=afterHit r (ms P) t)
    (nearHit : ClosedContact a (ms C) u) (nearTurn : b=afterHit a (ms C) u)
    (lastHit : ClosedContact b (ms P) s) (lastTurn : z=afterHit b (ms P) s)
    (firstMiss : TiltMissBefore (ms Q) q r t)
    (secondMiss : TiltMissBefore (ms Q) q a u)
    (thirdMiss : TiltMissBefore (ms Q) q b s)
    (rising : 0<a.direction.2) (descending : b.direction.2≤0)
    (exitRising : 0<z.direction.2) (exitMiss : TiltMiss (ms Q) q z)
    (pastNear : max (ms C).startPoint.1 (ms C).endPoint.1<xAtHeight z H)
    (pastFar : max (ms D).startPoint.1 (ms D).endPoint.1<xAtHeight z K) :
    EscapesWithReflectingTips ms r := by
  have firstPlace : a.origin=advance r.origin r.direction t := congrArg Ray.origin firstTurn
  have nearPlace : b.origin=advance a.origin a.direction u := congrArg Ray.origin nearTurn
  have finalPlace : z.origin=advance b.origin b.direction s := congrArg Ray.origin lastTurn
  have onLeft : a.origin∈(ms P).closedSegment := firstPlace.symm ▸ firstHit.2.1
  have onNear : b.origin.2=H := by
    rw [nearPlace]
    exact level_at_closed_point near nearHit.2.1
  have onLeftAgain : z.origin∈(ms P).closedSegment := finalPlace.symm ▸ lastHit.2.1
  have first : ClosedFirst ms r P t := by
    refine ⟨firstHit,?_⟩
    intro i τ earlier other
    have lowHeight : (advance r.origin r.direction τ).2<H := by
      change r.origin.2+τ*r.direction.2<H
      linarith only [initialBelow,mul_nonpos_of_nonneg_of_nonpos other.1.le initialDown]
    rcases complete i with same | same | same | same
    · subst i
      exact earlier.ne (closed_contact_time_unique other firstHit)
    · subst i
      exact (tilt_miss_before_iff right).mp firstMiss τ earlier other
    · subst i
      exact lowHeight.ne (level_at_closed_point near other.2.1)
    · subst i
      exact (lowHeight.trans higher).ne (level_at_closed_point far other.2.1)
  have middle : ClosedFirst ms a C u := by
    refine ⟨nearHit,?_⟩
    intro i τ earlier other
    have lowHeight : (advance a.origin a.direction τ).2<H := by
      have height := onNear
      rw [nearPlace] at height
      change a.origin.2+u*a.direction.2=H at height
      change a.origin.2+τ*a.direction.2<H
      linarith only [height,mul_lt_mul_of_pos_right earlier rising]
    rcases complete i with same | same | same | same
    · subst i
      exact ObtuseProjectionTrimming.no_contact_from_own_segment onLeft other
    · subst i
      exact (tilt_miss_before_iff right).mp secondMiss τ earlier other
    · subst i
      exact lowHeight.ne (level_at_closed_point near other.2.1)
    · subst i
      exact (lowHeight.trans higher).ne (level_at_closed_point far other.2.1)
  have last : ClosedFirst ms b P s := by
    refine ⟨lastHit,?_⟩
    intro i τ earlier other
    rcases complete i with same | same | same | same
    · subst i
      exact earlier.ne (closed_contact_time_unique other lastHit)
    · subst i
      exact (tilt_miss_before_iff right).mp thirdMiss τ earlier other
    · subst i
      have onCap : b.origin∈(ms C).closedSegment := nearPlace.symm ▸ nearHit.2.1
      exact ObtuseProjectionTrimming.no_contact_from_own_segment onCap other
    · subst i
      have level := level_at_closed_point far other.2.1
      change b.origin.2+τ*b.direction.2=K at level
      linarith only [onNear,higher,level,mul_nonpos_of_nonneg_of_nonpos other.1.le descending]
  refine ⟨[P,C,P],z,.hit first (firstTurn ▸ .hit middle (nearTurn ▸ .hit last (lastTurn ▸ .nil _))),?_,?_⟩
  · intro still
    exact exitRising.ne' (congrArg Prod.snd still)
  · intro i τ hit
    rcases complete i with same | same | same | same
    · subst i
      exact ObtuseProjectionTrimming.no_contact_from_own_segment onLeftAgain hit
    · subst i
      exact (tilt_miss_iff right).mp exitMiss τ hit
    · subst i
      exact clears_horizontal_of_crossing_right near exitRising pastNear τ hit
    · subst i
      exact clears_horizontal_of_crossing_right far exitRising pastFar τ hit


/-- A convenient sufficient test for the left, near, left route when
the ray passes below the right tip and departs away from its line. -/
theorem escape_left_near_left {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {q H K t u s : ℝ} {r a b z : Ray} (higher : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (initialBelow : r.origin.2<H) (initialDown : r.direction.2≤0)
    (firstHit : ClosedContact r (ms P) t) (firstTurn : a=afterHit r (ms P) t)
    (nearHit : ClosedContact a (ms C) u) (nearTurn : b=afterHit a (ms C) u)
    (lastHit : ClosedContact b (ms P) s) (lastTurn : z=afterHit b (ms P) s)
    (insideStart : sideValue q r.origin<0) (insideLeft : sideValue q a.origin<0)
    (insideNear : sideValue q b.origin<0)
    (rising : 0<a.direction.2) (descending : b.direction.2≤0)
    (_crossing : 0<sideValue q b.direction)
    (underTip : b.origin.2+(-sideValue q b.origin/sideValue q b.direction)*b.direction.2 <
      min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (exitRising : 0<z.direction.2)
    (exitStaysClear : (0<sideValue q z.origin ∧ 0≤sideValue q z.direction) ∨
      (sideValue q z.origin<0 ∧ sideValue q z.direction≤0))
    (pastNear : max (ms C).startPoint.1 (ms C).endPoint.1<xAtHeight z H)
    (pastFar : max (ms D).startPoint.1 (ms D).endPoint.1<xAtHeight z K) :
    EscapesWithReflectingTips ms r := by
  apply escape_left_near_left_of_tilt_misses ms P Q C D higher complete right near far
    initialBelow initialDown firstHit firstTurn nearHit nearTurn lastHit lastTurn
    _ _ _ rising descending exitRising _ pastNear pastFar
  · apply (tilt_miss_before_iff right).mpr
    intro τ earlier other
    have endInside := insideLeft
    rw [show a.origin=advance r.origin r.direction t from congrArg Ray.origin firstTurn] at endInside
    exact (stays_left_till_landing other.1.le earlier.le insideStart endInside).ne
      (side_at_closed_point right other.2.1)
  · apply (tilt_miss_before_iff right).mpr
    intro τ earlier other
    have endInside := insideNear
    rw [show b.origin=advance a.origin a.direction u from congrArg Ray.origin nearTurn] at endInside
    exact (stays_left_till_landing other.1.le earlier.le insideLeft endInside).ne
      (side_at_closed_point right other.2.1)
  · exact .inl (.inr (.inr (.inl underTip)))
  · apply (tilt_miss_iff right).mpr
    intro τ hit
    have support := side_at_closed_point right hit.2.1
    rw [sideValue_advance] at support
    rcases exitStaysClear with ⟨outside,away⟩ | ⟨inside,away⟩
    · exact (add_pos_of_pos_of_nonneg outside (mul_nonneg hit.1.le away)).ne' support
    · exact (add_neg_of_neg_of_nonpos inside (mul_nonpos_of_nonneg_of_nonpos hit.1.le away)).ne support

/-- The only possible transverse crossing of a horizontal line has this time. -/
noncomputable def horizontalTime (height : ℝ) (r : Ray) : ℝ :=
  (height-r.origin.2)/r.direction.2

/-- The horizontal line crossing misses the segment or lies outside the
forward ray. Directions parallel to the segment have no transverse contact. -/
def HorizontalMiss (m : Mirror) (height : ℝ) (r : Ray) : Prop :=
  r.direction.2=0 ∨ horizontalTime height r≤0 ∨
    xAtHeight r height<min m.startPoint.1 m.endPoint.1 ∨
    max m.startPoint.1 m.endPoint.1<xAtHeight r height

theorem horizontal_contact_exact {m : Mirror} {h t : ℝ} {r : Ray}
    (line : base m h) :
    ClosedContact r m t ↔ r.direction.2≠0 ∧ t=horizontalTime h r ∧ 0<t ∧
      min m.startPoint.1 m.endPoint.1≤xAtHeight r h ∧
      xAtHeight r h≤max m.startPoint.1 m.endPoint.1 := by
  have flat : m.tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
  have wide : m.tangent.1≠0 := by
    intro zero
    exact m.nondegenerate (Prod.ext (sub_eq_zero.mp zero).symm (line.1.trans line.2.symm))
  have rate : m.sideRate r.direction= -r.direction.2*m.tangent.1 := by
    rw [Mirror.sideRate,flat,mul_zero,zero_sub,neg_mul]
  constructor
  · intro hit
    have vertical : r.direction.2≠0 := by
      intro zero
      exact hit.2.2 (by rw [rate,zero,neg_zero,zero_mul])
    have level := level_at_closed_point line hit.2.1
    change r.origin.2+t*r.direction.2=h at level
    have time : t=horizontalTime h r := (eq_div_iff vertical).mpr (by linarith only [level])
    have member := hit.2.1
    change (r.origin.1+t*r.direction.1,r.origin.2+t*r.direction.2)∈m.closedSegment at member
    rw [level,time] at member
    have bounds := (ObtuseCornerReduction.horizontal_closed line _).mp member
    exact ⟨vertical,time,hit.1,bounds.1,bounds.2⟩
  · rintro ⟨vertical,rfl,positive,lower,upper⟩
    refine ⟨positive,?_,by rw [rate]; exact mul_ne_zero (neg_ne_zero.mpr vertical) wide⟩
    have level : r.origin.2+horizontalTime h r*r.direction.2=h := by
      rw [horizontalTime,div_mul_cancel₀ _ vertical]
      ring
    change (xAtHeight r h,r.origin.2+horizontalTime h r*r.direction.2)∈m.closedSegment
    rw [level]
    exact (ObtuseCornerReduction.horizontal_closed line _).mpr ⟨lower,upper⟩

theorem horizontal_miss_iff {m : Mirror} {r : Ray} {h : ℝ} (line : base m h) :
    HorizontalMiss m h r ↔ ∀ t, ¬ClosedContact r m t := by
  constructor
  · intro miss t hit
    obtain ⟨vertical,time,positive,lower,upper⟩ := (horizontal_contact_exact line).mp hit
    rcases miss with zero | past | left | right
    · exact vertical zero
    · exact (time ▸ positive).not_ge past
    · exact left.not_ge lower
    · exact right.not_ge upper
  · intro clear
    unfold HorizontalMiss
    by_contra! live
    exact clear _ ((horizontal_contact_exact line).mpr
      ⟨live.1,rfl,live.2.1,live.2.2.1,live.2.2.2⟩)

/-- A ray avoids a horizontal segment strictly before a proposed reflection. -/
def HorizontalMissBefore (m : Mirror) (h : ℝ) (r : Ray) (limit : ℝ) : Prop :=
  HorizontalMiss m h r ∨ limit≤horizontalTime h r

theorem horizontal_miss_before_iff {m : Mirror} {r : Ray} {h limit : ℝ} (line : base m h) :
    HorizontalMissBefore m h r limit ↔ ∀ t, t<limit → ¬ClosedContact r m t := by
  constructor
  · rintro (miss | later) t earlier hit
    · exact (horizontal_miss_iff line).mp miss t hit
    · exact earlier.not_ge (((horizontal_contact_exact line).mp hit).2.1 ▸ later)
  · intro clear
    by_cases miss : HorizontalMiss m h r
    · exact .inl miss
    · right
      by_contra! earlier
      obtain ⟨t,hit⟩ := not_forall.mp (mt (horizontal_miss_iff line).mpr miss)
      have contact : ClosedContact r m t := not_not.mp hit
      exact clear t (by rwa [((horizontal_contact_exact line).mp contact).2.1]) contact

/-- A ray can escape by reflecting on the left tilt and then the
far horizontal mirror. Each flight is checked against the finite segments. -/
theorem escape_left_far {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K t u : ℝ} {r a z : Ray}
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (firstHit : ClosedContact r (ms P) t) (firstTurn : a=afterHit r (ms P) t)
    (farHit : ClosedContact a (ms D) u) (farTurn : z=afterHit a (ms D) u)
    (firstMissRight : TiltMissBefore (ms Q) q r t)
    (firstMissNear : HorizontalMissBefore (ms C) H r t)
    (firstMissFar : HorizontalMissBefore (ms D) K r t)
    (secondMissRight : TiltMissBefore (ms Q) q a u)
    (secondMissNear : HorizontalMissBefore (ms C) H a u)
    (exitMissLeft : TiltMiss (ms P) p z) (exitMissRight : TiltMiss (ms Q) q z)
    (exitMissNear : HorizontalMiss (ms C) H z) :
    EscapesWithReflectingTips ms r := by
  have onLeft : a.origin∈(ms P).closedSegment :=
    (congrArg Ray.origin firstTurn).symm ▸ firstHit.2.1
  have onFar : z.origin∈(ms D).closedSegment :=
    (congrArg Ray.origin farTurn).symm ▸ farHit.2.1
  have first : ClosedFirst ms r P t := by
    refine ⟨firstHit,?_⟩
    intro i τ earlier other
    rcases complete i with rfl | rfl | rfl | rfl
    · exact earlier.ne (closed_contact_time_unique other firstHit)
    · exact (tilt_miss_before_iff right).mp firstMissRight τ earlier other
    · exact (horizontal_miss_before_iff near).mp firstMissNear τ earlier other
    · exact (horizontal_miss_before_iff far).mp firstMissFar τ earlier other
  have second : ClosedFirst ms a D u := by
    refine ⟨farHit,?_⟩
    intro i τ earlier other
    rcases complete i with rfl | rfl | rfl | rfl
    · exact ObtuseProjectionTrimming.no_contact_from_own_segment onLeft other
    · exact (tilt_miss_before_iff right).mp secondMissRight τ earlier other
    · exact (horizontal_miss_before_iff near).mp secondMissNear τ earlier other
    · exact earlier.ne (closed_contact_time_unique other farHit)
  refine ⟨[P,D],z,.hit first (firstTurn ▸ .hit second (farTurn ▸ .nil _)),?_,?_⟩
  · have vertical := ((horizontal_contact_exact far).mp farHit).1
    intro still
    rw [farTurn] at still
    have stop := congrArg Prod.snd still
    change (reflected (ms D) (a.direction.1,a.direction.2)).2=0 at stop
    rw [reflected_base far] at stop
    exact vertical (neg_eq_zero.mp stop)
  · intro i τ hit
    rcases complete i with rfl | rfl | rfl | rfl
    · exact (tilt_miss_iff left).mp exitMissLeft τ hit
    · exact (tilt_miss_iff right).mp exitMissRight τ hit
    · exact (horizontal_miss_iff near).mp exitMissNear τ hit
    · exact ObtuseProjectionTrimming.no_contact_from_own_segment onFar hit

/-- The horizontal crossing coordinate of the outgoing ray can be
computed from the virtual source of its word. The last bounce point
does not enter the crossing calculation. -/
theorem xAtHeight_from_virtual_source {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {start finish : Ray} (height : ℝ)
    (path : ClosedFollows ms word start finish) (vertical : finish.direction.2≠0) :
    let source := ObtuseReflectingHorizontalAlignment.virtualSource (word.map ms) start.origin
    xAtHeight finish height=source.1+((height-source.2)/finish.direction.2)*finish.direction.1 := by
  obtain ⟨t,_,position⟩ := ObtuseReflectingHorizontalAlignment.virtual_source_line path
  dsimp only [xAtHeight]
  rw [position]
  dsimp [advance]
  field_simp [vertical]
  ring

/-- Multiplying by the positive vertical speed makes the final
horizontal clearance test linear in the outgoing direction. -/
theorem right_of_horizontal_after_word_iff {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {start finish : Ray} {height cutoff : ℝ}
    (path : ClosedFollows ms word start finish) (up : 0<finish.direction.2) :
    let source := ObtuseReflectingHorizontalAlignment.virtualSource (word.map ms) start.origin
    cutoff<xAtHeight finish height ↔
      (cutoff-source.1)*finish.direction.2<(height-source.2)*finish.direction.1 := by
  rw [xAtHeight_from_virtual_source height path up.ne']
  let source := ObtuseReflectingHorizontalAlignment.virtualSource (word.map ms) start.origin
  change cutoff<source.1+((height-source.2)/finish.direction.2)*finish.direction.1 ↔ _
  rw [show ((height-source.2)/finish.direction.2)*finish.direction.1=
    ((height-source.2)*finish.direction.1)/finish.direction.2 by ring]
  exact (sub_lt_iff_lt_add'.symm).trans (lt_div_iff₀ up)

/-- The height at which the last outgoing ray crosses a tilted
support can be computed from the virtual source of the entire word. -/
theorem tiltHeight_from_virtual_source {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {start finish : Ray} (q : ℝ)
    (path : ClosedFollows ms word start finish) (transverse : sideValue q finish.direction≠0) :
    let source := ObtuseReflectingHorizontalAlignment.virtualSource (word.map ms) start.origin
    tiltHeight q finish=source.2+(-sideValue q source/sideValue q finish.direction)*finish.direction.2 := by
  obtain ⟨t,_,position⟩ := ObtuseReflectingHorizontalAlignment.virtual_source_line path
  dsimp only [tiltHeight,tiltTime]
  rw [position,sideValue_advance]
  change _+t*finish.direction.2+
    (-(_+t*sideValue q finish.direction)/sideValue q finish.direction)*finish.direction.2=_
  field_simp [transverse]
  ring

/-- On the chart with positive side rate, passing above a tilted
endpoint is a linear test in the outgoing direction. -/
theorem above_tilt_after_word_iff {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {start finish : Ray} {q height : ℝ}
    (path : ClosedFollows ms word start finish) (rate : 0<sideValue q finish.direction) :
    let source := ObtuseReflectingHorizontalAlignment.virtualSource (word.map ms) start.origin
    height<tiltHeight q finish ↔
      (height-source.2)*sideValue q finish.direction< -sideValue q source*finish.direction.2 := by
  rw [tiltHeight_from_virtual_source q path rate.ne']
  let source := ObtuseReflectingHorizontalAlignment.virtualSource (word.map ms) start.origin
  change height<source.2+(-sideValue q source/sideValue q finish.direction)*finish.direction.2 ↔ _
  rw [show (-sideValue q source/sideValue q finish.direction)*finish.direction.2=
    (-sideValue q source*finish.direction.2)/sideValue q finish.direction by ring]
  exact (sub_lt_iff_lt_add'.symm).trans (lt_div_iff₀ rate)

#print axioms tiltHeight_from_virtual_source
#print axioms above_tilt_after_word_iff
#print axioms xAtHeight_from_virtual_source
#print axioms right_of_horizontal_after_word_iff
#print axioms tilted_contact_exact
#print axioms tilt_miss_iff
#print axioms tilt_miss_before_iff
#print axioms escape_left_near_left_of_tilt_misses
#print axioms escape_left_near_left
#print axioms horizontal_contact_exact
#print axioms horizontal_miss_iff
#print axioms horizontal_miss_before_iff
#print axioms escape_left_far

end OMA.S_mo_286155.ObtuseLeftNearLeftEscape
