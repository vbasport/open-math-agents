import ObtuseUpperLeftCapReturn

namespace OMA.S_mo_286155.ObtuseClosedCapTransport

open TrapezoidBase ObtuseWedgePhase ObtuseLowerGapMap MirrorTipConventions
open MirrorEndpointEvents ObtuseDirectTipAim ObtuseSignedCapRecurrence ObtuseLeftNearLeftEscape

/-- A ray's angular moment at a horizontal reflection, including
when its contact is at a reflecting endpoint. -/
theorem closed_horizontal_moment {m : Mirror} {r : Ray} {level t : ℝ}
    (line : base m level) (hit : ClosedContact r m t) :
    moment (afterHit r m t).origin (afterHit r m t).direction=
      2*level*r.direction.1-moment r.origin r.direction := by
  let z := advance r.origin r.direction t
  have atLevel : z.2=level := level_at_closed_point line hit.2.1
  have turn := reflected_base line r.direction.1 r.direction.2
  rw [Prod.eta] at turn
  change moment z (reflected m r.direction)=_
  rw [turn,←moment_on_flight r.origin r.direction t]
  change moment z (r.direction.1,-r.direction.2)=2*level*r.direction.1-moment z r.direction
  unfold moment
  simp only [atLevel]
  ring

/-- Tilted reflections negate the angular moment about their common
apex. Transit between reflections preserves it. -/
theorem closed_tilted_transport {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)} {r a : Ray}
    (path : ClosedFollows ms w r a)
    (tilted : ∀ j∈w, ∃ p, side (ms j) p 0) :
    a.direction=w.foldl (fun v j => reflected (ms j) v) r.direction ∧
      moment a.origin a.direction=(-1:ℝ)^w.length*moment r.origin r.direction := by
  induction path with
  | nil => simp
  | @hit i t rest r stop first tail ih =>
    have tailTilted : ∀ j∈rest, ∃ p, side (ms j) p 0 :=
      fun j member => tilted j (List.mem_cons_of_mem _ member)
    obtain ⟨velocity,invariant⟩ := ih tailTilted
    obtain ⟨p,line⟩ := tilted i (by simp)
    let z := advance r.origin r.direction t
    have support : sideValue p z=0 := side_at_closed_point line first.1.2.1
    have newMoment : moment (afterHit r (ms i) t).origin (afterHit r (ms i) t).direction=
        -moment r.origin r.direction := by
      change moment z (reflected (ms i) r.direction)=_
      rw [moment_after_turn line support]
      change -moment (advance r.origin r.direction t) r.direction=_
      rw [moment_on_flight]
    refine ⟨velocity,?_⟩
    rw [invariant,newMoment,List.length_cons,pow_succ]
    ring

/-- A tilted itinerary with an actual horizontal contact fixes the
landing coordinate, reflected velocity and moment. No contact needs
to be in the interior of its segment. -/
theorem closed_horizontal_return {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {r a : Ray} {i : Fin n} {t level : ℝ}
    (path : ClosedFollows ms w r a) (tilted : ∀ j∈w, ∃ p, side (ms j) p 0)
    (cap : ClosedContact a (ms i) t) (line : base (ms i) level) :
    let v := w.foldl (fun v j => reflected (ms j) v) r.direction
    let J := (-1:ℝ)^w.length*moment r.origin r.direction
    let b := afterHit a (ms i) t
    v.2≠0 ∧ b.origin=((level*v.1-J)/v.2,level) ∧
      b.direction=(v.1,-v.2) ∧ moment b.origin b.direction=2*level*v.1-J := by
  obtain ⟨velocity,invariant⟩ := closed_tilted_transport path tilted
  have transverse : a.direction.2≠0 := by
    intro horizontal
    have flat : (ms i).tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
    apply cap.2.2
    simp [Mirror.sideRate,flat,horizontal]
  let z := advance a.origin a.direction t
  have atLevel : z.2=level := level_at_closed_point line cap.2.1
  have contactMoment : moment z a.direction=(-1:ℝ)^w.length*moment r.origin r.direction := by
    rw [show z=advance a.origin a.direction t from rfl,moment_on_flight,invariant]
  have x : z.1=(level*a.direction.1-(-1:ℝ)^w.length*moment r.origin r.direction)/a.direction.2 := by
    apply (eq_div_iff transverse).mpr
    change z.2*a.direction.1-z.1*a.direction.2=_ at contactMoment
    rw [atLevel] at contactMoment
    linarith only [contactMoment]
  have turned := reflected_base line a.direction.1 a.direction.2
  rw [Prod.eta] at turned
  have newMoment := closed_horizontal_moment line cap
  rw [invariant] at newMoment
  dsimp only
  rw [←velocity]
  exact ⟨transverse,Prod.ext x atLevel,turned,newMoment⟩

/-- A downward cap state stores the moment as its signed gap.
This identity also works for an upward departure with signed speed. -/
theorem cap_state_moment (s : CapState) (level : ℝ) (vertical : s.velocity.2≠0) :
    moment (s.ray level).origin (s.ray level).direction=s.gap := by
  have x := div_mul_cancel₀ (s.gap-level*s.velocity.1) vertical
  change level*s.velocity.1-((s.gap-level*s.velocity.1)/s.velocity.2)*(-s.velocity.2)=s.gap
  linarith only [x]

/-- The exact signed return state along any word of tilted mirrors
before the next horizontal hit. -/
noncomputable def tiltedCapTransfer {n : ℕ} (ms : Fin n → Mirror) (w : List (Fin n))
    (level : ℝ) (s : CapState) : CapState :=
  let v := w.foldl (fun v j => reflected (ms j) v) (s.velocity.1,-s.velocity.2)
  ⟨2*level*v.1-(-1:ℝ)^w.length*s.gap,v⟩

theorem tilted_cap_transfer_exact {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)}
    {s : CapState} {H K : ℝ} {a : Ray} {i : Fin n} {t : ℝ}
    (vertical : s.velocity.2≠0) (path : ClosedFollows ms w (s.ray H) a)
    (tilted : ∀ j∈w, ∃ p, side (ms j) p 0)
    (cap : ClosedContact a (ms i) t) (line : base (ms i) K) :
    let next := tiltedCapTransfer ms w K s
    next.velocity.2≠0 ∧ afterHit a (ms i) t=next.ray K := by
  have data := closed_horizontal_return path tilted cap line
  dsimp only at data
  rw [cap_state_moment s H vertical] at data
  let v := w.foldl (fun v j => reflected (ms j) v) (s.velocity.1,-s.velocity.2)
  let J := (-1:ℝ)^w.length*s.gap
  obtain ⟨speed,location,direction,_⟩ := data
  refine ⟨speed,?_⟩
  change afterHit a (ms i) t=⟨(((2*K*v.1-J)-K*v.1)/v.2,K),(v.1,-v.2)⟩
  rw [show 2*K*v.1-J-K*v.1=K*v.1-J by ring]
  let b := afterHit a (ms i) t
  have bParts : b=⟨b.origin,b.direction⟩ := by cases b; rfl
  calc
    b = ⟨b.origin,b.direction⟩ := bParts
    _ = _ := by rw [location,direction]; rfl

/-- An actual lower-to-far pair after a tilted path is a translation
in the moment coordinate. The slope after the two horizontal
reflections equals the slope immediately before the lower one. -/
theorem lower_far_transfer_after_tilts {n : ℕ} {ms : Fin n → Mirror}
    {w : List (Fin n)} {C D : Fin n} {H K : ℝ} {s : CapState} {a b : Ray}
    (levels : H<K) (near : base (ms C) H) (far : base (ms D) K)
    (vertical : s.velocity.2≠0)
    (path : ClosedFollows ms w (s.ray K) a) (tilted : ∀ j∈w, ∃ p, side (ms j) p 0)
    (pair : ClosedFollows ms [C,D] a b) :
    let v := w.foldl (fun v j => reflected (ms j) v) (s.velocity.1,-s.velocity.2)
    let next : CapState := ⟨2*(K-H)*v.1+(-1:ℝ)^w.length*s.gap,(v.1,-v.2)⟩
    0<next.velocity.2 ∧ b=next.ray K ∧ b.origin∈(ms D).closedSegment := by
  cases pair with
  | @hit _ t _ _ _ first rest =>
    cases rest with
    | @hit _ τ _ _ _ second tail =>
      cases tail
      let entry := tiltedCapTransfer ms w H s
      let v := w.foldl (fun v j => reflected (ms j) v) (s.velocity.1,-s.velocity.2)
      let J := (-1:ℝ)^w.length*s.gap
      have firstData := tilted_cap_transfer_exact vertical path tilted first.1 near
      obtain ⟨moving,atNear⟩ := firstData
      change afterHit a (ms C) t=entry.ray H at atNear
      have lastContact : ClosedContact (entry.ray H) (ms D) τ := atNear ▸ second.1
      obtain ⟨_,atFar⟩ := tilted_cap_transfer_exact (H:=H) moving
        (.nil (entry.ray H)) (by simp) lastContact far
      have level := level_at_closed_point far lastContact.2.1
      change H+τ*(-v.2)=K at level
      have rising : 0< -v.2 := by
        by_contra! down
        have drops := mul_nonpos_of_nonneg_of_nonpos lastContact.1.le down
        linarith only [drops,level,levels]
      have state : tiltedCapTransfer ms [] K entry=
          ⟨2*(K-H)*v.1+J,(v.1,-v.2)⟩ := by
        change (⟨2*K*v.1-1*(2*H*v.1-J),(v.1,-v.2)⟩ : CapState)=_
        congr 1
        ring
      refine ⟨rising,?_,second.1.2.1⟩
      rw [atNear,atFar,state]

/-- From between the horizontal levels, an upward ray that clears the
two tilts either hits the far mirror at its exact projected coordinate
or escapes. This applies both after the right tilt and after the lower
horizontal mirror. -/
theorem rising_switch_far_or_escape {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {p q H K : ℝ} {r : Ray}
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (above : H≤r.origin.2) (below : r.origin.2<K) (up : 0<r.direction.2)
    (missLeft : TiltMiss (ms P) p r) (missRight : TiltMiss (ms Q) q r) :
    let X := xAtHeight r K
    ((X,K)∈(ms D).closedSegment ∧ ClosedFollows ms [D] r
      ⟨(X,K),(r.direction.1,-r.direction.2)⟩) ∨ EscapesWithReflectingTips ms r := by
  let X := xAtHeight r K
  let t := horizontalTime K r
  have timePositive : 0<t := div_pos (sub_pos.mpr below) up
  have clearOthers (j : Fin n) (different : j≠D) (u : ℝ) :
      ¬ClosedContact r (ms j) u := by
    rcases complete j with rfl | rfl | rfl | same
    · exact (tilt_miss_iff left).mp missLeft u
    · exact (tilt_miss_iff right).mp missRight u
    · intro hit
      have level := level_at_closed_point near hit.2.1
      change r.origin.2+u*r.direction.2=H at level
      linarith only [level,above,mul_pos hit.1 up]
    · exact (different same).elim
  by_cases contact : (X,K)∈(ms D).closedSegment
  · obtain ⟨low,high⟩ := (ObtuseCornerReduction.horizontal_closed far X).mp contact
    have hit : ClosedContact r (ms D) t :=
      (horizontal_contact_exact far).mpr ⟨up.ne',rfl,timePositive,low,high⟩
    have first : ClosedFirst ms r D t := by
      refine ⟨hit,fun j u earlier candidate => ?_⟩
      by_cases same : j=D
      · subst j
        exact earlier.ne (closed_contact_time_unique candidate hit)
      · exact clearOthers j same u candidate
    have y : r.origin.2+t*r.direction.2=K := by
      dsimp only [t,horizontalTime]
      rw [div_mul_cancel₀ _ up.ne']
      ring
    have turn := reflected_base far r.direction.1 r.direction.2
    rw [Prod.eta] at turn
    have arrival : afterHit r (ms D) t=⟨(X,K),(r.direction.1,-r.direction.2)⟩ := by
      change (⟨(X,r.origin.2+t*r.direction.2),reflected (ms D) r.direction⟩ : Ray)=_
      rw [y,turn]
    exact .inl ⟨contact,.hit first (arrival.symm ▸ .nil _)⟩
  · refine .inr ⟨[],r,.nil _,fun zero => up.ne' (congrArg Prod.snd zero),?_⟩
    intro j u hit
    by_cases same : j=D
    · subst j
      obtain ⟨_,_,_,low,high⟩ := (horizontal_contact_exact far).mp hit
      exact contact ((ObtuseCornerReduction.horizontal_closed far X).mpr ⟨low,high⟩)
    · exact clearOthers j same u hit

/-- At a right tilt steeper than the diagonal in these coordinates,
an incoming down-and-right ray is reflected upward. -/
theorem right_tilt_sends_down_right_up {m : Mirror} {q u d : ℝ}
    (right : side m q 0) (steep : 1<q) (east : 0≤u) (down : 0<d) :
    0<(reflected m (u,-d)).2 := by
  rw [AcuteCapRates.reflection right]
  have scaled := AcuteCapRates.kick_eq q u (-d)
  have form : (1+q*q)*(AcuteCapRates.turn q u (-d)).2=(q*q-1)*d+2*q*u := by
    have product := congrArg (q*·) scaled
    dsimp [AcuteCapRates.turn]
    nlinarith only [product]
  have positive : 0<q*q-1 := by
    nlinarith only [mul_pos (sub_pos.mpr steep) (show 0<q+1 by linarith)]
  have rhs : 0<(q*q-1)*d+2*q*u :=
    add_pos_of_pos_of_nonneg (mul_pos positive down)
      (mul_nonneg (show 0≤2*q by linarith) east)
  rw [←form] at rhs
  exact pos_of_mul_pos_right rhs (AcuteCapRates.denom_pos q).le

/-- If an upper-left return starts at negative moment, then its next
positive-height right contact from inside the wedge approaches the
right tilt eastward. For a steep enough right tilt this forces the
reflection up. If the left tilt clears, the ray then reaches the far
mirror or escapes. -/
theorem upper_return_right_switch {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {p q H K t : ℝ} {s : CapState} (steep : 1<q) (positive : 0<H)
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (negativeGap : s.gap<0) (down : 0<(s.reflect p K).velocity.2)
    (inside : sideValue q ((s.reflect p K).ray K).origin<0)
    (first : ClosedFirst ms ((s.reflect p K).ray K) Q t)
    (high : H≤(afterHit ((s.reflect p K).ray K) (ms Q) t).origin.2)
    (miss : TiltMiss (ms P) p (afterHit ((s.reflect p K).ray K) (ms Q) t)) :
    let r := (s.reflect p K).ray K
    let a := afterHit r (ms Q) t
    let X := xAtHeight a K
    ((X,K)∈(ms D).closedSegment ∧ ClosedFollows ms [Q,D] r
      ⟨(X,K),(a.direction.1,-a.direction.2)⟩) ∨ EscapesWithReflectingTips ms r := by
  let state := s.reflect p K
  let r := state.ray K
  let a := afterHit r (ms Q) t
  have line := side_at_closed_point right first.1.2.1
  rw [sideValue_advance] at line
  have advanceRate : 0<t*sideValue q r.direction := by linarith only [line,inside]
  have rate : 0<sideValue q r.direction := pos_of_mul_pos_right advanceRate first.1.1.le
  have height : 0<a.origin.2 := positive.trans_le high
  have below : a.origin.2<K := by
    change K+t*(-state.velocity.2)<K
    linarith only [mul_pos first.1.1 down]
  have momentPositive : 0<state.gap := by
    rw [←cap_state_moment state K down.ne',←moment_on_flight r.origin r.direction t]
    exact (moment_on_support (side_at_closed_point right first.1.2.1)).symm ▸ mul_pos height rate
  have east : 0<state.velocity.1 := by
    by_contra! west
    have scale : 0≤2*K := by linarith only [height,below]
    have shift := mul_nonpos_of_nonneg_of_nonpos scale west
    change 0<s.gap+2*K*state.velocity.1 at momentPositive
    linarith only [momentPositive,negativeGap,shift]
  have up : 0<a.direction.2 :=
    right_tilt_sends_down_right_up right steep east.le down
  have clearsRight : TiltMiss (ms Q) q a := (tilt_miss_iff right).mpr
    (fun _ hit => ObtuseProjectionTrimming.no_contact_from_own_segment first.1.2.1 hit)
  rcases rising_switch_far_or_escape complete left right near far high below up miss clearsRight with
      ⟨land,following⟩ | escaped
  · exact .inl ⟨land,.hit first following⟩
  · exact .inr (ObtuseCapTipHandoff.prepend_closed_prefix (.hit first (.nil _)) escaped)

/-- A descending first hit on the lower horizontal mirror sends the
ray upward. If that leg clears both tilts, there is either escape or
a complete return to the far mirror with the exact translated state. -/
theorem lower_switch_far_or_escape {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {w : List (Fin n)} {p q H K t : ℝ} {s : CapState} {a : Ray}
    (levels : H<K) (vertical : s.velocity.2≠0)
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (path : ClosedFollows ms w (s.ray K) a) (tilted : ∀ j∈w, ∃ k, side (ms j) k 0)
    (down : a.direction.2<0) (hit : ClosedFirst ms a C t)
    (missLeft : TiltMiss (ms P) p (afterHit a (ms C) t))
    (missRight : TiltMiss (ms Q) q (afterHit a (ms C) t)) :
    let v := w.foldl (fun v j => reflected (ms j) v) (s.velocity.1,-s.velocity.2)
    let next : CapState := ⟨2*(K-H)*v.1+(-1:ℝ)^w.length*s.gap,(v.1,-v.2)⟩
    (0<next.velocity.2 ∧ ClosedFollows ms (w++[C,D]) (s.ray K) (next.ray K) ∧
      (next.ray K).origin∈(ms D).closedSegment) ∨ EscapesWithReflectingTips ms (s.ray K) := by
  let r := afterHit a (ms C) t
  have height : r.origin.2=H := level_at_closed_point near hit.1.2.1
  have up : 0<r.direction.2 := by
    change 0<(reflected (ms C) a.direction).2
    have turn := reflected_base near a.direction.1 a.direction.2
    rw [Prod.eta] at turn
    rw [turn]
    exact neg_pos.mpr down
  rcases rising_switch_far_or_escape complete left right near far height.ge
      (height.symm ▸ levels) up missLeft missRight with ⟨_,toward⟩ | escaped
  · have pair : ClosedFollows ms [C,D] a _ := .hit hit toward
    obtain ⟨speed,arrival,member⟩ := lower_far_transfer_after_tilts levels near far vertical path tilted pair
    exact .inl ⟨speed,arrival ▸ append_itinerary path pair,arrival ▸ member⟩
  · exact .inr (ObtuseCapTipHandoff.prepend_closed_prefix
      (append_itinerary path (.hit hit (.nil _))) escaped)

#print axioms closed_horizontal_moment
#print axioms closed_tilted_transport
#print axioms closed_horizontal_return
#print axioms cap_state_moment
#print axioms tilted_cap_transfer_exact
#print axioms lower_far_transfer_after_tilts
#print axioms rising_switch_far_or_escape
#print axioms right_tilt_sends_down_right_up
#print axioms upper_return_right_switch
#print axioms lower_switch_far_or_escape

end OMA.S_mo_286155.ObtuseClosedCapTransport
