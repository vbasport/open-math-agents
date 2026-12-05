import ObtuseAscendingFarBranch

namespace OMA.S_mo_286155.ObtuseGeneralHorizontalProbe

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorInteriorLeg MirrorTipConventions
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseHorizontalProbe
open AdaptiveApex ObtuseReflectingFanCapReturn ReflectingBranchCertificate ObtuseAscendingFarBranch

def horizontalSpeed (q : ℝ) : ℝ := q*q-1
def verticalSpeed (q : ℝ) : ℝ := 2*q

def eastLaunch (q x y : ℝ) : Ray := ⟨(x,y),(1+q*q,0)⟩

def afterRight (q y : ℝ) : Ray := ⟨(q*y,y),(horizontalSpeed q,verticalSpeed q)⟩

noncomputable def landingX (q y h : ℝ) : ℝ :=
  q*y+horizontalSpeed q*((h-y)/verticalSpeed q)

noncomputable def afterCap (q y h : ℝ) : Ray :=
  ⟨(landingX q y h,h),(horizontalSpeed q,-verticalSpeed q)⟩

noncomputable def rightReturnHeight (q y h : ℝ) : ℝ :=
  h-(1+q*q)*(h-y)/(3*q*q-1)

noncomputable def nearReturnX (q H y h : ℝ) : ℝ :=
  landingX q y h+horizontalSpeed q*((h-H)/verticalSpeed q)

private theorem after_right_reflection {m : Mirror} {q : ℝ} (line : side m q 0) :
    reflected m (1+q*q,0)=(horizontalSpeed q,verticalSpeed q) := by
  rw [AcuteCapRates.reflection line]
  have den := (AcuteCapRates.denom_pos q).ne'
  have kick : AcuteCapRates.kick q (1+q*q) 0=(-2:ℝ) := by
    apply mul_right_cancel₀ den
    rw [AcuteCapRates.kick_eq]
    ring
  simp only [AcuteCapRates.turn,kick]
  apply Prod.ext <;> dsimp [horizontalSpeed,verticalSpeed] <;> ring

private theorem east_first {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (point : (q*y,y)∈(ms 1).closedSegment) :
    ∃ t, ClosedFirst ms (eastLaunch q x y) 1 t ∧
      afterHit (eastLaunch q x y) (ms 1) t=afterRight q y := by
  have den := AcuteCapRates.denom_pos q
  let T := (q*y-x)/(1+q*q)
  have pos : 0<T := div_pos (sub_pos.mpr right) den
  have arrive : advance (eastLaunch q x y).origin (eastLaunch q x y).direction T=(q*y,y) := by
    apply Prod.ext
    · change x+T*(1+q*q)=q*y
      rw [div_mul_cancel₀ _ den.ne']
      ring
    · simp [advance,eastLaunch]
  have contact : ClosedContact (eastLaunch q x y) (ms 1) T := by
    refine ⟨pos,arrive.symm ▸ point,transverse_to_tilt geo.right ?_⟩
    simpa [eastLaunch,sideValue] using den.ne'
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro i t early hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point geo.left hit.2.1
      change x+t*(1+q*q)-(-k)*(y+t*0)=0 at on
      linarith only [on,left,mul_pos hit.1 den]
    · exact early.ne (closed_contact_time_unique hit contact)
    · have on := level_at_closed_point geo.near hit.2.1
      exact below.ne (by simpa [advance,eastLaunch] using on)
    · have on := level_at_closed_point geo.far hit.2.1
      exact (below.trans geo.heights).ne (by simpa [advance,eastLaunch] using on)
  · exact ray_eq arrive (after_right_reflection geo.right)

private theorem after_right_clears_sides {ms : Fin 4 → Mirror} {k q H K y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q) (yPos : 0<y) :
    (∀ t, ¬ClosedContact (afterRight q y) (ms 0) t) ∧
    (∀ t, ¬ClosedContact (afterRight q y) (ms 1) t) := by
  have leftRate : 0<sideValue (-k) (afterRight q y).direction := by
    dsimp [sideValue,afterRight,horizontalSpeed,verticalSpeed]
    nlinarith only [wide,sq_nonneg q]
  have rightRate : sideValue q (afterRight q y).direction<0 := by
    dsimp [sideValue,afterRight,horizontalSpeed,verticalSpeed]
    nlinarith only [sq_nonneg q]
  constructor
  · intro t hit
    have on := side_at_closed_point geo.left hit.2.1
    rw [sideValue_advance] at on
    have start : 0<sideValue (-k) (afterRight q y).origin := by
      change 0<q*y-(-k)*y
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans
        (mul_pos qPos yPos))
    exact (add_pos start (mul_pos hit.1 leftRate)).ne' on
  · intro t hit
    have on := side_at_closed_point geo.right hit.2.1
    rw [sideValue_advance,show sideValue q (afterRight q y).origin=0 by simp [sideValue,afterRight],
      zero_add] at on
    exact (mul_neg_of_pos_of_neg hit.1 rightRate).ne on

private theorem after_right_at_level {m : Mirror} {q y h t : ℝ}
    (qPos : 0<q) (line : base m h) (hit : ClosedContact (afterRight q y) m t) :
    (landingX q y h,h)∈m.closedSegment := by
  have on := level_at_closed_point line hit.2.1
  change y+t*verticalSpeed q=h at on
  have tEq : t=(h-y)/verticalSpeed q := by
    apply (eq_div_iff (show verticalSpeed q≠0 by unfold verticalSpeed; positivity)).mpr
    linarith only [on]
  have arrive : advance (afterRight q y).origin (afterRight q y).direction t=(landingX q y h,h) := by
    apply Prod.ext
    · change q*y+t*horizontalSpeed q=landingX q y h
      rw [tEq]
      unfold landingX
      ring
    · exact on
  exact arrive ▸ hit.2.1

private theorem after_right_first_cap {ms : Fin 4 → Mirror} {k q H K y h : ℝ} {i : Fin 4}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q) (yPos : 0<y)
    (below : y<h) (line : base (ms i) h) (point : (landingX q y h,h)∈(ms i).closedSegment)
    (earlierNear : i≠2 → (landingX q y H,H)∉(ms 2).closedSegment)
    (height : h=H ∨ h=K) :
    ∃ t, ClosedFirst ms (afterRight q y) i t ∧
      afterHit (afterRight q y) (ms i) t=afterCap q y h := by
  have speed : 0<verticalSpeed q := by unfold verticalSpeed; positivity
  let T := (h-y)/verticalSpeed q
  have pos : 0<T := div_pos (sub_pos.mpr below) speed
  have arrive : advance (afterRight q y).origin (afterRight q y).direction T=(landingX q y h,h) := by
    apply Prod.ext
    · change q*y+T*horizontalSpeed q=landingX q y h
      unfold landingX T
      ring
    · change y+T*verticalSpeed q=h
      rw [div_mul_cancel₀ _ speed.ne']
      ring
  have contact : ClosedContact (afterRight q y) (ms i) T :=
    ⟨pos,arrive.symm ▸ point,transverse_to_horizontal line speed.ne'⟩
  have clear := after_right_clears_sides geo kPos qPos wide yPos
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro j t early hit
    rcases index_values j with rfl | rfl | rfl | rfl
    · exact clear.1 t hit
    · exact clear.2 t hit
    · by_cases same : i=2
      · subst i
        exact early.ne (closed_contact_time_unique hit contact)
      · exact earlierNear same (after_right_at_level qPos geo.near hit)
    · have on := level_at_closed_point geo.far hit.2.1
      change y+t*verticalSpeed q=K at on
      have before := mul_lt_mul_of_pos_right early speed
      have Tprod : T*verticalSpeed q=h-y := div_mul_cancel₀ _ speed.ne'
      have hLe : h≤K := height.elim (fun h => h ▸ geo.heights.le) (fun h => h.le)
      linarith only [on,before,Tprod,hLe]
  · exact ray_eq arrive (reflected_base line (horizontalSpeed q) (verticalSpeed q))

/-- For every obtuse angle, a trapped horizontal launch must first
reflect on the right tilt and then meet one of the two parallel mirrors. -/
theorem horizontal_probe_forces_cap {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (trap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ClosedFollows ms [1] (eastLaunch q x y) (afterRight q y) ∧
      ((landingX q y H,H)∈(ms 2).closedSegment ∨ (landingX q y K,K)∈(ms 3).closedSegment) := by
  have nearRight := right_source_to_near_span_of_no_escape geo (neg_lt_zero.mpr kPos) qPos
    yPos below left right le_rfl below.le trap
  obtain ⟨t,first,bounce⟩ := east_first geo below left right nearRight
  refine ⟨.hit first (by rw [bounce]; exact .nil _),?_⟩
  by_contra missing
  apply trap
  have den := AcuteCapRates.denom_pos q
  refine ⟨(1+q*q,0),fun stopped => den.ne' (congrArg Prod.fst stopped),
    reflect_and_escape first ?_⟩
  change EscapesWithReflectingTips ms (afterHit (eastLaunch q x y) (ms 1) t)
  rw [bounce]
  have speed : 0<verticalSpeed q := by unfold verticalSpeed; positivity
  apply escape_if_every_first_continuation_escapes
    (fun stopped => speed.ne' (congrArg Prod.snd stopped))
  intro i u hit
  have clear := after_right_clears_sides geo kPos qPos wide yPos
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact (clear.1 u hit.1).elim
  · exact (clear.2 u hit.1).elim
  · exact (missing (.inl (after_right_at_level qPos geo.near hit.1))).elim
  · exact (missing (.inr (after_right_at_level qPos geo.far hit.1))).elim

#print axioms horizontal_probe_forces_cap

private theorem cap_landing_pos {q y h : ℝ} (qLarge : 1≤q) (positive : 0<y) (above : y<h) :
    0<landingX q y h := by
  have qPos : 0<q := zero_lt_one.trans_le qLarge
  have xNonneg : 0≤horizontalSpeed q := by
    dsimp [horizontalSpeed]
    nlinarith only [qLarge,mul_nonneg (sub_nonneg.mpr qLarge) (add_nonneg qPos.le zero_le_one)]
  exact add_pos_of_pos_of_nonneg (mul_pos qPos positive)
    (mul_nonneg xNonneg (div_nonneg (sub_nonneg.mpr above.le) (by unfold verticalSpeed; positivity)))

private theorem after_cap_left_hit_escapes {ms : Fin 4 → Mirror} {k q H K y h t : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q) (ordered : k≤q)
    (Hpos : 0<H) (yPos : 0<y) (above : y<h)
    (hit : ClosedContact (afterCap q y h) (ms 0) t) :
    EscapesWithReflectingTips ms (afterHit (afterCap q y h) (ms 0) t) := by
  let r := afterCap q y h
  let a := afterHit r (ms 0) t
  let X := horizontalSpeed q
  let B := verticalSpeed q
  let j := AcuteCapRates.kick (-k) X (-B)
  have qPos : 0<q := zero_lt_one.trans_le qLarge
  have hPos := yPos.trans above
  have Xnonneg : 0≤X := by
    dsimp [X,horizontalSpeed]
    nlinarith only [qLarge,mul_nonneg (sub_nonneg.mpr qLarge) (add_nonneg qPos.le zero_le_one)]
  have startX := cap_landing_pos qLarge yPos above
  have xPos : 0<a.origin.1 := add_pos_of_pos_of_nonneg startX (mul_nonneg hit.1.le Xnonneg)
  have onLeft : sideValue (-k) a.origin=0 := side_at_closed_point geo.left hit.2.1
  have yNeg : a.origin.2<0 := by
    by_contra! positive
    have check := mul_nonneg kPos.le positive
    change a.origin.1-(-k)*a.origin.2=0 at onLeft
    nlinarith only [onLeft,xPos,check]
  have incoming : sideValue (-k) r.direction<0 := by
    have start : 0<sideValue (-k) r.origin :=
      sub_pos.mpr ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) hPos).trans startX)
    have atWall := onLeft
    change sideValue (-k) (advance r.origin r.direction t)=0 at atWall
    rw [sideValue_advance] at atWall
    by_contra! bad
    exact (add_pos_of_pos_of_nonneg start (mul_nonneg hit.1.le bad)).ne' atWall
  have jPos : 0<j := by
    change X-(-k)*(-B)<0 at incoming
    apply div_pos _ (AcuteCapRates.denom_pos (-k))
    linarith only [incoming]
  have jLaw : j*(1+k*k)=2*(k*B-X) := by
    have h := AcuteCapRates.kick_eq (-k) X (-B)
    change j*(1+(-k)*(-k))=2*((-k)*(-B)-X) at h
    simpa only [neg_mul_neg] using h
  have velocity : a.direction=(X+j,-B+k*j) := by
    change reflected (ms 0) (X,-B)=_
    rw [AcuteCapRates.reflection geo.left]
    apply Prod.ext
    · rfl
    · dsimp [AcuteCapRates.turn,j]
      ring
  have vx : 0<a.direction.1 := by
    rw [velocity]
    exact add_pos_of_nonneg_of_pos Xnonneg jPos
  have leftRate : 0<sideValue (-k) a.direction := by
    change X-(-k)*(-B)<0 at incoming
    rw [velocity]
    change 0<X+j-(-k)*(-B+k*j)
    linarith only [jLaw,incoming]
  have outsideRight : 0≤sideValue q a.origin := by
    change 0≤a.origin.1-q*a.origin.2
    linarith only [xPos,mul_neg_of_pos_of_neg qPos yNeg]
  by_cases rises : 0<a.direction.2
  · have rate : sideValue q a.direction*(1+k*k)=(1+2*q*k-k*k)*(1+q*q) := by
      rw [velocity]
      change (X+j-q*(-B+k*j))*(1+k*k)=(1+2*q*k-k*k)*(1+q*q)
      calc
        (X+j-q*(-B+k*j))*(1+k*k) =
            (X+q*B)*(1+k*k)+(1-q*k)*(j*(1+k*k)) := by ring
        _ = (1+2*q*k-k*k)*(1+q*q) := by
          rw [jLaw]
          dsimp [X,B,horizontalSpeed,verticalSpeed]
          ring
    have dominance : q*a.direction.2≤a.direction.1 := by
      have term := mul_le_mul_of_nonneg_right ordered kPos.le
      have product := mul_pos qPos kPos
      have bound : 0≤1+2*q*k-k*k := by linarith only [term,product]
      have scaled : 0≤sideValue q a.direction*(1+k*k) :=
        rate.symm ▸ mul_nonneg bound (AcuteCapRates.denom_pos q).le
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (AcuteCapRates.denom_pos k)).mp scaled)
    exact ReflectingApexDrift.escape_from_state_weak geo (neg_lt_zero.mpr kPos) qPos Hpos
      vx rises dominance (r := a) ⟨xPos.le,onLeft.ge,outsideRight,Or.inr (Or.inr ⟨onLeft,yNeg.le⟩),
        le_rfl,(abs_of_pos rises).le⟩
  · refine ⟨[],a,.nil _,fun stops => vx.ne' (congrArg Prod.fst stops),?_⟩
    intro i s contact
    have down := le_of_not_gt rises
    have belowApex : (advance a.origin a.direction s).2<0 := by
      change a.origin.2+s*a.direction.2<0
      linarith only [yNeg,mul_nonpos_of_nonneg_of_nonpos contact.1.le down]
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point geo.left contact.2.1
      rw [sideValue_advance,onLeft,zero_add] at on
      exact (mul_pos contact.1 leftRate).ne' on
    · have on := side_at_closed_point geo.right contact.2.1
      change (advance a.origin a.direction s).1-q*(advance a.origin a.direction s).2=0 at on
      have rightward : 0<(advance a.origin a.direction s).1 :=
        add_pos xPos (mul_pos contact.1 vx)
      linarith only [on,rightward,mul_neg_of_pos_of_neg qPos belowApex]
    · exact (belowApex.trans Hpos).ne (level_at_closed_point geo.near contact.2.1)
    · exact ((belowApex.trans Hpos).trans geo.heights).ne
        (level_at_closed_point geo.far contact.2.1)

private theorem cap_return_hits_right_at_height {m : Mirror} {q y h t : ℝ}
    (qLarge : 1≤q) (line : side m q 0) (hit : ClosedContact (afterCap q y h) m t) :
    (q*rightReturnHeight q y h,rightReturnHeight q y h)∈m.closedSegment := by
  have qPos : 0<q := zero_lt_one.trans_le qLarge
  have Bpos : 0<verticalSpeed q := by unfold verticalSpeed; positivity
  have den : 0<3*q*q-1 := by
    nlinarith only [qLarge,mul_nonneg (sub_nonneg.mpr qLarge) (add_nonneg qPos.le zero_le_one)]
  have on := side_at_closed_point line hit.2.1
  change landingX q y h+t*horizontalSpeed q-q*(h+t*(-verticalSpeed q))=0 at on
  have prod : t*(3*q*q-1)=q*h-landingX q y h := by
    dsimp [horizontalSpeed,verticalSpeed] at on
    linarith only [on]
  have disperse : (q*h-landingX q y h)*verticalSpeed q=(1+q*q)*(h-y) := by
    unfold landingX
    calc
      (q*h-(q*y+horizontalSpeed q*((h-y)/verticalSpeed q)))*verticalSpeed q =
          q*(h-y)*verticalSpeed q-horizontalSpeed q*(((h-y)/verticalSpeed q)*verticalSpeed q) := by ring
      _ = _ := by
        rw [div_mul_cancel₀ _ Bpos.ne']
        unfold horizontalSpeed verticalSpeed
        ring
  have drop : t*verticalSpeed q=(1+q*q)*(h-y)/(3*q*q-1) := by
    apply (eq_div_iff den.ne').mpr
    calc
      (t*verticalSpeed q)*(3*q*q-1)=(t*(3*q*q-1))*verticalSpeed q := by ring
      _ = _ := by rw [prod,disperse]
  have arrival : advance (afterCap q y h).origin (afterCap q y h).direction t=
      (q*rightReturnHeight q y h,rightReturnHeight q y h) := by
    have level : h+t*(-verticalSpeed q)=rightReturnHeight q y h := by
      unfold rightReturnHeight
      linarith only [drop]
    apply Prod.ext
    · change landingX q y h+t*horizontalSpeed q=q*rightReturnHeight q y h
      rw [←level]
      linarith only [on]
    · exact level
  exact arrival ▸ hit.2.1

private theorem cap_return_hits_near_at_x {m : Mirror} {q H y h t : ℝ}
    (qPos : 0<q) (line : base m H) (hit : ClosedContact (afterCap q y h) m t) :
    (nearReturnX q H y h,H)∈m.closedSegment := by
  have Bpos : 0<verticalSpeed q := by unfold verticalSpeed; positivity
  have on := level_at_closed_point line hit.2.1
  change h+t*(-verticalSpeed q)=H at on
  have tEq : t=(h-H)/verticalSpeed q := by
    apply (eq_div_iff Bpos.ne').mpr
    linarith only [on]
  have arrival : advance (afterCap q y h).origin (afterCap q y h).direction t=(nearReturnX q H y h,H) := by
    apply Prod.ext
    · change landingX q y h+t*horizontalSpeed q=nearReturnX q H y h
      rw [tEq]
      unfold nearReturnX
      ring
    · exact on
  exact arrival ▸ hit.2.1

private theorem cap_return_forces_right_or_near {ms : Fin 4 → Mirror} {k q H K y h : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q) (ordered : k≤q)
    (yPos : 0<y) (below : y<H) (above : y<h) (height : h=H ∨ h=K)
    (trap : ¬EscapesWithReflectingTips ms (afterCap q y h)) :
    (q*rightReturnHeight q y h,rightReturnHeight q y h)∈(ms 1).closedSegment ∨
      (h=K ∧ (nearReturnX q H y h,H)∈(ms 2).closedSegment) := by
  have qPos : 0<q := zero_lt_one.trans_le qLarge
  have Bpos : 0<verticalSpeed q := by unfold verticalSpeed; positivity
  by_contra missing
  apply trap
  apply escape_if_every_first_continuation_escapes
    (fun stopped => (neg_ne_zero.mpr Bpos.ne') (congrArg Prod.snd stopped))
  intro i t hit
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact after_cap_left_hit_escapes geo kPos qLarge ordered (yPos.trans below) yPos above hit.1
  · exact (missing (.inl (cap_return_hits_right_at_height qLarge geo.right hit.1))).elim
  · have atNear := level_at_closed_point geo.near hit.1.2.1
    change h+t*(-verticalSpeed q)=H at atNear
    have drop := mul_neg_of_pos_of_neg hit.1.1 (neg_neg_of_pos Bpos)
    have hFar : h=K := height.resolve_left (by
      intro hNear
      linarith only [hNear,drop,atNear])
    exact (missing (.inr ⟨hFar,cap_return_hits_near_at_x qPos geo.near hit.1⟩)).elim
  · have atFar := level_at_closed_point geo.far hit.1.2.1
    change h+t*(-verticalSpeed q)=K at atFar
    have drop := mul_neg_of_pos_of_neg hit.1.1 (neg_neg_of_pos Bpos)
    have hLe : h≤K := height.elim (fun hNear => hNear ▸ geo.heights.le) (fun hFar => hFar.le)
    exact (not_lt_of_ge hLe (by linarith only [atFar,drop])).elim

/-- Orient the layout with the larger absolute tilt on the right.
In a trap, an eastward launch must follow either right–near or
right–far. The next eligible nonescaping contact is on the right
tilt, or on the near mirror after the far rebound. -/
theorem horizontal_probe_forces_return {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q) (ordered : k≤q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (trap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ((landingX q y H,H)∈(ms 2).closedSegment ∧
      ClosedFollows ms [1,2] (eastLaunch q x y) (afterCap q y H) ∧
        (q*rightReturnHeight q y H,rightReturnHeight q y H)∈(ms 1).closedSegment) ∨
    (ClosedFollows ms [1,3] (eastLaunch q x y) (afterCap q y K) ∧
      ((q*rightReturnHeight q y K,rightReturnHeight q y K)∈(ms 1).closedSegment ∨
        (nearReturnX q H y K,H)∈(ms 2).closedSegment)) := by
  have qPos : 0<q := zero_lt_one.trans_le qLarge
  have point := right_source_to_near_span_of_no_escape geo (neg_lt_zero.mpr kPos) qPos
    yPos below left right le_rfl below.le trap
  obtain ⟨t,first,bounce⟩ := east_first geo below left right point
  have cap := (horizontal_probe_forces_cap geo kPos qPos wide yPos below left right trap).2
  have onCap {i : Fin 4} {h : ℝ} (above : y<h) (line : base (ms i) h)
      (point : (landingX q y h,h)∈(ms i).closedSegment)
      (clear : i≠2 → (landingX q y H,H)∉(ms 2).closedSegment) (level : h=H ∨ h=K) :
      ClosedFollows ms [1,i] (eastLaunch q x y) (afterCap q y h) ∧
        ((q*rightReturnHeight q y h,rightReturnHeight q y h)∈(ms 1).closedSegment ∨
          (h=K ∧ (nearReturnX q H y h,H)∈(ms 2).closedSegment)) := by
    obtain ⟨u,second,capBounce⟩ := after_right_first_cap geo kPos qPos wide yPos above line point clear level
    refine ⟨.hit first (by rw [bounce]; exact .hit second (by rw [capBounce]; exact .nil _)),?_⟩
    apply cap_return_forces_right_or_near geo kPos qLarge ordered yPos below above level
    intro leaves
    apply trap
    have den := AcuteCapRates.denom_pos q
    refine ⟨(1+q*q,0),fun zero => den.ne' (congrArg Prod.fst zero),reflect_and_escape first ?_⟩
    change EscapesWithReflectingTips ms (afterHit (eastLaunch q x y) (ms 1) t)
    rw [bounce]
    apply reflect_and_escape second
    rwa [capBounce]
  by_cases near : (landingX q y H,H)∈(ms 2).closedSegment
  · obtain ⟨path,force⟩ := onCap below geo.near near (fun different => (different rfl).elim) (.inl rfl)
    exact .inl ⟨near,path,force.resolve_right (fun nearAgain => geo.heights.ne nearAgain.1)⟩
  · obtain ⟨path,force⟩ := onCap (below.trans geo.heights) geo.far (cap.resolve_left near)
      (fun _ => near) (.inr rfl)
    exact .inr ⟨path,force.imp id And.right⟩

/-- The angle hypotheses for the return criterion can always be met
by orienting the larger absolute tilt to the right. -/
theorem larger_tilt_orientation {k q : ℝ} (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q) :
    (1≤q ∧ k≤q) ∨ (1≤k ∧ q≤k) := by
  by_cases ordered : k≤q
  · refine .inl ⟨?_,ordered⟩
    by_contra! small
    have bound := mul_lt_mul_of_pos_left small qPos
    have product := mul_le_mul_of_nonneg_right ordered qPos.le
    linarith only [wide,small,bound,product]
  · have other := (lt_of_not_ge ordered).le
    refine .inr ⟨?_,other⟩
    by_contra! small
    have bound := mul_lt_mul_of_pos_left small kPos
    have product := mul_le_mul_of_nonneg_left other kPos.le
    linarith only [wide,small,bound,product]

#print axioms horizontal_probe_forces_return
#print axioms larger_tilt_orientation

private theorem near_return_past_corner {q H y K : ℝ} (qLarge : 1≤q)
    (high : H<rightReturnHeight q y K) : q*H<nearReturnX q H y K := by
  have qPos : 0<q := zero_lt_one.trans_le qLarge
  have Bpos : 0<verticalSpeed q := by unfold verticalSpeed; positivity
  have den : 0<3*q*q-1 := by
    nlinarith only [qLarge,mul_nonneg (sub_nonneg.mpr qLarge) (add_nonneg qPos.le zero_le_one)]
  let A := horizontalSpeed q
  let B := verticalSpeed q
  let D := 3*q*q-1
  let N := (1+q*q)*(K-y)
  have identity : B*(nearReturnX q H y K-q*H)=D*(rightReturnHeight q y K-H) := by
    change B*(q*y+A*((K-y)/B)+A*((K-H)/B)-q*H)=D*(K-N/D-H)
    calc
      _ = B*(q*y-q*H)+A*(((K-y)/B)*B)+A*(((K-H)/B)*B) := by ring
      _ = D*(K-H)-N := by
        rw [div_mul_cancel₀ _ Bpos.ne',div_mul_cancel₀ _ Bpos.ne']
        dsimp [A,B,D,N,horizontalSpeed,verticalSpeed]
        ring
      _ = _ := by
        have product : D*(N/D)=N := by rw [mul_comm,div_mul_cancel₀ _ den.ne']
        linarith only [product]
  have scaled : 0<B*(nearReturnX q H y K-q*H) := by
    rw [identity]
    exact mul_pos den (sub_pos.mpr high)
  exact sub_pos.mp ((mul_pos_iff_of_pos_left Bpos).mp scaled)

/-- If the horizontal probe misses the near mirror on its way up,
and its later right-tilt crossing is above the near mirror and beyond
the tilted segment, the layout admits escape. -/
theorem escape_of_short_right_after_far {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q) (ordered : k≤q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearMiss : (landingX q y H,H)∉(ms 2).closedSegment)
    (farHigh : H<rightReturnHeight q y K)
    (rightShort : max (ms 1).startPoint.2 (ms 1).endPoint.2<rightReturnHeight q y K) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trap
  have falls := horizontal_probe_forces_return geo kPos qLarge ordered wide yPos below left right trap
  obtain ⟨_,rightOrNear⟩ := falls.resolve_left (fun near => nearMiss near.1)
  · rcases rightOrNear with hitRight | hitNear
    · exact rightShort.not_ge (ObtuseApexEscapeFan.height_range hitRight).2
    · have qPos : 0<q := zero_lt_one.trans_le qLarge
      have nearBound := ObtuseApexDeparture.near_right_extent_of_no_fan geo kPos qPos wide
        yPos below left right disjoint (no_fan_of_no_escape trap)
      have hitBound := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp hitNear).2
      exact (near_return_past_corner qLarge farHigh).not_ge (hitBound.trans nearBound.le)

#print axioms escape_of_short_right_after_far

noncomputable def secondRightX (q : ℝ) : ℝ :=
  (q^4-6*q*q+1)/(1+q*q)

noncomputable def secondRightY (q : ℝ) : ℝ :=
  4*q*(q*q-1)/(1+q*q)

noncomputable def afterRightReturn (q y K : ℝ) : Ray :=
  ⟨(q*rightReturnHeight q y K,rightReturnHeight q y K),(secondRightX q,secondRightY q)⟩

noncomputable def secondFarLandingX (q y K : ℝ) : ℝ :=
  q*K-(1+q*q)*(K-y)/secondRightY q

private theorem second_right_rises {q : ℝ} (steep : 1<q) : 0<secondRightY q := by
  have qPos := zero_lt_one.trans steep
  have qSq : 0<q*q-1 := by
    nlinarith only [mul_pos (sub_pos.mpr steep) (add_pos qPos zero_lt_one)]
  exact div_pos (mul_pos (mul_pos (by norm_num) qPos) qSq) (AcuteCapRates.denom_pos q)

private theorem second_right_rate (q : ℝ) : sideValue q (secondRightX q,secondRightY q)=-(3*q*q-1) := by
  have den := (AcuteCapRates.denom_pos q).ne'
  dsimp [sideValue,secondRightX,secondRightY]
  field_simp
  ring

private theorem far_right_reflection {m : Mirror} {q : ℝ} (line : side m q 0) :
    reflected m (horizontalSpeed q,-verticalSpeed q)=(secondRightX q,secondRightY q) := by
  have den := (AcuteCapRates.denom_pos q).ne'
  rw [AcuteCapRates.reflection line]
  apply Prod.ext <;> dsimp [AcuteCapRates.turn,AcuteCapRates.kick,horizontalSpeed,verticalSpeed,
    secondRightX,secondRightY] <;> field_simp <;> ring

private theorem far_return_first_right {ms : Fin 4 → Mirror} {k q H K y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q)
    (yPos : 0<y) (below : y<H) (returnHigh : H<rightReturnHeight q y K)
    (present : (q*rightReturnHeight q y K,rightReturnHeight q y K)∈(ms 1).closedSegment) :
    ∃ t, ClosedFirst ms (afterCap q y K) 1 t ∧
      afterHit (afterCap q y K) (ms 1) t=afterRightReturn q y K := by
  let A := horizontalSpeed q
  let B := verticalSpeed q
  let D := 3*q*q-1
  let N := (1+q*q)*(K-y)
  let z := rightReturnHeight q y K
  have qPos : 0<q := zero_lt_one.trans_le qLarge
  have Bpos : 0<B := by unfold B verticalSpeed; positivity
  have Dpos : 0<D := by
    dsimp [D]
    nlinarith only [mul_nonneg (sub_nonneg.mpr qLarge) (add_nonneg qPos.le zero_le_one)]
  have yFar := below.trans geo.heights
  have Npos : 0<N := mul_pos (AcuteCapRates.denom_pos q) (sub_pos.mpr yFar)
  have Apos : 0≤A := by
    dsimp [A,horizontalSpeed]
    nlinarith only [mul_nonneg (sub_nonneg.mpr qLarge) (add_nonneg qPos.le zero_le_one)]
  let T := N/(B*D)
  have Tpos : 0<T := div_pos Npos (mul_pos Bpos Dpos)
  have land := cap_landing_pos qLarge yPos yFar
  have drop : T*B=N/D := by
    dsimp only [T]
    field_simp [Bpos.ne',Dpos.ne']
  have atZ : K+T*(-B)=z := by
    change K+T*(-B)=K-N/D
    linarith only [drop]
  have split : A+q*B=D := by dsimp [A,B,D,horizontalSpeed,verticalSpeed]; ring
  have gap : (q*K-landingX q y K)*B=N := by
    unfold landingX
    change (q*K-(q*y+A*((K-y)/B)))*B=N
    calc
      _ = q*(K-y)*B-A*(((K-y)/B)*B) := by ring
      _ = _ := by
        rw [div_mul_cancel₀ _ Bpos.ne']
        dsimp [N,A,B,horizontalSpeed,verticalSpeed]
        ring
  have reachesSide : landingX q y K+T*A=q*(K+T*(-B)) := by
    apply mul_right_cancel₀ Bpos.ne'
    calc
      (landingX q y K+T*A)*B =
        q*(K+T*(-B))*B + (T*B)*(A+q*B) - (q*K-landingX q y K)*B := by ring
      _ = _ := by
        rw [drop,split,gap,div_mul_cancel₀ _ Dpos.ne']
        ring
  have arrive : advance (afterCap q y K).origin (afterCap q y K).direction T=(q*z,z) := by
    apply Prod.ext
    · change landingX q y K+T*A=q*z
      rw [reachesSide,atZ]
    · exact atZ
  have touch : ClosedContact (afterCap q y K) (ms 1) T := by
    refine ⟨Tpos,arrive.symm ▸ present,transverse_to_tilt geo.right ?_⟩
    change A-q*(-B)≠0
    linarith only [split,Dpos]
  refine ⟨T,⟨touch,?_⟩,?_⟩
  · intro i t earlier hit
    have yHigh : H<K+t*(-B) := by
      have less := mul_lt_mul_of_pos_right earlier Bpos
      linarith only [less,atZ,returnHigh]
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point geo.left hit.2.1
      change landingX q y K+t*A-(-k)*(K+t*(-B))=0 at on
      have pos : 0<K+t*(-B) := (yPos.trans below).trans yHigh
      linarith only [on,land,mul_nonneg hit.1.le Apos,mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) pos]
    · exact earlier.ne (closed_contact_time_unique hit touch)
    · have on := level_at_closed_point geo.near hit.2.1
      exact yHigh.ne' on
    · have on := level_at_closed_point geo.far hit.2.1
      change K+t*(-B)=K at on
      linarith only [on,mul_neg_of_pos_of_neg hit.1 (neg_neg_of_pos Bpos)]
  · exact ray_eq arrive (far_right_reflection geo.right)

private theorem second_far_projection {q y K : ℝ} (steep : 1<q) :
    ∃ t, advance (afterRightReturn q y K).origin (afterRightReturn q y K).direction t=
      (secondFarLandingX q y K,K) := by
  have qPos := zero_lt_one.trans steep
  have den : 0<3*q*q-1 := by
    nlinarith only [mul_pos (sub_pos.mpr steep) (add_pos qPos zero_lt_one)]
  have Bpos := second_right_rises steep
  let R := rightReturnHeight q y K
  let D := 3*q*q-1
  let N := (1+q*q)*(K-y)
  let T := (K-R)/secondRightY q
  have product : T*secondRightY q=K-R := div_mul_cancel₀ _ Bpos.ne'
  have span : K-R=N/D := by
    change K-(K-N/D)=N/D
    ring
  have rate := second_right_rate q
  change secondRightX q-q*secondRightY q= -D at rate
  have rest : T*D=N/secondRightY q := by
    apply (eq_div_iff Bpos.ne').mpr
    calc
      (T*D)*secondRightY q=(T*secondRightY q)*D := by ring
      _ = N := by rw [product,span,div_mul_cancel₀ _ den.ne']
  refine ⟨T,?_⟩
  apply Prod.ext
  · change q*R+T*secondRightX q=q*K-N/secondRightY q
    have factor := congrArg (fun a : ℝ => T*a) rate
    have productQ := congrArg (fun a : ℝ => q*a) product
    linarith only [factor,productQ,rest]
  · change R+T*secondRightY q=K
    linarith only [product]

private theorem escape_after_closed_path {n : ℕ} {ms : Fin n → Mirror} {r a : Ray} {word : List (Fin n)}
    (path : ClosedFollows ms word r a) (tail : EscapesWithReflectingTips ms a) :
    EscapesWithReflectingTips ms r := by
  induction path with
  | nil => exact tail
  | hit first _ ih => exact reflect_and_escape first (ih tail)

private theorem append_closed_paths {n : ℕ} {ms : Fin n → Mirror}
    {r a b : Ray} {p q : List (Fin n)}
    (prefixPath : ClosedFollows ms p r a) (tail : ClosedFollows ms q a b) :
    ClosedFollows ms (p++q) r b := by
  induction prefixPath with
  | nil => exact tail
  | hit first _ ih => exact .hit first (ih tail)

private theorem path_to_far_right_return {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (steep : 1<q) (ordered : k≤q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearMiss : (landingX q y H,H)∉(ms 2).closedSegment) (returnHigh : H<rightReturnHeight q y K)
    (trap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ClosedFollows ms [1,3,1] (eastLaunch q x y) (afterRightReturn q y K) := by
  have qPos := zero_lt_one.trans steep
  have next := horizontal_probe_forces_return geo kPos steep.le ordered wide yPos below left right trap
  obtain ⟨path,returned⟩ := next.resolve_left (fun near => nearMiss near.1)
  have nearBound := ObtuseApexDeparture.near_right_extent_of_no_fan geo kPos qPos wide
    yPos below left right disjoint (no_fan_of_no_escape trap)
  have rightPoint := returned.resolve_right (fun near =>
    (near_return_past_corner steep.le returnHigh).not_ge
      (((ObtuseCornerReduction.horizontal_closed geo.near _).mp near).2.trans nearBound.le))
  obtain ⟨_,first,bounce⟩ := far_return_first_right geo kPos steep.le yPos below returnHigh rightPoint
  exact append_closed_paths path (.hit first (by rw [bounce]; exact .nil _))

noncomputable def afterSecondFar (q y K : ℝ) : Ray :=
  ⟨(secondFarLandingX q y K,K),(secondRightX q,-secondRightY q)⟩

/-- The signed separation between the two far landing positions. -/
theorem far_landing_separation {q y K : ℝ} (steep : 1<q) :
    landingX q y K-secondFarLandingX q y K=
      (1+q*q)*(3-q*q)*(K-y)/(4*q*(q*q-1)) := by
  have qPos := zero_lt_one.trans steep
  have sqPos : 0<q*q-1 := by
    nlinarith only [mul_pos (sub_pos.mpr steep) (add_pos qPos zero_lt_one)]
  let A := q*q-1
  let B := 2*q
  let D := 4*q*A
  let N := 1+q*q
  have Bpos : 0<B := by dsimp [B]; positivity
  have Dpos : 0<D := mul_pos (mul_pos (by norm_num) qPos) sqPos
  have Npos : 0<N := AcuteCapRates.denom_pos q
  change q*y+A*((K-y)/B)-(q*K-N*(K-y)/(D/N))=N*(3-q*q)*(K-y)/D
  field_simp [Bpos.ne',Dpos.ne',Npos.ne']
  dsimp [A,B,D,N]
  ring

#print axioms far_landing_separation


noncomputable def secondFarViaLeftX (k q y K : ℝ) : ℝ :=
  horizontalProjection (projectedLeftRebound k (afterRightReturn q y K)) K

noncomputable def afterSecondFarViaLeft (k q y K : ℝ) : Ray :=
  afterProjectedHorizontal (projectedLeftRebound k (afterRightReturn q y K)) K

/-- With the larger tilt on the right, a trapped horizontal probe in
the specified far branch reaches a second far landing. It gets there
either directly after the right return or after one opposing left
reflection. Both possible landing positions depend only on the
supporting lines and the source height. -/
theorem far_probe_forces_direct_or_left_second_landing {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q) (ordered : k≤q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearMiss : (landingX q y H,H)∉(ms 2).closedSegment)
    (returnHigh : H<rightReturnHeight q y K)
    (trap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (landingX q y K,K)∈(ms 3).closedSegment ∧
      (((secondFarLandingX q y K,K)∈(ms 3).closedSegment ∧
          ClosedFollows ms [1,3,1,3] (eastLaunch q x y) (afterSecondFar q y K)) ∨
        (secondFarLandingX q y K<(-k)*K ∧ (secondFarViaLeftX k q y K,K)∈(ms 3).closedSegment ∧
          ClosedFollows ms [1,3,1,0,3] (eastLaunch q x y) (afterSecondFarViaLeft k q y K))) := by
  have steep : 1<q := by
    by_contra! qSmall
    have same : q=1 := le_antisymm qSmall qLarge
    norm_num [same,rightReturnHeight] at returnHigh
    linarith only [returnHigh,below]
  have qPos := zero_lt_one.trans steep
  have firstFar := (horizontal_probe_forces_cap geo kPos qPos wide yPos below left right trap).2.resolve_left nearMiss
  let r := afterRightReturn q y K
  have path : ClosedFollows ms [1,3,1] (eastLaunch q x y) r :=
    path_to_far_right_return geo kPos steep ordered wide yPos below left right disjoint nearMiss returnHigh trap
  have trapped : ¬EscapesWithReflectingTips ms r := by
    intro escape
    apply trap
    have den := AcuteCapRates.denom_pos q
    exact ⟨(1+q*q,0),fun stopped => den.ne' (congrArg Prod.fst stopped),escape_after_closed_path path escape⟩
  have up : 0<r.direction.2 := second_right_rises steep
  have high : H<r.origin.2 := returnHigh
  have onRight : sideValue q r.origin=0 := by simp [r,afterRightReturn,sideValue]
  have rightRate : sideValue q r.direction<0 := by
    change sideValue q (secondRightX q,secondRightY q)<0
    rw [second_right_rate]
    nlinarith only [mul_pos (sub_pos.mpr steep) (add_pos qPos zero_lt_one)]
  have leftStart : 0<sideValue (-k) r.origin := by
    have pos : 0<rightReturnHeight q y K := (yPos.trans below).trans returnHigh
    change 0<q*rightReturnHeight q y K-(-k)*rightReturnHeight q y K
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) pos).trans (mul_pos qPos pos))
  obtain ⟨T,atFar⟩ := second_far_projection (y := y) (K := K) steep
  have heightAtFar : r.origin.2+T*r.direction.2=K := congrArg Prod.snd atFar
  have projection : horizontalProjection r K=secondFarLandingX q y K :=
    congrArg Prod.fst ((horizontal_projection_at_level up (congrArg Prod.snd atFar)).symm.trans atFar)
  refine ⟨firstFar,?_⟩
  rcases trapped_ascending_ray_forces_far geo kPos wide high up onRight.le rightRate leftStart trapped with
    ⟨t,first,point⟩ | ⟨t,s,first,second,point⟩
  · have bounce : afterHit r (ms 3) t=afterSecondFar q y K := by
      rw [after_hit_eq_projected_horizontal geo.far up first.1]
      change (⟨(horizontalProjection r K,K),(secondRightX q,-secondRightY q)⟩ : Ray)=_
      rw [projection]
      rfl
    exact .inl ⟨by simpa only [projection] using point,
      append_closed_paths path (.hit first (by rw [bounce]; exact .nil _))⟩
  · let a := afterHit r (ms 0) t
    have leftBounce : a=projectedLeftRebound k r :=
      after_hit_eq_projected_left_rebound geo.left leftStart first.1
    have rising : 0<a.direction.2 := (upward_left_reflection_clears_except_far geo kPos wide
      high up onRight.le rightRate leftStart first.1).1
    have atEnd := level_at_closed_point geo.far second.1.2.1
    change a.origin.2+s*a.direction.2=K at atEnd
    have leftBeforeFar : r.origin.2+t*r.direction.2<K := by
      change a.origin.2<K
      linarith only [atEnd,mul_pos second.1.1 rising]
    have before : t<T := by
      apply (mul_lt_mul_iff_of_pos_right up).mp
      linarith only [heightAtFar,leftBeforeFar]
    have leftOn := side_at_closed_point geo.left first.1.2.1
    rw [sideValue_advance] at leftOn
    have leftRate : sideValue (-k) r.direction<0 := by
      by_contra! nonnegative
      exact (add_pos_of_pos_of_nonneg leftStart (mul_nonneg first.1.1.le nonnegative)).ne' leftOn
    have directOutside : secondFarLandingX q y K<(-k)*K := by
      have crossing : sideValue (-k) (advance r.origin r.direction T)<0 := by
        rw [sideValue_advance]
        linarith only [leftOn,mul_lt_mul_of_neg_right before leftRate]
      rw [atFar] at crossing
      exact sub_neg.mp crossing
    have farBounce : afterHit a (ms 3) s=afterSecondFarViaLeft k q y K := by
      rw [after_hit_eq_projected_horizontal geo.far rising second.1,leftBounce]
      rfl
    have member : (secondFarViaLeftX k q y K,K)∈(ms 3).closedSegment := by
      change (horizontalProjection (projectedLeftRebound k r) K,K)∈(ms 3).closedSegment
      rw [←leftBounce]
      exact point
    exact .inr ⟨directOutside,member,append_closed_paths path
      (.hit first (.hit second (by rw [farBounce]; exact .nil _)))⟩

/-- Missing both possible second far landings rules out trapping
regardless of the relative tilt sizes, after orienting the larger
tilt to the right and taking the specified far-return branch. -/
theorem escape_of_missing_both_second_far_positions {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q) (ordered : k≤q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearMiss : (landingX q y H,H)∉(ms 2).closedSegment)
    (returnHigh : H<rightReturnHeight q y K)
    (directMiss : (secondFarLandingX q y K,K)∉(ms 3).closedSegment)
    (leftMiss : (secondFarViaLeftX k q y K,K)∉(ms 3).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trap
  have second := (far_probe_forces_direct_or_left_second_landing geo kPos qLarge ordered wide
    yPos below left right disjoint nearMiss returnHigh trap).2
  exact second.elim (fun direct => directMiss direct.1) (fun viaLeft => leftMiss viaLeft.2.1)

#print axioms far_probe_forces_direct_or_left_second_landing
#print axioms escape_of_missing_both_second_far_positions

/-- If the eastward ray misses the near mirror on its first ascent,
and the far return reaches the right tilt above the near level, a
trap must contain both far landings whenever the second far
projection is at or to the right of the left far corner. -/
theorem far_probe_forces_two_landings {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (steep : 1<q) (ordered : k≤q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearMiss : (landingX q y H,H)∉(ms 2).closedSegment)
    (returnHigh : H<rightReturnHeight q y K) (insideAtFar : (-k)*K≤secondFarLandingX q y K)
    (trap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (landingX q y K,K)∈(ms 3).closedSegment ∧
      (secondFarLandingX q y K,K)∈(ms 3).closedSegment := by
  obtain ⟨first,direct | viaLeft⟩ := far_probe_forces_direct_or_left_second_landing geo kPos steep.le
    ordered wide yPos below left right disjoint nearMiss returnHigh trap
  · exact ⟨first,direct.1⟩
  · exact (viaLeft.1.not_ge insideAtFar).elim

#print axioms far_probe_forces_two_landings

private theorem second_far_inside_left_of_angle_bound {k q y K : ℝ} (steep : 1<q)
    (wide : 1≤k*q) (angle : (5/3:ℝ)≤q*q) (yPos : 0<y) (below : y<K) :
    (-k)*K≤secondFarLandingX q y K := by
  have qPos := zero_lt_one.trans steep
  have Bpos := second_right_rises steep
  have den := (AcuteCapRates.denom_pos q).ne'
  have kLower : 1/q≤k := (div_le_iff₀ qPos).mpr (by simpa [mul_comm] using wide)
  have identity : (q+1/q)*secondRightY q=4*(q*q-1) := by
    unfold secondRightY
    field_simp [qPos.ne',den]
    ring
  have speed : 1+q*q≤(q+k)*secondRightY q := by
    have comparison : q+1/q≤q+k := by
      simpa [add_comm] using add_le_add_left kLower q
    have bound := mul_le_mul_of_nonneg_right comparison Bpos.le
    rw [identity] at bound
    linarith only [bound,angle]
  have factor : (1+q*q)/secondRightY q≤q+k := (div_le_iff₀ Bpos).mpr speed
  have sumPos : 0≤q+k := by
    have pos : 0<1/q := one_div_pos.mpr qPos
    linarith only [qPos,kLower,pos]
  have earlier := mul_le_mul_of_nonneg_right factor (sub_nonneg.mpr below.le)
  have later := mul_le_mul_of_nonneg_left (sub_le_self K yPos.le) sumPos
  have span : (1+q*q)/secondRightY q*(K-y)≤(q+k)*K := earlier.trans later
  unfold secondFarLandingX
  rw [←div_mul_eq_mul_div]
  linarith only [span]

/-- For relative slope squared at least five thirds, the second far
projection is always within the left corner bound. Hence any trap
in the specified far branch must cover both far landing positions. -/
theorem far_probe_forces_two_landings_of_angle_bound {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q) (ordered : k≤q) (wide : 1≤k*q)
    (angle : (5/3:ℝ)≤q*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearMiss : (landingX q y H,H)∉(ms 2).closedSegment)
    (returnHigh : H<rightReturnHeight q y K)
    (trap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (landingX q y K,K)∈(ms 3).closedSegment ∧
      (secondFarLandingX q y K,K)∈(ms 3).closedSegment := by
  have steep : 1<q := by
    rcases qLarge.eq_or_lt with same | steep
    · rw [←same] at angle
      norm_num at angle
    · exact steep
  exact far_probe_forces_two_landings geo kPos steep ordered wide yPos below left right
    disjoint nearMiss returnHigh (second_far_inside_left_of_angle_bound steep wide angle
      yPos (below.trans geo.heights)) trap

/-- A far segment shorter than the distance between the two required
landings cannot trap every ray in this branch. -/
theorem escape_of_short_far_between_landings {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q) (ordered : k≤q) (wide : 1≤k*q)
    (angle : (5/3:ℝ)≤q*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearMiss : (landingX q y H,H)∉(ms 2).closedSegment)
    (returnHigh : H<rightReturnHeight q y K)
    (short : |(ms 3).endPoint.1-(ms 3).startPoint.1| < |landingX q y K-secondFarLandingX q y K|) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trap
  obtain ⟨first,second⟩ := far_probe_forces_two_landings_of_angle_bound geo kPos qLarge
    ordered wide angle yPos below left right disjoint nearMiss returnHigh trap
  exact short.not_ge (horizontal_length_covers_distance geo.far first second)

#print axioms far_probe_forces_two_landings_of_angle_bound
#print axioms escape_of_short_far_between_landings

/-- The eastward probe has the exact four-reflection prefix through
the second far landing, under the two-landing hypotheses for a trap. -/
theorem far_probe_follows_second_far {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (steep : 1<q) (ordered : k≤q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearMiss : (landingX q y H,H)∉(ms 2).closedSegment)
    (returnHigh : H<rightReturnHeight q y K) (insideAtFar : (-k)*K≤secondFarLandingX q y K)
    (trap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ClosedFollows ms [1,3,1,3] (eastLaunch q x y) (afterSecondFar q y K) := by
  have routes := (far_probe_forces_direct_or_left_second_landing geo kPos steep.le ordered wide
    yPos below left right disjoint nearMiss returnHigh trap).2
  exact (routes.resolve_right (fun viaLeft => viaLeft.1.not_ge insideAtFar)).2

#print axioms far_probe_follows_second_far

/-- The far mirror must be long enough for at least one of the
two possible second far landings. This length condition does not
require any extra lower bound on the tilt beyond obtuseness. -/
theorem escape_of_far_shorter_than_both_landing_spans {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLarge : 1≤q) (ordered : k≤q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearMiss : (landingX q y H,H)∉(ms 2).closedSegment)
    (returnHigh : H<rightReturnHeight q y K)
    (short : |(ms 3).endPoint.1-(ms 3).startPoint.1| <
      min |landingX q y K-secondFarLandingX q y K| |landingX q y K-secondFarViaLeftX k q y K|) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trap
  obtain ⟨first,direct | viaLeft⟩ := far_probe_forces_direct_or_left_second_landing geo kPos qLarge
    ordered wide yPos below left right disjoint nearMiss returnHigh trap
  · exact short.not_ge ((min_le_left _ _).trans (horizontal_length_covers_distance geo.far first direct.1))
  · exact short.not_ge ((min_le_right _ _).trans (horizontal_length_covers_distance geo.far first viaLeft.2.1))

#print axioms escape_of_far_shorter_than_both_landing_spans

end OMA.S_mo_286155.ObtuseGeneralHorizontalProbe
