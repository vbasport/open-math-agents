import ObtuseUnfoldedApexReturn

namespace OMA.S_mo_286155.ObtuseHorizontalProbe

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions
open ObtuseApexEscapeFan ObtuseDirectTipAim ObtuseDirectTipEscape ReflectingBranchCertificate
open AdaptiveApex ReflectingCornerEscapeFan ObtuseNearApexEscape ObtuseReflectingFanCapReturn
theorem no_fan_of_no_escape {ms : Fin 4 → Mirror} {x y : ℝ}
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ¬EscapeFan ms (x,y) := by
  rintro ⟨a,b,δ,δPos,independent,fan⟩
  let e := δ/2
  have moving : advance a b e≠(0,0) := by
    intro zero
    have vx := congrArg Prod.fst zero
    have vy := congrArg Prod.snd zero
    change a.1*b.2-a.2*b.1≠0 at independent
    apply independent
    change a.1+e*b.1=0 at vx
    change a.2+e*b.2=0 at vy
    nlinarith only [congrArg (fun z : ℝ => z*b.2) vx,congrArg (fun z : ℝ => z*b.1) vy]
  exact trapped ⟨_,moving,fan e ⟨half_pos δPos,half_lt_self δPos⟩⟩

private theorem right_source_height_of_no_escape
    {ms : Fin 4 → Mirror} {p q H K x y : ℝ} (geo : Layout ms p q H K)
    (left : p*y<x) (below : y<H)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (q*y,y)∈(ms 1).closedSegment := by
  by_contra gap
  apply noEscape
  refine ⟨(1,0),by norm_num,?_⟩
  apply escape_if_every_first_continuation_escapes (by norm_num)
  intro i t first
  rcases index_values i with rfl | rfl | rfl | rfl
  · have hit := side_at_closed_point geo.left first.1.2.1
    dsimp [advance,sideValue] at hit
    linarith only [hit,left,first.1.1]
  · have hit := side_at_closed_point geo.right first.1.2.1
    dsimp [advance,sideValue] at hit
    have atSupport : advance (x,y) (1,0) t=(q*y,y) := by
      apply Prod.ext
      · dsimp [advance]
        linarith only [hit]
      · simp [advance]
    exact (gap (atSupport ▸ first.1.2.1)).elim
  · have hit := level_at_closed_point geo.near first.1.2.1
    have yEq : y=H := by simpa [advance] using hit
    exact (below.ne yEq).elim
  · have hit := level_at_closed_point geo.far first.1.2.1
    have yEq : y=K := by simpa [advance] using hit
    exact ((below.trans geo.heights).ne yEq).elim

/-- Without an escaping ray the right tilt covers all heights from
the source up to the near mirror. -/
theorem right_source_to_near_span_of_no_escape
    {ms : Fin 4 → Mirror} {p q H K x y z : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (left : p*y<x) (right : x<q*y) (lo : y≤z) (hi : z≤H)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (q*z,z)∈(ms 1).closedSegment := by
  have lowHit := right_source_height_of_no_escape geo left below noEscape
  have highHit : (q*H,H)∈(ms 1).closedSegment := by
    by_contra missing
    exact no_fan_of_no_escape noEscape
      (near_corner_escape_fan geo pNeg qPos yPos below left right missing)
  exact tilted_closed geo.right ((height_range lowHit).1.trans lo)
    (hi.trans (height_range highHit).2)

#print axioms right_source_to_near_span_of_no_escape

/-- The launch is horizontal, with speed chosen to make the first
reflected velocity integral at the original right tilt. -/
def eastLaunch (x y : ℝ) : Ray := ⟨(x,y),(389,0)⟩

noncomputable def eastRightBounce (y : ℝ) : Ray := ⟨((17/10)*y,y),(189,340)⟩

/-- Horizontal coordinate at level h after the initial right reflection. -/
noncomputable def eastLanding (y h : ℝ) : ℝ := (17/10)*y+(189/340)*(h-y)

private theorem east_first_right {ms : Fin 4 → Mirror} {K x y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y) (below : y<1)
    (present : ((17/10)*y,y)∈(ms 1).closedSegment) :
    ∃ t, ClosedFirst ms (eastLaunch x y) 1 t ∧
      afterHit (eastLaunch x y) (ms 1) t=eastRightBounce y := by
  let T := ((17/10)*y-x)/389
  have pos : 0<T := div_pos (sub_pos.mpr right) (by norm_num)
  have atPoint : advance (eastLaunch x y).origin (eastLaunch x y).direction T=
      ((17/10)*y,y) := by
    apply Prod.ext <;> norm_num [eastLaunch,advance,T]
  have contact : ClosedContact (eastLaunch x y) (ms 1) T :=
    ⟨pos,atPoint.symm ▸ present,transverse_to_tilt geo.right (by norm_num [eastLaunch,sideValue])⟩
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      have positive := hit.1
      norm_num [eastLaunch,advance,sideValue] at eq
      linarith only [left,positive,eq]
    · exact earlier.ne (closed_contact_time_unique hit contact)
    · have eq := level_at_closed_point geo.near hit.2.1
      exact below.ne (by simpa [eastLaunch,advance] using eq)
    · have eq := level_at_closed_point geo.far hit.2.1
      exact (below.trans geo.heights).ne (by simpa [eastLaunch,advance] using eq)
  · obtain ⟨vx,vy⟩ := reflection_coordinates geo.right (389,0)
    norm_num at vx vy
    apply ray_eq atPoint
    change reflected (ms 1) (389,0)=(189,340)
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])

private theorem east_bounce_clear_tilts {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (yPos : 0<y) :
    (∀ t, ¬ClosedContact (eastRightBounce y) (ms 0) t) ∧
    (∀ t, ¬ClosedContact (eastRightBounce y) (ms 1) t) := by
  constructor
  · intro t hit
    have eq := side_at_closed_point geo.left hit.2.1
    norm_num [eastRightBounce,advance,sideValue] at eq
    linarith only [eq,yPos,hit.1]
  · intro t hit
    have eq := side_at_closed_point geo.right hit.2.1
    norm_num [eastRightBounce,advance,sideValue] at eq
    linarith only [eq,hit.1]

private theorem east_bounce_lands_at {m : Mirror} {h y t : ℝ}
    (level : base m h) (hit : ClosedContact (eastRightBounce y) m t) :
    (eastLanding y h,h)∈m.closedSegment := by
  have eq := level_at_closed_point level hit.2.1
  change y+t*340=h at eq
  have landing : advance (eastRightBounce y).origin (eastRightBounce y).direction t=
      (eastLanding y h,h) := by
    apply Prod.ext
    · norm_num [eastRightBounce,advance,eastLanding]
      linarith only [eq]
    · exact eq
  exact landing ▸ hit.2.1

/-- Failure of the horizontal launch forces one of the two cap landings
after its first bounce. This splits a candidate trapping layout by the
exact near and far points that the launch can reach. -/
theorem east_probe_forces_a_cap_landing
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (yBelow : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (eastLanding y 1,1)∈(ms 2).closedSegment ∨
    (eastLanding y K,K)∈(ms 3).closedSegment := by
  by_contra missing
  have rightPoint := right_source_height_of_no_escape geo left yBelow noEscape
  obtain ⟨t,first,bounce⟩ := east_first_right geo left right yBelow rightPoint
  have clear := east_bounce_clear_tilts geo yPos
  apply noEscape
  refine ⟨(389,0),by norm_num,reflect_and_escape first ?_⟩
  change EscapesWithReflectingTips ms (afterHit (eastLaunch x y) (ms 1) t)
  rw [bounce]
  apply escape_if_every_first_continuation_escapes (by norm_num [eastRightBounce])
  intro i u contact
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact (clear.1 u contact.1).elim
  · exact (clear.2 u contact.1).elim
  · exact (missing (.inl (east_bounce_lands_at geo.near contact.1))).elim
  · exact (missing (.inr (east_bounce_lands_at geo.far contact.1))).elim

#print axioms east_probe_forces_a_cap_landing

noncomputable def eastNearBounce (y : ℝ) : Ray :=
  ⟨(eastLanding y 1,1),(189,-340)⟩

noncomputable def eastReturnHeight (y : ℝ) : ℝ :=
  1-(389/767)*(1-y)

noncomputable def eastSecondRightBounce (y : ℝ) : Ray :=
  ⟨((17/10)*eastReturnHeight y,eastReturnHeight y),(-(79879/389),128520/389)⟩

private theorem east_first_near {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (yPos : 0<y) (below : y<1)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment) :
    ∃ t, ClosedFirst ms (eastRightBounce y) 2 t ∧
      afterHit (eastRightBounce y) (ms 2) t=eastNearBounce y := by
  let T := (1-y)/340
  have pos : 0<T := div_pos (sub_pos.mpr below) (by norm_num)
  have atPoint : advance (eastRightBounce y).origin (eastRightBounce y).direction T=
      (eastLanding y 1,1) := by
    apply Prod.ext <;> dsimp only [eastRightBounce,advance,eastLanding,T] <;> ring
  have touch : ClosedContact (eastRightBounce y) (ms 2) T :=
    ⟨pos,atPoint.symm ▸ near,transverse_to_horizontal geo.near (by norm_num [eastRightBounce])⟩
  have clear := east_bounce_clear_tilts geo yPos
  refine ⟨T,⟨touch,?_⟩,?_⟩
  · intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact clear.1 t hit
    · exact clear.2 t hit
    · exact earlier.ne (closed_contact_time_unique hit touch)
    · have eq := level_at_closed_point geo.far hit.2.1
      have levels := geo.heights
      dsimp [T] at earlier
      norm_num [eastRightBounce,advance] at eq
      linarith only [levels,earlier,eq]
  · exact ray_eq atPoint (reflected_base geo.near 189 340)

private theorem east_return_height_bounds {y : ℝ} (below : y<1) :
    y<eastReturnHeight y ∧ eastReturnHeight y<1 := by
  constructor <;> norm_num [eastReturnHeight] <;> linarith only [below]

private theorem east_second_right {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (yPos : 0<y) (below : y<1)
    (span : ((17/10)*eastReturnHeight y,eastReturnHeight y)∈(ms 1).closedSegment) :
    ∃ t, ClosedFirst ms (eastNearBounce y) 1 t ∧
      afterHit (eastNearBounce y) (ms 1) t=eastSecondRightBounce y := by
  let T := (389/(340*767):ℝ)*(1-y)
  have pos : 0<T := mul_pos (by norm_num) (sub_pos.mpr below)
  have atPoint : advance (eastNearBounce y).origin (eastNearBounce y).direction T=
      ((17/10)*eastReturnHeight y,eastReturnHeight y) := by
    apply Prod.ext <;>
      norm_num [eastNearBounce,advance,eastLanding,eastReturnHeight,T] <;> ring
  have touch : ClosedContact (eastNearBounce y) (ms 1) T :=
    ⟨pos,atPoint.symm ▸ span,transverse_to_tilt geo.right (by norm_num [eastNearBounce,sideValue])⟩
  refine ⟨T,⟨touch,?_⟩,?_⟩
  · intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      have positive := hit.1
      norm_num [eastNearBounce,advance,eastLanding,sideValue] at eq
      dsimp [T] at earlier
      linarith only [eq,yPos,below,positive,earlier]
    · exact earlier.ne (closed_contact_time_unique hit touch)
    · have eq := level_at_closed_point geo.near hit.2.1
      norm_num [eastNearBounce,advance] at eq
      linarith only [eq,hit.1]
    · have eq := level_at_closed_point geo.far hit.2.1
      have levels := geo.heights
      norm_num [eastNearBounce,advance] at eq
      linarith only [eq,hit.1,levels]
  · obtain ⟨vx,vy⟩ := reflection_coordinates geo.right (189,-340)
    norm_num at vx vy
    apply ray_eq atPoint
    change reflected (ms 1) (189,-340)=(-(79879/389),128520/389)
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])

/-- On the near-landing branch, a no-escape layout must reflect the east
probe at the near mirror and then immediately at the right tilt again. -/
theorem east_near_probe_follows_right_near_right
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment) :
    ClosedFollows ms [1,2,1] (eastLaunch x y) (eastSecondRightBounce y) := by
  have rightPoint := right_source_height_of_no_escape geo left below noEscape
  obtain ⟨t,first,bounce⟩ := east_first_right geo left right below rightPoint
  obtain ⟨u,nearFirst,nearBounce⟩ := east_first_near geo yPos below near
  have returnBounds := east_return_height_bounds below
  have span := right_source_to_near_span_of_no_escape geo (by norm_num) (by norm_num)
    yPos below left right returnBounds.1.le returnBounds.2.le noEscape
  obtain ⟨s,secondRight,secondBounce⟩ := east_second_right geo yPos below span
  exact .hit first (by
    rw [bounce]
    exact .hit nearFirst (by
      rw [nearBounce]
      exact .hit secondRight (by rw [secondBounce]; exact .nil _)))

#print axioms east_near_probe_follows_right_near_right

/-- The next near-mirror coordinate after the second visit to the right tilt. -/
noncomputable def eastSecondNearX (y : ℝ) : ℝ :=
  17/10-(151321/128520)*(1-y)

noncomputable def eastSecondNearBounce (y : ℝ) : Ray :=
  ⟨(eastSecondNearX y,1),(-(79879/389),-(128520/389))⟩

private theorem east_second_near {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (near : (eastSecondNearX y,1)∈(ms 2).closedSegment) :
    ∃ t, ClosedFirst ms (eastSecondRightBounce y) 2 t ∧
      afterHit (eastSecondRightBounce y) (ms 2) t=eastSecondNearBounce y := by
  let T := (1-eastReturnHeight y)/(128520/389)
  have pos : 0<T := div_pos (sub_pos.mpr (east_return_height_bounds below).2) (by norm_num)
  have atPoint : advance (eastSecondRightBounce y).origin (eastSecondRightBounce y).direction T=
      (eastSecondNearX y,1) := by
    apply Prod.ext <;>
      dsimp only [eastSecondRightBounce,advance,eastReturnHeight,eastSecondNearX,T] <;> ring
  have touch : ClosedContact (eastSecondRightBounce y) (ms 2) T :=
    ⟨pos,atPoint.symm ▸ near,
      transverse_to_horizontal geo.near (by norm_num [eastSecondRightBounce])⟩
  refine ⟨T,⟨touch,?_⟩,?_⟩
  · intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      norm_num [eastSecondRightBounce,advance,sideValue,eastReturnHeight] at eq
      norm_num [T,eastReturnHeight] at earlier
      linarith only [eq,earlier,yLow]
    · have eq := side_at_closed_point geo.right hit.2.1
      norm_num [eastSecondRightBounce,advance,sideValue] at eq
      linarith only [eq,hit.1]
    · exact earlier.ne (closed_contact_time_unique hit touch)
    · have eq := level_at_closed_point geo.far hit.2.1
      have levels := geo.heights
      norm_num [eastSecondRightBounce,advance] at eq
      norm_num [T] at earlier
      linarith only [eq,levels,earlier]
  · exact ray_eq atPoint (reflected_base geo.near (-(79879/389)) (128520/389))

private theorem append_probe_path {n : ℕ} {ms : Fin n → Mirror} {a b c : Ray} {p q : List (Fin n)}
    (first : ClosedFollows ms p a b) (second : ClosedFollows ms q b c) :
    ClosedFollows ms (p++q) a c := by
  induction first with
  | nil => exact second
  | hit hit tail ih => exact .hit hit (ih second)

/-- If the near mirror catches the east probe once, a sufficiently long
near mirror also catches its second return. The first four reflections
are then fixed, regardless of the far mirror endpoints. -/
theorem east_near_probe_has_four_forced_reflections
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yLow : (39/40:ℝ)≤y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment) :
    ClosedFollows ms [1,2,1,2] (eastLaunch x y) (eastSecondNearBounce y) := by
  have yPos := (by norm_num : (0:ℝ)<39/40).trans_le yLow
  have path := east_near_probe_follows_right_near_right geo yPos below left right noEscape near
  have endpoints := (ObtuseCornerReduction.horizontal_closed geo.near _).mp near
  have large : (3/10:ℝ)≤eastSecondNearX y := by
    norm_num [eastSecondNearX]
    linarith only [yLow]
  have ordered : eastSecondNearX y≤eastLanding y 1 := by
    norm_num [eastSecondNearX,eastLanding]
    linarith only [below]
  have contact := (ObtuseCornerReduction.horizontal_closed geo.near _).mpr
    ⟨nearLo.trans large,ordered.trans endpoints.2⟩
  obtain ⟨t,first,bounced⟩ := east_second_near geo yLow below contact
  exact append_probe_path path (.hit first (by rw [bounced]; exact .nil _))

#print axioms east_near_probe_has_four_forced_reflections

noncomputable def eastFarBounce (y K : ℝ) : Ray :=
  ⟨(eastLanding y K,K),(189,-340)⟩

/-- Height at which the first far-mirror rebound reaches the right tilt. -/
noncomputable def eastFarReturnHeight (y K : ℝ) : ℝ :=
  K-(389/767)*(K-y)

private theorem east_first_far {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (yPos : 0<y) (below : y<1)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (far : (eastLanding y K,K)∈(ms 3).closedSegment) :
    ∃ t, ClosedFirst ms (eastRightBounce y) 3 t ∧
      afterHit (eastRightBounce y) (ms 3) t=eastFarBounce y K := by
  let T := (K-y)/340
  have pos : 0<T := div_pos (sub_pos.mpr (below.trans geo.heights)) (by norm_num)
  have atPoint : advance (eastRightBounce y).origin (eastRightBounce y).direction T=
      (eastLanding y K,K) := by
    apply Prod.ext <;> dsimp only [eastRightBounce,advance,eastLanding,T] <;> ring
  have touch : ClosedContact (eastRightBounce y) (ms 3) T :=
    ⟨pos,atPoint.symm ▸ far,transverse_to_horizontal geo.far (by norm_num [eastRightBounce])⟩
  have clear := east_bounce_clear_tilts geo yPos
  refine ⟨T,⟨touch,?_⟩,?_⟩
  · intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact clear.1 t hit
    · exact clear.2 t hit
    · exact nearMiss (east_bounce_lands_at geo.near hit)
    · exact earlier.ne (closed_contact_time_unique hit touch)
  · exact ray_eq atPoint (reflected_base geo.far 189 340)

private theorem far_bounce_right_height {m : Mirror} {K y t : ℝ}
    (line : side m (17/10) 0) (hit : ClosedContact (eastFarBounce y K) m t) :
    ((17/10)*eastFarReturnHeight y K,eastFarReturnHeight y K)∈m.closedSegment := by
  have eq := side_at_closed_point line hit.2.1
  norm_num [eastFarBounce,advance,sideValue,eastLanding] at eq
  have point : advance (eastFarBounce y K).origin (eastFarBounce y K).direction t=
      ((17/10)*eastFarReturnHeight y K,eastFarReturnHeight y K) := by
    apply Prod.ext <;>
      norm_num [eastFarBounce,advance,eastLanding,eastFarReturnHeight] <;> linarith only [eq]
  exact point ▸ hit.2.1

private theorem far_bounce_left_continuation_escapes
    {ms : Fin 4 → Mirror} {K y t : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (hit : ClosedContact (eastFarBounce y K) (ms 0) t) :
    EscapesWithReflectingTips ms (afterHit (eastFarBounce y K) (ms 0) t) := by
  let a : Ray := afterHit (eastFarBounce y K) (ms 0) t
  have positive := hit.1
  have aboveSource := below.trans geo.heights
  have onLeft : sideValue (-(3/5):ℝ) a.origin=0 := side_at_closed_point geo.left hit.2.1
  have xPos : 0<a.origin.1 := by
    norm_num [a,afterHit,eastFarBounce,eastLanding,advance]
    linarith only [positive,yPos,aboveSource]
  have yNeg : a.origin.2<0 := by
    norm_num [sideValue] at onLeft
    linarith only [xPos,onLeft]
  have velocity : a.direction=((3588/17),-(5555/17)) := by
    obtain ⟨vx,vy⟩ := reflection_coordinates geo.left (189,-340)
    norm_num at vx vy
    change reflected (ms 0) (189,-340)=_
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])
  have moving : a.direction≠(0,0) := by rw [velocity]; norm_num
  refine ⟨[],a,.nil _,moving,?_⟩
  intro i s contact
  rcases index_values i with rfl | rfl | rfl | rfl
  · have eq := side_at_closed_point geo.left contact.2.1
    rw [sideValue_advance,onLeft,velocity] at eq
    norm_num [sideValue] at eq
    linarith only [eq,contact.1]
  · have eq := side_at_closed_point geo.right contact.2.1
    rw [sideValue_advance,velocity] at eq
    norm_num [sideValue] at eq
    linarith only [eq,contact.1,xPos,yNeg]
  · have eq := level_at_closed_point geo.near contact.2.1
    change a.origin.2+s*a.direction.2=1 at eq
    rw [velocity] at eq
    norm_num at eq
    linarith only [eq,contact.1,yNeg]
  · have eq := level_at_closed_point geo.far contact.2.1
    change a.origin.2+s*a.direction.2=K at eq
    rw [velocity] at eq
    norm_num at eq
    linarith only [eq,contact.1,yNeg,geo.heights]

/-- If the east probe misses the near mirror on its first rising leg,
a no-escape layout must catch the far landing and the subsequent
right-tilt landing. The latter is above the near mirror when
`eastFarReturnHeight y K > 1`. -/
theorem east_far_probe_forces_opposing_contact
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (farReturn : 1<eastFarReturnHeight y K)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ClosedFollows ms [1,3] (eastLaunch x y) (eastFarBounce y K) ∧
      ((17/10)*eastFarReturnHeight y K,eastFarReturnHeight y K)∈(ms 1).closedSegment := by
  have rightPoint := right_source_height_of_no_escape geo left below noEscape
  obtain ⟨t,first,bounce⟩ := east_first_right geo left right below rightPoint
  have far := (east_probe_forces_a_cap_landing geo yPos below left right noEscape).resolve_left nearMiss
  obtain ⟨u,farFirst,farBounce⟩ := east_first_far geo yPos below nearMiss far
  refine ⟨.hit first (by rw [bounce]; exact .hit farFirst (by rw [farBounce]; exact .nil _)),?_⟩
  by_contra rightMiss
  apply noEscape
  refine ⟨(389,0),by norm_num,reflect_and_escape first ?_⟩
  change EscapesWithReflectingTips ms (afterHit (eastLaunch x y) (ms 1) t)
  rw [bounce]
  apply reflect_and_escape farFirst
  rw [farBounce]
  apply escape_if_every_first_continuation_escapes (by norm_num [eastFarBounce])
  intro i s contact
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact far_bounce_left_continuation_escapes geo yPos below contact.1
  · exact (rightMiss (far_bounce_right_height geo.right contact.1)).elim
  · have level := level_at_closed_point geo.near contact.1.2.1
    have hit : ((advance (eastFarBounce y K).origin (eastFarBounce y K).direction s).1,1)∈
        (ms 2).closedSegment := by rw [←level]; exact contact.1.2.1
    have limit := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp hit).2.trans nearHi
    norm_num [eastFarBounce,advance,eastLanding] at level limit
    norm_num [eastFarReturnHeight] at farReturn
    linarith only [level,limit,farReturn]
  · have eq := level_at_closed_point geo.far contact.1.2.1
    norm_num [eastFarBounce,advance] at eq
    linarith only [eq,contact.1.1]

#print axioms east_far_probe_forces_opposing_contact

noncomputable def eastFarRightBounce (y K : ℝ) : Ray :=
  ⟨((17/10)*eastFarReturnHeight y K,eastFarReturnHeight y K),
    (-(79879/389),128520/389)⟩

/-- The horizontal coordinate of the second far crossing on the far branch. -/
noncomputable def eastSecondFarX (y K : ℝ) : ℝ :=
  (17/10)*K-(151321/128520)*(K-y)

private theorem far_return_first_right {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (yPos : 0<y) (below : y<1)
    (farReturn : 1<eastFarReturnHeight y K)
    (present : ((17/10)*eastFarReturnHeight y K,eastFarReturnHeight y K)∈(ms 1).closedSegment) :
    ∃ t, ClosedFirst ms (eastFarBounce y K) 1 t ∧
      afterHit (eastFarBounce y K) (ms 1) t=eastFarRightBounce y K := by
  let T := (389/(340*767):ℝ)*(K-y)
  have levels := below.trans geo.heights
  have pos : 0<T := mul_pos (by norm_num) (sub_pos.mpr levels)
  have atPoint : advance (eastFarBounce y K).origin (eastFarBounce y K).direction T=
      ((17/10)*eastFarReturnHeight y K,eastFarReturnHeight y K) := by
    apply Prod.ext <;>
      (norm_num [eastFarBounce,advance,eastLanding,eastFarReturnHeight,T]; ring)
  have touch : ClosedContact (eastFarBounce y K) (ms 1) T :=
    ⟨pos,atPoint.symm ▸ present,transverse_to_tilt geo.right (by norm_num [eastFarBounce,sideValue])⟩
  refine ⟨T,⟨touch,?_⟩,?_⟩
  · intro i t before hit
    have high : 1<K-340*t := by
      norm_num [T] at before
      norm_num [eastFarReturnHeight] at farReturn
      linarith only [before,farReturn]
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      norm_num [eastFarBounce,advance,sideValue,eastLanding] at eq
      linarith only [eq,high,levels,yPos,hit.1]
    · exact before.ne (closed_contact_time_unique hit touch)
    · have eq := level_at_closed_point geo.near hit.2.1
      norm_num [eastFarBounce,advance] at eq
      linarith only [high,eq]
    · have eq := level_at_closed_point geo.far hit.2.1
      norm_num [eastFarBounce,advance] at eq
      linarith only [eq,hit.1]
  · obtain ⟨vx,vy⟩ := reflection_coordinates geo.right (189,-340)
    norm_num at vx vy
    apply ray_eq atPoint
    change reflected (ms 1) (189,-340)=(-(79879/389),128520/389)
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])

private theorem rising_left_continuation_escapes
    {ms : Fin 4 → Mirror} {K t : ℝ} {r : Ray} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (hit : ClosedContact r (ms 0) t)
    (incoming : r.direction=((-(79879/389),128520/389):Point))
    (high : K<(afterHit r (ms 0) t).origin.2) :
    EscapesWithReflectingTips ms (afterHit r (ms 0) t) := by
  let a := afterHit r (ms 0) t
  have leftStart : sideValue (-(3/5):ℝ) a.origin=0 := side_at_closed_point geo.left hit.2.1
  have rightStart : sideValue (17/10:ℝ) a.origin<0 := by
    have yHigh := geo.heights.trans high
    norm_num [sideValue] at leftStart ⊢
    linarith only [leftStart,yHigh]
  have velocity : a.direction=((-(1288768/6613),2226345/6613):Point) := by
    obtain ⟨vx,vy⟩ := reflection_coordinates geo.left (-(79879/389),128520/389)
    norm_num at vx vy
    change reflected (ms 0) r.direction=_
    rw [incoming]
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])
  refine ⟨[],a,.nil _,by rw [velocity]; norm_num,?_⟩
  intro i s contact
  rcases index_values i with rfl | rfl | rfl | rfl
  · have eq := side_at_closed_point geo.left contact.2.1
    rw [sideValue_advance,leftStart,velocity] at eq
    norm_num [sideValue] at eq
    linarith only [eq,contact.1]
  · have eq := side_at_closed_point geo.right contact.2.1
    rw [sideValue_advance,velocity] at eq
    norm_num [sideValue] at eq rightStart
    linarith only [eq,contact.1,rightStart]
  · have eq := level_at_closed_point geo.near contact.2.1
    change a.origin.2+s*a.direction.2=1 at eq
    rw [velocity] at eq
    norm_num at eq
    linarith only [eq,contact.1,high,geo.heights]
  · have eq := level_at_closed_point geo.far contact.2.1
    change a.origin.2+s*a.direction.2=K at eq
    rw [velocity] at eq
    norm_num at eq
    linarith only [eq,contact.1,high]

private theorem left_continuation_above_far_escapes
    {ms : Fin 4 → Mirror} {K y t : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (hit : ClosedContact (eastFarRightBounce y K) (ms 0) t) :
    EscapesWithReflectingTips ms (afterHit (eastFarRightBounce y K) (ms 0) t) := by
  let a := afterHit (eastFarRightBounce y K) (ms 0) t
  have leftEq := side_at_closed_point geo.left hit.2.1
  have high : K<a.origin.2 := by
    have KPos := zero_lt_one.trans geo.heights
    norm_num [eastFarRightBounce,advance,sideValue,eastFarReturnHeight] at leftEq
    norm_num [a,afterHit,eastFarRightBounce,advance,eastFarReturnHeight]
    linarith only [leftEq,yPos,KPos]
  exact rising_left_continuation_escapes geo hit rfl high

/-- In the far branch of a trapping layout, the far mirror must contain
both far landings of the east probe. The two points give a required span. -/
theorem east_far_probe_forces_two_far_landings
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (farReturn : 1<eastFarReturnHeight y K)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (eastSecondFarX y K,K)∈(ms 3).closedSegment ∧
    (eastLanding y K,K)∈(ms 3).closedSegment := by
  have far := (east_probe_forces_a_cap_landing geo yPos below left right noEscape).resolve_left nearMiss
  refine ⟨?_,far⟩
  have ⟨path,rightHit⟩ := east_far_probe_forces_opposing_contact geo yPos below left right
    farReturn nearHi nearMiss noEscape
  obtain ⟨t,first,bounce⟩ := far_return_first_right geo yPos below farReturn rightHit
  by_contra secondMiss
  apply noEscape
  refine ⟨(389,0),by norm_num,?_⟩
  have escape : EscapesWithReflectingTips ms (eastFarRightBounce y K) := by
    apply escape_if_every_first_continuation_escapes (by norm_num [eastFarRightBounce])
    intro i s next
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact left_continuation_above_far_escapes geo yPos next.1
    · have eq := side_at_closed_point geo.right next.1.2.1
      norm_num [eastFarRightBounce,advance,sideValue] at eq
      exact (by linarith only [eq,next.1.1] : False).elim
    · have eq := level_at_closed_point geo.near next.1.2.1
      change eastFarReturnHeight y K+s*(128520/389)=1 at eq
      exact (by linarith only [eq,next.1.1,farReturn] : False).elim
    · have eq := level_at_closed_point geo.far next.1.2.1
      norm_num [eastFarRightBounce,advance,eastFarReturnHeight] at eq
      have atPoint : advance (eastFarRightBounce y K).origin (eastFarRightBounce y K).direction s=
          (eastSecondFarX y K,K) := by
        apply Prod.ext <;>
          (norm_num [eastFarRightBounce,advance,eastFarReturnHeight,eastSecondFarX]; linarith only [eq])
      exact (secondMiss (atPoint ▸ next.1.2.1)).elim
  obtain ⟨word,a,tail,moving,clear⟩ := escape
  have firstThen : ClosedFollows ms (1::3::1::word) (eastLaunch x y) a :=
    append_probe_path path (.hit first (by rwa [bounce]))
  exact ⟨1::3::1::word,a,firstThen,moving,clear⟩

#print axioms east_far_probe_forces_two_far_landings

/-- A candidate trap in the remaining corner range has one of two
certified horizontal-probe branches. The near branch fixes four
reflections. The far branch bounds the near endpoint and requires
explicit spans on the right and far mirrors. -/
theorem intermediate_horizontal_probe_split
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 3≤K) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ((eastLanding y 1,1)∈(ms 2).closedSegment ∧
      ClosedFollows ms [1,2,1,2] (eastLaunch x y) (eastSecondNearBounce y)) ∨
    (max (ms 2).startPoint.1 (ms 2).endPoint.1<eastLanding y 1 ∧
      (∀ h∈Set.Icc y (eastFarReturnHeight y K), ((17/10)*h,h)∈(ms 1).closedSegment) ∧
      (∀ z∈Set.Icc (eastSecondFarX y K) (eastLanding y K), (z,K)∈(ms 3).closedSegment)) := by
  by_cases near : (eastLanding y 1,1)∈(ms 2).closedSegment
  · exact Or.inl ⟨near,east_near_probe_has_four_forced_reflections geo yLow below
      left right nearLo noEscape near⟩
  have yPos := (by norm_num : (0:ℝ)<39/40).trans_le yLow
  have returnAbove : 1<eastFarReturnHeight y K := by
    norm_num [eastFarReturnHeight]
    linarith only [height,yLow]
  have nearUpper : max (ms 2).startPoint.1 (ms 2).endPoint.1<eastLanding y 1 := by
    by_contra! upper
    have lower : (3/10:ℝ)≤eastLanding y 1 := by
      norm_num [eastLanding]
      linarith only [yLow]
    exact near ((ObtuseCornerReduction.horizontal_closed geo.near _).mpr
      ⟨nearLo.trans lower,upper⟩)
  have rightLow := right_source_height_of_no_escape geo left below noEscape
  have rightHigh := (east_far_probe_forces_opposing_contact geo yPos below left right
    returnAbove nearHi near noEscape).2
  obtain ⟨farLow,farHigh⟩ := east_far_probe_forces_two_far_landings geo yPos below left right
    returnAbove nearHi near noEscape
  refine Or.inr ⟨nearUpper,?_,?_⟩
  · intro h bounds
    exact tilted_closed geo.right ((height_range rightLow).1.trans bounds.1)
      (bounds.2.trans (height_range rightHigh).2)
  · intro z bounds
    exact (ObtuseCornerReduction.horizontal_closed geo.far z).mpr
      ⟨((ObtuseCornerReduction.horizontal_closed geo.far _).mp farLow).1.trans bounds.1,
       bounds.2.trans ((ObtuseCornerReduction.horizontal_closed geo.far _).mp farHigh).2⟩

#print axioms intermediate_horizontal_probe_split

noncomputable def eastSecondFarBounce (y K : ℝ) : Ray :=
  ⟨(eastSecondFarX y K,K),(-(79879/389),-(128520/389))⟩

noncomputable def eastFarBranchNearX (y K : ℝ) : ℝ :=
  eastSecondFarX y K-(79879/128520)*(K-1)

noncomputable def eastFarBranchNearBounce (y K : ℝ) : Ray :=
  ⟨(eastFarBranchNearX y K,1),(-(79879/389),128520/389)⟩

/-- A third far landing reached after the far branch returns to the near mirror. -/
noncomputable def eastThirdFarX (y K : ℝ) : ℝ :=
  eastFarBranchNearX y K-(79879/128520)*(K-1)

private theorem far_second_far_first {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (yPos : 0<y) (below : y<1)
    (returnAbove : 1<eastFarReturnHeight y K)
    (second : (eastSecondFarX y K,K)∈(ms 3).closedSegment) :
    ∃ t, ClosedFirst ms (eastFarRightBounce y K) 3 t ∧
      afterHit (eastFarRightBounce y K) (ms 3) t=eastSecondFarBounce y K := by
  let T := (K-eastFarReturnHeight y K)/(128520/389)
  have up : 0<(128520/389:ℝ) := by norm_num
  have farHigher : eastFarReturnHeight y K<K := by
    have earlier := below.trans geo.heights
    norm_num [eastFarReturnHeight]
    linarith only [earlier]
  have pos : 0<T := div_pos (sub_pos.mpr farHigher) up
  have atPoint : advance (eastFarRightBounce y K).origin (eastFarRightBounce y K).direction T=
      (eastSecondFarX y K,K) := by
    apply Prod.ext <;>
      dsimp only [eastFarRightBounce,advance,eastFarReturnHeight,eastSecondFarX,T] <;> ring
  have contact : ClosedContact (eastFarRightBounce y K) (ms 3) T :=
    ⟨pos,atPoint.symm ▸ second,transverse_to_horizontal geo.far up.ne'⟩
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro i t before hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      have KPos := zero_lt_one.trans geo.heights
      norm_num [T,eastFarReturnHeight] at before
      norm_num [eastFarRightBounce,advance,sideValue,eastFarReturnHeight] at eq
      linarith only [eq,before,yPos,KPos]
    · have eq := side_at_closed_point geo.right hit.2.1
      norm_num [eastFarRightBounce,advance,sideValue] at eq
      linarith only [eq,hit.1]
    · have eq := level_at_closed_point geo.near hit.2.1
      change eastFarReturnHeight y K+t*(128520/389)=1 at eq
      linarith only [eq,hit.1,returnAbove]
    · exact before.ne (closed_contact_time_unique hit contact)
  · exact ray_eq atPoint (reflected_base geo.far (-(79879/389)) (128520/389))

private theorem far_branch_near_first {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (heightLo : 3≤K) (heightHi : K≤28/5)
    (yLow : (39/40:ℝ)≤y) (below : y<1)
    (near : (eastFarBranchNearX y K,1)∈(ms 2).closedSegment) :
    ∃ t, ClosedFirst ms (eastSecondFarBounce y K) 2 t ∧
      afterHit (eastSecondFarBounce y K) (ms 2) t=eastFarBranchNearBounce y K := by
  let T := (K-1)/(128520/389)
  have pos : 0<T := div_pos (sub_pos.mpr geo.heights) (by norm_num)
  have atPoint : advance (eastSecondFarBounce y K).origin (eastSecondFarBounce y K).direction T=
      (eastFarBranchNearX y K,1) := by
    apply Prod.ext <;> dsimp only [eastSecondFarBounce,advance,eastFarBranchNearX,T] <;> ring
  have contact : ClosedContact (eastSecondFarBounce y K) (ms 2) T :=
    ⟨pos,atPoint.symm ▸ near,transverse_to_horizontal geo.near (by norm_num [eastSecondFarBounce])⟩
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro i t before hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      norm_num [T] at before
      norm_num [eastSecondFarBounce,advance,sideValue,eastSecondFarX] at eq
      linarith only [eq,before,yLow,heightHi]
    · have eq := side_at_closed_point geo.right hit.2.1
      norm_num [T] at before
      norm_num [eastSecondFarBounce,advance,sideValue,eastSecondFarX] at eq
      linarith only [eq,before,below,heightLo]
    · exact before.ne (closed_contact_time_unique hit contact)
    · have eq := level_at_closed_point geo.far hit.2.1
      norm_num [eastSecondFarBounce,advance] at eq
      linarith only [eq,hit.1]
  · apply ray_eq atPoint
    change reflected (ms 2) (-(79879/389),-(128520/389))=(-(79879/389),128520/389)
    simpa only [neg_neg] using reflected_base geo.near (-(79879/389)) (-(128520/389))

private theorem no_escape_after_east_prefix {ms : Fin 4 → Mirror} {x y : ℝ}
    {word : List (Fin 4)} {r : Ray} (path : ClosedFollows ms word (eastLaunch x y) r)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ¬EscapesWithReflectingTips ms r := by
  rintro ⟨tail,a,follows,moving,clear⟩
  exact noEscape ⟨(389,0),by norm_num,word++tail,a,append_probe_path path follows,moving,clear⟩

private theorem east_far_branch_path_to_near
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : 3≤K) (heightHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearSpan : (8/5:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ClosedFollows ms [1,3,1,3,2] (eastLaunch x y) (eastFarBranchNearBounce y K) ∧
    eastFarBranchNearX y K≤(8/5:ℝ) := by
  have yPos := (by norm_num : (0:ℝ)<39/40).trans_le yLow
  have returnAbove : 1<eastFarReturnHeight y K := by
    norm_num [eastFarReturnHeight]
    linarith only [heightLo,yLow]
  have ⟨path,rightHit⟩ := east_far_probe_forces_opposing_contact geo yPos below left right
    returnAbove nearHi nearMiss noEscape
  have ⟨second,_⟩ := east_far_probe_forces_two_far_landings geo yPos below left right
    returnAbove nearHi nearMiss noEscape
  obtain ⟨t,first,bounce⟩ := far_return_first_right geo yPos below returnAbove rightHit
  obtain ⟨u,farFirst,farBounce⟩ := far_second_far_first geo yPos below returnAbove second
  have nearLow : (3/10:ℝ)≤eastFarBranchNearX y K := by
    norm_num [eastFarBranchNearX,eastSecondFarX]
    linarith only [heightHi,yLow]
  have nearHigh : eastFarBranchNearX y K≤(8/5:ℝ) := by
    norm_num [eastFarBranchNearX,eastSecondFarX]
    linarith only [heightLo,below]
  obtain ⟨w,nearFirst,nearBounce⟩ := far_branch_near_first geo heightLo heightHi yLow below
    ((ObtuseCornerReduction.horizontal_closed geo.near _).mpr
      ⟨nearLo.trans nearLow,nearHigh.trans nearSpan⟩)
  refine ⟨append_probe_path path (.hit first ?_),nearHigh⟩
  rw [bounce]
  apply ClosedFollows.hit farFirst
  rw [farBounce]
  apply ClosedFollows.hit nearFirst
  rw [nearBounce]
  exact .nil _

private theorem far_branch_near_left_contact_above {ms : Fin 4 → Mirror} {K y t : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (heightHi : K≤28/5) (yLow : (39/40:ℝ)≤y)
    (contact : ClosedContact (eastFarBranchNearBounce y K) (ms 0) t) :
    K<(advance (eastFarBranchNearBounce y K).origin (eastFarBranchNearBounce y K).direction t).2 := by
  have eq := side_at_closed_point geo.left contact.2.1
  norm_num [eastFarBranchNearBounce,eastFarBranchNearX,eastSecondFarX,advance,sideValue] at eq
  norm_num [eastFarBranchNearBounce,advance]
  linarith only [eq,yLow,heightHi]

/-- The far branch forces a third far contact after the probe bounces
on the near mirror. The resulting far span is wider than the span
between the first two far contacts. -/
theorem east_far_probe_forces_third_far_landing
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : 3≤K) (heightHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearSpan : (8/5:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (eastThirdFarX y K,K)∈(ms 3).closedSegment := by
  obtain ⟨path,nearHigh⟩ := east_far_branch_path_to_near geo heightLo heightHi yLow below
    left right nearLo nearSpan nearHi nearMiss noEscape
  by_contra thirdMiss
  apply no_escape_after_east_prefix path noEscape
  apply escape_if_every_first_continuation_escapes (by norm_num [eastFarBranchNearBounce])
  intro i s next
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact rising_left_continuation_escapes geo next.1 rfl
      (far_branch_near_left_contact_above geo heightHi yLow next.1)
  · have eq := side_at_closed_point geo.right next.1.2.1
    norm_num [eastFarBranchNearBounce,advance,sideValue] at eq
    exact (by linarith only [eq,next.1.1,nearHigh] : False).elim
  · have eq := level_at_closed_point geo.near next.1.2.1
    norm_num [eastFarBranchNearBounce,advance] at eq
    exact (by linarith only [eq,next.1.1] : False).elim
  · have eq := level_at_closed_point geo.far next.1.2.1
    norm_num [eastFarBranchNearBounce,advance] at eq
    have atPoint : advance (eastFarBranchNearBounce y K).origin
        (eastFarBranchNearBounce y K).direction s=(eastThirdFarX y K,K) := by
      apply Prod.ext <;>
        (norm_num [eastFarBranchNearBounce,advance,eastThirdFarX]; linarith only [eq])
    exact (thirdMiss (atPoint ▸ next.1.2.1)).elim

#print axioms east_far_probe_forces_third_far_landing

noncomputable def eastThirdFarBounce (y K : ℝ) : Ray :=
  ⟨(eastThirdFarX y K,K),(-(79879/389),-(128520/389))⟩

private theorem far_branch_third_far_first {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (heightHi : K≤28/5)
    (yLow : (39/40:ℝ)≤y) (nearHigh : eastFarBranchNearX y K≤(8/5:ℝ))
    (third : (eastThirdFarX y K,K)∈(ms 3).closedSegment) :
    ∃ t, ClosedFirst ms (eastFarBranchNearBounce y K) 3 t ∧
      afterHit (eastFarBranchNearBounce y K) (ms 3) t=eastThirdFarBounce y K := by
  let T := (K-1)/(128520/389)
  have pos : 0<T := div_pos (sub_pos.mpr geo.heights) (by norm_num)
  have atPoint : advance (eastFarBranchNearBounce y K).origin
      (eastFarBranchNearBounce y K).direction T=(eastThirdFarX y K,K) := by
    apply Prod.ext <;> dsimp only [eastFarBranchNearBounce,advance,eastThirdFarX,T] <;> ring
  have contact : ClosedContact (eastFarBranchNearBounce y K) (ms 3) T :=
    ⟨pos,atPoint.symm ▸ third,transverse_to_horizontal geo.far (by norm_num [eastFarBranchNearBounce])⟩
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro i t before hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have high := far_branch_near_left_contact_above geo heightHi yLow hit
      norm_num [eastFarBranchNearBounce,advance] at high
      norm_num [T] at before
      linarith only [high,before]
    · have eq := side_at_closed_point geo.right hit.2.1
      norm_num [eastFarBranchNearBounce,advance,sideValue] at eq
      linarith only [eq,hit.1,nearHigh]
    · have eq := level_at_closed_point geo.near hit.2.1
      norm_num [eastFarBranchNearBounce,advance] at eq
      linarith only [eq,hit.1]
    · exact before.ne (closed_contact_time_unique hit contact)
  · exact ray_eq atPoint (reflected_base geo.far (-(79879/389)) (128520/389))

/-- Left-support height after the third far rebound of the horizontal probe. -/
noncomputable def eastFarBranchLeftHeight (y K : ℝ) : ℝ :=
  ((79879/128520)*K-eastThirdFarX y K)/(79879/128520+3/5)

theorem east_far_branch_left_height_between {y K : ℝ}
    (heightLo : 3≤K) (heightHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1) :
    1<eastFarBranchLeftHeight y K ∧ eastFarBranchLeftHeight y K<K := by
  constructor <;> norm_num [eastFarBranchLeftHeight,eastThirdFarX,eastFarBranchNearX,eastSecondFarX] <;>
    linarith only [heightLo,heightHi,yLow,below]

/-- If the left mirror misses the downward ray after the third far rebound,
the ray escapes. Both the near crossing and the right-support crossing are
outside any mirror starting in the nonnegative range. -/
theorem east_far_probe_forces_higher_left_contact
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : 3≤K) (heightHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (nearMin : 0≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearSpan : (8/5:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (rightLo : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ((-(3/5))*eastFarBranchLeftHeight y K,eastFarBranchLeftHeight y K)∈(ms 0).closedSegment := by
  obtain ⟨path,nearHigh⟩ := east_far_branch_path_to_near geo heightLo heightHi yLow below
    left right nearLo nearSpan nearHi nearMiss noEscape
  have third := east_far_probe_forces_third_far_landing geo heightLo heightHi yLow below left right
    nearLo nearSpan nearHi nearMiss noEscape
  obtain ⟨t,first,bounce⟩ := far_branch_third_far_first geo heightHi yLow nearHigh third
  have prefixPath : ClosedFollows ms (1::3::1::3::2::3::[]) (eastLaunch x y)
      (eastThirdFarBounce y K) :=
    append_probe_path path (.hit first (by rw [bounce]; exact .nil _))
  by_contra miss
  apply no_escape_after_east_prefix prefixPath noEscape
  apply escape_if_every_first_continuation_escapes (by norm_num [eastThirdFarBounce])
  intro i s next
  rcases index_values i with rfl | rfl | rfl | rfl
  · have eq := side_at_closed_point geo.left next.1.2.1
    norm_num [eastThirdFarBounce,advance,sideValue] at eq
    have land : advance (eastThirdFarBounce y K).origin (eastThirdFarBounce y K).direction s=
        ((-(3/5))*eastFarBranchLeftHeight y K,eastFarBranchLeftHeight y K) := by
      apply Prod.ext <;>
        (norm_num [eastThirdFarBounce,advance,eastFarBranchLeftHeight]; linarith only [eq])
    exact (miss (land ▸ next.1.2.1)).elim
  · have eq := side_at_closed_point geo.right next.1.2.1
    have above := rightLo.trans (height_range next.1.2.1).1
    change 0≤(advance (eastThirdFarBounce y K).origin (eastThirdFarBounce y K).direction s).2 at above
    norm_num [eastThirdFarBounce,advance,sideValue,eastThirdFarX,eastFarBranchNearX,eastSecondFarX] at eq
    norm_num [eastThirdFarBounce,advance] at above
    exact (by linarith only [eq,above,heightLo,below] : False).elim
  · have level := level_at_closed_point geo.near next.1.2.1
    have land : ((advance (eastThirdFarBounce y K).origin (eastThirdFarBounce y K).direction s).1,1)∈
        (ms 2).closedSegment := by rw [←level]; exact next.1.2.1
    have bound := nearMin.trans ((ObtuseCornerReduction.horizontal_closed geo.near _).mp land).1
    norm_num [eastThirdFarBounce,advance] at level
    norm_num [eastThirdFarBounce,advance,eastThirdFarX,eastFarBranchNearX,eastSecondFarX] at bound
    exact (by linarith only [level,bound,heightLo,below] : False).elim
  · have eq := level_at_closed_point geo.far next.1.2.1
    norm_num [eastThirdFarBounce,advance] at eq
    exact (by linarith only [eq,next.1.1] : False).elim

#print axioms east_far_probe_forces_higher_left_contact

/-- If the horizontal probe takes the far branch, the entire interval
between its third and first far landings must be part of the far mirror. -/
theorem east_far_probe_forces_extended_far_span
    {ms : Fin 4 → Mirror} {K x y z : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : 3≤K) (heightHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearSpan : (8/5:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (nearMiss : (eastLanding y 1,1)∉(ms 2).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    (bounds : z∈Set.Icc (eastThirdFarX y K) (eastLanding y K)) :
    (z,K)∈(ms 3).closedSegment := by
  have yPos := (by norm_num : (0:ℝ)<39/40).trans_le yLow
  have first := (east_probe_forces_a_cap_landing geo yPos below left right noEscape).resolve_left nearMiss
  have third := east_far_probe_forces_third_far_landing geo heightLo heightHi yLow below left right
    nearLo nearSpan nearHi nearMiss noEscape
  exact (ObtuseCornerReduction.horizontal_closed geo.far z).mpr
    ⟨((ObtuseCornerReduction.horizontal_closed geo.far _).mp third).1.trans bounds.1,
     bounds.2.trans ((ObtuseCornerReduction.horizontal_closed geo.far _).mp first).2⟩

#print axioms east_far_probe_forces_extended_far_span

/-- At the intermediate heights the extended span is at least two and
a half times the normalized near height. -/
theorem east_extended_far_span_width {y K : ℝ} (below : y<1) (heightLo : 3≤K) :
    (5/2:ℝ)≤eastLanding y K-eastThirdFarX y K := by
  norm_num [eastLanding,eastThirdFarX,eastFarBranchNearX,eastSecondFarX]
  linarith only [below,heightLo]

#print axioms east_extended_far_span_width

/-- The fifth contact height on the near branch, when the right tilt
contains the point reached after the second near reflection. -/
noncomputable def eastThirdRightHeight (y : ℝ) : ℝ :=
  1-(151321/138605)*(1-y)

private theorem no_tilt_contact_of_positive_rate {m : Mirror} {k t : ℝ} {r : Ray}
    (line : side m k 0) (start : 0≤sideValue k r.origin)
    (rate : 0<sideValue k r.direction) (hit : ClosedContact r m t) : False := by
  have eq := side_at_closed_point line hit.2.1
  rw [sideValue_advance] at eq
  linarith only [eq,start,mul_pos hit.1 rate]

private theorem near_contact_outside_right_is_impossible {ms : Fin 4 → Mirror} {K : ℝ} {z : Point}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (hit : z∈(ms 2).closedSegment) (exterior : 0<sideValue (17/10) z) : False := by
  have level := level_at_closed_point geo.near hit
  have onNear : (z.1,1)∈(ms 2).closedSegment := by rw [←level]; exact hit
  have upper := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp onNear).2.trans nearHi
  norm_num [sideValue,level] at exterior
  linarith only [upper,exterior]

private theorem right_exterior_at_near_misses {ms : Fin 4 → Mirror} {K t : ℝ} {r : Ray}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (start : 0≤sideValue (17/10) r.origin) (rate : 0<sideValue (17/10) r.direction)
    (hit : ClosedContact r (ms 2) t) : False := by
  apply near_contact_outside_right_is_impossible geo nearHi hit.2.1
  rw [sideValue_advance]
  exact add_pos_of_nonneg_of_pos start (mul_pos hit.1 rate)

private theorem far_rebound_right_exterior_escapes {ms : Fin 4 → Mirror} {K t : ℝ} {r : Ray}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (up : 0<r.direction.2) (hit : ClosedContact r (ms 3) t)
    (aLeft : 0≤sideValue (-(3/5)) (advance r.origin r.direction t))
    (aRight : 0≤sideValue (17/10) (advance r.origin r.direction t))
    (downLeft : 0<sideValue (-(3/5)) (r.direction.1,-r.direction.2))
    (downRight : 0<sideValue (17/10) (r.direction.1,-r.direction.2)) :
    EscapesWithReflectingTips ms (afterHit r (ms 3) t) := by
  let a := afterHit r (ms 3) t
  have direction : a.direction=(r.direction.1,-r.direction.2) := by
    change reflected (ms 3) r.direction=_
    simpa only [Prod.eta] using reflected_base geo.far r.direction.1 r.direction.2
  have level : a.origin.2=K := level_at_closed_point geo.far hit.2.1
  have down : a.direction.2<0 := by rw [direction]; exact neg_neg_of_pos up
  apply escape_if_every_first_continuation_escapes
    (r := a) (fun eq => down.ne (congrArg Prod.snd eq))
  intro j s next
  rcases index_values j with rfl | rfl | rfl | rfl
  · exact (no_tilt_contact_of_positive_rate geo.left aLeft (by rwa [direction]) next.1).elim
  · exact (no_tilt_contact_of_positive_rate geo.right aRight (by rwa [direction]) next.1).elim
  · exact (right_exterior_at_near_misses geo nearHi aRight (by rwa [direction]) next.1).elim
  · have eq := level_at_closed_point geo.far next.1.2.1
    change a.origin.2+s*a.direction.2=K at eq
    exact (by linarith only [eq,level,mul_neg_of_pos_of_neg next.1.1 down] : False).elim

private theorem northeast_exterior_escapes {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (up : 0<r.direction.2)
    (leftStart : 0≤sideValue (-(3/5)) r.origin) (rightStart : 0≤sideValue (17/10) r.origin)
    (leftRate : 0<sideValue (-(3/5)) r.direction) (rightRate : 0<sideValue (17/10) r.direction)
    (downLeft : 0<sideValue (-(3/5)) (r.direction.1,-r.direction.2))
    (downRight : 0<sideValue (17/10) (r.direction.1,-r.direction.2)) :
    EscapesWithReflectingTips ms r := by
  apply escape_if_every_first_continuation_escapes (fun eq => up.ne' (congrArg Prod.snd eq))
  intro i t first
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact (no_tilt_contact_of_positive_rate geo.left leftStart leftRate first.1).elim
  · exact (no_tilt_contact_of_positive_rate geo.right rightStart rightRate first.1).elim
  · exact (right_exterior_at_near_misses geo nearHi rightStart rightRate first.1).elim
  · refine far_rebound_right_exterior_escapes geo nearHi up first.1 ?_ ?_ downLeft downRight
    · rw [sideValue_advance]
      exact add_nonneg leftStart (mul_nonneg first.1.1.le leftRate.le)
    · rw [sideValue_advance]
      exact add_nonneg rightStart (mul_nonneg first.1.1.le rightRate.le)

private theorem ascending_exit_if_right_crossing_missed {ms : Fin 4 → Mirror} {K T : ℝ} {r : Ray}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (up : 0<r.direction.2)
    (leftStart : 0≤sideValue (-(3/5)) r.origin)
    (leftRate : 0<sideValue (-(3/5)) r.direction) (rightRate : 0<sideValue (17/10) r.direction)
    (downLeft : 0<sideValue (-(3/5)) (r.direction.1,-r.direction.2))
    (downRight : 0<sideValue (17/10) (r.direction.1,-r.direction.2))
    (crossBelow : (advance r.origin r.direction T).2<1)
    (crossing : sideValue (17/10) (advance r.origin r.direction T)=0)
    (rightMiss : ∀ t, ¬ClosedContact r (ms 1) t) :
    EscapesWithReflectingTips ms r := by
  have outside {t : ℝ} (above : 1≤(advance r.origin r.direction t).2) :
      0<sideValue (17/10) (advance r.origin r.direction t) := by
    have earlier : T<t := by
      by_contra! earlier
      have order := mul_le_mul_of_nonneg_right earlier up.le
      change r.origin.2+T*r.direction.2<1 at crossBelow
      change 1≤r.origin.2+t*r.direction.2 at above
      linarith only [crossBelow,above,order]
    rw [sideValue_advance] at crossing ⊢
    linarith only [crossing,mul_pos (sub_pos.mpr earlier) rightRate]
  apply escape_if_every_first_continuation_escapes (fun eq => up.ne' (congrArg Prod.snd eq))
  intro i t first
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact (no_tilt_contact_of_positive_rate geo.left leftStart leftRate first.1).elim
  · exact (rightMiss t first.1).elim
  · have level := level_at_closed_point geo.near first.1.2.1
    exact (near_contact_outside_right_is_impossible geo nearHi first.1.2.1 (outside level.ge)).elim
  · have level := level_at_closed_point geo.far first.1.2.1
    apply far_rebound_right_exterior_escapes geo nearHi up first.1 ?_ ?_ downLeft downRight
    · rw [sideValue_advance]
      exact add_nonneg leftStart (mul_nonneg first.1.1.le leftRate.le)
    · exact (outside (by rw [level]; exact geo.heights.le)).le

private theorem third_near_return_left_escapes
    {ms : Fin 4 → Mirror} {K y t : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yLow : (39/40:ℝ)≤y)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (hit : ClosedContact (eastSecondNearBounce y) (ms 0) t) :
    EscapesWithReflectingTips ms (afterHit (eastSecondNearBounce y) (ms 0) t) := by
  let a := afterHit (eastSecondNearBounce y) (ms 0) t
  have onLeft : sideValue (-(3/5):ℝ) a.origin=0 := side_at_closed_point geo.left hit.2.1
  have yNeg : a.origin.2<0 := by
    have eq := onLeft
    norm_num [a,afterHit,eastSecondNearBounce,eastSecondNearX,advance,sideValue] at eq
    norm_num [a,afterHit,eastSecondNearBounce,advance]
    linarith only [eq,yLow]
  have sideRight : 0≤sideValue (17/10:ℝ) a.origin := by
    norm_num [sideValue] at onLeft ⊢
    linarith only [onLeft,yNeg]
  have direction : a.direction=((2566832/6613),170025/6613) := by
    obtain ⟨vx,vy⟩ := reflection_coordinates geo.left (-(79879/389),-(128520/389))
    norm_num at vx vy
    change reflected (ms 0) (-(79879/389),-(128520/389))=_
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])
  exact northeast_exterior_escapes geo nearHi
    (by rw [direction]; norm_num) onLeft.ge sideRight
    (by rw [direction]; norm_num [sideValue]) (by rw [direction]; norm_num [sideValue])
    (by rw [direction]; norm_num [sideValue]) (by rw [direction]; norm_num [sideValue])

/-- Missing the fifth contact makes the near-branch probe escape. Thus
a candidate trap must include a further, lower point on the right tilt. -/
theorem east_near_probe_forces_third_right_contact
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yLow : (39/40:ℝ)≤y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ((17/10)*eastThirdRightHeight y,eastThirdRightHeight y)∈(ms 1).closedSegment := by
  by_contra rightMiss
  have path := east_near_probe_has_four_forced_reflections geo yLow below left right
    nearLo noEscape near
  have escape : EscapesWithReflectingTips ms (eastSecondNearBounce y) := by
    apply escape_if_every_first_continuation_escapes (by norm_num [eastSecondNearBounce])
    intro i t first
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact third_near_return_left_escapes geo yLow nearHi first.1
    · have eq := side_at_closed_point geo.right first.1.2.1
      norm_num [eastSecondNearBounce,eastSecondNearX,advance,sideValue] at eq
      have target : advance (eastSecondNearBounce y).origin (eastSecondNearBounce y).direction t=
          ((17/10)*eastThirdRightHeight y,eastThirdRightHeight y) := by
        apply Prod.ext <;>
          (norm_num [eastSecondNearBounce,eastSecondNearX,eastThirdRightHeight,advance]; linarith only [eq])
      exact (rightMiss (target ▸ first.1.2.1)).elim
    · have eq := level_at_closed_point geo.near first.1.2.1
      norm_num [eastSecondNearBounce,advance] at eq
      exact (by linarith only [eq,first.1.1] : False).elim
    · have eq := level_at_closed_point geo.far first.1.2.1
      norm_num [eastSecondNearBounce,advance] at eq
      exact (by linarith only [eq,first.1.1,geo.heights] : False).elim
  obtain ⟨word,a,tail,moving,clear⟩ := escape
  exact noEscape ⟨(389,0),by norm_num,_,a,append_probe_path path tail,moving,clear⟩

#print axioms east_near_probe_forces_third_right_contact

noncomputable def eastThirdRightBounce (y : ℝ) : Ray :=
  ⟨((17/10)*eastThirdRightHeight y,eastThirdRightHeight y),
    (-(58793931/151321),-(2868580/151321))⟩

/-- The left contact reached immediately after the third right reflection. -/
noncomputable def eastNearBranchLeftHeight (y : ℝ) : ℝ :=
  (53917345/60515079)*eastThirdRightHeight y

noncomputable def eastNearBranchLeftBounce (y : ℝ) : Ray :=
  ⟨((-(3/5))*eastNearBranchLeftHeight y,eastNearBranchLeftHeight y),
    (513380148/2572457,858960325/2572457)⟩

/-- The far crossing after the sixth reflection of the near branch. -/
noncomputable def eastNearBranchFarX (y K : ℝ) : ℝ :=
  (-(3/5))*eastNearBranchLeftHeight y+
    (513380148/858960325)*(K-eastNearBranchLeftHeight y)

private theorem east_third_right_first {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yLow : (39/40:ℝ)≤y) (below : y<1)
    (present : ((17/10)*eastThirdRightHeight y,eastThirdRightHeight y)∈(ms 1).closedSegment) :
    ∃ t, ClosedFirst ms (eastSecondNearBounce y) 1 t ∧
      afterHit (eastSecondNearBounce y) (ms 1) t=eastThirdRightBounce y := by
  let T := (151321/138605)*(1-y)/(128520/389)
  have pos : 0<T := div_pos (mul_pos (by norm_num) (sub_pos.mpr below)) (by norm_num)
  have atPoint : advance (eastSecondNearBounce y).origin (eastSecondNearBounce y).direction T=
      ((17/10)*eastThirdRightHeight y,eastThirdRightHeight y) := by
    apply Prod.ext <;>
      dsimp only [eastSecondNearBounce,advance,eastSecondNearX,eastThirdRightHeight,T] <;> ring
  have contact : ClosedContact (eastSecondNearBounce y) (ms 1) T :=
    ⟨pos,atPoint.symm ▸ present,
      transverse_to_tilt geo.right (by norm_num [eastSecondNearBounce,sideValue])⟩
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      norm_num [eastSecondNearBounce,eastSecondNearX,advance,sideValue] at eq
      norm_num [T] at earlier
      linarith only [eq,earlier,yLow]
    · exact earlier.ne (closed_contact_time_unique hit contact)
    · have eq := level_at_closed_point geo.near hit.2.1
      norm_num [eastSecondNearBounce,advance] at eq
      linarith only [eq,hit.1]
    · have eq := level_at_closed_point geo.far hit.2.1
      norm_num [eastSecondNearBounce,advance] at eq
      linarith only [eq,hit.1,geo.heights]
  · obtain ⟨vx,vy⟩ := reflection_coordinates geo.right (-(79879/389),-(128520/389))
    norm_num at vx vy
    apply ray_eq atPoint
    change reflected (ms 1) (-(79879/389),-(128520/389))=(-(58793931/151321),-(2868580/151321))
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])

private theorem east_near_branch_left_first {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (apex : (0,0)∈(ms 0).closedSegment) (nearCorner : (-(3/5),1)∈(ms 0).closedSegment) :
    ∃ t, ClosedFirst ms (eastThirdRightBounce y) 0 t ∧
      afterHit (eastThirdRightBounce y) (ms 0) t=eastNearBranchLeftBounce y := by
  let T := (3480383/605150790)*eastThirdRightHeight y
  have rightPos : 0<eastThirdRightHeight y := by
    norm_num [eastThirdRightHeight]
    linarith only [yLow]
  have rightBelow : eastThirdRightHeight y<1 := by
    norm_num [eastThirdRightHeight]
    linarith only [below]
  have pos : 0<T := mul_pos (by norm_num) rightPos
  have leftPos : 0<eastNearBranchLeftHeight y := by
    norm_num [eastNearBranchLeftHeight]
    linarith only [rightPos]
  have leftBelow : eastNearBranchLeftHeight y<1 := by
    norm_num [eastNearBranchLeftHeight]
    linarith only [rightBelow]
  have atPoint : advance (eastThirdRightBounce y).origin (eastThirdRightBounce y).direction T=
      ((-(3/5))*eastNearBranchLeftHeight y,eastNearBranchLeftHeight y) := by
    apply Prod.ext <;>
      dsimp only [eastThirdRightBounce,advance,eastNearBranchLeftHeight,T] <;> ring
  have present := tilted_closed geo.left ((height_range apex).1.trans leftPos.le)
    (leftBelow.le.trans (height_range nearCorner).2)
  have contact : ClosedContact (eastThirdRightBounce y) (ms 0) T :=
    ⟨pos,atPoint.symm ▸ present,transverse_to_tilt geo.left (by norm_num [eastThirdRightBounce,sideValue])⟩
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact earlier.ne (closed_contact_time_unique hit contact)
    · have eq := side_at_closed_point geo.right hit.2.1
      norm_num [eastThirdRightBounce,advance,sideValue] at eq
      linarith only [eq,hit.1]
    · have eq := level_at_closed_point geo.near hit.2.1
      norm_num [eastThirdRightBounce,advance] at eq
      linarith only [eq,hit.1,rightBelow]
    · have eq := level_at_closed_point geo.far hit.2.1
      norm_num [eastThirdRightBounce,advance] at eq
      linarith only [eq,hit.1,rightBelow,geo.heights]
  · obtain ⟨vx,vy⟩ := reflection_coordinates geo.left (-(58793931/151321),-(2868580/151321))
    norm_num at vx vy
    apply ray_eq atPoint
    change reflected (ms 0) (-(58793931/151321),-(2868580/151321))=(513380148/2572457,858960325/2572457)
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])

/-- A trap in the near branch must carry the eastbound launch through
six reflections, then cover its next landing on the far mirror. -/
theorem east_near_probe_forces_far_landing_after_six
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yLow : (39/40:ℝ)≤y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (nearMin : 0≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ClosedFollows ms [1,2,1,2,1,0] (eastLaunch x y) (eastNearBranchLeftBounce y) ∧
    (eastNearBranchFarX y K,K)∈(ms 3).closedSegment := by
  have yPos := (by norm_num : (0:ℝ)<39/40).trans_le yLow
  obtain ⟨corner,_,_⟩ := corners_of_no_fan geo (by norm_num) (by norm_num)
    yPos below (by norm_num) left right disjoint (no_fan_of_no_escape noEscape)
  have leftCorner : (-(3/5),1)∈(ms 0).closedSegment := by simpa using corner
  have path := east_near_probe_has_four_forced_reflections geo yLow below left right
    nearLo noEscape near
  have fifth := east_near_probe_forces_third_right_contact geo yLow below left right
    nearLo nearHi near noEscape
  obtain ⟨t,firstRight,rightBounce⟩ := east_third_right_first geo yLow below fifth
  obtain ⟨s,firstLeft,leftBounce⟩ := east_near_branch_left_first geo yLow below apex leftCorner
  have prefixPath : ClosedFollows ms [1,2,1,2,1,0] (eastLaunch x y) (eastNearBranchLeftBounce y) :=
    append_probe_path path (.hit firstRight (by rw [rightBounce]; exact .hit firstLeft (by rw [leftBounce]; exact .nil _)))
  refine ⟨prefixPath,?_⟩
  by_contra miss
  have clearRay : EscapesWithReflectingTips ms (eastNearBranchLeftBounce y) := by
    apply escape_if_every_first_continuation_escapes (by norm_num [eastNearBranchLeftBounce])
    intro i u next
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left next.1.2.1
      norm_num [eastNearBranchLeftBounce,advance,sideValue] at eq
      exact (by linarith only [eq,next.1.1] : False).elim
    · have eq := side_at_closed_point geo.right next.1.2.1
      norm_num [eastNearBranchLeftBounce,advance,sideValue,eastNearBranchLeftHeight,eastThirdRightHeight] at eq
      exact (by linarith only [eq,next.1.1,yLow] : False).elim
    · have level := level_at_closed_point geo.near next.1.2.1
      have hit : ((advance (eastNearBranchLeftBounce y).origin (eastNearBranchLeftBounce y).direction u).1,1)∈
          (ms 2).closedSegment := by rw [←level]; exact next.1.2.1
      have lower := nearMin.trans ((ObtuseCornerReduction.horizontal_closed geo.near _).mp hit).1
      norm_num [eastNearBranchLeftBounce,advance,eastNearBranchLeftHeight,eastThirdRightHeight] at level lower
      exact (by linarith only [level,lower,yLow] : False).elim
    · have level := level_at_closed_point geo.far next.1.2.1
      norm_num [eastNearBranchLeftBounce,advance] at level
      have atPoint : advance (eastNearBranchLeftBounce y).origin (eastNearBranchLeftBounce y).direction u=
          (eastNearBranchFarX y K,K) := by
        apply Prod.ext <;> (norm_num [eastNearBranchLeftBounce,advance,eastNearBranchFarX]; linarith only [level])
      exact (miss (atPoint ▸ next.1.2.1)).elim
  obtain ⟨word,a,tail,moving,clear⟩ := clearRay
  exact noEscape ⟨(389,0),by norm_num,_,a,append_probe_path prefixPath tail,moving,clear⟩

#print axioms east_near_probe_forces_far_landing_after_six

private theorem descending_left_exterior_escapes {ms : Fin 4 → Mirror} {K t : ℝ} {r : Ray}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (east : 0<r.direction.1) (down : r.direction.2<0)
    (incoming : sideValue (-(3/5)) r.direction<0)
    (below : (advance r.origin r.direction t).2<0) (hit : ClosedContact r (ms 0) t) :
    EscapesWithReflectingTips ms (afterHit r (ms 0) t) := by
  let a := afterHit r (ms 0) t
  have startLeft : sideValue (-(3/5):ℝ) a.origin=0 := side_at_closed_point geo.left hit.2.1
  have aBelow : a.origin.2<0 := below
  have startRight : 0≤sideValue (17/10) a.origin := by
    norm_num [sideValue] at startLeft ⊢
    linarith only [startLeft,aBelow]
  have rateLeft : 0<sideValue (-(3/5)) a.direction := by
    change 0<sideValue (-(3/5)) (reflected (ms 0) r.direction)
    rw [own_turn geo.left r.direction]
    exact neg_pos.mpr incoming
  obtain ⟨vx,vy⟩ := reflection_coordinates geo.left r.direction
  change a.direction.1*(1+(-(3/5))*(-(3/5)))=_ at vx
  change a.direction.2*(1+(-(3/5))*(-(3/5)))=_ at vy
  norm_num [sideValue] at vx vy incoming
  have aDown : a.direction.2<0 := by linarith only [vy,east,down]
  have rateRight : 0<sideValue (17/10) a.direction := by
    norm_num [sideValue]
    linarith only [vx,down,incoming,aDown]
  refine ⟨[],a,.nil _,fun eq => aDown.ne (congrArg Prod.snd eq),?_⟩
  intro i s next
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact no_tilt_contact_of_positive_rate geo.left startLeft.ge rateLeft next
  · exact no_tilt_contact_of_positive_rate geo.right startRight rateRight next
  · have eq := level_at_closed_point geo.near next.2.1
    change a.origin.2+s*a.direction.2=1 at eq
    linarith only [eq,aBelow,mul_neg_of_pos_of_neg next.1 aDown]
  · have eq := level_at_closed_point geo.far next.2.1
    change a.origin.2+s*a.direction.2=K at eq
    linarith only [eq,aBelow,mul_neg_of_pos_of_neg next.1 aDown,geo.heights]

private theorem downward_far_exit_if_right_missed {ms : Fin 4 → Mirror} {K T : ℝ} {r : Ray}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (atFar : r.origin.2=K) (startX : 0≤r.origin.1) (east : 0<r.direction.1)
    (down : r.direction.2<0) (leftRate : sideValue (-(3/5)) r.direction<0)
    (above : 1<(advance r.origin r.direction T).2)
    (atRight : sideValue (17/10) (advance r.origin r.direction T)=0)
    (rightMiss : ∀ t, ¬ClosedContact r (ms 1) t) :
    EscapesWithReflectingTips ms r := by
  apply escape_if_every_first_continuation_escapes (fun eq => down.ne (congrArg Prod.snd eq))
  intro i t first
  rcases index_values i with rfl | rfl | rfl | rfl
  · have side := side_at_closed_point geo.left first.1.2.1
    have below : (advance r.origin r.direction t).2<0 := by
      have xPos : 0<(advance r.origin r.direction t).1 :=
        add_pos_of_nonneg_of_pos startX (mul_pos first.1.1 east)
      norm_num [sideValue] at side
      linarith only [xPos,side]
    exact descending_left_exterior_escapes geo east down leftRate below first.1
  · exact (rightMiss t first.1).elim
  · have level := level_at_closed_point geo.near first.1.2.1
    have later : T<t := by
      by_contra! earlier
      have order := mul_le_mul_of_nonpos_right earlier down.le
      change 1<r.origin.2+T*r.direction.2 at above
      change r.origin.2+t*r.direction.2=1 at level
      linarith only [order,above,level]
    have rightRate : 0<sideValue (17/10) r.direction := by
      norm_num [sideValue]
      linarith only [east,down]
    have outside : 0<sideValue (17/10) (advance r.origin r.direction t) := by
      rw [sideValue_advance] at atRight ⊢
      linarith only [atRight,mul_pos (sub_pos.mpr later) rightRate]
    have hit : ((advance r.origin r.direction t).1,1)∈(ms 2).closedSegment := by
      rw [←level]
      exact first.1.2.1
    have bound := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp hit).2.trans nearHi
    norm_num [sideValue,level] at outside
    exact (by linarith only [outside,bound] : False).elim
  · have eq := level_at_closed_point geo.far first.1.2.1
    change r.origin.2+t*r.direction.2=K at eq
    exact (by linarith only [eq,atFar,mul_neg_of_pos_of_neg first.1.1 down] : False).elim

noncomputable def eastNearBranchFarBounce (y K : ℝ) : Ray :=
  ⟨(eastNearBranchFarX y K,K),(513380148/2572457,-(858960325/2572457))⟩

noncomputable def eastNearBranchFarReturnHeight (y K : ℝ) : ℝ :=
  (eastNearBranchFarX y K+(513380148/858960325)*K)/((17/10)+(513380148/858960325))

private theorem east_near_branch_far_first
    {ms : Fin 4 → Mirror} {K y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yLow : (39/40:ℝ)≤y) (below : y<1)
    (nearMin : 0≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (far : (eastNearBranchFarX y K,K)∈(ms 3).closedSegment) :
    ∃ t, ClosedFirst ms (eastNearBranchLeftBounce y) 3 t ∧
      afterHit (eastNearBranchLeftBounce y) (ms 3) t=eastNearBranchFarBounce y K := by
  let T := (K-eastNearBranchLeftHeight y)/(858960325/2572457)
  have lower : eastNearBranchLeftHeight y<1 := by
    norm_num [eastNearBranchLeftHeight,eastThirdRightHeight]
    linarith only [below]
  have pos : 0<T := div_pos (sub_pos.mpr (lower.trans geo.heights)) (by norm_num)
  have atPoint : advance (eastNearBranchLeftBounce y).origin (eastNearBranchLeftBounce y).direction T=
      (eastNearBranchFarX y K,K) := by
    apply Prod.ext <;> dsimp only [eastNearBranchLeftBounce,advance,eastNearBranchFarX,T] <;> ring
  have touch : ClosedContact (eastNearBranchLeftBounce y) (ms 3) T :=
    ⟨pos,atPoint.symm ▸ far,transverse_to_horizontal geo.far (by norm_num [eastNearBranchLeftBounce])⟩
  refine ⟨T,⟨touch,?_⟩,?_⟩
  · intro i t before hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      norm_num [eastNearBranchLeftBounce,advance,sideValue] at eq
      linarith only [eq,hit.1]
    · have eq := side_at_closed_point geo.right hit.2.1
      norm_num [eastNearBranchLeftBounce,advance,sideValue,eastNearBranchLeftHeight,eastThirdRightHeight] at eq
      linarith only [eq,hit.1,yLow]
    · have level := level_at_closed_point geo.near hit.2.1
      have actual : ((advance (eastNearBranchLeftBounce y).origin (eastNearBranchLeftBounce y).direction t).1,1)∈
          (ms 2).closedSegment := by rw [←level]; exact hit.2.1
      have lower := nearMin.trans ((ObtuseCornerReduction.horizontal_closed geo.near _).mp actual).1
      norm_num [eastNearBranchLeftBounce,advance,eastNearBranchLeftHeight,eastThirdRightHeight] at level lower
      linarith only [level,lower,yLow]
    · exact before.ne (closed_contact_time_unique hit touch)
  · exact ray_eq atPoint (reflected_base geo.far (513380148/2572457) (858960325/2572457))

noncomputable def eastNearBranchFarRightBounce (y K : ℝ) : Ray :=
  ⟨((17/10)*eastNearBranchFarReturnHeight y K,eastNearBranchFarReturnHeight y K),
    (-(1288768/6613),2226345/6613)⟩

/-- A second far contact on the branch that initially hit the near mirror. -/
noncomputable def eastNearBranchSecondFarX (y K : ℝ) : ℝ :=
  (17/10)*eastNearBranchFarReturnHeight y K-
    (1288768/2226345)*(K-eastNearBranchFarReturnHeight y K)

private theorem near_far_return_first_right
    {ms : Fin 4 → Mirror} {K y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 3≤K) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (blocked : ¬EscapesWithReflectingTips ms (eastNearBranchFarBounce y K)) :
    ∃ t, ClosedFirst ms (eastNearBranchFarBounce y K) 1 t ∧
      afterHit (eastNearBranchFarBounce y K) (ms 1) t=eastNearBranchFarRightBounce y K := by
  let r := eastNearBranchFarBounce y K
  let T := (K-eastNearBranchFarReturnHeight y K)/(858960325/2572457)
  have returnAbove : 1<eastNearBranchFarReturnHeight y K := by
    norm_num [eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight]
    linarith only [height,below]
  have returnBelow : eastNearBranchFarReturnHeight y K<K := by
    norm_num [eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight]
    linarith only [height,yLow]
  have startX : 0≤r.origin.1 := by
    norm_num [r,eastNearBranchFarBounce,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight]
    linarith only [height,below]
  have pos : 0<T := div_pos (sub_pos.mpr returnBelow) (by norm_num)
  have atPoint : advance r.origin r.direction T=
      ((17/10)*eastNearBranchFarReturnHeight y K,eastNearBranchFarReturnHeight y K) := by
    apply Prod.ext <;>
      dsimp only [r,eastNearBranchFarBounce,advance,eastNearBranchFarReturnHeight,T] <;> ring
  have present : ((17/10)*eastNearBranchFarReturnHeight y K,eastNearBranchFarReturnHeight y K)∈
      (ms 1).closedSegment := by
    by_contra miss
    apply blocked
    refine downward_far_exit_if_right_missed (r := r) geo nearHi rfl startX
      (by norm_num [r,eastNearBranchFarBounce]) (by norm_num [r,eastNearBranchFarBounce])
      (by norm_num [r,eastNearBranchFarBounce,sideValue])
      (by rwa [atPoint]) (by rw [atPoint]; simp [sideValue]) ?_
    intro t hit
    have eq := side_at_closed_point geo.right hit.2.1
    norm_num [r,eastNearBranchFarBounce,advance,sideValue] at eq
    have atContact : advance r.origin r.direction t=
        ((17/10)*eastNearBranchFarReturnHeight y K,eastNearBranchFarReturnHeight y K) := by
      apply Prod.ext <;>
        (norm_num [r,eastNearBranchFarBounce,advance,eastNearBranchFarReturnHeight];
          linarith only [eq])
    exact miss (atContact ▸ hit.2.1)
  have touch : ClosedContact r (ms 1) T :=
    ⟨pos,atPoint.symm ▸ present,transverse_to_tilt geo.right (by norm_num [r,eastNearBranchFarBounce,sideValue])⟩
  refine ⟨T,⟨touch,?_⟩,?_⟩
  · intro i t before hit
    have levelAbove : 1<K-t*(858960325/2572457) := by
      norm_num [T] at before
      linarith only [before,returnAbove]
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      change 0≤eastNearBranchFarX y K at startX
      norm_num [r,eastNearBranchFarBounce,advance,sideValue] at eq
      linarith only [eq,levelAbove,startX,hit.1]
    · exact before.ne (closed_contact_time_unique hit touch)
    · have eq := level_at_closed_point geo.near hit.2.1
      norm_num [r,eastNearBranchFarBounce,advance] at eq
      linarith only [levelAbove,eq]
    · have eq := level_at_closed_point geo.far hit.2.1
      norm_num [r,eastNearBranchFarBounce,advance] at eq
      linarith only [eq,hit.1]
  · obtain ⟨vx,vy⟩ := reflection_coordinates geo.right (513380148/2572457,-(858960325/2572457))
    norm_num at vx vy
    apply ray_eq atPoint
    change reflected (ms 1) (513380148/2572457,-(858960325/2572457))=
      (-(1288768/6613),2226345/6613)
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])

private theorem east_near_branch_path_to_far_right
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 3≤K) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (nearMin : 0≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ClosedFollows ms [1,2,1,2,1,0,3,1] (eastLaunch x y) (eastNearBranchFarRightBounce y K) ∧
    (eastNearBranchFarX y K,K)∈(ms 3).closedSegment ∧
    ((17/10)*eastNearBranchFarReturnHeight y K,eastNearBranchFarReturnHeight y K)∈(ms 1).closedSegment := by
  obtain ⟨path,far⟩ := east_near_probe_forces_far_landing_after_six geo yLow below
    left right apex nearMin nearLo nearHi near disjoint noEscape
  obtain ⟨u,farFirst,farBounce⟩ := east_near_branch_far_first geo yLow below nearMin far
  have farPath : ClosedFollows ms (1::2::1::2::1::0::3::[]) (eastLaunch x y)
      (eastNearBranchFarBounce y K) :=
    append_probe_path path (.hit farFirst (by rw [farBounce]; exact .nil _))
  obtain ⟨t,rightFirst,rightBounce⟩ := near_far_return_first_right geo height yLow below nearHi
    (no_escape_after_east_prefix farPath noEscape)
  have rightPath : ClosedFollows ms (1::2::1::2::1::0::3::1::[]) (eastLaunch x y)
      (eastNearBranchFarRightBounce y K) :=
    append_probe_path farPath (.hit rightFirst (by rw [rightBounce]; exact .nil _))
  have rightContact : (eastNearBranchFarRightBounce y K).origin∈(ms 1).closedSegment := by
    rw [←congrArg Ray.origin rightBounce]
    exact rightFirst.1.2.1
  exact ⟨rightPath,far,rightContact⟩

/-- The earlier near branch also forces two far landings, both reached
after the six-reflection prefix. Missing either offers an escape. -/
theorem east_near_probe_forces_two_far_landings
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 3≤K) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (nearMin : 0≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (eastNearBranchFarX y K,K)∈(ms 3).closedSegment ∧
    (eastNearBranchSecondFarX y K,K)∈(ms 3).closedSegment ∧
    ((17/10)*eastNearBranchFarReturnHeight y K,eastNearBranchFarReturnHeight y K)∈(ms 1).closedSegment := by
  obtain ⟨rightPath,far,rightContact⟩ := east_near_branch_path_to_far_right geo height yLow below
    left right apex nearMin nearLo nearHi near disjoint noEscape
  refine ⟨far,?_,rightContact⟩
  have returnAbove : 1<eastNearBranchFarReturnHeight y K := by
    norm_num [eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight]
    linarith only [height,below]
  by_contra miss
  apply no_escape_after_east_prefix rightPath noEscape
  apply escape_if_every_first_continuation_escapes (by norm_num [eastNearBranchFarRightBounce])
  intro i s next
  rcases index_values i with rfl | rfl | rfl | rfl
  · have eq := side_at_closed_point geo.left next.1.2.1
    norm_num [eastNearBranchFarRightBounce,advance,sideValue] at eq
    exact (by linarith only [eq,next.1.1,returnAbove] : False).elim
  · have eq := side_at_closed_point geo.right next.1.2.1
    norm_num [eastNearBranchFarRightBounce,advance,sideValue] at eq
    exact (by linarith only [eq,next.1.1] : False).elim
  · have eq := level_at_closed_point geo.near next.1.2.1
    change eastNearBranchFarReturnHeight y K+s*(2226345/6613)=1 at eq
    exact (by linarith only [eq,next.1.1,returnAbove] : False).elim
  · have level := level_at_closed_point geo.far next.1.2.1
    norm_num [eastNearBranchFarRightBounce,advance] at level
    have landing : advance (eastNearBranchFarRightBounce y K).origin
        (eastNearBranchFarRightBounce y K).direction s=(eastNearBranchSecondFarX y K,K) := by
      apply Prod.ext <;>
        (norm_num [eastNearBranchFarRightBounce,advance,eastNearBranchSecondFarX]; linarith only [level])
    exact (miss (landing ▸ next.1.2.1)).elim

#print axioms east_near_probe_forces_two_far_landings

noncomputable def eastNearBranchSecondFarBounce (y K : ℝ) : Ray :=
  ⟨(eastNearBranchSecondFarX y K,K),(-(1288768/6613),-(2226345/6613))⟩

private theorem near_branch_second_far_first {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (height : 3≤K)
    (yLow : (39/40:ℝ)≤y) (below : y<1)
    (far : (eastNearBranchSecondFarX y K,K)∈(ms 3).closedSegment) :
    ∃ t, ClosedFirst ms (eastNearBranchFarRightBounce y K) 3 t ∧
      afterHit (eastNearBranchFarRightBounce y K) (ms 3) t=eastNearBranchSecondFarBounce y K := by
  let T := (K-eastNearBranchFarReturnHeight y K)/(2226345/6613)
  have returnAbove : 1<eastNearBranchFarReturnHeight y K := by
    norm_num [eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight]
    linarith only [height,below]
  have returnBelow : eastNearBranchFarReturnHeight y K<K := by
    norm_num [eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight]
    linarith only [height,yLow]
  have pos : 0<T := div_pos (sub_pos.mpr returnBelow) (by norm_num)
  have atPoint : advance (eastNearBranchFarRightBounce y K).origin
      (eastNearBranchFarRightBounce y K).direction T=(eastNearBranchSecondFarX y K,K) := by
    apply Prod.ext <;> dsimp only [eastNearBranchFarRightBounce,advance,eastNearBranchSecondFarX,T] <;> ring
  have contact : ClosedContact (eastNearBranchFarRightBounce y K) (ms 3) T :=
    ⟨pos,atPoint.symm ▸ far,transverse_to_horizontal geo.far (by norm_num [eastNearBranchFarRightBounce])⟩
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro i t before hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq := side_at_closed_point geo.left hit.2.1
      norm_num [eastNearBranchFarRightBounce,advance,sideValue] at eq
      linarith only [eq,hit.1,returnAbove]
    · have eq := side_at_closed_point geo.right hit.2.1
      norm_num [eastNearBranchFarRightBounce,advance,sideValue] at eq
      linarith only [eq,hit.1]
    · have eq := level_at_closed_point geo.near hit.2.1
      norm_num [eastNearBranchFarRightBounce,advance] at eq
      linarith only [eq,hit.1,returnAbove]
    · exact before.ne (closed_contact_time_unique hit contact)
  · exact ray_eq atPoint (reflected_base geo.far (-(1288768/6613)) (2226345/6613))

noncomputable def eastNearBranchLowerLeftHeight (y K : ℝ) : ℝ :=
  ((1288768/2226345)*K-eastNearBranchSecondFarX y K)/(1288768/2226345+3/5)

noncomputable def eastNearBranchLowerLeftBounce (y K : ℝ) : Ray :=
  ⟨((-(3/5))*eastNearBranchLowerLeftHeight y K,eastNearBranchLowerLeftHeight y K),
    (43705319/112421,1520760/112421)⟩

/-- The lower right contact after the second far reflection and the ensuing left reflection. -/
noncomputable def eastNearBranchLowerRightHeight (y K : ℝ) : ℝ :=
  (44617775/41120027)*eastNearBranchLowerLeftHeight y K

theorem east_near_branch_lower_right_height_bounds {y K : ℝ}
    (heightLo : 3≤K) (heightHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1) :
    (4/5:ℝ)<eastNearBranchLowerRightHeight y K ∧ eastNearBranchLowerRightHeight y K<9/10 := by
  constructor <;>
    norm_num [eastNearBranchLowerRightHeight,eastNearBranchLowerLeftHeight,eastNearBranchSecondFarX,
      eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight] <;>
    linarith only [heightLo,heightHi,yLow,below]

private theorem near_branch_second_far_first_left {ms : Fin 4 → Mirror} {K y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (heightLo : 3≤K) (heightHi : K≤28/5)
    (yLow : (39/40:ℝ)≤y) (below : y<1)
    (apex : (0,0)∈(ms 0).closedSegment) (corner : (-(3/5),1)∈(ms 0).closedSegment)
    (rightLo : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (nearMin : 0≤min (ms 2).startPoint.1 (ms 2).endPoint.1) :
    ∃ t, ClosedFirst ms (eastNearBranchSecondFarBounce y K) 0 t ∧
      afterHit (eastNearBranchSecondFarBounce y K) (ms 0) t=eastNearBranchLowerLeftBounce y K := by
  let H := eastNearBranchLowerLeftHeight y K
  let T := (K-H)/(2226345/6613)
  have bounds := east_near_branch_lower_right_height_bounds heightLo heightHi yLow below
  have hPos : 0<H := by
    change 0<eastNearBranchLowerLeftHeight y K
    norm_num [eastNearBranchLowerRightHeight] at bounds
    linarith only [bounds.1]
  have hBelow : H<1 := by
    change eastNearBranchLowerLeftHeight y K<1
    norm_num [eastNearBranchLowerRightHeight] at bounds
    linarith only [bounds.2]
  have pos : 0<T := div_pos (sub_pos.mpr (hBelow.trans geo.heights)) (by norm_num)
  have atPoint : advance (eastNearBranchSecondFarBounce y K).origin
      (eastNearBranchSecondFarBounce y K).direction T=((-(3/5))*H,H) := by
    apply Prod.ext <;>
      dsimp only [eastNearBranchSecondFarBounce,advance,H,T,eastNearBranchLowerLeftHeight] <;> ring
  have present := tilted_closed geo.left ((height_range apex).1.trans hPos.le)
    (hBelow.le.trans (height_range corner).2)
  have contact : ClosedContact (eastNearBranchSecondFarBounce y K) (ms 0) T :=
    ⟨pos,atPoint.symm ▸ present,transverse_to_tilt geo.left (by norm_num [eastNearBranchSecondFarBounce,sideValue])⟩
  refine ⟨T,⟨contact,?_⟩,?_⟩
  · intro i t before hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact before.ne (closed_contact_time_unique hit contact)
    · have eq := side_at_closed_point geo.right hit.2.1
      have above := rightLo.trans (height_range hit.2.1).1
      change 0≤(advance (eastNearBranchSecondFarBounce y K).origin
        (eastNearBranchSecondFarBounce y K).direction t).2 at above
      norm_num [eastNearBranchSecondFarBounce,advance,sideValue,eastNearBranchSecondFarX,
        eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight] at eq
      norm_num [eastNearBranchSecondFarBounce,advance] at above
      linarith only [eq,above,heightLo,heightHi,yLow,below]
    · have level := level_at_closed_point geo.near hit.2.1
      have onNear : ((advance (eastNearBranchSecondFarBounce y K).origin
          (eastNearBranchSecondFarBounce y K).direction t).1,1)∈(ms 2).closedSegment := by
        rw [←level]
        exact hit.2.1
      have bound := nearMin.trans ((ObtuseCornerReduction.horizontal_closed geo.near _).mp onNear).1
      norm_num [eastNearBranchSecondFarBounce,advance] at level
      norm_num [eastNearBranchSecondFarBounce,advance,eastNearBranchSecondFarX,
        eastNearBranchFarReturnHeight,eastNearBranchFarX,eastNearBranchLeftHeight,eastThirdRightHeight] at bound
      linarith only [level,bound,heightLo,heightHi,yLow,below]
    · have eq := level_at_closed_point geo.far hit.2.1
      norm_num [eastNearBranchSecondFarBounce,advance] at eq
      linarith only [eq,hit.1]
  · obtain ⟨vx,vy⟩ := reflection_coordinates geo.left (-(1288768/6613),-(2226345/6613))
    norm_num at vx vy
    apply ray_eq atPoint
    change reflected (ms 0) (-(1288768/6613),-(2226345/6613))=(43705319/112421,1520760/112421)
    exact Prod.ext (by linarith only [vx]) (by linarith only [vy])

/-- In the intermediate height interval, the near branch forces a right
contact below nine tenths of the near height. If that point is missing,
the ray passes to the right of the near mirror and can escape. -/
theorem east_near_probe_forces_lower_right_contact
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : 3≤K) (heightHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment) (corner : (-(3/5),1)∈(ms 0).closedSegment)
    (rightLo : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (nearMin : 0≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (near : (eastLanding y 1,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ((17/10)*eastNearBranchLowerRightHeight y K,eastNearBranchLowerRightHeight y K)∈(ms 1).closedSegment := by
  obtain ⟨path,_,_⟩ := east_near_branch_path_to_far_right geo heightLo yLow below left right apex
    nearMin nearLo nearHi near disjoint noEscape
  obtain ⟨_,second,_⟩ := east_near_probe_forces_two_far_landings geo heightLo yLow below left right apex
    nearMin nearLo nearHi near disjoint noEscape
  obtain ⟨t,farFirst,farBounce⟩ := near_branch_second_far_first geo heightLo yLow below second
  obtain ⟨u,leftFirst,leftBounce⟩ := near_branch_second_far_first_left geo heightLo heightHi yLow below
    apex corner rightLo nearMin
  have fullPath : ClosedFollows ms (1::2::1::2::1::0::3::1::3::0::[]) (eastLaunch x y)
      (eastNearBranchLowerLeftBounce y K) :=
    append_probe_path path (.hit farFirst (by
      rw [farBounce]
      exact .hit leftFirst (by rw [leftBounce]; exact .nil _)))
  let r := eastNearBranchLowerLeftBounce y K
  let T := (eastNearBranchLowerRightHeight y K-eastNearBranchLowerLeftHeight y K)/(1520760/112421)
  have atPoint : advance r.origin r.direction T=
      ((17/10)*eastNearBranchLowerRightHeight y K,eastNearBranchLowerRightHeight y K) := by
    apply Prod.ext <;> dsimp only [r,eastNearBranchLowerLeftBounce,advance,T,eastNearBranchLowerRightHeight] <;> ring
  by_contra miss
  apply no_escape_after_east_prefix fullPath noEscape
  refine ascending_exit_if_right_crossing_missed (r := r) geo nearHi
    (by norm_num [r,eastNearBranchLowerLeftBounce])
    (by norm_num [r,eastNearBranchLowerLeftBounce,sideValue])
    (by norm_num [r,eastNearBranchLowerLeftBounce,sideValue])
    (by norm_num [r,eastNearBranchLowerLeftBounce,sideValue])
    (by norm_num [r,eastNearBranchLowerLeftBounce,sideValue])
    (by norm_num [r,eastNearBranchLowerLeftBounce,sideValue]) ?_ (by rw [atPoint]; simp [sideValue]) ?_
  · rw [atPoint]
    exact (east_near_branch_lower_right_height_bounds heightLo heightHi yLow below).2.trans (by norm_num)
  · intro s hit
    have eq := side_at_closed_point geo.right hit.2.1
    norm_num [r,eastNearBranchLowerLeftBounce,advance,sideValue] at eq
    have land : advance r.origin r.direction s=
        ((17/10)*eastNearBranchLowerRightHeight y K,eastNearBranchLowerRightHeight y K) := by
      apply Prod.ext <;>
        (norm_num [r,eastNearBranchLowerLeftBounce,advance,eastNearBranchLowerRightHeight]; linarith only [eq])
    exact miss (land ▸ hit.2.1)

#print axioms east_near_branch_lower_right_height_bounds
#print axioms east_near_probe_forces_lower_right_contact

/-- The two required near-branch far landings delimit a nonempty
interval at the remaining intermediate heights. -/
theorem east_near_branch_far_span_width {y K : ℝ} (yLow : (39/40:ℝ)≤y) (height : 3≤K) :
    (1/30:ℝ)≤eastNearBranchSecondFarX y K-eastNearBranchFarX y K := by
  norm_num [eastNearBranchSecondFarX,eastNearBranchFarReturnHeight,eastNearBranchFarX,
    eastNearBranchLeftHeight,eastThirdRightHeight]
  linarith only [yLow,height]

/-- In the intermediate corner range, a trapping layout has a
required span on the far mirror in either branch of the horizontal
probe, with the span selected by whether the first near landing hits. -/
theorem intermediate_east_probe_forces_branch_far_span
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : 3≤K) (heightHi : K≤28/5) (yLow : (39/40:ℝ)≤y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (nearMin : 0≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearLo : min (ms 2).startPoint.1 (ms 2).endPoint.1≤(3/10:ℝ))
    (nearSpan : (8/5:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noEscape : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ((eastLanding y 1,1)∈(ms 2).closedSegment ∧
      ∀ z∈Set.Icc (eastNearBranchFarX y K) (eastNearBranchSecondFarX y K),
        (z,K)∈(ms 3).closedSegment) ∨
    ((eastLanding y 1,1)∉(ms 2).closedSegment ∧
      ∀ z∈Set.Icc (eastThirdFarX y K) (eastLanding y K), (z,K)∈(ms 3).closedSegment) := by
  by_cases near : (eastLanding y 1,1)∈(ms 2).closedSegment
  · obtain ⟨farLow,farHigh,_⟩ := east_near_probe_forces_two_far_landings geo heightLo yLow below
      left right apex nearMin nearLo nearHi near disjoint noEscape
    refine Or.inl ⟨near,?_⟩
    intro z atSpan
    exact (ObtuseCornerReduction.horizontal_closed geo.far z).mpr
      ⟨((ObtuseCornerReduction.horizontal_closed geo.far _).mp farLow).1.trans atSpan.1,
       atSpan.2.trans ((ObtuseCornerReduction.horizontal_closed geo.far _).mp farHigh).2⟩
  · exact Or.inr ⟨near,fun _ atSpan => east_far_probe_forces_extended_far_span geo heightLo heightHi
      yLow below left right nearLo nearSpan nearHi near noEscape atSpan⟩

#print axioms east_near_branch_far_span_width
#print axioms intermediate_east_probe_forces_branch_far_span

end OMA.S_mo_286155.ObtuseHorizontalProbe
