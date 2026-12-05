import ObtuseMixedProjection

namespace OMA.S_mo_286155.ObtuseTwoTiltOverlap

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseReflectingHorizontalAlignment

private theorem advance_again (s v : Point) (t u : ℝ) :
    advance (advance s v t) v u=advance s v (t+u) := by
  apply Prod.ext <;> dsimp [advance] <;> ring

/-- The direction from the virtual source through height `Z` on
the right tilted support, with that crossing at time one. -/
noncomputable def rightAim (q Z : ℝ) (source : Point) : Ray :=
  ⟨source,(q*Z-source.1,Z-source.2)⟩

/-- If an outgoing ray can reach both tilts from a virtual source
inside their wedge, it is descending. When the right mirror is
above the apex, it is reached before the left mirror, which is
reached below the apex. The two contact heights satisfy the
radial projection formula in cross-multiplied form. -/
theorem two_tilt_contact_order {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {m l : Mirror} {p q t u : ℝ}
    (path : ClosedFollows ms word r a)
    (ordered : p<q) (left : side m p 0) (right : side l q 0)
    (leftHit : ClosedContact a m t) (rightHit : ClosedContact a l u)
    (insideLeft : 0<sideValue p (virtualSource (word.map ms) r.origin))
    (insideRight : sideValue q (virtualSource (word.map ms) r.origin)<0)
    (rightLow : 0<min l.startPoint.2 l.endPoint.2) :
    let source := virtualSource (word.map ms) r.origin
    let Y := (advance a.origin a.direction t).2
    let Z := (advance a.origin a.direction u).2
    0<Z ∧ a.direction.2<0 ∧ u<t ∧ Y<0 ∧
      0<sideValue p source-(q-p)*Z ∧
      (-Y)*(sideValue p source-(q-p)*Z)=(-sideValue q source)*Z := by
  let source := virtualSource (word.map ms) r.origin
  let P := advance a.origin a.direction t
  let Q := advance a.origin a.direction u
  obtain ⟨past,pastNonnegative,position⟩ := virtual_source_line path
  have pPosition : P=advance source a.direction (past+t) := by
    change advance a.origin a.direction t=_
    rw [position,advance_again]
  have qPosition : Q=advance source a.direction (past+u) := by
    change advance a.origin a.direction u=_
    rw [position,advance_again]
  have pLine := side_at_closed_point left leftHit.2.1
  have qLine := side_at_closed_point right rightHit.2.1
  have pRate : sideValue p a.direction<0 := by
    have atP := pLine
    change sideValue p P=0 at atP
    rw [pPosition,sideValue_advance] at atP
    have neg : (past+t)*sideValue p a.direction<0 := by linarith only [atP,insideLeft]
    exact neg_of_mul_neg_right neg (add_nonneg pastNonnegative leftHit.1.le)
  have qRate : 0<sideValue q a.direction := by
    have atQ := qLine
    change sideValue q Q=0 at atQ
    rw [qPosition,sideValue_advance] at atQ
    have pos : 0<(past+u)*sideValue q a.direction := by linarith only [atQ,insideRight]
    exact pos_of_mul_pos_right pos (add_nonneg pastNonnegative rightHit.1.le)
  have down : a.direction.2<0 := by
    have decreasing : (q-p)*a.direction.2<0 := by
      dsimp [sideValue] at pRate qRate
      linarith only [pRate,qRate]
    exact neg_of_mul_neg_right decreasing (sub_nonneg.mpr ordered.le)
  have above : 0<Q.2 := rightLow.trans_le (ObtuseBelowTipMargin.closed_height_bounds rightHit.2.1).1
  have leftAt : P.1=p*P.2 := sub_eq_zero.mp pLine
  have rightAt : Q.1=q*Q.2 := sub_eq_zero.mp qLine
  have room : 0<sideValue p source-(q-p)*Q.2 := by
    have signed : sideValue p Q=(q-p)*Q.2 := by
      dsimp only [sideValue]
      rw [rightAt]
      ring
    have atQ : sideValue p Q=sideValue p source+(past+u)*sideValue p a.direction := by
      rw [qPosition,sideValue_advance]
    have loses := mul_neg_of_pos_of_neg (add_pos_of_nonneg_of_pos pastNonnegative rightHit.1) pRate
    linarith only [signed,atQ,loses]
  have collinear : (P.1-source.1)*(Q.2-source.2)=(Q.1-source.1)*(P.2-source.2) := by
    rw [pPosition,qPosition]
    dsimp [advance]
    ring
  rw [leftAt,rightAt] at collinear
  have relation : (-P.2)*(sideValue p source-(q-p)*Q.2)=(-sideValue q source)*Q.2 := by
    dsimp [sideValue]
    nlinarith only [collinear]
  have leftBelow : P.2<0 := by
    have product : 0<(-P.2)*(sideValue p source-(q-p)*Q.2) :=
      relation.symm ▸ mul_pos (neg_pos.mpr insideRight) above
    exact neg_pos.mp (pos_of_mul_pos_left product room.le)
  have order : u<t := by
    have leftHeight : P.2=a.origin.2+t*a.direction.2 := rfl
    have rightHeight : Q.2=a.origin.2+u*a.direction.2 := rfl
    by_contra! backwards
    linarith only [leftHeight,rightHeight,leftBelow,above,
      mul_le_mul_of_nonpos_right backwards down.le]
  exact ⟨above,down,order,leftBelow,room,relation⟩

/-- The lower tip of the right mirror imposes a minimum depth on
the left mirror for any overlap of their forward contact intervals. -/
theorem two_tilt_contacts_extent {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {m l : Mirror} {p q t u : ℝ}
    (path : ClosedFollows ms word r a)
    (ordered : p<q) (left : side m p 0) (right : side l q 0)
    (leftHit : ClosedContact a m t) (rightHit : ClosedContact a l u)
    (insideLeft : 0<sideValue p (virtualSource (word.map ms) r.origin))
    (insideRight : sideValue q (virtualSource (word.map ms) r.origin)<0)
    (rightLow : 0<min l.startPoint.2 l.endPoint.2) :
    let source := virtualSource (word.map ms) r.origin
    let L := min l.startPoint.2 l.endPoint.2
    let room := sideValue p source-(q-p)*L
    0<room ∧ L*(-sideValue q source)/room≤ -min m.startPoint.2 m.endPoint.2 := by
  let source := virtualSource (word.map ms) r.origin
  let L := min l.startPoint.2 l.endPoint.2
  let Y := (advance a.origin a.direction t).2
  let Z := (advance a.origin a.direction u).2
  obtain ⟨_,_,_,negative,roomAt,relation⟩ :=
    two_tilt_contact_order path ordered left right leftHit rightHit insideLeft insideRight rightLow
  have lBound : L≤Z := (ObtuseBelowTipMargin.closed_height_bounds rightHit.2.1).1
  have yBound : min m.startPoint.2 m.endPoint.2≤Y :=
    (ObtuseBelowTipMargin.closed_height_bounds leftHit.2.1).1
  have increase := mul_le_mul_of_nonneg_left lBound (sub_nonneg.mpr ordered.le)
  have moreRoom : sideValue p source-(q-p)*Z≤sideValue p source-(q-p)*L :=
    sub_le_sub_left increase _
  have room : 0<sideValue p source-(q-p)*L := roomAt.trans_le moreRoom
  have smaller : L*(-sideValue q source)≤(-sideValue q source)*Z := by
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left lBound (neg_nonneg.mpr insideRight.le)
  change (-Y)*(sideValue p source-(q-p)*Z)=(-sideValue q source)*Z at relation
  have depth : L*(-sideValue q source)/ (sideValue p source-(q-p)*L)≤ -Y := by
    apply (div_le_iff₀ room).mpr
    rw [←relation] at smaller
    exact smaller.trans (mul_le_mul_of_nonneg_left moreRoom (neg_nonneg.mpr negative.le))
  exact ⟨room,depth.trans (neg_le_neg yBound)⟩

private theorem horizontal_image {m : Mirror} {H : ℝ} (line : base m H) (z : Point) :
    ObtuseTwoGlue.image m z=(z.1,2*H-z.2) := by
  unfold ObtuseTwoGlue.image RaySegmentTest.toward
  rw [reflected_base line]
  apply Prod.ext <;> dsimp [advance]
  · ring
  · rw [line.1]
    ring

/-- Reflecting a source below the cap across the cap keeps its
virtual source strictly between the tilted supports. -/
theorem virtual_source_after_cap {n : ℕ} {ms : Fin n → Mirror} {C : Fin n}
    {p q H : ℝ} {source : Point} (flat : base (ms C) H)
    (below : source.2<H) (pNegative : p<0) (qPositive : 0<q)
    (insideLeft : 0<sideValue p source) (insideRight : sideValue q source<0) :
    virtualSource ([C].map ms) source=(source.1,2*H-source.2) ∧
      0<sideValue p (virtualSource ([C].map ms) source) ∧
      sideValue q (virtualSource ([C].map ms) source)<0 := by
  have point : virtualSource ([C].map ms) source=(source.1,2*H-source.2) :=
    horizontal_image flat source
  refine ⟨point,?_,?_⟩
  · rw [point]
    dsimp [sideValue] at insideLeft ⊢
    have deeper := mul_neg_of_neg_of_pos pNegative (sub_pos.mpr below)
    nlinarith only [deeper,insideLeft]
  · rw [point]
    dsimp [sideValue] at insideRight ⊢
    have deeper := mul_pos qPositive (sub_pos.mpr below)
    nlinarith only [deeper,insideRight]

/-- An aim at a point of the right mirror meets it transversely
at time one when the virtual source is inside that support. -/
theorem right_aim_contacts_right {source : Point} {l : Mirror} {q Z : ℝ}
    (right : side l q 0) (insideRight : sideValue q source<0)
    (onMirror : (q*Z,Z)∈l.closedSegment) : ClosedContact (rightAim q Z source) l 1 := by
  have position : advance source (rightAim q Z source).direction 1=(q*Z,Z) := by
    apply Prod.ext <;> dsimp [advance,rightAim] <;> ring
  have rate : sideValue q (rightAim q Z source).direction= -sideValue q source := by
    dsimp [rightAim,sideValue]
    ring
  exact ⟨zero_lt_one,position.symm ▸ onMirror,transverse_to_tilt right
    (rate.symm ▸ (neg_pos.mpr insideRight).ne')⟩

/-- For an aim through a positive height of the right tilt, these
affine inequalities in that height describe exactly which rays
can then continue on the same line to the left tilted segment. -/
theorem right_aim_later_left_iff {source : Point} {m : Mirror} {p q Z : ℝ}
    (ordered : p<q) (left : side m p 0) (insideLeft : 0<sideValue p source)
    (positiveHeight : 0<Z) :
    let room := sideValue p source-(q-p)*Z
    (∃ t>1, ClosedContact (rightAim q Z source) m t) ↔
      0<room ∧ min m.startPoint.2 m.endPoint.2*room≤sideValue q source*Z ∧
        sideValue q source*Z≤max m.startPoint.2 m.endPoint.2*room := by
  let room := sideValue p source-(q-p)*Z
  let ray := rightAim q Z source
  have rate : sideValue p ray.direction= -room := by
    dsimp [ray,rightAim,room,sideValue]
    ring
  have timeValue : ObtuseLeftNearLeftEscape.tiltTime p ray=sideValue p source/room := by
    unfold ObtuseLeftNearLeftEscape.tiltTime
    rw [rate]
    change -sideValue p source / -room=sideValue p source/room
    exact neg_div_neg_eq _ _
  have heightValue (positive : 0<room) :
      ObtuseLeftNearLeftEscape.tiltHeight p ray=sideValue q source*Z/room := by
    unfold ObtuseLeftNearLeftEscape.tiltHeight
    rw [timeValue]
    change source.2+sideValue p source/room*(Z-source.2)=sideValue q source*Z/room
    have nonzero : sideValue p source-(q-p)*Z≠0 := positive.ne'
    dsimp only [room]
    field_simp [nonzero]
    dsimp [sideValue]
    ring
  change (∃ t>1, ClosedContact ray m t) ↔ _
  constructor
  · rintro ⟨t,_,hit⟩
    have support := side_at_closed_point left hit.2.1
    rw [sideValue_advance,rate] at support
    change sideValue p source+t*(-room)=0 at support
    have amount : t*room=sideValue p source := by linarith only [support]
    have positive : 0<room := pos_of_mul_pos_right (amount.symm ▸ insideLeft) hit.1.le
    obtain ⟨_,_,_,lo,hi⟩ := (ObtuseLeftNearLeftEscape.tilted_contact_exact left).mp hit
    rw [heightValue positive] at lo hi
    exact ⟨positive,(le_div_iff₀ positive).mp lo,(div_le_iff₀ positive).mp hi⟩
  · rintro ⟨positive,lo,hi⟩
    let t := ObtuseLeftNearLeftEscape.tiltTime p ray
    have further : 1<t := by
      dsimp only [t]
      rw [timeValue]
      have reduces := mul_pos (sub_pos.mpr ordered) positiveHeight
      apply (lt_div_iff₀ positive).mpr
      change 1*(sideValue p source-(q-p)*Z)<sideValue p source
      linarith only [reduces]
    refine ⟨t,further,(ObtuseLeftNearLeftEscape.tilted_contact_exact left).mpr
      ⟨by rw [rate]; exact neg_ne_zero.mpr positive.ne',rfl,zero_lt_one.trans further,?_,?_⟩⟩
    · rw [heightValue positive]
      exact (le_div_iff₀ positive).mpr lo
    · rw [heightValue positive]
      exact (div_le_iff₀ positive).mpr hi

#print axioms right_aim_contacts_right
#print axioms right_aim_later_left_iff

/-- Insufficient depth on the left prevents a single forward ray
from reaching both tilted segments. The comparison is written
without divisions and handles an unreachable lower right tip. -/
theorem two_tilt_contacts_impossible_of_shortfall {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {m l : Mirror} {p q t u : ℝ} (path : ClosedFollows ms word r a)
    (ordered : p<q) (left : side m p 0) (right : side l q 0)
    (insideLeft : 0<sideValue p (virtualSource (word.map ms) r.origin))
    (insideRight : sideValue q (virtualSource (word.map ms) r.origin)<0)
    (rightLow : 0<min l.startPoint.2 l.endPoint.2)
    (shortfall : let source := virtualSource (word.map ms) r.origin
      let L := min l.startPoint.2 l.endPoint.2
      let room := sideValue p source-(q-p)*L
      room≤0 ∨ (-min m.startPoint.2 m.endPoint.2)*room<L*(-sideValue q source)) :
    ClosedContact a m t → ¬ClosedContact a l u := by
  intro leftContact rightContact
  obtain ⟨positive,depth⟩ := two_tilt_contacts_extent path ordered left right leftContact rightContact
    insideLeft insideRight rightLow
  exact shortfall.elim positive.not_ge (fun tooShort => (not_lt_of_ge ((div_le_iff₀ positive).mp depth)) tooShort)

open MirrorSlopeSigns MirrorSlopePaths ObtuseEscapeBands ObtuseMirrorPriority

/-- When the only possible next mirrors are the two tilts, a
left-depth shortfall leaves an escaping direction if neither
mirror alone covers the reachable launch interval. -/
theorem escape_when_only_two_tilts {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {lo hi : ℝ} {j P Q : Fin n} {p q : ℝ}
    (wide : lo<hi) (last : some j=word.getLast?)
    (disjoint : ∀ i k, i≠k → Disjoint (ms i).closedSegment (ms k).closedSegment)
    (priority : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun i k => ∀ u∈Set.Icc lo hi,
      Present o (copy ms word) u i → Present o (copy ms word) u k →
        time o (copy ms word i) u≤time o (copy ms word k) u))
    (reached : ∀ u, lo<u → u<hi → ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (only : ∀ i∈after, i=P ∨ i=Q)
    (ordered : p<q) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (insideLeft : 0<sideValue p (virtualSource (word.map ms) o))
    (insideRight : sideValue q (virtualSource (word.map ms) o)<0)
    (rightLow : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (shortfall : let source := virtualSource (word.map ms) o
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      let room := sideValue p source-(q-p)*L
      room≤0 ∨ (-min (ms P).startPoint.2 (ms P).endPoint.2)*room<L*(-sideValue q source))
    (noSpans : ∀ i∈after, (contactBand o (copy ms word i) (lo,hi)).contains lo →
      (contactBand o (copy ms word i) (lo,hi)).2<hi) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  refine escape_when_only_disjoint_bands wide last disjoint priority sorted reached only ?_ noSpans
  intro pAfter qAfter u lower upper pBand qBand
  obtain ⟨a,path⟩ := reached u lower upper
  have inside : Band.contains (lo,hi) u := ⟨lower.le,upper.le⟩
  have order := sorted.imp (fun compare => compare u ⟨lower.le,upper.le⟩)
  obtain ⟨t,pHit⟩ :=
    (physical_contact_iff_after path last inside disjoint priority order).mpr ⟨pAfter,pBand⟩
  obtain ⟨s,qHit⟩ :=
    (physical_contact_iff_after path last inside disjoint priority order).mpr ⟨qAfter,qBand⟩
  exact two_tilt_contacts_impossible_of_shortfall path ordered left right insideLeft insideRight rightLow
    shortfall pHit qHit

#print axioms two_tilt_contacts_impossible_of_shortfall
#print axioms escape_when_only_two_tilts

/-- After the first lower-cap reflection, possible overlap of
the two tilted mirrors restricts the original source to an
explicit half-plane, at fixed mirror slopes and endpoint heights. -/
theorem two_tilt_contacts_after_cap_source_bound {n : ℕ} {ms : Fin n → Mirror}
    {C : Fin n} {r a : Ray} {m l : Mirror} {p q H t u : ℝ}
    (path : ClosedFollows ms [C] r a) (flat : base (ms C) H)
    (below : r.origin.2<H) (pNegative : p<0) (qPositive : 0<q)
    (insideLeft : 0<sideValue p r.origin) (insideRight : sideValue q r.origin<0)
    (left : side m p 0) (right : side l q 0)
    (leftHit : ClosedContact a m t) (rightHit : ClosedContact a l u)
    (rightLow : 0<min l.startPoint.2 l.endPoint.2) :
    let D := -min m.startPoint.2 m.endPoint.2
    let L := min l.startPoint.2 l.endPoint.2
    (D*p+L*q)*(2*H-r.origin.2)+D*(q-p)*L≤(D+L)*r.origin.1 := by
  obtain ⟨image,insideL,insideR⟩ :=
    virtual_source_after_cap flat below pNegative qPositive insideLeft insideRight
  have ordered := pNegative.trans qPositive
  obtain ⟨room,depth⟩ :=
    two_tilt_contacts_extent path ordered left right leftHit rightHit insideL insideR rightLow
  have cross := (div_le_iff₀ room).mp depth
  rw [image] at cross
  dsimp [sideValue] at cross
  dsimp only
  nlinarith only [cross]

#print axioms two_tilt_contacts_after_cap_source_bound

/-- For a source below the lower cap, a reflection there sends
the ray down. If both tilts are possible contacts, the right tilt
is the actual next reflection in the four-mirror scene. -/
theorem two_tilt_right_first_after_cap {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {r a : Ray} {p q H K t u : ℝ}
    (path : ClosedFollows ms [C] r a)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (near : base (ms C) H) (far : base (ms D) K) (levels : H<K)
    (below : r.origin.2<H) (pNegative : p<0) (qPositive : 0<q)
    (insideLeft : 0<sideValue p r.origin) (insideRight : sideValue q r.origin<0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (leftHit : ClosedContact a (ms P) t) (rightHit : ClosedContact a (ms Q) u)
    (rightLow : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    ClosedFirst ms a Q u := by
  obtain ⟨_,insideL,insideR⟩ :=
    virtual_source_after_cap (p := p) (q := q) near below pNegative qPositive insideLeft insideRight
  obtain ⟨_,down,order,_,_,_⟩ :=
    two_tilt_contact_order path (pNegative.trans qPositive) left right leftHit rightHit insideL insideR rightLow
  have origin : a.origin.2=H := by
    cases path with
    | hit first tail =>
      cases tail
      exact level_at_closed_point near first.1.2.1
  refine ⟨rightHit,fun i s earlier candidate => ?_⟩
  have height : (advance a.origin a.direction s).2<H := by
    change a.origin.2+s*a.direction.2<H
    linarith only [origin,mul_neg_of_pos_of_neg candidate.1 down]
  rcases complete i with same | same | same | same
  · subst i
    have when := closed_contact_time_unique candidate leftHit
    exact order.not_ge (when ▸ earlier.le)
  · subst i
    exact earlier.ne (closed_contact_time_unique candidate rightHit)
  · subst i
    exact height.ne (level_at_closed_point near candidate.2.1)
  · subst i
    exact (height.trans levels).ne (level_at_closed_point far candidate.2.1)

#print axioms two_tilt_right_first_after_cap

#print axioms two_tilt_contact_order
#print axioms two_tilt_contacts_extent
#print axioms virtual_source_after_cap

end OMA.S_mo_286155.ObtuseTwoTiltOverlap
