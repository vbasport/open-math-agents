import ObtuseEscapeBands

namespace OMA.S_mo_286155.ObtuseMixedProjection

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseReflectingHorizontalAlignment

/-- Horizontal coordinate obtained by projecting a point at height
`Z` on the tilt onto the horizontal support through the source. -/
noncomputable def projectTilt (p H : ℝ) (source : Point) (Z : ℝ) : ℝ :=
  p*H+sideValue p source*(Z-H)/(Z-source.2)

/-- The projected horizontal coordinate is increasing above the
source when the source lies strictly to the right of the tilt. -/
theorem projectTilt_mono {p H Z W : ℝ} {source : Point}
    (below : source.2<H) (right : 0<sideValue p source)
    (above : source.2<Z) (ordered : Z≤W) :
    projectTilt p H source Z≤projectTilt p H source W := by
  unfold projectTilt
  apply add_le_add_right
  have wAbove := above.trans_le ordered
  apply (div_le_div_iff₀ (sub_pos.mpr above) (sub_pos.mpr wAbove)).mpr
  have amount := mul_nonneg (mul_nonneg right.le (sub_nonneg.mpr below.le)) (sub_nonneg.mpr ordered)
  nlinarith only [amount]

private theorem advance_again (s v : Point) (t u : ℝ) :
    advance (advance s v t) v u=advance s v (t+u) := by
  apply Prod.ext <;> dsimp [advance] <;> ring

/-- If both the tilt and horizontal segment are potential contacts
on an outgoing ray, the horizontal contact is the radial projection
of the tilt contact through the virtual source. -/
theorem mixed_contacts_projection {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {m c : Mirror} {p H t u : ℝ}
    (path : ClosedFollows ms word r a) (tilt : side m p 0) (flat : base c H)
    (tiltHit : ClosedContact a m t) (flatHit : ClosedContact a c u)
    (below : (virtualSource (word.map ms) r.origin).2<H) :
    let source := virtualSource (word.map ms) r.origin
    let Z := (advance a.origin a.direction t).2
    0<a.direction.2 ∧ source.2<Z ∧
      (advance a.origin a.direction u).1=projectTilt p H source Z := by
  let source := virtualSource (word.map ms) r.origin
  let T := advance a.origin a.direction t
  let C := advance a.origin a.direction u
  obtain ⟨clock,nonnegative,position⟩ := virtual_source_line path
  have atTilt : T=advance source a.direction (clock+t) := by
    change advance a.origin a.direction t=_
    rw [position,advance_again]
  have atFlat : C=advance source a.direction (clock+u) := by
    change advance a.origin a.direction u=_
    rw [position,advance_again]
  have onTilt : T.1=p*T.2 := sub_eq_zero.mp (side_at_closed_point tilt tiltHit.2.1)
  have onFlat : C.2=H := level_at_closed_point flat flatHit.2.1
  have flatHeight : C.2=source.2+(clock+u)*a.direction.2 := congrArg Prod.snd atFlat
  have tiltHeight : T.2=source.2+(clock+t)*a.direction.2 := congrArg Prod.snd atTilt
  have up : 0<a.direction.2 := by
    have positive : 0<(clock+u)*a.direction.2 := by linarith only [flatHeight,onFlat,below]
    exact pos_of_mul_pos_right positive (add_nonneg nonnegative flatHit.1.le)
  have above : source.2<T.2 := by
    rw [tiltHeight]
    exact lt_add_of_pos_right _ (mul_pos (add_pos_of_nonneg_of_pos nonnegative tiltHit.1) up)
  have collinear : (C.1-source.1)*(T.2-source.2)=(T.1-source.1)*(C.2-source.2) := by
    rw [atFlat,atTilt]
    dsimp [advance]
    ring
  rw [onTilt,onFlat] at collinear
  have equal : (C.1-p*H)*(T.2-source.2)=sideValue p source*(T.2-H) := by
    dsimp [sideValue]
    nlinarith only [collinear]
  refine ⟨up,above,?_⟩
  change C.1=projectTilt p H source T.2
  dsimp [projectTilt]
  exact sub_eq_iff_eq_add'.mp ((eq_div_iff (sub_pos.mpr above).ne').mpr equal)

/-- If the cap starts to the right of the tilt at cap height and
the virtual source is below the cap on the same side of the tilt,
a shared ray reaches the cap first. Moreover, the cap contact
cannot lie beyond the projected upper endpoint of the tilted mirror. -/
theorem mixed_contacts_cap_first {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {m c : Mirror} {p H t u : ℝ}
    (path : ClosedFollows ms word r a) (tilt : side m p 0) (flat : base c H)
    (tiltHit : ClosedContact a m t) (flatHit : ClosedContact a c u)
    (below : (virtualSource (word.map ms) r.origin).2<H)
    (right : 0<sideValue p (virtualSource (word.map ms) r.origin))
    (capStart : p*H<min c.startPoint.1 c.endPoint.1) :
    u<t ∧ H<(advance a.origin a.direction t).2 ∧
      min c.startPoint.1 c.endPoint.1≤projectTilt p H (virtualSource (word.map ms) r.origin)
        (max m.startPoint.2 m.endPoint.2) := by
  let source := virtualSource (word.map ms) r.origin
  let Z := (advance a.origin a.direction t).2
  let X := (advance a.origin a.direction u).1
  obtain ⟨up,above,projected⟩ := mixed_contacts_projection path tilt flat tiltHit flatHit below
  change X=projectTilt p H source Z at projected
  have capCoord : min c.startPoint.1 c.endPoint.1≤X := by
    have horizontal := level_at_closed_point flat flatHit.2.1
    have position : (X,H)∈c.closedSegment := by
      rw [←horizontal,Prod.eta]
      exact flatHit.2.1
    exact ((ObtuseCornerReduction.horizontal_closed flat X).mp position).1
  have zHigh : H<Z := by
    have cross : p*H<X := capStart.trans_le capCoord
    rw [projected,projectTilt] at cross
    have projectedPos : 0<sideValue p source*(Z-H)/(Z-source.2) := by linarith only [cross]
    have numeratorPos := (lt_div_iff₀ (sub_pos.mpr above)).mp projectedPos
    rw [zero_mul] at numeratorPos
    have upper := pos_of_mul_pos_right numeratorPos right.le
    exact sub_pos.mp upper
  have ordering : u<t := by
    have level := level_at_closed_point flat flatHit.2.1
    change a.origin.2+u*a.direction.2=H at level
    change H<a.origin.2+t*a.direction.2 at zHigh
    by_contra! back
    linarith only [level,zHigh,mul_le_mul_of_nonneg_right back up.le]
  have tiltEnd : Z≤max m.startPoint.2 m.endPoint.2 :=
    (ObtuseBelowTipMargin.closed_height_bounds tiltHit.2.1).2
  refine ⟨ordering,zHigh,?_⟩
  rw [projected] at capCoord
  exact capCoord.trans (projectTilt_mono below right above tiltEnd)

/-- A gap between the projected upper tilt endpoint and the start
of the lower cap rules out a common forward contact after the word. -/
theorem mixed_contacts_impossible_of_projected_gap {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {m c : Mirror} {p H t u : ℝ}
    (path : ClosedFollows ms word r a) (tilt : side m p 0) (flat : base c H)
    (below : (virtualSource (word.map ms) r.origin).2<H)
    (right : 0<sideValue p (virtualSource (word.map ms) r.origin))
    (capStart : p*H<min c.startPoint.1 c.endPoint.1)
    (gap : projectTilt p H (virtualSource (word.map ms) r.origin)
      (max m.startPoint.2 m.endPoint.2)<min c.startPoint.1 c.endPoint.1) :
    ClosedContact a m t → ¬ClosedContact a c u := by
  intro tiltHit flatHit
  exact gap.not_ge (mixed_contacts_cap_first path tilt flat tiltHit flatHit below right capStart).2.2

/-- Shared contacts force both a bound on the cap start and a
minimum extension of the tilt above cap height. The first
inequality is independent of the length of the tilted mirror. -/
theorem mixed_contacts_extent_threshold {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {m c : Mirror} {p H t u : ℝ}
    (path : ClosedFollows ms word r a) (tilt : side m p 0) (flat : base c H)
    (tiltHit : ClosedContact a m t) (flatHit : ClosedContact a c u)
    (below : (virtualSource (word.map ms) r.origin).2<H)
    (right : 0<sideValue p (virtualSource (word.map ms) r.origin))
    (capStart : p*H<min c.startPoint.1 c.endPoint.1) :
    let source := virtualSource (word.map ms) r.origin
    let offset := min c.startPoint.1 c.endPoint.1-p*H
    offset<sideValue p source ∧
      H+offset*(H-source.2)/(sideValue p source-offset)≤max m.startPoint.2 m.endPoint.2 := by
  let source := virtualSource (word.map ms) r.origin
  let offset := min c.startPoint.1 c.endPoint.1-p*H
  let top := max m.startPoint.2 m.endPoint.2
  obtain ⟨_,tall,projection⟩ := mixed_contacts_cap_first path tilt flat tiltHit flatHit below right capStart
  have topHigh : H<top := tall.trans_le (ObtuseBelowTipMargin.closed_height_bounds tiltHit.2.1).2
  have topAbove : source.2<top := below.trans topHigh
  have delta : offset≤sideValue p source*(top-H)/(top-source.2) := by
    change min c.startPoint.1 c.endPoint.1≤projectTilt p H source top at projection
    dsimp only [projectTilt] at projection
    dsimp [offset]
    linarith only [projection]
  have mulBound := (le_div_iff₀ (sub_pos.mpr topAbove)).mp delta
  have bound : offset*(H-source.2)≤(sideValue p source-offset)*(top-H) := by
    nlinarith only [mulBound]
  have necessary : 0<(sideValue p source-offset)*(top-H) :=
    (mul_pos (sub_pos.mpr capStart) (sub_pos.mpr below)).trans_le bound
  have slack := pos_of_mul_pos_left necessary (sub_nonneg.mpr topHigh.le)
  refine ⟨sub_pos.mp slack,?_⟩
  have gain : offset*(H-source.2)/(sideValue p source-offset)≤top-H :=
    (div_le_iff₀ slack).mpr (by linarith only [bound,show (top-H)*(sideValue p source-offset)=
      (sideValue p source-offset)*(top-H) by ring])
  linarith only [gain]

/-- A source reflected once across the right support lies below
the cap and to the right of the left support in this explicit
portion of the source region. -/
theorem virtual_source_after_right {n : ℕ} {ms : Fin n → Mirror} {Q : Fin n}
    {p q H x y : ℝ} (support : side (ms Q) q 0)
    (pNonpositive : p≤0) (qPositive : 0<q)
    (xNonnegative : 0≤x) (inside : x<q*y) (below : y<H)
    (reflectedAbove : (q*q-1)*y≤2*q*x) :
    let source := virtualSource ([Q].map ms) (x,y)
    source.2<H ∧ 0<sideValue p source := by
  have source : virtualSource ([Q].map ms) (x,y)=AcuteCapRates.turn q x y := by
    change ObtuseTwoGlue.image (ms Q) (x,y)=_
    rw [ObtuseTipProjectionPair.image_eq_reflected_of_support support,AcuteCapRates.reflection support]
  rw [source]
  let k := AcuteCapRates.kick q x y
  have kickPos : 0<k :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr inside)) (AcuteCapRates.denom_pos q)
  have belowAgain : y-q*k<H := by
    linarith only [below,mul_pos qPositive kickPos]
  have kickLaw := AcuteCapRates.kick_eq q x y
  have reflectedHeight : 0≤y-q*k := by
    apply nonneg_of_mul_nonneg_left _ (AcuteCapRates.denom_pos q)
    have eq : (y-q*k)*(1+q*q)=2*q*x-(q*q-1)*y := by
      calc
        _ = y*(1+q*q)-q*(k*(1+q*q)) := by ring
        _ = _ := by rw [kickLaw]; ring
    rw [eq]
    exact sub_nonneg.mpr reflectedAbove
  have reflectedX : 0<x+k := add_pos_of_nonneg_of_pos xNonnegative kickPos
  exact ⟨belowAgain,sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg pNonpositive reflectedHeight).trans_lt reflectedX)⟩

#print axioms mixed_contacts_extent_threshold
#print axioms virtual_source_after_right

/-- A cap that starts beyond the limiting projection of the left
support cannot share a forward contact with the tilt, regardless
of the length of its physical segment. -/
theorem mixed_contacts_impossible_of_cap_position {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {m c : Mirror} {p H t u : ℝ}
    (path : ClosedFollows ms word r a) (tilt : side m p 0) (flat : base c H)
    (below : (virtualSource (word.map ms) r.origin).2<H)
    (right : 0<sideValue p (virtualSource (word.map ms) r.origin))
    (capStart : p*H<min c.startPoint.1 c.endPoint.1)
    (tooFar : sideValue p (virtualSource (word.map ms) r.origin)≤min c.startPoint.1 c.endPoint.1-p*H) :
    ClosedContact a m t → ¬ClosedContact a c u := by
  intro tiltHit capHit
  exact (mixed_contacts_extent_threshold path tilt flat tiltHit capHit below right capStart).1.not_ge tooFar

#print axioms mixed_contacts_impossible_of_cap_position

open MirrorSlopeSigns MirrorSlopePaths ObtuseMirrorPriority ObtuseEscapeBands

/-- For a common reachable prefix, the two remaining bands cannot
share a slope if the projected tilt stops short of the cap. -/
theorem mixed_bands_disjoint_of_projected_gap {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {lo hi : ℝ} {j P C : Fin n} {p H : ℝ}
    (last : some j=word.getLast?)
    (disjoint : ∀ i k, i≠k → Disjoint (ms i).closedSegment (ms k).closedSegment)
    (priority : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun i k => ∀ u∈Set.Icc lo hi,
      Present o (copy ms word) u i → Present o (copy ms word) u k →
        time o (copy ms word i) u≤time o (copy ms word k) u))
    (reached : ∀ u, lo<u → u<hi → ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (pAfter : P∈after) (cAfter : C∈after)
    (tilt : side (ms P) p 0) (flat : base (ms C) H)
    (below : (virtualSource (word.map ms) o).2<H) (right : 0<sideValue p (virtualSource (word.map ms) o))
    (capStart : p*H<min (ms C).startPoint.1 (ms C).endPoint.1)
    (gap : projectTilt p H (virtualSource (word.map ms) o)
      (max (ms P).startPoint.2 (ms P).endPoint.2)<min (ms C).startPoint.1 (ms C).endPoint.1) :
    ∀ u, lo<u → u<hi → (contactBand o (copy ms word P) (lo,hi)).contains u →
      ¬(contactBand o (copy ms word C) (lo,hi)).contains u := by
  intro u loU uHi pHit cHit
  obtain ⟨a,path⟩ := reached u loU uHi
  have inside : Band.contains (lo,hi) u := ⟨loU.le,uHi.le⟩
  have order := sorted.imp (fun ordered => ordered u ⟨loU.le,uHi.le⟩)
  obtain ⟨t,first⟩ := (physical_contact_iff_after path last inside disjoint priority order).mpr ⟨pAfter,pHit⟩
  obtain ⟨s,second⟩ := (physical_contact_iff_after path last inside disjoint priority order).mpr ⟨cAfter,cHit⟩
  exact mixed_contacts_impossible_of_projected_gap path tilt flat below right capStart gap first second

/-- If the only remaining mirrors are a tilt and a cap, a projected
gap between them guarantees escape whenever neither alone can
block the entire reachable launch interval. -/
theorem escape_when_only_mixed_bands {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {lo hi : ℝ} {j P C : Fin n} {p H : ℝ}
    (wide : lo<hi) (last : some j=word.getLast?)
    (disjoint : ∀ i k, i≠k → Disjoint (ms i).closedSegment (ms k).closedSegment)
    (priority : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun i k => ∀ u∈Set.Icc lo hi,
      Present o (copy ms word) u i → Present o (copy ms word) u k →
        time o (copy ms word i) u≤time o (copy ms word k) u))
    (reached : ∀ u, lo<u → u<hi → ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (only : ∀ i∈after, i=P ∨ i=C)
    (tilt : side (ms P) p 0) (flat : base (ms C) H)
    (below : (virtualSource (word.map ms) o).2<H) (right : 0<sideValue p (virtualSource (word.map ms) o))
    (capStart : p*H<min (ms C).startPoint.1 (ms C).endPoint.1)
    (gap : projectTilt p H (virtualSource (word.map ms) o)
      (max (ms P).startPoint.2 (ms P).endPoint.2)<min (ms C).startPoint.1 (ms C).endPoint.1)
    (noSpans : ∀ i∈after, (contactBand o (copy ms word i) (lo,hi)).contains lo →
      (contactBand o (copy ms word i) (lo,hi)).2<hi) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ :=
  escape_when_only_disjoint_bands wide last disjoint priority sorted reached only
    (fun pAfter cAfter => mixed_bands_disjoint_of_projected_gap last disjoint priority
      sorted reached pAfter cAfter tilt flat below right capStart gap) noSpans

#print axioms mixed_bands_disjoint_of_projected_gap
#print axioms escape_when_only_mixed_bands

/-- The full ray through `(X,H)` is parametrized so that the
horizontal crossing has time one. -/
noncomputable def capAim (source : Point) (X H : ℝ) : Ray :=
  ⟨source,(X-source.1,H-source.2)⟩

theorem cap_aim_contacts_cap {source : Point} {c : Mirror} {X H : ℝ}
    (flat : base c H) (below : source.2<H) (onCap : (X,H)∈c.closedSegment) :
    ClosedContact (capAim source X H) c 1 := by
  have height : (capAim source X H).direction.2=H-source.2 := rfl
  have nonzero := (sub_pos.mpr below).ne'
  have atTime : ObtuseLeftNearLeftEscape.horizontalTime H (capAim source X H)=1 := by
    dsimp [ObtuseLeftNearLeftEscape.horizontalTime,capAim]
    exact div_self nonzero
  have atX : ObtuseLeftNearLeftEscape.xAtHeight (capAim source X H) H=X := by
    change source.1+ObtuseLeftNearLeftEscape.horizontalTime H (capAim source X H)*(X-source.1)=X
    rw [atTime]
    ring
  apply (ObtuseLeftNearLeftEscape.horizontal_contact_exact flat).mpr
  rw [atTime,atX]
  exact ⟨height.trans_ne nonzero,rfl,zero_lt_one,(ObtuseCornerReduction.horizontal_closed flat _).mp onCap⟩

/-- Exact affine tests for whether a ray aimed through a cap point
would also reach the left tilt farther along that same line.
The inequalities use both actual tilt endpoints. -/
theorem cap_aim_later_tilt_iff {source : Point} {m : Mirror} {p X H : ℝ}
    (tilt : side m p 0) (right : 0<sideValue p source) (inside : p*H<X) :
    let offset := X-p*H
    let room := sideValue p source-offset
    (∃ t>1, ClosedContact (capAim source X H) m t) ↔
      0<room ∧
        (min m.startPoint.2 m.endPoint.2-H)*room≤offset*(H-source.2) ∧
        offset*(H-source.2)≤(max m.startPoint.2 m.endPoint.2-H)*room := by
  let offset := X-p*H
  let room := sideValue p source-offset
  let ray := capAim source X H
  have rate : sideValue p ray.direction= -room := by
    dsimp [ray,capAim,room,offset,sideValue]
    ring
  have timeValue (positive : 0<room) :
      ObtuseLeftNearLeftEscape.tiltTime p ray=sideValue p source/room := by
    unfold ObtuseLeftNearLeftEscape.tiltTime
    rw [rate]
    change -sideValue p source / -room=sideValue p source/room
    exact neg_div_neg_eq _ _
  have heightValue (positive : 0<room) :
      ObtuseLeftNearLeftEscape.tiltHeight p ray=H+offset*(H-source.2)/room := by
    unfold ObtuseLeftNearLeftEscape.tiltHeight
    rw [timeValue positive]
    change source.2+(sideValue p source/room)*(H-source.2)=H+offset*(H-source.2)/room
    have nonzero : sideValue p source-offset≠0 := positive.ne'
    dsimp only [room]
    field_simp [nonzero]
    ring
  change (∃ t>1, ClosedContact ray m t) ↔ _
  constructor
  · rintro ⟨t,beyond,contact⟩
    have support := side_at_closed_point tilt contact.2.1
    rw [sideValue_advance,rate] at support
    have amount : t*room=sideValue p source := by
      change sideValue p source+t*(-room)=0 at support
      linarith only [support]
    have positive : 0<room := pos_of_mul_pos_right (amount.symm ▸ right) contact.1.le
    obtain ⟨_,_,_,low,high⟩ := (ObtuseLeftNearLeftEscape.tilted_contact_exact tilt).mp contact
    rw [heightValue positive] at low high
    have lowEq := (le_div_iff₀ positive).mp (sub_le_iff_le_add'.mpr low)
    have highEq := (div_le_iff₀ positive).mp (le_sub_iff_add_le'.mpr high)
    exact ⟨positive,lowEq,highEq⟩
  · rintro ⟨positive,low,high⟩
    let t := ObtuseLeftNearLeftEscape.tiltTime p ray
    have further : 1<t := by
      dsimp only [t]
      rw [timeValue positive]
      apply (lt_div_iff₀ positive).mpr
      change 1*(sideValue p source-(X-p*H))<sideValue p source
      linarith only [inside]
    refine ⟨t,further,(ObtuseLeftNearLeftEscape.tilted_contact_exact tilt).mpr
      ⟨by rw [rate]; exact neg_ne_zero.mpr positive.ne',rfl,zero_lt_one.trans further,?_,?_⟩⟩
    · rw [heightValue positive]
      exact sub_le_iff_le_add'.mp ((le_div_iff₀ positive).mpr low)
    · rw [heightValue positive]
      exact le_sub_iff_add_le'.mp ((div_le_iff₀ positive).mpr high)

#print axioms cap_aim_contacts_cap
#print axioms cap_aim_later_tilt_iff

#print axioms projectTilt_mono
#print axioms mixed_contacts_projection
#print axioms mixed_contacts_cap_first
#print axioms mixed_contacts_impossible_of_projected_gap

end OMA.S_mo_286155.ObtuseMixedProjection
