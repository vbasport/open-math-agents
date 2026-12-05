import ObtuseMixedTiltReturn

namespace OMA.S_mo_286155.ObtuseInteriorBelow

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseTiltOnlyTermination ObtuseMixedTiltReturn

/-- The oriented reentry margin after a tilted reflection, measured
from an arbitrary starting point of the flight. -/
noncomputable def interiorReentryMargin (p q : ℝ) (start : Point) (height : ℝ) : ℝ :=
  (q-p)*(q-p)*height-(q-p)*sideValue p start-
    reentryFactor p q*((q-p)*sideValue q start)

/-- A tilted reflection reverses the normal rate of its own support.
The other normal rate is given by the reentry margin. -/
theorem interior_below_rates {m : Mirror} {p q t : ℝ} {r : Ray}
    (line : side m q 0) (hit : ClosedContact r m t) :
    let a := afterHit r m t
    t*((q-p)*sideValue p a.direction)=interiorReentryMargin p q r.origin a.origin.2 ∧
      t*((q-p)*sideValue q a.direction)=(q-p)*sideValue q r.origin := by
  let a := afterHit r m t
  let g := q-p
  have onQ : sideValue q a.origin=0 := side_at_closed_point line hit.2.1
  have pOrigin : sideValue p a.origin=g*a.origin.2 := by
    have x : a.origin.1=q*a.origin.2 := sub_eq_zero.mp onQ
    dsimp [sideValue,g]
    rw [x]
    ring
  have pFlight : t*sideValue p r.direction=g*a.origin.2-sideValue p r.origin := by
    have atLine := pOrigin
    change sideValue p (advance r.origin r.direction t)=_ at atLine
    rw [sideValue_advance] at atLine
    linarith only [atLine]
  have qFlight : t*sideValue q r.direction= -sideValue q r.origin := by
    have atLine := onQ
    change sideValue q (advance r.origin r.direction t)=0 at atLine
    rw [sideValue_advance] at atLine
    linarith only [atLine]
  have kick : t*AcuteCapRates.kick q r.direction.1 r.direction.2=
      -2*(t*sideValue q r.direction)/(1+q*q) := by
    dsimp [AcuteCapRates.kick,sideValue]
    ring
  change t*(g*sideValue p (reflected m r.direction))=_ ∧
    t*(g*sideValue q (reflected m r.direction))=_
  constructor
  · rw [cross_rate_on_reflection line]
    calc
      _ = g*(t*sideValue p r.direction+
          (t*AcuteCapRates.kick q r.direction.1 r.direction.2)*(1+p*q)) := by ring
      _ = _ := by rw [pFlight,kick,qFlight]; dsimp [interiorReentryMargin,reentryFactor,g]; ring
  · rw [own_turn line,show t*(g*(-sideValue q r.direction))=
      -g*(t*sideValue q r.direction) by ring,qFlight]
    ring

/-- If a ray from the wedge hits below the apex with a nonpositive
reentry margin, it has no further transverse contact. The horizontal
segments must lie on the wedge side of the opposite support. -/
theorem interior_below_clears_with_nonpositive_margin {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q t : ℝ} {r : Ray}
    (distinct : p≠q) (first : side (ms P) p 0) (second : side (ms Q) q 0)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, 0≤(q-p)*sideValue p z)
    (start : (q-p)*sideValue q r.origin≤0)
    (hit : ClosedContact r (ms Q) t) (below : (advance r.origin r.direction t).2<0)
    (margin : interiorReentryMargin p q r.origin (advance r.origin r.direction t).2≤0) :
    let a := afterHit r (ms Q) t
    a.direction≠(0,0) ∧ ∀ i u, ¬ClosedContact a (ms i) u := by
  let a := afterHit r (ms Q) t
  let g := q-p
  have gapNe : g≠0 := sub_ne_zero.mpr distinct.symm
  have square : 0<g*g := mul_self_pos.mpr gapNe
  have onQ : sideValue q a.origin=0 := side_at_closed_point second hit.2.1
  have pOrigin : g*sideValue p a.origin<0 := by
    have x : a.origin.1=q*a.origin.2 := sub_eq_zero.mp onQ
    have scaled : g*sideValue p a.origin=g*g*a.origin.2 := by
      dsimp [sideValue,g]
      rw [x]
      ring
    rw [scaled]
    exact mul_neg_of_pos_of_neg square below
  obtain ⟨pRate,qRate⟩ := interior_below_rates (p:=p) second hit
  have pOut : g*sideValue p a.direction≤0 := by
    by_contra! enters
    exact (mul_pos hit.1 enters).not_ge (pRate ▸ margin)
  have qOut : g*sideValue q a.direction<0 := by
    have incident := nonzero_support_rate second hit.2.2
    have nonzero : g*sideValue q a.direction≠0 := by
      change g*sideValue q (reflected (ms Q) r.direction)≠0
      rw [own_turn second]
      exact mul_ne_zero gapNe (neg_ne_zero.mpr incident)
    apply lt_of_le_of_ne _ nonzero
    by_contra! positive
    exact (mul_pos hit.1 positive).not_ge (qRate ▸ start)
  refine ⟨?_,?_⟩
  · intro zero
    rw [zero] at qOut
    simp [sideValue] at qOut
  · intro i u contact
    have afterOutside : g*sideValue p (advance a.origin a.direction u)<0 := by
      rw [sideValue_advance,show g*(sideValue p a.origin+u*sideValue p a.direction)=
        g*sideValue p a.origin+u*(g*sideValue p a.direction) by ring]
      exact add_neg_of_neg_of_nonpos pOrigin (mul_nonpos_of_nonneg_of_nonpos contact.1.le pOut)
    rcases complete i with rfl | rfl | onC | onD
    · rw [side_at_closed_point first contact.2.1,mul_zero] at afterOutside
      exact lt_irrefl _ afterOutside
    · have lands := side_at_closed_point second contact.2.1
      rw [sideValue_advance,onQ,zero_add] at lands
      have crossed : u*(g*sideValue q a.direction)=0 := by
        calc
          _ = g*(u*sideValue q a.direction) := by ring
          _ = 0 := by rw [lands,mul_zero]
      exact (mul_neg_of_pos_of_neg contact.1 qOut).ne crossed
    · exact afterOutside.not_ge (insideCaps i (.inl onC) _ contact.2.1)
    · exact afterOutside.not_ge (insideCaps i (.inr onD) _ contact.2.1)

/-- A below-apex hit after a flight from inside a right wedge is
followed immediately by a clear half-line when the caps are inside. -/
theorem perpendicular_inside_below_clears {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q t : ℝ} {r : Ray}
    (distinct : p≠q) (perpendicular : 1+p*q=0)
    (first : side (ms P) p 0) (second : side (ms Q) q 0)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, 0≤(q-p)*sideValue p z)
    (startP : 0≤(q-p)*sideValue p r.origin) (startQ : (q-p)*sideValue q r.origin≤0)
    (hit : ClosedContact r (ms Q) t) (below : (advance r.origin r.direction t).2<0) :
    let a := afterHit r (ms Q) t
    a.direction≠(0,0) ∧ ∀ i u, ¬ClosedContact a (ms i) u := by
  apply interior_below_clears_with_nonpositive_margin distinct first second complete
    insideCaps startQ hit below
  have square : 0<(q-p)*(q-p) := mul_self_pos.mpr (sub_ne_zero.mpr distinct.symm)
  have zero : reentryFactor p q=0 := by simp [reentryFactor,perpendicular]
  unfold interiorReentryMargin
  rw [zero,zero_mul,sub_zero]
  exact sub_nonpos.mpr ((mul_neg_of_pos_of_neg square below).le.trans startP)

/-- The closed positive sector of the two tilted supports. -/
def InPositiveSector (p q : ℝ) (z : Point) : Prop := 0≤sideValue p z ∧ sideValue q z≤0

theorem positive_sector_height_nonnegative {p q : ℝ} {z : Point} (ordered : p<q)
    (inside : InPositiveSector p q z) : 0≤z.2 := by
  have h : 0≤sideValue p z-sideValue q z := sub_nonneg.mpr (inside.2.trans inside.1)
  have product : 0≤(q-p)*z.2 := by dsimp [sideValue] at h; nlinarith only [h]
  exact nonneg_of_mul_nonneg_right product (sub_pos.mpr ordered)

/-- With perpendicular supports and both horizontal segments inside
the wedge, every contact of an infinite reflecting-tip trajectory
started inside the wedge stays above or at the apex. -/
theorem perpendicular_infinite_trace_stays_in_sector {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q : ℝ} (ordered : p<q) (perpendicular : 1+p*q=0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, InPositiveSector p q z)
    (r : ℕ → Ray) (i : ℕ → Fin n) (time : ℕ → ℝ)
    (start : InPositiveSector p q (r 0).origin)
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (time j) ∧
      r (j+1)=afterHit (r j) (ms (i j)) (time j)) :
    ∀ j, InPositiveSector p q (r j).origin ∧ 0≤(r j).origin.2 := by
  have posGap := sub_pos.mpr ordered
  have negGap := sub_neg.mpr ordered
  have inside (j : ℕ) : InPositiveSector p q (r j).origin := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have member : (r (j+1)).origin∈(ms (i j)).closedSegment := by
        rw [(steps j).2]
        exact (steps j).1.1.2.1
      have hit := (steps j).1.1
      have nextHit := (steps (j+1)).1.1
      rcases complete (i j) with atP | atQ | atC | atD
      · rw [atP] at member hit
        have notBelow : 0≤(r (j+1)).origin.2 := by
          by_contra! below
          have switched : 1+q*p=0 := by simpa only [mul_comm q p] using perpendicular
          have caps (k) (named : k=C ∨ k=D) (z) (on : z∈(ms k).closedSegment) :
              0≤(p-q)*sideValue q z :=
            mul_nonneg_of_nonpos_of_nonpos negGap.le (insideCaps k named z on).2
          have lower : (advance (r j).origin (r j).direction (time j)).2<0 := by
            rw [(steps j).2,atP] at below
            exact below
          have clear := (perpendicular_inside_below_clears ordered.ne.symm switched right left
            (fun k => by rcases complete k with h | h | h | h
                         exacts [.inr (.inl h),.inl h,.inr (.inr (.inl h)),.inr (.inr (.inr h))])
            caps (mul_nonneg_of_nonpos_of_nonpos negGap.le ih.2)
            (mul_nonpos_of_nonpos_of_nonneg negGap.le ih.1) hit lower).2
          rw [(steps j).2,atP] at nextHit
          exact clear _ _ nextHit
        have on := side_at_closed_point left member
        have x : (r (j+1)).origin.1=p*(r (j+1)).origin.2 := sub_eq_zero.mp on
        refine ⟨on.ge,?_⟩
        dsimp [sideValue]
        rw [x,←sub_mul]
        exact mul_nonpos_of_nonpos_of_nonneg negGap.le notBelow
      · rw [atQ] at member hit
        have notBelow : 0≤(r (j+1)).origin.2 := by
          by_contra! below
          have caps (k) (named : k=C ∨ k=D) (z) (on : z∈(ms k).closedSegment) :
              0≤(q-p)*sideValue p z := mul_nonneg posGap.le (insideCaps k named z on).1
          have lower : (advance (r j).origin (r j).direction (time j)).2<0 := by
            rw [(steps j).2,atQ] at below
            exact below
          have clear := (perpendicular_inside_below_clears ordered.ne perpendicular left right complete
            caps (mul_nonneg posGap.le ih.1) (mul_nonpos_of_nonneg_of_nonpos posGap.le ih.2)
            hit lower).2
          rw [(steps j).2,atQ] at nextHit
          exact clear _ _ nextHit
        have on := side_at_closed_point right member
        have x : (r (j+1)).origin.1=q*(r (j+1)).origin.2 := sub_eq_zero.mp on
        refine ⟨?_,on.le⟩
        dsimp [sideValue]
        rw [x,←sub_mul]
        exact mul_nonneg posGap.le notBelow
      · exact insideCaps _ (.inl atC) _ member
      · exact insideCaps _ (.inr atD) _ member
  intro j
  exact ⟨inside j,positive_sector_height_nonnegative ordered (inside j)⟩

private theorem affine_nonnegative_inside {x rate t u : ℝ} (time : 0<t)
    (starts : 0≤x) (ends : 0≤x+t*rate) (inside : 0≤u ∧ u≤t) : 0≤x+u*rate := by
  have balance : t*(x+u*rate)=(t-u)*x+u*(x+t*rate) := by ring
  apply nonneg_of_mul_nonneg_right _ time
  rw [balance]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr inside.2) starts) (mul_nonneg inside.1 ends)

/-- Between consecutive contacts, an infinite trajectory in the
perpendicular cap-contained layout stays in the positive sector. -/
theorem perpendicular_infinite_flights_stay_in_sector {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q : ℝ} (ordered : p<q) (perpendicular : 1+p*q=0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, InPositiveSector p q z)
    (r : ℕ → Ray) (i : ℕ → Fin n) (time : ℕ → ℝ)
    (start : InPositiveSector p q (r 0).origin)
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (time j) ∧
      r (j+1)=afterHit (r j) (ms (i j)) (time j))
    (j : ℕ) (u : ℝ) (during : 0≤u ∧ u≤time j) :
    InPositiveSector p q (advance (r j).origin (r j).direction u) := by
  have inside := perpendicular_infinite_trace_stays_in_sector ordered perpendicular left right
    complete insideCaps r i time start steps
  have ⟨startP,startQ⟩ := (inside j).1
  have ⟨endP,endQ⟩ := (inside (j+1)).1
  rw [(steps j).2] at endP endQ
  change 0≤sideValue p (advance (r j).origin (r j).direction (time j)) at endP
  change sideValue q (advance (r j).origin (r j).direction (time j))≤0 at endQ
  rw [sideValue_advance] at endP endQ
  constructor
  · rw [sideValue_advance]
    exact affine_nonnegative_inside (steps j).1.1.1 startP endP during
  · have negEnd : 0≤ -sideValue q (r j).origin+time j*(-sideValue q (r j).direction) := by
      linarith only [endQ]
    have negDuring := affine_nonnegative_inside (steps j).1.1.1 (neg_nonneg.mpr startQ) negEnd during
    rw [sideValue_advance]
    linarith only [negDuring]

/-- A nondegenerate height clipping that retains all nonnegative
parts of the mirrors preserves trapping for a launch inside the
perpendicular wedge. An escape in the clipped layout therefore
also implies an escape for the original launch. -/
theorem perpendicular_height_clipping_preserves_trapping {n : ℕ} {ms trimmed : Fin n → Mirror}
    {P Q C D : Fin n} {p q : ℝ} {start : Ray} (ordered : p<q) (perpendicular : 1+p*q=0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, InPositiveSector p q z)
    (inside : InPositiveSector p q start.origin) (moving : start.direction≠(0,0))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (smaller : ∀ i, (trimmed i).closedSegment⊆(ms i).closedSegment)
    (retained : ∀ i z, z∈(ms i).closedSegment → 0≤z.2 → z∈(trimmed i).closedSegment)
    (trapped : ¬EscapesWithReflectingTips ms start) :
    ¬EscapesWithReflectingTips trimmed start := by
  obtain ⟨r,i,time,initial,steps⟩ := ObtuseReflectingSwitchDepth.closed_infinite_path moving trapped
  have allInside := perpendicular_infinite_trace_stays_in_sector ordered perpendicular left right
    complete insideCaps r i time (by rw [initial]; exact inside) steps
  apply ObtuseProjectionTrimming.retained_infinite_trace_preserves_trapping
    disjoint smaller r i time initial steps
  intro j
  apply retained _ _ _ (allInside (j+1)).2
  rw [(steps j).2]
  exact (steps j).1.1.2.1

private theorem tilt_positive_height_clip {m : Mirror} {k : ℝ} (line : side m k 0)
    (positive : 0<max m.startPoint.2 m.endPoint.2) :
    ∃ clipped : Mirror, clipped.closedSegment=m.closedSegment∩{z | 0≤z.2} := by
  let low := min m.startPoint.2 m.endPoint.2
  let cut := max 0 low
  let high := max m.startPoint.2 m.endPoint.2
  have heightsDistinct : m.startPoint.2≠m.endPoint.2 := by
    intro same
    exact m.nondegenerate (Prod.ext (by rw [line.1,line.2,same]) same)
  have lowHigh : low<high := by
    rcases lt_or_gt_of_ne heightsDistinct with up | down
    · simpa [low,high,min_eq_left up.le,max_eq_right up.le] using up
    · simpa [low,high,min_eq_right down.le,max_eq_left down.le] using down
  have cutHigh : cut<high := max_lt positive lowHigh
  let clipped : Mirror := ⟨(k*cut,cut),(k*high,high),fun same =>
    cutHigh.ne (congrArg Prod.snd same)⟩
  have clippedLine : side clipped k 0 := by
    constructor <;> simp [clipped]
  refine ⟨clipped,Set.ext fun z => ?_⟩
  constructor
  · intro member
    obtain ⟨lo,hi⟩ := ObtuseBelowTipMargin.closed_height_bounds member
    change min cut high≤z.2 at lo
    change z.2≤max cut high at hi
    rw [min_eq_left cutHigh.le] at lo
    rw [max_eq_right cutHigh.le] at hi
    have x : z=(k*z.2,z.2) := Prod.ext (sub_eq_zero.mp (side_at_closed_point clippedLine member)) rfl
    exact ⟨x.symm ▸ ObtuseDirectTipEscape.tilted_closed line
      ((le_max_right 0 low).trans lo) hi,(le_max_left 0 low).trans lo⟩
  · intro member
    obtain ⟨lo,hi⟩ := ObtuseBelowTipMargin.closed_height_bounds member.1
    have x : z=(k*z.2,z.2) := Prod.ext (sub_eq_zero.mp (side_at_closed_point line member.1)) rfl
    exact x.symm ▸ ObtuseDirectTipEscape.tilted_closed clippedLine
      ((min_eq_left cutHigh.le).symm ▸ max_le member.2 lo)
      ((max_eq_right cutHigh.le).symm ▸ hi)

/-- Construct the layout with the portions below the apex removed.
For an inside launch, an escape in this layout gives an escape in
the original perpendicular layout. -/
theorem perpendicular_positive_height_layout {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {p q : ℝ} (ordered : p<q) (perpendicular : 1+p*q=0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, InPositiveSector p q z)
    (leftPositive : 0<max (ms P).startPoint.2 (ms P).endPoint.2)
    (rightPositive : 0<max (ms Q).startPoint.2 (ms Q).endPoint.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ trimmed : Fin n → Mirror,
      (∀ i, (trimmed i).closedSegment=(ms i).closedSegment∩{z | 0≤z.2}) ∧
      ∀ start : Ray, InPositiveSector p q start.origin → start.direction≠(0,0) →
        EscapesWithReflectingTips trimmed start → EscapesWithReflectingTips ms start := by
  classical
  have pieces (i : Fin n) : ∃ clipped : Mirror,
      clipped.closedSegment=(ms i).closedSegment∩{z | 0≤z.2} := by
    rcases complete i with rfl | rfl | onC | onD
    · exact tilt_positive_height_clip left leftPositive
    · exact tilt_positive_height_clip right rightPositive
    · exact ⟨ms i,Set.ext fun z => ⟨fun member =>
        ⟨member,positive_sector_height_nonnegative ordered (insideCaps i (.inl onC) z member)⟩,
        fun member => member.1⟩⟩
    · exact ⟨ms i,Set.ext fun z => ⟨fun member =>
        ⟨member,positive_sector_height_nonnegative ordered (insideCaps i (.inr onD) z member)⟩,
        fun member => member.1⟩⟩
  choose trimmed geometry using pieces
  refine ⟨trimmed,geometry,?_⟩
  intro start inside moving escaped
  by_contra trapped
  have smaller (i) : (trimmed i).closedSegment⊆(ms i).closedSegment := by
    rw [geometry]
    exact Set.inter_subset_left
  have retained (i) (z) (member : z∈(ms i).closedSegment) (high : 0≤z.2) :
      z∈(trimmed i).closedSegment := by rw [geometry]; exact ⟨member,high⟩
  exact perpendicular_height_clipping_preserves_trapping ordered perpendicular left right
    complete insideCaps inside moving disjoint smaller retained trapped escaped

/-- In a right wedge with both horizontal mirrors inside the
sector, the aim at the apex escapes. If a tilted segment covers the
apex, the reflection sends the ray outside the opposite support. -/
theorem perpendicular_cap_contained_apex_aim_escapes {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K x y : ℝ} (perpendicular : 1+p*q=0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) (levels : H<K)
    (height : 0<y) (below : y<H) (insideP : p*y<x) (insideQ : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (insideCaps : ∀ i, (i=C ∨ i=D) → ∀ z∈(ms i).closedSegment, InPositiveSector p q z) :
    EscapesWithReflectingTips ms ⟨(x,y),(-x,-y)⟩ := by
  let r : Ray := ⟨(x,y),(-x,-y)⟩
  have apex : advance r.origin r.direction 1=(0,0) := by
    apply Prod.ext <;> dsimp [advance,r] <;> ring
  have towardP : sideValue p r.direction<0 := by dsimp [sideValue,r]; linarith only [insideP]
  have towardQ : 0<sideValue q r.direction := by dsimp [sideValue,r]; linarith only [insideQ]
  have onlyApex {m : Mirror} {k u : ℝ} (line : side m k 0)
      (initial : x-k*y≠0) (hit : ClosedContact r m u) : u=1 := by
    have contact := side_at_closed_point line hit.2.1
    have form : sideValue k (advance r.origin r.direction u)=(1-u)*(x-k*y) := by
      dsimp [advance,sideValue,r]
      ring
    rw [form] at contact
    exact (sub_eq_zero.mp ((mul_eq_zero.mp contact).resolve_right initial)).symm
  have capClear {m : Mirror} {level : ℝ} (line : base m level) (high : y<level) (u : ℝ) :
      ¬ClosedContact r m u := by
    intro hit
    have on := level_at_closed_point line hit.2.1
    change y+u*(-y)=level at on
    linarith only [on,high,mul_neg_of_pos_of_neg hit.1 (neg_neg_of_pos height)]
  have noEarlier (i : Fin n) (u : ℝ) (early : u<1) : ¬ClosedContact r (ms i) u := by
    intro hit
    rcases complete i with rfl | rfl | rfl | rfl
    · exact early.ne (onlyApex left (sub_pos.mpr insideP).ne' hit)
    · exact early.ne (onlyApex right (sub_neg.mpr insideQ).ne hit)
    · exact capClear near below u hit
    · exact capClear far (below.trans levels) u hit
  have clearsFromApex {m : Mirror} {k u : ℝ} {v : Point} (line : side m k 0) :
      ¬ClosedContact (⟨(0,0),v⟩ : Ray) m u := by
    intro hit
    have on := side_at_closed_point line hit.2.1
    rw [sideValue_advance,show sideValue k (0,0)=0 by simp [sideValue],zero_add] at on
    exact (mul_ne_zero hit.1.ne' (nonzero_support_rate line hit.2.2)) on
  by_cases onP : (0,0)∈(ms P).closedSegment
  · let v := reflected (ms P) r.direction
    have outside : 0<sideValue q v := by
      change 0<sideValue q (reflected (ms P) r.direction)
      rw [cross_rate_on_reflection left,mul_comm q p,perpendicular,mul_zero,add_zero]
      exact towardQ
    have first : ClosedFirst ms r P 1 :=
      ⟨⟨zero_lt_one,apex.symm ▸ onP,transverse_to_tilt left towardP.ne⟩,noEarlier⟩
    apply ObtuseDirectTipEscape.reflect_and_escape first
    have after : afterHit r (ms P) 1=(⟨(0,0),v⟩ : Ray) := by
      change (⟨advance r.origin r.direction 1,v⟩ : Ray)=_
      rw [apex]
    rw [after]
    refine ⟨[],_,.nil _,?_,?_⟩
    · intro zero
      change v=(0,0) at zero
      rw [zero] at outside
      simp [sideValue] at outside
    · intro i u hit
      have atSide : 0<sideValue q (advance (0,0) v u) := by
        rw [sideValue_advance,show sideValue q (0,0)=0 by simp [sideValue],zero_add]
        exact mul_pos hit.1 outside
      rcases complete i with rfl | rfl | onC | onD
      · exact clearsFromApex left hit
      · exact clearsFromApex right hit
      · exact atSide.not_ge (insideCaps i (.inl onC) _ hit.2.1).2
      · exact atSide.not_ge (insideCaps i (.inr onD) _ hit.2.1).2
  by_cases onQ : (0,0)∈(ms Q).closedSegment
  · let v := reflected (ms Q) r.direction
    have outside : sideValue p v<0 := by
      change sideValue p (reflected (ms Q) r.direction)<0
      rw [cross_rate_on_reflection right,perpendicular,mul_zero,add_zero]
      exact towardP
    have first : ClosedFirst ms r Q 1 :=
      ⟨⟨zero_lt_one,apex.symm ▸ onQ,transverse_to_tilt right towardQ.ne'⟩,noEarlier⟩
    apply ObtuseDirectTipEscape.reflect_and_escape first
    have after : afterHit r (ms Q) 1=(⟨(0,0),v⟩ : Ray) := by
      change (⟨advance r.origin r.direction 1,v⟩ : Ray)=_
      rw [apex]
    rw [after]
    refine ⟨[],_,.nil _,?_,?_⟩
    · intro zero
      change v=(0,0) at zero
      rw [zero] at outside
      simp [sideValue] at outside
    · intro i u hit
      have atSide : sideValue p (advance (0,0) v u)<0 := by
        rw [sideValue_advance,show sideValue p (0,0)=0 by simp [sideValue],zero_add]
        exact mul_neg_of_pos_of_neg hit.1 outside
      rcases complete i with rfl | rfl | onC | onD
      · exact clearsFromApex left hit
      · exact clearsFromApex right hit
      · exact atSide.not_ge (insideCaps i (.inl onC) _ hit.2.1).1
      · exact atSide.not_ge (insideCaps i (.inr onD) _ hit.2.1).1
  refine ⟨[],r,.nil _,fun zero => (neg_ne_zero.mpr height.ne') (congrArg Prod.snd zero),?_⟩
  intro i u hit
  rcases complete i with rfl | rfl | rfl | rfl
  · have member := hit.2.1
    rw [onlyApex left (sub_pos.mpr insideP).ne' hit,apex] at member
    exact onP member
  · have member := hit.2.1
    rw [onlyApex right (sub_neg.mpr insideQ).ne hit,apex] at member
    exact onQ member
  · exact capClear near below u hit
  · exact capClear far (below.trans levels) u hit

#print axioms interior_below_rates
#print axioms interior_below_clears_with_nonpositive_margin
#print axioms perpendicular_inside_below_clears
#print axioms perpendicular_infinite_trace_stays_in_sector
#print axioms perpendicular_infinite_flights_stay_in_sector
#print axioms perpendicular_height_clipping_preserves_trapping
#print axioms perpendicular_positive_height_layout
#print axioms perpendicular_cap_contained_apex_aim_escapes

end OMA.S_mo_286155.ObtuseInteriorBelow
