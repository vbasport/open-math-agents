import ObtuseFarFanTiltExtent

namespace OMA.S_mo_286155.ObtuseFarFanCapWindows

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseClosedTiltBridge
open ObtuseLeftNearLeftEscape ObtuseTiltOnlyTermination
open ObtuseLowerMirrorApexAim ObtuseFarFanTiltExtent ObtuseCornerLaunchEscape

/-- The straight line containing the ray after its lower-mirror
and right-tilt reflections. The source of this line is the virtual
image reflected first in the lower horizontal line and then in the tilt. -/
noncomputable def rightReflectedSourceRay (q U x Y ξ : ℝ) : Ray :=
  ⟨AcuteCapRates.turn q x Y,AcuteCapRates.turn q ξ (-U)⟩

private noncomputable def landingNumerator (r : Ray) (h : ℝ) : ℝ :=
  r.origin.1*r.direction.2+(h-r.origin.2)*r.direction.1

/-- With upward velocity, the two inequalities are exactly the
closed landing test at a horizontal level. They are affine in ξ. -/
noncomputable def rightCapWindow (q U x Y h : ℝ) (m : Mirror) : Set ℝ :=
  { ξ | let r := rightReflectedSourceRay q U x Y ξ
        min m.startPoint.1 m.endPoint.1*r.direction.2≤landingNumerator r h ∧
        landingNumerator r h≤max m.startPoint.1 m.endPoint.1*r.direction.2 }

private theorem turn_advance (q : ℝ) (o v : Point) (t : ℝ) :
    AcuteCapRates.turn q (advance o v t).1 (advance o v t).2 =
      advance (AcuteCapRates.turn q o.1 o.2) (AcuteCapRates.turn q v.1 v.2) t := by
  apply Prod.ext <;> dsimp only [advance,AcuteCapRates.turn,AcuteCapRates.kick] <;>
    field_simp [(AcuteCapRates.denom_pos q).ne'] <;> ring

private theorem turn_fixes_support (q h : ℝ) : AcuteCapRates.turn q (q*h) h=(q*h,h) := by
  simp [AcuteCapRates.turn,AcuteCapRates.kick]

private theorem shifted_x_at_height (o v : Point) (h t : ℝ) (vertical : v.2≠0) :
    xAtHeight ⟨advance o v t,v⟩ h=xAtHeight ⟨o,v⟩ h := by
  dsimp only [xAtHeight,advance]
  field_simp [vertical]
  ring

private theorem x_at_height_numerator {r : Ray} (h : ℝ) (vertical : r.direction.2≠0) :
    xAtHeight r h = landingNumerator r h/r.direction.2 := by
  apply (eq_div_iff vertical).mpr
  unfold xAtHeight landingNumerator
  rw [add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ vertical]

/-- An upward virtual ray is in the window precisely when its
landing lies in the closed horizontal span. -/
theorem rightCapWindow_iff_landing {q U x Y h ξ : ℝ} {m : Mirror}
    (up : 0<(rightReflectedSourceRay q U x Y ξ).direction.2) :
    ξ∈rightCapWindow q U x Y h m ↔
      min m.startPoint.1 m.endPoint.1≤xAtHeight (rightReflectedSourceRay q U x Y ξ) h ∧
      xAtHeight (rightReflectedSourceRay q U x Y ξ) h≤max m.startPoint.1 m.endPoint.1 := by
  rw [x_at_height_numerator h up.ne']
  exact and_congr (le_div_iff₀ up).symm (div_le_iff₀ up).symm

private theorem right_return_affine (q U ξ : ℝ) :
    (AcuteCapRates.turn q ξ (-U)).1 =
      (AcuteCapRates.turn q 0 (-U)).1+ξ*(AcuteCapRates.turn q 1 0).1 ∧
    (AcuteCapRates.turn q ξ (-U)).2 =
      (AcuteCapRates.turn q 0 (-U)).2+ξ*(AcuteCapRates.turn q 1 0).2 := by
  constructor <;> dsimp only [AcuteCapRates.turn,AcuteCapRates.kick] <;>
    field_simp [(AcuteCapRates.denom_pos q).ne'] <;> ring

theorem cap_window_has_affine_guards (q U x Y h : ℝ) (m : Mirror) :
    ∃ A B C D : ℝ, ∀ ξ, ξ∈rightCapWindow q U x Y h m ↔ 0≤A+B*ξ ∧ 0≤C+D*ξ := by
  let o := AcuteCapRates.turn q x Y
  let w := AcuteCapRates.turn q 0 (-U)
  let v := AcuteCapRates.turn q 1 0
  let lo := min m.startPoint.1 m.endPoint.1
  let hi := max m.startPoint.1 m.endPoint.1
  refine ⟨(o.1-lo)*w.2+(h-o.2)*w.1,(o.1-lo)*v.2+(h-o.2)*v.1,
    (hi-o.1)*w.2-(h-o.2)*w.1,(hi-o.1)*v.2-(h-o.2)*v.1,?_⟩
  intro ξ
  change (lo*(AcuteCapRates.turn q ξ (-U)).2≤
      o.1*(AcuteCapRates.turn q ξ (-U)).2+(h-o.2)*(AcuteCapRates.turn q ξ (-U)).1 ∧
    o.1*(AcuteCapRates.turn q ξ (-U)).2+(h-o.2)*(AcuteCapRates.turn q ξ (-U)).1≤
      hi*(AcuteCapRates.turn q ξ (-U)).2) ↔ _
  obtain ⟨hw1,hw2⟩ := right_return_affine q U ξ
  change (AcuteCapRates.turn q ξ (-U)).1=w.1+ξ*v.1 at hw1
  change (AcuteCapRates.turn q ξ (-U)).2=w.2+ξ*v.2 at hw2
  rw [hw1,hw2]
  constructor <;> intro h <;> exact ⟨by nlinarith only [h.1],by nlinarith only [h.2]⟩

private theorem right_branch_rebound_of_span {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (lo : min (ms C).startPoint.1 (ms C).endPoint.1<lowerCrossingOfSupportAim p H K x y)
    (hi : lowerCrossingOfSupportAim q H K x y<max (ms C).startPoint.1 (ms C).endPoint.1)
    {ξ : ℝ} (hξ : ξ∈Set.Icc (-p*(K-y)) (q*K-x))
    (blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(x,y),(ξ,K-y)⟩) :
    let v := rightReflectedSourceRay q (K-y) x (2*H-y) ξ
    let Z := H-(K-y)*((q*H-(x+(H-y)/(K-y)*ξ))/(ξ+q*(K-y)))
    ∃ rebound : Ray, MovesInsideWedge p q rebound ∧
      rebound.origin.2=Z ∧ rebound.origin∈(ms Q).closedSegment ∧
      rebound.direction=v.direction ∧
      (∀ h, xAtHeight rebound h=xAtHeight v h) ∧
      ¬EscapesWithReflectingTips ms rebound := by
  let U := K-y
  let Y := 2*H-y
  let t := (H-y)/U
  let a := x+t*ξ
  let initial : Ray := ⟨(x,y),(ξ,U)⟩
  let descending : Ray := ⟨(a,H),(ξ,-U)⟩
  let v := rightReflectedSourceRay q U x Y ξ
  have up : 0<U := sub_pos.mpr (below.trans levels)
  have clock : t*U=H-y := div_mul_cancel₀ _ up.ne'
  have tPos : 0<t := div_pos (sub_pos.mpr below) up
  have tBelow : t<1 := (div_lt_one up).mpr (by dsimp only [U]; linarith only [levels])
  have xiPos : 0<ξ := (mul_pos (neg_pos.mpr pNeg) up).trans_le hξ.1
  have fanLeft : p*K≤x+ξ :=
    (mul_lt_mul_of_neg_left (below.trans levels) pNeg).le.trans
      (insideLeft.trans (lt_add_of_pos_right _ xiPos)).le
  have fanRight : x+ξ≤q*K := by linarith only [hξ.2]
  have first := (far_fan_hits_lower_interior_first_of_span ms P Q C D
    below levels insideLeft insideRight complete left right near far lo hi fanLeft fanRight).1
  have firstC : ClosedFirst ms initial C t := by
    simpa only [add_sub_cancel_left] using first
  have landC : advance initial.origin initial.direction t=(a,H) := by
    apply Prod.ext
    · rfl
    · change y+t*U=H
      linarith only [clock]
  have afterC : afterHit initial (ms C) t=descending := by
    change (⟨advance initial.origin initial.direction t,reflected (ms C) (ξ,U)⟩ : Ray)=_
    rw [landC,reflected_base near]
  have blockedC : ¬EscapesWithReflectingTips ms descending := by
    intro h
    exact blockedLaunch (reflect_and_escape firstC (afterC.symm ▸ h))
  have atLeft : p*H<a := by
    have lower := mul_nonneg tPos.le xiPos.le
    dsimp only [a]
    linarith only [mul_neg_of_neg_of_pos pNeg (sub_pos.mpr below),insideLeft,lower]
  have atRight : a<q*H := by
    have blend : a-q*H=(1-t)*(x-q*y)+t*(x+ξ-q*K) := by
      dsimp only [a]
      have weighted := congrArg (fun z : ℝ => q*z) clock
      dsimp only [U] at weighted
      nlinarith only [weighted]
    exact sub_neg.mp (blend ▸ add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.mpr tBelow) (sub_neg.mpr insideRight))
      (mul_nonpos_of_nonneg_of_nonpos tPos.le (sub_nonpos.mpr fanRight)))
  have leftRate : 0≤ξ+p*U := by linarith only [hξ.1]
  have rightRate : 0<ξ+q*U := add_pos xiPos (mul_pos qPos up)
  let s := (q*H-a)/(ξ+q*U)
  let Z := H-U*s
  obtain ⟨landQ,firstQ⟩ := trapped_descent_away_left_first_right left right near far levels
    complete atLeft atRight up leftRate rightRate blockedC
  have qTime : s*(ξ+q*U)=q*H-a := div_mul_cancel₀ _ rightRate.ne'
  have zPos : 0<Z := by
    have weighted : Z*(ξ+q*U)=H*(ξ+p*U)+U*(a-p*H) := by
      dsimp only [Z]
      nlinarith only [congrArg (fun z : ℝ => U*z) qTime]
    apply pos_of_mul_pos_left _ rightRate.le
    rw [weighted]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (positive.trans below).le leftRate)
      (mul_pos up (sub_pos.mpr atLeft))
  let rebound : Ray := ⟨(q*Z,Z),v.direction⟩
  have afterQ : afterHit descending (ms Q) s=rebound := by
    change (⟨advance (a,H) (ξ,-U) s,reflected (ms Q) (ξ,-U)⟩ : Ray)=_
    rw [landQ,AcuteCapRates.reflection right]
    rfl
  have across : 0<sideValue p v.direction := by
    change 0<sideValue p (AcuteCapRates.turn q ξ (-U))
    rw [←AcuteCapRates.reflection right,cross_rate_on_reflection right]
    have baseRate : sideValue p (ξ,-U)=ξ+p*U := by dsimp [sideValue]; ring
    rw [baseRate]
    apply add_pos_of_nonneg_of_pos leftRate
    have kick : AcuteCapRates.kick q (ξ,-U).1 (ξ,-U).2<0 := by
      unfold AcuteCapRates.kick
      exact div_neg_of_neg_of_pos (by nlinarith only [rightRate]) (AcuteCapRates.denom_pos q)
    exact mul_pos_of_neg_of_neg kick wide
  have away : sideValue q v.direction<0 := by
    change sideValue q (AcuteCapRates.turn q ξ (-U))<0
    rw [←AcuteCapRates.reflection right,own_turn right]
    change -(ξ-q*(-U))<0
    have h : ξ-q*(-U)=ξ+q*U := by ring
    rw [h]
    exact neg_lt_zero.mpr rightRate
  have inside : MovesInsideWedge p q rebound := by
    refine ⟨?_,by simp [rebound,sideValue],across,away⟩
    change 0≤q*Z-p*Z
    rw [←sub_mul]
    exact (mul_pos (sub_pos.mpr (pNeg.trans qPos)) zPos).le
  have rising : 0<v.direction.2 := moves_inside_wedge_rises (r:=rebound) (pNeg.trans qPos) inside
  have virtualC : advance (x,Y) (ξ,-U) t=(a,H) := by
    apply Prod.ext
    · rfl
    · change Y+t*(-U)=H
      dsimp only [Y]
      linarith only [clock]
  have virtualQ : advance (x,Y) (ξ,-U) (t+s)=(q*Z,Z) := by
    calc
      _=advance (advance (x,Y) (ξ,-U) t) (ξ,-U) s := by
        apply Prod.ext <;> dsimp only [advance] <;> ring
      _=_ := by rw [virtualC]; exact landQ
  have virtualReturn : advance v.origin v.direction (t+s)=(q*Z,Z) := by
    change advance (AcuteCapRates.turn q x Y) (AcuteCapRates.turn q ξ (-U)) (t+s)=(q*Z,Z)
    rw [←turn_advance q (x,Y) (ξ,-U) (t+s),virtualQ]
    exact turn_fixes_support q Z
  have proj (h : ℝ) : xAtHeight rebound h=xAtHeight v h := by
    change xAtHeight ⟨(q*Z,Z),v.direction⟩ h=_
    rw [←virtualReturn]
    exact shifted_x_at_height _ _ _ _ rising.ne'
  have onTilt : rebound.origin∈(ms Q).closedSegment := by
    have member := firstQ.1.2.1
    change advance (a,H) (ξ,-U) s∈(ms Q).closedSegment at member
    change (q*Z,Z)∈(ms Q).closedSegment
    rwa [landQ] at member
  refine ⟨rebound,inside,rfl,onTilt,rfl,proj,?_⟩
  intro tail
  exact blockedC (reflect_and_escape firstQ (afterQ.symm ▸ tail))
/-- The first tilted contact in the right return branch also bounds
the bottom of the right mirror. -/
theorem right_bottom_required_of_lower_return {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (lo : min (ms C).startPoint.1 (ms C).endPoint.1<lowerCrossingOfSupportAim p H K x y)
    (hi : lowerCrossingOfSupportAim q H K x y<max (ms C).startPoint.1 (ms C).endPoint.1)
    {ξ : ℝ} (hξ : ξ∈Set.Icc (-p*(K-y)) (q*K-x))
    (blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(x,y),(ξ,K-y)⟩) :
    min (ms Q).startPoint.2 (ms Q).endPoint.2≤
      H-(K-y)*((q*H-(x+(H-y)/(K-y)*ξ))/(ξ+q*(K-y))) := by
  obtain ⟨rebound,_,height,onTilt,_,_,_⟩ := right_branch_rebound_of_span ms P Q C D
    pNeg qPos wide positive below levels insideLeft insideRight complete left right near far
    lo hi hξ blockedLaunch
  exact height ▸ (ObtuseBelowTipMargin.closed_height_bounds onTilt).1

private theorem trapped_right_branch_rebound {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {ξ : ℝ} (hξ : ξ∈Set.Icc (-p*(K-y)) (q*K-x)) :
    let v := rightReflectedSourceRay q (K-y) x (2*H-y) ξ
    let Z := H-(K-y)*((q*H-(x+(H-y)/(K-y)*ξ))/(ξ+q*(K-y)))
    ∃ rebound : Ray, MovesInsideWedge p q rebound ∧
      rebound.origin.2=Z ∧ rebound.origin∈(ms Q).closedSegment ∧
      rebound.direction=v.direction ∧
      (∀ h, xAtHeight rebound h=xAtHeight v h) ∧
      ¬EscapesWithReflectingTips ms rebound := by
  obtain ⟨lo,hi⟩ := trapped_lower_span_strictly_covers_far_projections_any_upper_span
    ms P Q C D pNeg qPos wide.le positive below levels insideLeft insideRight complete left right
    near far leftDisjoint rightDisjoint trapped
  have blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(x,y),(ξ,K-y)⟩ :=
    fun escape => trapped ⟨_,fun zero => (sub_pos.mpr (below.trans levels)).ne' (congrArg Prod.snd zero),escape⟩
  exact right_branch_rebound_of_span ms P Q C D pNeg qPos wide positive below levels
    insideLeft insideRight complete left right near far lo hi hξ blockedLaunch

/-- A trap forces the union of two cap windows to cover the whole
rightward branch from the left-parallel aim to the upper right corner. -/
theorem trapped_right_branch_covered_by_cap_windows {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    Set.Icc (-p*(K-y)) (q*K-x) ⊆
      rightCapWindow q (K-y) x (2*H-y) H (ms C) ∪ rightCapWindow q (K-y) x (2*H-y) K (ms D) := by
  intro ξ hξ
  let U := K-y
  let Y := 2*H-y
  let v := rightReflectedSourceRay q U x Y ξ
  obtain ⟨rebound,inside,_,_,vel,proj,blocked⟩ := trapped_right_branch_rebound ms P Q C D
    pNeg qPos wide positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped hξ
  have rising : 0<v.direction.2 := by
    rw [←vel]
    exact moves_inside_wedge_rises (pNeg.trans qPos) inside
  have locate {c : Fin n} {h s : ℝ} (flat : base (ms c) h)
      (contact : ClosedContact rebound (ms c) s) : ξ∈rightCapWindow q U x Y h (ms c) := by
    have b := (horizontal_contact_exact flat).mp contact
    exact (rightCapWindow_iff_landing rising).mpr (proj h ▸ b.2.2.2)
  by_contra noWindows
  obtain ⟨noC,noD⟩ : ξ∉rightCapWindow q U x Y H (ms C) ∧
      ξ∉rightCapWindow q U x Y K (ms D) :=
    ⟨fun hc => noWindows (.inl hc),fun hd => noWindows (.inr hd)⟩
  have tail : EscapesWithReflectingTips ms rebound := by
    obtain ⟨noP,noQ⟩ := moves_inside_wedge_clears_tilts left right inside
    have up : 0<rebound.direction.2 := moves_inside_wedge_rises (pNeg.trans qPos) inside
    refine ⟨[],rebound,.nil _,fun zero => up.ne' (congrArg Prod.snd zero),?_⟩
    intro i s hit
    rcases complete i with rfl | rfl | rfl | rfl
    · exact noP s hit
    · exact noQ s hit
    · exact noC (locate near hit)
    · exact noD (locate far hit)
  exact blocked tail

/-- The descending ray after the rightward branch reflects on the upper
mirror. The height of its origin is the upper mirror's level. -/
noncomputable def rightFarDescent (q U x Y K ξ : ℝ) : Ray :=
  let v := rightReflectedSourceRay q U x Y ξ
  ⟨(xAtHeight v K,K),(v.direction.1,-v.direction.2)⟩

/-- A return that misses the lower mirror reaches the upper mirror in
a trap. This gives the physical ray after the third reflection. -/
theorem right_branch_after_far_of_span {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (lo : min (ms C).startPoint.1 (ms C).endPoint.1<lowerCrossingOfSupportAim p H K x y)
    (hi : lowerCrossingOfSupportAim q H K x y<max (ms C).startPoint.1 (ms C).endPoint.1)
    {ξ : ℝ} (hξ : ξ∈Set.Icc (-p*(K-y)) (q*K-x))
    (blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(x,y),(ξ,K-y)⟩)
    (miss : ξ∉rightCapWindow q (K-y) x (2*H-y) H (ms C)) :
    let r := rightFarDescent q (K-y) x (2*H-y) K ξ
    r.direction.2<0 ∧ ¬EscapesWithReflectingTips ms r := by
  let v := rightReflectedSourceRay q (K-y) x (2*H-y) ξ
  obtain ⟨rebound,inside,_,_,vel,proj,blocked⟩ := right_branch_rebound_of_span ms P Q C D
    pNeg qPos wide positive below levels insideLeft insideRight complete left right near far
    lo hi hξ blockedLaunch
  have rising : 0<rebound.direction.2 := moves_inside_wedge_rises (pNeg.trans qPos) inside
  have vUp : 0<v.direction.2 := by rwa [←vel]
  obtain ⟨noP,noQ⟩ := moves_inside_wedge_clears_tilts left right inside
  have noC (t : ℝ) (hit : ClosedContact rebound (ms C) t) : False := by
    have edges := (horizontal_contact_exact near).mp hit
    exact miss ((rightCapWindow_iff_landing vUp).mpr (proj H ▸ edges.2.2.2))
  have farHit : ∃ t, ClosedContact rebound (ms D) t := by
    by_contra! none
    apply blocked
    refine ⟨[],rebound,.nil _,fun zero => rising.ne' (congrArg Prod.snd zero),?_⟩
    intro i t hit
    rcases complete i with rfl | rfl | rfl | rfl
    · exact noP t hit
    · exact noQ t hit
    · exact noC t hit
    · exact none t hit
  obtain ⟨t,hit⟩ := farHit
  have time := ((horizontal_contact_exact far).mp hit).2.1
  have first : ClosedFirst ms rebound D t := by
    refine ⟨hit,?_⟩
    intro i s earlier contact
    rcases complete i with rfl | rfl | rfl | rfl
    · exact noP s contact
    · exact noQ s contact
    · exact noC s contact
    · exact earlier.ne (((horizontal_contact_exact far).mp contact).2.1.trans time.symm)
  have place : advance rebound.origin rebound.direction t=(xAtHeight v K,K) := by
    apply Prod.ext
    · change rebound.origin.1+t*rebound.direction.1=xAtHeight v K
      rw [time]
      exact proj K
    · exact level_at_closed_point far hit.2.1
  have reflected : afterHit rebound (ms D) t=rightFarDescent q (K-y) x (2*H-y) K ξ := by
    change (⟨advance rebound.origin rebound.direction t,reflected (ms D) rebound.direction⟩ : Ray)=_
    rw [place,vel,←Prod.eta v.direction,reflected_base far]
    rfl
  exact ⟨neg_lt_zero.mpr vUp, fun escape => blocked (reflect_and_escape first (reflected.symm ▸ escape))⟩

theorem trapped_right_branch_after_far {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {ξ : ℝ} (hξ : ξ∈Set.Icc (-p*(K-y)) (q*K-x))
    (miss : ξ∉rightCapWindow q (K-y) x (2*H-y) H (ms C)) :
    let r := rightFarDescent q (K-y) x (2*H-y) K ξ
    r.direction.2<0 ∧ ¬EscapesWithReflectingTips ms r := by
  obtain ⟨lo,hi⟩ := trapped_lower_span_strictly_covers_far_projections_any_upper_span
    ms P Q C D pNeg qPos wide.le positive below levels insideLeft insideRight complete left right
    near far leftDisjoint rightDisjoint trapped
  have blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(x,y),(ξ,K-y)⟩ :=
    fun escape => trapped ⟨_,fun zero => (sub_pos.mpr (below.trans levels)).ne' (congrArg Prod.snd zero),escape⟩
  exact right_branch_after_far_of_span ms P Q C D pNeg qPos wide positive below levels
    insideLeft insideRight complete left right near far lo hi hξ blockedLaunch miss

/-- If both flights on either side of the upper reflection miss the
lower mirror, its next contact must be with a tilted mirror. -/
theorem right_far_descent_requires_tilt_of_span {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (lo : min (ms C).startPoint.1 (ms C).endPoint.1<lowerCrossingOfSupportAim p H K x y)
    (hi : lowerCrossingOfSupportAim q H K x y<max (ms C).startPoint.1 (ms C).endPoint.1)
    {ξ : ℝ} (hξ : ξ∈Set.Icc (-p*(K-y)) (q*K-x))
    (blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(x,y),(ξ,K-y)⟩)
    (missUp : ξ∉rightCapWindow q (K-y) x (2*H-y) H (ms C))
    (missDown : HorizontalMiss (ms C) H (rightFarDescent q (K-y) x (2*H-y) K ξ)) :
    let r := rightFarDescent q (K-y) x (2*H-y) K ξ
    ∃ i t, (i=P ∨ i=Q) ∧ ClosedFirst ms r i t ∧
      ¬EscapesWithReflectingTips ms (afterHit r (ms i) t) := by
  let r := rightFarDescent q (K-y) x (2*H-y) K ξ
  obtain ⟨down,blocked⟩ := right_branch_after_far_of_span ms P Q C D
    pNeg qPos wide positive below levels insideLeft insideRight complete left right near far
    lo hi hξ blockedLaunch missUp
  have contact : ∃ i t, ClosedContact r (ms i) t := by
    by_contra! none
    exact blocked ⟨[],r,.nil _,fun zero => down.ne (congrArg Prod.snd zero),none⟩
  obtain ⟨i,t,first⟩ := ReflectingBranchCertificate.exists_first_of_contact contact
  have tail : ¬EscapesWithReflectingTips ms (afterHit r (ms i) t) :=
    fun escape => blocked (reflect_and_escape first escape)
  refine ⟨i,t,?_,first,tail⟩
  rcases complete i with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact ((horizontal_miss_iff near).mp missDown t first.1).elim
  · have height := level_at_closed_point far first.1.2.1
    change K+t*r.direction.2=K at height
    linarith only [height,mul_neg_of_pos_of_neg first.1.1 down]

theorem trapped_right_far_descent_requires_tilt {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {ξ : ℝ} (hξ : ξ∈Set.Icc (-p*(K-y)) (q*K-x))
    (missUp : ξ∉rightCapWindow q (K-y) x (2*H-y) H (ms C))
    (missDown : HorizontalMiss (ms C) H (rightFarDescent q (K-y) x (2*H-y) K ξ)) :
    let r := rightFarDescent q (K-y) x (2*H-y) K ξ
    ∃ i t, (i=P ∨ i=Q) ∧ ClosedFirst ms r i t ∧
      ¬EscapesWithReflectingTips ms (afterHit r (ms i) t) := by
  obtain ⟨lo,hi⟩ := trapped_lower_span_strictly_covers_far_projections_any_upper_span
    ms P Q C D pNeg qPos wide.le positive below levels insideLeft insideRight complete left right
    near far leftDisjoint rightDisjoint trapped
  have blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(x,y),(ξ,K-y)⟩ :=
    fun escape => trapped ⟨_,fun zero => (sub_pos.mpr (below.trans levels)).ne' (congrArg Prod.snd zero),escape⟩
  exact right_far_descent_requires_tilt_of_span ms P Q C D pNeg qPos wide positive below levels
    insideLeft insideRight complete left right near far lo hi hξ blockedLaunch missUp missDown

/-- If the only possible left contact sends the ray into the exterior
escape cone, trapping this launch requires the right tilted mirror to
reach its exact crossing height. -/
theorem right_contact_required_of_outward_left_return {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (lo : min (ms C).startPoint.1 (ms C).endPoint.1<lowerCrossingOfSupportAim p H K x y)
    (hi : lowerCrossingOfSupportAim q H K x y<max (ms C).startPoint.1 (ms C).endPoint.1)
    {ξ : ℝ} (hξ : ξ∈Set.Icc (-p*(K-y)) (q*K-x))
    (blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(x,y),(ξ,K-y)⟩)
    (missUp : ξ∉rightCapWindow q (K-y) x (2*H-y) H (ms C))
    (missDown : HorizontalMiss (ms C) H (rightFarDescent q (K-y) x (2*H-y) K ξ))
    (leftBelow : tiltHeight p (rightFarDescent q (K-y) x (2*H-y) K ξ)<0)
    (outward :
      let r := rightFarDescent q (K-y) x (2*H-y) K ξ
      let w := AcuteCapRates.turn p r.direction.1 r.direction.2
      w≠(0,0) ∧ q*q*|w.2|≤q*w.1) :
    let r := rightFarDescent q (K-y) x (2*H-y) K ξ
    ∃ t, ClosedFirst ms r Q t ∧ ¬EscapesWithReflectingTips ms (afterHit r (ms Q) t) := by
  let r := rightFarDescent q (K-y) x (2*H-y) K ξ
  let z := tiltHeight p r
  let w := AcuteCapRates.turn p r.direction.1 r.direction.2
  obtain ⟨i,t,which,first,blocked⟩ := right_far_descent_requires_tilt_of_span ms P Q C D
    pNeg qPos wide positive below levels insideLeft insideRight complete left right near far
    lo hi hξ blockedLaunch missUp missDown
  rcases which with onLeft | onRight
  · subst i
    have time := ((tilted_contact_exact left).mp first.1).2.1
    have height : (advance r.origin r.direction t).2=z := by rw [time]; rfl
    have onLine := side_at_closed_point left first.1.2.1
    have point : advance r.origin r.direction t=(p*z,z) := by
      apply Prod.ext _ height
      change (advance r.origin r.direction t).1-p*(advance r.origin r.direction t).2=0 at onLine
      exact height ▸ sub_eq_zero.mp onLine
    have next : afterHit r (ms P) t=(⟨(p*z,z),w⟩ : Ray) := by
      change (⟨advance r.origin r.direction t,reflected (ms P) r.direction⟩ : Ray)=_
      rw [point,←Prod.eta r.direction,AcuteCapRates.reflection left]
    exfalso
    apply blocked
    rw [next]
    apply ObtusePerpendicularApexEscape.outward_ray_escapes
      (mul_pos qPos (sub_pos.mpr (pNeg.trans qPos))) left right near far complete
      (positive.trans below) levels outward.1
    · change 0≤q*(p*z-q*z)
      rw [←sub_mul]
      exact mul_nonneg qPos.le (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pNeg.trans qPos).le) leftBelow.le)
    · simp [sideValue]
    · exact outward.2
  · subst i
    exact ⟨t,first,blocked⟩

/-- The forced right contact gives a lower bound on the tilt top. -/
theorem right_extent_required_of_outward_left_return {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (lo : min (ms C).startPoint.1 (ms C).endPoint.1<lowerCrossingOfSupportAim p H K x y)
    (hi : lowerCrossingOfSupportAim q H K x y<max (ms C).startPoint.1 (ms C).endPoint.1)
    {ξ : ℝ} (hξ : ξ∈Set.Icc (-p*(K-y)) (q*K-x))
    (blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(x,y),(ξ,K-y)⟩)
    (missUp : ξ∉rightCapWindow q (K-y) x (2*H-y) H (ms C))
    (missDown : HorizontalMiss (ms C) H (rightFarDescent q (K-y) x (2*H-y) K ξ))
    (leftBelow : tiltHeight p (rightFarDescent q (K-y) x (2*H-y) K ξ)<0)
    (outward :
      let r := rightFarDescent q (K-y) x (2*H-y) K ξ
      let w := AcuteCapRates.turn p r.direction.1 r.direction.2
      w≠(0,0) ∧ q*q*|w.2|≤q*w.1) :
    tiltHeight q (rightFarDescent q (K-y) x (2*H-y) K ξ)≤max (ms Q).startPoint.2 (ms Q).endPoint.2 := by
  obtain ⟨t,first,_⟩ := right_contact_required_of_outward_left_return ms P Q C D
    pNeg qPos wide positive below levels insideLeft insideRight complete left right near far
    lo hi hξ blockedLaunch missUp missDown leftBelow outward
  exact ((tilted_contact_exact right).mp first.1).2.2.2.2

/-- The ray after a tilted reflection at its forward line crossing. -/
noncomputable def tiltedRebound (q : ℝ) (r : Ray) : Ray :=
  ⟨(q*tiltHeight q r,tiltHeight q r),AcuteCapRates.turn q r.direction.1 r.direction.2⟩

theorem afterHit_eq_tiltedRebound {r : Ray} {m : Mirror} {q t : ℝ}
    (line : side m q 0) (hit : ClosedContact r m t) :
    afterHit r m t=tiltedRebound q r := by
  have time := ((tilted_contact_exact line).mp hit).2.1
  have height : (advance r.origin r.direction t).2=tiltHeight q r := by rw [time]; rfl
  have onLine := side_at_closed_point line hit.2.1
  have point : advance r.origin r.direction t=(q*tiltHeight q r,tiltHeight q r) := by
    apply Prod.ext _ height
    exact height ▸ sub_eq_zero.mp onLine
  change (⟨advance r.origin r.direction t,reflected m r.direction⟩ : Ray)=_
  rw [point,←Prod.eta r.direction,AcuteCapRates.reflection line]
  rfl

/-- The ray after a horizontal reflection at the given level. -/
noncomputable def horizontalRebound (K : ℝ) (r : Ray) : Ray :=
  ⟨(xAtHeight r K,K),(r.direction.1,-r.direction.2)⟩

/-- If every possible tilted first contact leads to escape and the
lower mirror is missed, a trapped ray reaches the upper mirror. -/
theorem blocked_requires_upper_rebound {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {H K : ℝ} {r : Ray}
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (near : base (ms C) H) (far : base (ms D) K)
    (moving : r.direction≠(0,0)) (miss : HorizontalMiss (ms C) H r)
    (leftEscape : ∀ t, ClosedFirst ms r P t → EscapesWithReflectingTips ms (afterHit r (ms P) t))
    (rightEscape : ∀ t, ClosedFirst ms r Q t → EscapesWithReflectingTips ms (afterHit r (ms Q) t))
    (blocked : ¬EscapesWithReflectingTips ms r) :
    min (ms D).startPoint.1 (ms D).endPoint.1≤xAtHeight r K ∧
      xAtHeight r K≤max (ms D).startPoint.1 (ms D).endPoint.1 ∧
      ¬EscapesWithReflectingTips ms (horizontalRebound K r) := by
  have contact : ∃ i t, ClosedContact r (ms i) t := by
    by_contra! none
    exact blocked ⟨[],r,.nil _,moving,none⟩
  obtain ⟨i,t,first⟩ := ReflectingBranchCertificate.exists_first_of_contact contact
  rcases complete i with isLeft | isRight | isNear | isFar
  · subst i
    exact (blocked (reflect_and_escape first (leftEscape t first))).elim
  · subst i
    exact (blocked (reflect_and_escape first (rightEscape t first))).elim
  · subst i
    exact ((horizontal_miss_iff near).mp miss t first.1).elim
  · subst i
    have h := (horizontal_contact_exact far).mp first.1
    have point : advance r.origin r.direction t=(xAtHeight r K,K) := by
      apply Prod.ext
      · change r.origin.1+t*r.direction.1=xAtHeight r K
        rw [h.2.1]
        rfl
      · exact level_at_closed_point far first.1.2.1
    have turn : afterHit r (ms D) t=horizontalRebound K r := by
      change (⟨advance r.origin r.direction t,reflected (ms D) r.direction⟩ : Ray)=_
      rw [point,←Prod.eta r.direction,reflected_base far]
      rfl
    exact ⟨h.2.2.2.1,h.2.2.2.2, fun escape => blocked (reflect_and_escape first (turn.symm ▸ escape))⟩

/-- A rising ray inside the wedge that misses the lower mirror either
escapes or reaches the upper mirror at the exact projected landing. -/
theorem blocked_inside_requires_upper_rebound {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K : ℝ} {r : Ray}
    (order : p<q) (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (inside : MovesInsideWedge p q r) (miss : HorizontalMiss (ms C) H r)
    (blocked : ¬EscapesWithReflectingTips ms r) :
    min (ms D).startPoint.1 (ms D).endPoint.1≤xAtHeight r K ∧
      xAtHeight r K≤max (ms D).startPoint.1 (ms D).endPoint.1 ∧
      ¬EscapesWithReflectingTips ms (horizontalRebound K r) := by
  have up := moves_inside_wedge_rises order inside
  obtain ⟨missP,missQ⟩ := moves_inside_wedge_clears_tilts left right inside
  exact blocked_requires_upper_rebound complete near far (fun zero => up.ne' (congrArg Prod.snd zero))
    miss (fun t first => (missP t first.1).elim) (fun t first => (missQ t first.1).elim) blocked

/-- A ray inside the wedge above the upper level flies clear of all
four mirrors. -/
theorem inside_above_upper_escapes {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K : ℝ} {r : Ray}
    (order : p<q) (levels : H<K) (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (high : K≤r.origin.2) (inside : MovesInsideWedge p q r) :
    EscapesWithReflectingTips ms r := by
  have up := moves_inside_wedge_rises order inside
  obtain ⟨missP,missQ⟩ := moves_inside_wedge_clears_tilts left right inside
  have missCap {m : Mirror} {h : ℝ} (line : base m h) (low : h≤K) (t : ℝ)
      (hit : ClosedContact r m t) : False := by
    have hHit := level_at_closed_point line hit.2.1
    change r.origin.2+t*r.direction.2=h at hHit
    linarith only [hHit,high,low,mul_pos hit.1 up]
  refine ⟨[],r,.nil _,fun zero => up.ne' (congrArg Prod.snd zero),?_⟩
  intro i t hit
  rcases complete i with rfl | rfl | rfl | rfl
  · exact missP t hit
  · exact missQ t hit
  · exact missCap near levels.le t hit
  · exact missCap far le_rfl t hit

private theorem affine_halfspace_clips_interval {L R A B z : ℝ}
    (good : 0≤A+B*z) :
    ∃ lo hi : ℝ, ∀ ξ, (ξ∈Set.Icc L R ∧ 0≤A+B*ξ) ↔ ξ∈Set.Icc lo hi := by
  rcases lt_trichotomy B 0 with negative | zero | positive
  · refine ⟨L,min R (-A/B),?_⟩
    intro ξ
    change ((L≤ξ ∧ ξ≤R) ∧ 0≤A+B*ξ) ↔ L≤ξ ∧ ξ≤min R (-A/B)
    have gate : 0≤A+B*ξ ↔ ξ≤ -A/B := by
      rw [le_div_iff_of_neg negative]
      constructor <;> intro h <;> linarith only [h]
    rw [gate,le_min_iff]
    tauto
  · refine ⟨L,R,?_⟩
    intro ξ
    constructor
    · exact And.left
    · intro h
      exact ⟨h,by simpa only [zero,zero_mul,add_zero] using good⟩
  · refine ⟨max L (-A/B),R,?_⟩
    intro ξ
    change ((L≤ξ ∧ ξ≤R) ∧ 0≤A+B*ξ) ↔ max L (-A/B)≤ξ ∧ ξ≤R
    have gate : 0≤A+B*ξ ↔ -A/B≤ξ := by
      rw [div_le_iff₀ positive]
      constructor <;> intro h <;> linarith only [h]
    rw [gate,max_le_iff]
    tauto

/-- A nonempty cap window clipped to a closed launch interval is a
closed interval. This uses the two affine guards only. -/
theorem cap_window_clips_to_closed_interval {q U x Y h L R z : ℝ} {m : Mirror}
    (caught : z∈rightCapWindow q U x Y h m) :
    ∃ lo hi : ℝ, ∀ ξ, (ξ∈Set.Icc L R ∧ ξ∈rightCapWindow q U x Y h m) ↔ ξ∈Set.Icc lo hi := by
  obtain ⟨A,B,C,D,guard⟩ := cap_window_has_affine_guards q U x Y h m
  have g := (guard z).mp caught
  obtain ⟨l,r,first⟩ := affine_halfspace_clips_interval (L:=L) (R:=R) g.1
  obtain ⟨lo,hi,second⟩ := affine_halfspace_clips_interval (L:=l) (R:=r) g.2
  refine ⟨lo,hi,?_⟩
  intro ξ
  rw [guard ξ,←second ξ,←first ξ]
  tauto

/-- Coverage by the two cap windows cannot switch between exclusive
endpoints without an interior launch whose projected landings
both lie on their respective horizontal segments. -/
theorem cap_windows_overlap_at_switch {q U x Y H K L R : ℝ} {C D : Mirror}
    (ordered : L<R)
    (covers : Set.Icc L R ⊆ rightCapWindow q U x Y H C ∪ rightCapWindow q U x Y K D)
    (firstC : L∈rightCapWindow q U x Y H C) (firstD : L∉rightCapWindow q U x Y K D)
    (lastD : R∈rightCapWindow q U x Y K D) (lastC : R∉rightCapWindow q U x Y H C) :
    ∃ ξ∈Set.Ioo L R, ξ∈rightCapWindow q U x Y H C ∧ ξ∈rightCapWindow q U x Y K D := by
  have lIn : L∈Set.Icc L R := ⟨le_rfl,ordered.le⟩
  have rIn : R∈Set.Icc L R := ⟨ordered.le,le_rfl⟩
  obtain ⟨lC,hC,left⟩ := cap_window_clips_to_closed_interval (L:=L) (R:=R) firstC
  obtain ⟨lD,hD,right⟩ := cap_window_clips_to_closed_interval (L:=L) (R:=R) lastD
  have lc := (left L).mp ⟨lIn,firstC⟩
  have rd := (right R).mp ⟨rIn,lastD⟩
  have beforeEnd : hC<R := by
    by_contra! h
    exact lastC ((left R).mpr ⟨lc.1.trans ordered.le,h⟩).2
  have afterStart : L<lD := by
    by_contra! h
    exact firstD ((right L).mpr ⟨h,ordered.le.trans rd.2⟩).2
  have overlap : lD≤hC := by
    by_contra! gap
    obtain ⟨z,hz,kz⟩ := exists_between gap
    have inRange : z∈Set.Icc L R := ⟨lc.2.trans hz.le,kz.le.trans rd.1⟩
    rcases covers inRange with c | d
    · exact hz.not_ge ((left z).mp ⟨inRange,c⟩).2
    · exact kz.not_ge ((right z).mp ⟨inRange,d⟩).1
  have inside : lD∈Set.Ioo L R := ⟨afterStart,overlap.trans_lt beforeEnd⟩
  refine ⟨lD,inside,((left lD).mpr ⟨lc.1.trans afterStart.le,overlap⟩).2,?_⟩
  exact ((right lD).mpr ⟨le_rfl,rd.1.trans rd.2⟩).2

/-- If the two ends of the branch require different caps, a lack of
overlap between their landing windows forces an escaping launch. -/
theorem escape_of_right_branch_cap_switch_without_overlap {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment) :
    let L := -p*(K-y)
    let R := q*K-x
    let nearWindow := rightCapWindow q (K-y) x (2*H-y) H (ms C)
    let farWindow := rightCapWindow q (K-y) x (2*H-y) K (ms D)
    L<R → L∈nearWindow → L∉farWindow → R∈farWindow → R∉nearWindow →
    (∀ ξ∈Set.Ioo L R, ¬(ξ∈nearWindow ∧ ξ∈farWindow)) →
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  dsimp only
  intro order firstC firstD lastD lastC disjoint
  by_contra trapped
  have cover := trapped_right_branch_covered_by_cap_windows ms P Q C D pNeg qPos wide
    positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped
  obtain ⟨ξ,inside,caught⟩ := cap_windows_overlap_at_switch order cover firstC firstD lastD lastC
  exact disjoint ξ inside caught

/-- Horizontal displacement per unit rise on the return leg. -/
noncomputable def rightReturnSlope (q U ξ : ℝ) : ℝ :=
  (AcuteCapRates.turn q ξ (-U)).1/(AcuteCapRates.turn q ξ (-U)).2

private theorem right_return_up_formula (q U ξ : ℝ) :
    (AcuteCapRates.turn q ξ (-U)).2=(2*q*ξ+(q*q-1)*U)/(1+q*q) := by
  dsimp only [AcuteCapRates.turn,AcuteCapRates.kick]
  field_simp [(AcuteCapRates.denom_pos q).ne']
  ring

theorem right_return_up_of_steep {q U ξ : ℝ} (steep : 1≤q) (up : 0<U) (east : 0<ξ) :
    0<(AcuteCapRates.turn q ξ (-U)).2 := by
  have qPos := zero_lt_one.trans_le steep
  rw [right_return_up_formula]
  apply div_pos _ (AcuteCapRates.denom_pos q)
  have square : 0≤q*q-1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr steep) (add_nonneg qPos.le zero_le_one)]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) qPos) east)
    (mul_nonneg square up.le)

theorem reflected_source_below_lower {q H x y : ℝ}
    (steep : 1≤q) (below : y<H) (inside : x<q*y) :
    (AcuteCapRates.turn q x (2*H-y)).2<H := by
  have qPos := zero_lt_one.trans_le steep
  have formula : (AcuteCapRates.turn q x (2*H-y)).2 =
      (2*q*x+(1-q*q)*(2*H-y))/(1+q*q) := by
    dsimp only [AcuteCapRates.turn,AcuteCapRates.kick]
    field_simp [(AcuteCapRates.denom_pos q).ne']
    ring
  rw [formula]
  apply (div_lt_iff₀ (AcuteCapRates.denom_pos q)).mpr
  have square : 0≤q*q-1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr steep) (add_nonneg qPos.le zero_le_one)]
  have heightGain := mul_pos (show 0<3*q*q-1 by linarith only [square]) (sub_pos.mpr below)
  have lateralGain := mul_pos (mul_pos (show 0<(2:ℝ) by norm_num) qPos) (sub_pos.mpr inside)
  nlinarith only [heightGain,lateralGain]

theorem right_return_slope_difference {q U L R : ℝ}
    (left : (AcuteCapRates.turn q L (-U)).2≠0)
    (right : (AcuteCapRates.turn q R (-U)).2≠0) :
    rightReturnSlope q U R-rightReturnSlope q U L =
      U*(R-L)/((AcuteCapRates.turn q L (-U)).2*(AcuteCapRates.turn q R (-U)).2) := by
  let a := AcuteCapRates.turn q L (-U)
  let b := AcuteCapRates.turn q R (-U)
  have det : b.1*a.2-a.1*b.2=U*(R-L) := by
    dsimp only [a,b,AcuteCapRates.turn,AcuteCapRates.kick]
    field_simp [(AcuteCapRates.denom_pos q).ne']
    ring
  apply (eq_div_iff (mul_ne_zero left right)).mpr
  change (b.1/b.2-a.1/a.2)*(a.2*b.2)=_
  calc
    _=b.1*a.2-a.1*b.2 := by
      field_simp [(show a.2≠0 from left),(show b.2≠0 from right)]
    _=_ := det

/-- Every slope between the two endpoint return slopes occurs on
the physical parameter interval. The inverse follows from the
affine equation w_x-s*w_y=0. -/
private theorem return_slope_attains_interval {q U L R s : ℝ} (order : L≤R)
    (up : ∀ ξ∈Set.Icc L R, 0<(AcuteCapRates.turn q ξ (-U)).2)
    (lower : rightReturnSlope q U L≤s) (upper : s≤rightReturnSlope q U R) :
    ∃ ξ∈Set.Icc L R, rightReturnSlope q U ξ=s := by
  let f := fun ξ => (AcuteCapRates.turn q ξ (-U)).1-s*(AcuteCapRates.turn q ξ (-U)).2
  have aUp := up L ⟨le_rfl,order⟩
  have bUp := up R ⟨order,le_rfl⟩
  have a : f L≤0 := by
    have h := (div_le_iff₀ aUp).mp lower
    dsimp only [f]
    linarith only [h]
  have b : 0≤f R := by
    have h := (le_div_iff₀ bUp).mp upper
    dsimp only [f]
    linarith only [h]
  by_cases equal : f L=0
  · exact ⟨L,⟨le_rfl,order⟩,(div_eq_iff aUp.ne').mpr (sub_eq_zero.mp equal)⟩
  · have negative := lt_of_le_of_ne a equal
    let t := -f L/(f R-f L)
    have den : 0<f R-f L := sub_pos.mpr (negative.trans_le b)
    have t0 : 0≤t := div_nonneg (neg_nonneg.mpr a) den.le
    have t1 : t≤1 := (div_le_one den).mpr (by linarith only [b])
    let ξ := (1-t)*L+t*R
    have range : ξ∈Set.Icc L R := by
      dsimp only [ξ]
      exact ⟨by nlinarith only [mul_nonneg t0 (sub_nonneg.mpr order)],
        by nlinarith only [mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr order)]⟩
    have interpolation : f ξ=(1-t)*f L+t*f R := by
      dsimp only [f]
      obtain ⟨h1,h2⟩ := right_return_affine q U ξ
      obtain ⟨l1,l2⟩ := right_return_affine q U L
      obtain ⟨r1,r2⟩ := right_return_affine q U R
      rw [h1,h2,l1,l2,r1,r2]
      dsimp only [ξ]
      ring
    have clock : t*(f R-f L)= -f L := div_mul_cancel₀ _ den.ne'
    have zero : f ξ=0 := by rw [interpolation]; nlinarith only [clock]
    exact ⟨ξ,range,(div_eq_iff (up ξ range).ne').mpr (sub_eq_zero.mp zero)⟩

private theorem cap_window_slope_mem {q U x Y h ξ : ℝ} {m : Mirror}
    (up : 0<(AcuteCapRates.turn q ξ (-U)).2)
    (below : (AcuteCapRates.turn q x Y).2<h)
    (caught : ξ∈rightCapWindow q U x Y h m) :
    rightReturnSlope q U ξ∈horizontalSlopeSpan (AcuteCapRates.turn q x Y) m h := by
  let r := rightReflectedSourceRay q U x Y ξ
  have project : xAtHeight r h=r.origin.1+(h-r.origin.2)*rightReturnSlope q U ξ := by
    dsimp only [xAtHeight,rightReturnSlope,rightReflectedSourceRay,r]
    rw [div_mul_eq_mul_div,mul_div_assoc]
  have a : min m.startPoint.1 m.endPoint.1≤xAtHeight r h := by
    rw [x_at_height_numerator h up.ne']
    exact (le_div_iff₀ up).mpr caught.1
  have b : xAtHeight r h≤max m.startPoint.1 m.endPoint.1 := by
    rw [x_at_height_numerator h up.ne']
    exact (div_le_iff₀ up).mpr caught.2
  rw [project] at a b
  refine ⟨(div_le_iff₀ (sub_pos.mpr below)).mpr ?_,(le_div_iff₀ (sub_pos.mpr below)).mpr ?_⟩
  · change min m.startPoint.1 m.endPoint.1-r.origin.1≤rightReturnSlope q U ξ*(h-r.origin.2)
    nlinarith only [a]
  · change rightReturnSlope q U ξ*(h-r.origin.2)≤max m.startPoint.1 m.endPoint.1-r.origin.1
    nlinarith only [b]

private theorem split_interval_width {A B a b c d : ℝ}
    (left : A∈Set.Icc a b) (right : B∈Set.Icc c d)
    (cover : Set.Icc A B ⊆ Set.Icc a b ∪ Set.Icc c d) :
    B-A≤(b-a)+(d-c) := by
  by_cases overlap : c≤b
  · linarith only [left.1,right.2,overlap]
  · have gap : b<c := lt_of_not_ge overlap
    obtain ⟨z,after,before⟩ := exists_between gap
    have available : z∈Set.Icc A B := ⟨left.2.trans after.le,before.le.trans right.1⟩
    rcases cover available with one | two
    · exact (after.not_ge one.2).elim
    · exact (before.not_ge two.1).elim

theorem two_intervals_width {A B a b c d : ℝ}
    (order : A≤B) (first : a≤b) (second : c≤d)
    (cover : Set.Icc A B ⊆ Set.Icc a b ∪ Set.Icc c d) :
    B-A≤(b-a)+(d-c) := by
  rcases cover (show A∈Set.Icc A B from ⟨le_rfl,order⟩) with ac | ad
  · rcases cover (show B∈Set.Icc A B from ⟨order,le_rfl⟩) with bc | bd
    · linarith only [ac.1,bc.2,second]
    · exact split_interval_width ac bd cover
  · rcases cover (show B∈Set.Icc A B from ⟨order,le_rfl⟩) with bc | bd
    · have swapped : Set.Icc A B ⊆ Set.Icc c d ∪ Set.Icc a b := by
        intro z range
        exact (cover range).symm
      simpa only [add_comm] using split_interval_width ad bc swapped
    · linarith only [ad.1,bd.2,first]

/-- The cap windows cover the branch expressed in outgoing slope
coordinates. The virtual source is below both cap levels. -/
theorem trapped_right_branch_slope_spans_cover {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    let U := K-y
    let L := -p*U
    let R := q*K-x
    let o := AcuteCapRates.turn q x (2*H-y)
    L≤R →
    rightReturnSlope q U L≤rightReturnSlope q U R ∧
      Set.Icc (rightReturnSlope q U L) (rightReturnSlope q U R) ⊆
        horizontalSlopeSpan o (ms C) H ∪ horizontalSlopeSpan o (ms D) K := by
  let U := K-y
  let L := -p*U
  let R := q*K-x
  let o := AcuteCapRates.turn q x (2*H-y)
  dsimp only
  intro ordered
  have up : 0<U := sub_pos.mpr (below.trans levels)
  have lPos : 0<L := mul_pos (neg_pos.mpr pNeg) up
  have upwards (ξ : ℝ) (inside : ξ∈Set.Icc L R) : 0<(AcuteCapRates.turn q ξ (-U)).2 :=
    right_return_up_of_steep steep up (lPos.trans_le inside.1)
  have lUp := upwards L ⟨le_rfl,ordered⟩
  have rUp := upwards R ⟨ordered,le_rfl⟩
  have slopes : rightReturnSlope q U L≤rightReturnSlope q U R := by
    apply sub_nonneg.mp
    rw [right_return_slope_difference lUp.ne' rUp.ne']
    exact div_nonneg (mul_nonneg up.le (sub_nonneg.mpr ordered)) (mul_pos lUp rUp).le
  have nearPos : o.2<H := reflected_source_below_lower steep below insideRight
  have farPos := nearPos.trans levels
  have coverage := trapped_right_branch_covered_by_cap_windows ms P Q C D pNeg
    (zero_lt_one.trans_le steep) wide positive below levels insideLeft insideRight complete
    left right near far leftDisjoint rightDisjoint trapped
  have slopeCover : Set.Icc (rightReturnSlope q U L) (rightReturnSlope q U R) ⊆
      horizontalSlopeSpan o (ms C) H ∪ horizontalSlopeSpan o (ms D) K := by
    intro s range
    obtain ⟨ξ,inBranch,returns⟩ := return_slope_attains_interval ordered upwards range.1 range.2
    rw [←returns]
    rcases coverage inBranch with c | d
    · exact .inl (cap_window_slope_mem (upwards ξ inBranch) nearPos c)
    · exact .inr (cap_window_slope_mem (upwards ξ inBranch) farPos d)
  exact ⟨slopes,slopeCover⟩

/-- With a steep right tilt, the reflected virtual source lies below
both caps. The sum of their widths in return slope coordinates must
cover the whole interval of slopes of the rightward branch. -/
theorem trapped_right_branch_requires_cap_width_budget {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    let U := K-y
    let L := -p*U
    let R := q*K-x
    let o := AcuteCapRates.turn q x (2*H-y)
    L≤R →
    rightReturnSlope q U R-rightReturnSlope q U L≤
      (max (ms C).startPoint.1 (ms C).endPoint.1-min (ms C).startPoint.1 (ms C).endPoint.1)/(H-o.2)+
      (max (ms D).startPoint.1 (ms D).endPoint.1-min (ms D).startPoint.1 (ms D).endPoint.1)/(K-o.2) := by
  let U := K-y
  let L := -p*U
  let R := q*K-x
  let o := AcuteCapRates.turn q x (2*H-y)
  dsimp only
  intro ordered
  obtain ⟨slopes,slopeCover⟩ := trapped_right_branch_slope_spans_cover ms P Q C D pNeg steep
    wide positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped ordered
  have nearPos : o.2<H := reflected_source_below_lower steep below insideRight
  have farPos := nearPos.trans levels
  have endpoints (m : Mirror) (h : ℝ) (clear : o.2<h) :
      (min m.startPoint.1 m.endPoint.1-o.1)/(h-o.2)≤
        (max m.startPoint.1 m.endPoint.1-o.1)/(h-o.2) := by
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr clear.le)
    exact sub_le_sub_right ((min_le_left _ _).trans (le_max_left _ _)) _
  have bound := two_intervals_width slopes (endpoints (ms C) H nearPos) (endpoints (ms D) K farPos)
    slopeCover
  have width (m : Mirror) (h : ℝ) :
      (max m.startPoint.1 m.endPoint.1-o.1)/(h-o.2) -
        (min m.startPoint.1 m.endPoint.1-o.1)/(h-o.2)=
        (max m.startPoint.1 m.endPoint.1-min m.startPoint.1 m.endPoint.1)/(h-o.2) := by
    rw [←sub_div]
    ring
  rwa [width, width] at bound

/-- If the combined slope widths fall short, some launch escapes. -/
theorem escape_of_small_right_cap_width_budget {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment) :
    let U := K-y
    let L := -p*U
    let R := q*K-x
    let o := AcuteCapRates.turn q x (2*H-y)
    L≤R →
    (max (ms C).startPoint.1 (ms C).endPoint.1-min (ms C).startPoint.1 (ms C).endPoint.1)/(H-o.2)+
      (max (ms D).startPoint.1 (ms D).endPoint.1-min (ms D).startPoint.1 (ms D).endPoint.1)/(K-o.2)<
    rightReturnSlope q U R-rightReturnSlope q U L →
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  dsimp only
  intro ordered insufficient
  by_contra trapped
  exact insufficient.not_ge (trapped_right_branch_requires_cap_width_budget ms P Q C D
    pNeg steep wide positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped ordered)

/-- The branch has positive length when the right tilt is at least
as steep in magnitude as the left. -/
theorem right_branch_nondegenerate_of_steeper_right {p q K x y : ℝ}
    (steeper : -p≤q) (below : y<K) (inside : x<q*y) :
    -p*(K-y)<q*K-x := by
  have gain := mul_nonneg (show 0≤p+q by linarith only [steeper]) (sub_nonneg.mpr below.le)
  nlinarith only [gain,inside]

/-- An asymmetric example in which the right-branch slope budget
works for upper width 16 and lower width 1/10. -/
theorem escape_of_small_caps_with_asymmetric_tilts {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-(3/10:ℝ)) 0) (right : side (ms Q) 4 0)
    (near : base (ms C) 2) (far : base (ms D) 10)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1 -
      min (ms C).startPoint.1 (ms C).endPoint.1≤1/10)
    (farWidth : max (ms D).startPoint.1 (ms D).endPoint.1 -
      min (ms D).startPoint.1 (ms D).endPoint.1≤16) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(-(1/2),199/100),v⟩ := by
  apply escape_of_small_right_cap_width_budget ms P Q C D (p:= -(3/10:ℝ)) (q:=4)
    (H:=2) (K:=10) (x:= -(1/2:ℝ)) (y:=199/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) complete left right near far leftDisjoint rightDisjoint (by norm_num)
  norm_num [rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
  linarith only [nearWidth,farWidth]

#print axioms rightCapWindow_iff_landing
#print axioms right_bottom_required_of_lower_return
#print axioms afterHit_eq_tiltedRebound
#print axioms blocked_inside_requires_upper_rebound
#print axioms blocked_requires_upper_rebound
#print axioms inside_above_upper_escapes
#print axioms right_contact_required_of_outward_left_return
#print axioms right_extent_required_of_outward_left_return
#print axioms right_branch_after_far_of_span
#print axioms right_far_descent_requires_tilt_of_span
#print axioms trapped_right_branch_after_far
#print axioms trapped_right_far_descent_requires_tilt
#print axioms escape_of_small_caps_with_asymmetric_tilts
#print axioms right_branch_nondegenerate_of_steeper_right
#print axioms escape_of_small_right_cap_width_budget
#print axioms trapped_right_branch_slope_spans_cover
#print axioms trapped_right_branch_requires_cap_width_budget
#print axioms right_return_slope_difference
#print axioms escape_of_right_branch_cap_switch_without_overlap
#print axioms cap_window_clips_to_closed_interval
#print axioms cap_windows_overlap_at_switch
#print axioms cap_window_has_affine_guards
#print axioms trapped_right_branch_covered_by_cap_windows

end OMA.S_mo_286155.ObtuseFarFanCapWindows
