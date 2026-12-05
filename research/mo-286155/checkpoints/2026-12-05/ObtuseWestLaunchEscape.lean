import ObtuseClosedTiltBridge

namespace OMA.S_mo_286155.ObtuseWestLaunchEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseLeftNearLeftEscape ObtuseClosedTiltBridge

noncomputable def westRebound (p y : ℝ) : Ray :=
  ⟨(p*y,y),((1-p*p)/(1+p*p),(-2*p)/(1+p*p))⟩

noncomputable def westLanding (p y h : ℝ) : ℝ :=
  ((p*p-1)*h+(1+p*p)*y)/(2*p)

/-- The source height beyond which the westward rebound lands
strictly left of the given horizontal endpoint. -/
noncomputable def westHeightCut (p h endpoint : ℝ) : ℝ :=
  (2*p*endpoint-(p*p-1)*h)/(1+p*p)

theorem west_landing_left_iff {p y h endpoint : ℝ} (pNegative : p<0) :
    westLanding p y h<endpoint ↔ westHeightCut p h endpoint<y := by
  have denominator : 2*p<0 := by linarith only [pNegative]
  rw [westLanding,div_lt_iff_of_neg denominator,westHeightCut,div_lt_iff₀ (AcuteCapRates.denom_pos p)]
  constructor <;> intro test <;> linarith only [test]

private theorem west_velocity {m : Mirror} {p : ℝ} (line : side m p 0) :
    reflected m (-1,0)=((1-p*p)/(1+p*p),(-2*p)/(1+p*p)) := by
  rw [AcuteCapRates.reflection line (-1) 0]
  apply Prod.ext <;> dsimp only [AcuteCapRates.turn,AcuteCapRates.kick] <;>
    field_simp [(AcuteCapRates.denom_pos p).ne'] <;> ring

/-- Under the obtuse angle inequality the westward reflection
heads into the wedge and clears both tilted supports. -/
theorem west_rebound_into_wedge {p q y : ℝ} (pNegative : p<0) (qPositive : 0<q)
    (wide : 1+p*q≤0) (yPositive : 0<y) : MovesInsideWedge p q (westRebound p y) := by
  let r := westRebound p y
  have pOrigin : sideValue p r.origin=0 := by simp [r,westRebound,sideValue]
  have qOrigin : sideValue q r.origin<0 := by
    change p*y-q*y<0
    linarith only [mul_neg_of_neg_of_pos pNegative yPositive,mul_pos qPositive yPositive]
  have pRate : sideValue p r.direction=1 := by
    dsimp only [r,westRebound,sideValue]
    field_simp [(AcuteCapRates.denom_pos p).ne']
    ring
  have qRate : sideValue q r.direction=(1-p*p+2*p*q)/(1+p*p) := by
    dsimp only [r,westRebound,sideValue]
    field_simp [(AcuteCapRates.denom_pos p).ne']
    ring
  refine ⟨pOrigin.ge,qOrigin.le,?_,?_⟩
  · rw [pRate]
    norm_num
  · rw [qRate]
    exact div_neg_of_neg_of_pos (by nlinarith only [wide,mul_self_nonneg p]) (AcuteCapRates.denom_pos p)

theorem x_at_height_of_west_rebound {p y h : ℝ} (pNegative : p<0) :
    xAtHeight (westRebound p y) h=westLanding p y h := by
  have vertical : -2*p≠0 := (show 0< -2*p by linarith only [pNegative]).ne'
  dsimp only [xAtHeight,westRebound,westLanding]
  field_simp [pNegative.ne,vertical,(AcuteCapRates.denom_pos p).ne']
  ring

/-- From an interior source, the westward ray can hit only the
left tilt. If the two projected horizontal landings are clear,
the ray escapes after at most one reflection. -/
theorem west_escape_of_horizontal_misses {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (missNear : (westLanding p y H,H)∉(ms C).closedSegment)
    (missFar : (westLanding p y K,K)∉(ms D).closedSegment) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩ := by
  let r : Ray := ⟨(x,y),(-1,0)⟩
  let a := westRebound p y
  have onlyLeft (i : Fin n) (t : ℝ) (hit : ClosedContact r (ms i) t) : i=P := by
    have missHorizontal {m : Mirror} {L : ℝ} (line : base m L) (high : y<L) :
        ¬ClosedContact r m t := by
      intro contact
      have altitude := level_at_closed_point line contact.2.1
      change y+t*0=L at altitude
      linarith only [altitude,high]
    rcases complete i with rfl | rfl | rfl | rfl
    · rfl
    · have location := side_at_closed_point right hit.2.1
      rw [sideValue_advance] at location
      change (x-q*y)+t*(-1-q*0)=0 at location
      linarith only [insideRight,hit.1,location]
    · exact (missHorizontal near below hit).elim
    · exact (missHorizontal far (below.trans levels) hit).elim
  have point (t : ℝ) (hit : ClosedContact r (ms P) t) :
      advance r.origin r.direction t=(p*y,y) := by
    have location := side_at_closed_point left hit.2.1
    rw [sideValue_advance] at location
    change (x-p*y)+t*(-1-p*0)=0 at location
    apply Prod.ext
    · change x+t*(-1)=p*y
      linarith only [location]
    · simp [r,advance]
  by_cases touches : (p*y,y)∈(ms P).closedSegment
  · let t := x-p*y
    have lands : advance r.origin r.direction t=(p*y,y) := by
      apply Prod.ext <;> dsimp only [r,advance,t] <;> ring
    have rate : sideValue p r.direction≠0 := by norm_num [r,sideValue]
    have hit : ClosedContact r (ms P) t :=
      ⟨sub_pos.mpr insideLeft,lands.symm ▸ touches,transverse_to_tilt left rate⟩
    have first : ClosedFirst ms r P t := by
      refine ⟨hit,?_⟩
      intro i u earlier contact
      have same := onlyLeft i u contact
      subst i
      exact earlier.ne (closed_contact_time_unique contact hit)
    have rebound : afterHit r (ms P) t=a := by
      change (⟨advance r.origin r.direction t,reflected (ms P) (-1,0)⟩ : Ray)=_
      rw [lands,west_velocity left]
      rfl
    have into := west_rebound_into_wedge pNegative qPositive wide positive
    obtain ⟨clearLeft,clearRight⟩ := moves_inside_wedge_clears_tilts left right into
    have rising := moves_inside_wedge_rises (pNegative.trans qPositive) into
    have clearFlat {m : Mirror} {h : ℝ} (line : base m h)
        (miss : (westLanding p y h,h)∉m.closedSegment) (s : ℝ) : ¬ClosedContact a m s := by
      intro contact
      obtain ⟨_,_,_,lo,hi⟩ := (horizontal_contact_exact line).mp contact
      change min m.startPoint.1 m.endPoint.1≤xAtHeight (westRebound p y) h at lo
      change xAtHeight (westRebound p y) h≤max m.startPoint.1 m.endPoint.1 at hi
      rw [x_at_height_of_west_rebound pNegative] at lo hi
      exact miss ((ObtuseCornerReduction.horizontal_closed line _).mpr ⟨lo,hi⟩)
    apply reflect_and_escape first
    rw [rebound]
    refine ⟨[],a,.nil _,fun zero => rising.ne' (congrArg Prod.snd zero),?_⟩
    intro i s
    rcases complete i with rfl | rfl | rfl | rfl
    · exact clearLeft s
    · exact clearRight s
    · exact clearFlat near missNear s
    · exact clearFlat far missFar s
  · refine ⟨[],r,.nil _,?_,?_⟩
    · intro zero
      have horizontal := congrArg Prod.fst zero
      norm_num [r] at horizontal
    · intro i t hit
      have same := onlyLeft i t hit
      subst i
      exact touches (point t hit ▸ hit.2.1)

/-- A source above the two horizontal endpoint cuts has a westward
escape, with no restriction on the right endpoints of the caps. -/
theorem west_escape_above_cap_cuts {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (aboveNear : westHeightCut p H (min (ms C).startPoint.1 (ms C).endPoint.1)<y)
    (aboveFar : westHeightCut p K (min (ms D).startPoint.1 (ms D).endPoint.1)<y) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩ := by
  apply west_escape_of_horizontal_misses ms P Q C D pNegative qPositive wide positive below levels
    insideLeft insideRight complete left right near far
  · intro member
    exact ((west_landing_left_iff pNegative).mpr aboveNear).not_ge
      ((ObtuseCornerReduction.horizontal_closed near _).mp member).1
  · intro member
    exact ((west_landing_left_iff pNegative).mpr aboveFar).not_ge
      ((ObtuseCornerReduction.horizontal_closed far _).mp member).1

/-- Two inequalities on the cap endpoints suffice for every
interior source in the obtuse triangle to escape westward. -/
theorem west_escape_from_every_interior_source {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (nearEndpoint : (p*p-1)*H/(2*p)≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (farEndpoint : (p*p-1)*K/(2*p)≤min (ms D).startPoint.1 (ms D).endPoint.1) :
    ∀ x y : ℝ, 0<y → y<H → p*y<x → x<q*y → EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩ := by
  intro x y positive below insideLeft insideRight
  have cutoff (h endpoint : ℝ) (safe : (p*p-1)*h/(2*p)≤endpoint) : westHeightCut p h endpoint≤0 := by
    have onRight := (div_le_iff_of_neg (show 2*p<0 by linarith only [pNegative])).mp safe
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [onRight]) (AcuteCapRates.denom_pos p).le
  exact west_escape_above_cap_cuts ms P Q C D pNegative qPositive wide positive below levels
    insideLeft insideRight complete left right near far
    ((cutoff _ _ nearEndpoint).trans_lt positive) ((cutoff _ _ farEndpoint).trans_lt positive)

/-- An explicit family of strictly obtuse layouts for which every
interior source escapes westward, with arbitrary tilted endpoints
and no upper bound on either horizontal height. -/
theorem west_escape_for_tilt_and_cap_family {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K : ℝ} (pRange : -21/10≤p ∧ p≤ -19/10) (qLower : 19/10≤q)
    (height : 19/10≤H) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (nearEndpoint : -11/10≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (farEndpoint : -11/10≤min (ms D).startPoint.1 (ms D).endPoint.1) :
    1+p*q<0 ∧
      ∀ x y : ℝ, 0<y → y<H → p*y<x → x<q*y → EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩ := by
  have pNegative : p<0 := by linarith only [pRange.2]
  have qPositive : 0<q := by linarith only [qLower]
  have angle : 1+p*q<0 := by
    have bound : p*q≤(-19/10)*q := mul_le_mul_of_nonneg_right pRange.2 qPositive.le
    have product := mul_le_mul_of_nonpos_left qLower (by norm_num : (-19/10:ℝ)≤0)
    linarith only [bound,product]
  have pSquare : (19/10:ℝ)^2≤p*p := by
    have bound := (sq_le_sq₀ (by norm_num : (0:ℝ)≤19/10) (neg_nonneg.mpr pNegative.le)).mpr
      (show 19/10≤ -p by linarith only [pRange.2])
    simpa only [pow_two,neg_mul_neg] using bound
  have capCut (L : ℝ) (above : 19/10≤L) : (p*p-1)*L/(2*p)≤ -11/10 := by
    apply (div_le_iff_of_neg (show 2*p<0 by linarith only [pNegative])).mpr
    have bound := mul_le_mul (show (261/100:ℝ)≤p*p-1 by linarith only [pSquare]) above
      (by norm_num : (0:ℝ)≤19/10) (by linarith only [pSquare])
    linarith only [bound,pRange.1]
  exact ⟨angle,west_escape_from_every_interior_source ms P Q C D pNegative qPositive angle.le levels
    complete left right near far ((capCut H height).trans nearEndpoint)
    ((capCut K (height.trans levels.le)).trans farEndpoint)⟩

noncomputable def eastLanding (q y h : ℝ) : ℝ :=
  ((q*q-1)*h+(1+q*q)*y)/(2*q)

noncomputable def eastHeightCut (q h endpoint : ℝ) : ℝ :=
  (2*q*endpoint-(q*q-1)*h)/(1+q*q)

theorem east_landing_right_iff {q y h endpoint : ℝ} (qPositive : 0<q) :
    endpoint<eastLanding q y h ↔ eastHeightCut q h endpoint<y := by
  have denominator : 0<2*q := by linarith only [qPositive]
  rw [eastLanding,lt_div_iff₀ denominator,eastHeightCut,div_lt_iff₀ (AcuteCapRates.denom_pos q)]
  constructor <;> intro test <;> linarith only [test]

/-- Reflecting the whole scene horizontally gives the corresponding
eastward escape test with the right mirror as its only contact. -/
theorem east_escape_of_horizontal_misses {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (missNear : (eastLanding q y H,H)∉(ms C).closedSegment)
    (missFar : (eastLanding q y K,K)∉(ms D).closedSegment) :
    EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩ := by
  let F := ObtuseCornerReduction.flip
  let scene (i : Fin n) := F.mirror (ms i)
  have swapped (i : Fin n) : i=Q ∨ i=P ∨ i=C ∨ i=D := by
    rcases complete i with atP | atQ | atC | atD
    · exact .inr (.inl atP)
    · exact .inl atQ
    · exact .inr (.inr (.inl atC))
    · exact .inr (.inr (.inr atD))
  have angle : 1+(-q)*(-p)≤0 := by nlinarith only [wide]
  have left' : (-q)*y< -x := by linarith only [insideRight]
  have right' : -x<(-p)*y := by linarith only [insideLeft]
  have reflectedMiss (i : Fin n) (h : ℝ) (miss : (eastLanding q y h,h)∉(ms i).closedSegment) :
      (westLanding (-q) y h,h)∉(scene i).closedSegment := by
    intro arrives
    have location : F.point (eastLanding q y h,h)=(westLanding (-q) y h,h) := by
      rw [show F.point (eastLanding q y h,h)=(-eastLanding q y h,h) from ObtuseCornerReduction.flip_point _]
      apply Prod.ext
      · dsimp only [eastLanding,westLanding]
        field_simp [qPositive.ne']
      · rfl
    have contact := (MirrorFrame.map_closedSegment F (eastLanding q y h,h) (ms i)).mp
      (location.symm ▸ arrives)
    exact miss contact
  have path := west_escape_of_horizontal_misses scene Q P C D (neg_lt_zero.mpr qPositive)
    (neg_pos.mpr pNegative) angle positive below levels left' right' swapped
    (ObtuseCornerReduction.flip_line right) (ObtuseCornerReduction.flip_line left)
    (ObtuseCornerReduction.flip_base near) (ObtuseCornerReduction.flip_base far)
    (reflectedMiss C H missNear) (reflectedMiss D K missFar)
  apply (MirrorTipFrame.map_tip_escape_iff F ms ⟨(x,y),(1,0)⟩).mp
  have mapped : F.ray ⟨(x,y),(1,0)⟩=⟨(-x,y),(-1,0)⟩ := by
    change (⟨F.point (x,y),F.vector (1,0)⟩ : Ray)=_
    rw [show F.point (x,y)=(-x,y) from ObtuseCornerReduction.flip_point _,
      show F.vector (1,0)=(-1,0) from ObtuseCornerReduction.flip_vector _]
  rw [mapped]
  exact path

/-- If both horizontal directions fail to escape, the source height
lies below a cutoff from each side of the two horizontal mirrors. -/
theorem trapping_bounds_height_from_both_horizontal_probes {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (westTrapped : ¬EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩)
    (eastTrapped : ¬EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩) :
    y≤min
      (max (westHeightCut p H (min (ms C).startPoint.1 (ms C).endPoint.1))
        (westHeightCut p K (min (ms D).startPoint.1 (ms D).endPoint.1)))
      (max (eastHeightCut q H (max (ms C).startPoint.1 (ms C).endPoint.1))
        (eastHeightCut q K (max (ms D).startPoint.1 (ms D).endPoint.1))) := by
  apply le_min
  · apply le_of_not_gt
    intro tooHigh
    obtain ⟨aboveNear,aboveFar⟩ := max_lt_iff.mp tooHigh
    exact westTrapped (west_escape_above_cap_cuts ms P Q C D pNegative qPositive wide positive
      below levels insideLeft insideRight complete left right near far aboveNear aboveFar)
  · apply le_of_not_gt
    intro tooHigh
    obtain ⟨aboveNear,aboveFar⟩ := max_lt_iff.mp tooHigh
    have capMiss {m : Mirror} {h : ℝ} (line : base m h)
        (above : eastHeightCut q h (max m.startPoint.1 m.endPoint.1)<y) :
        (eastLanding q y h,h)∉m.closedSegment := by
      intro member
      exact ((east_landing_right_iff qPositive).mpr above).not_ge
        ((ObtuseCornerReduction.horizontal_closed line _).mp member).2
    exact eastTrapped (east_escape_of_horizontal_misses ms P Q C D pNegative qPositive wide positive
      below levels insideLeft insideRight complete left right near far (capMiss near aboveNear) (capMiss far aboveFar))

/-- In a strictly obtuse wedge the limiting east and west landing
slopes at the apex are separated by a positive amount. -/
theorem horizontal_landing_slope_gap {p q : ℝ} (pNegative : p<0) (qPositive : 0<q)
    (wide : 1+p*q<0) :
    0<(q*q-1)/(2*q)-(p*p-1)/(2*p) := by
  have identity : (q*q-1)/(2*q)-(p*p-1)/(2*p)=(q-p)*(1+p*q)/(2*p*q) := by
    field_simp [pNegative.ne,qPositive.ne']
    ring
  rw [identity]
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr (pNegative.trans qPositive)) wide)
    (mul_neg_of_neg_of_pos (by linarith only [pNegative] : 2*p<0) qPositive)

/-- If both horizontal spans project into an interval of slope
no wider than the gap between the horizontal probes, one fixed
horizontal direction escapes from the entire interior triangle. -/
theorem escape_from_every_source_of_narrow_projected_caps {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) {p q H K low high : ℝ} (pNegative : p<0) (qPositive : 0<q)
    (wide : 1+p*q≤0) (Hpositive : 0<H) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (nearSpan : low*H≤min (ms C).startPoint.1 (ms C).endPoint.1 ∧
      max (ms C).startPoint.1 (ms C).endPoint.1≤high*H)
    (farSpan : low*K≤min (ms D).startPoint.1 (ms D).endPoint.1 ∧
      max (ms D).startPoint.1 (ms D).endPoint.1≤high*K)
    (narrow : high-low≤(q*q-1)/(2*q)-(p*p-1)/(2*p)) :
    ∃ v : Point, (v=(-1,0) ∨ v=(1,0)) ∧
      ∀ x y : ℝ, 0<y → y<H → p*y<x → x<q*y → EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have Kpositive := Hpositive.trans levels
  by_cases west : (p*p-1)/(2*p)≤low
  · have threshold (h : ℝ) (pos : 0<h) : (p*p-1)*h/(2*p)≤low*h := by
      rw [show (p*p-1)*h/(2*p)=((p*p-1)/(2*p))*h by ring]
      exact mul_le_mul_of_nonneg_right west pos.le
    exact ⟨(-1,0),.inl rfl,west_escape_from_every_interior_source ms P Q C D
      pNegative qPositive wide levels complete left right near far
      ((threshold H Hpositive).trans nearSpan.1) ((threshold K Kpositive).trans farSpan.1)⟩
  have east : high≤(q*q-1)/(2*q) := by linarith only [narrow,lt_of_not_ge west]
  refine ⟨(1,0),.inr rfl,?_⟩
  intro x y positive below insideLeft insideRight
  have miss {m : Mirror} {h : ℝ} (line : base m h) (pos : 0<h)
      (rightEnd : max m.startPoint.1 m.endPoint.1≤high*h) :
      (eastLanding q y h,h)∉m.closedSegment := by
    have endpoint : max m.startPoint.1 m.endPoint.1≤(q*q-1)*h/(2*q) := by
      rw [show (q*q-1)*h/(2*q)=((q*q-1)/(2*q))*h by ring]
      exact rightEnd.trans (mul_le_mul_of_nonneg_right east pos.le)
    have scaled := (le_div_iff₀ (show 0<2*q by linarith only [qPositive])).mp endpoint
    have cutoff : eastHeightCut q h (max m.startPoint.1 m.endPoint.1)≤0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [scaled]) (AcuteCapRates.denom_pos q).le
    intro member
    exact ((east_landing_right_iff qPositive).mpr (cutoff.trans_lt positive)).not_ge
      ((ObtuseCornerReduction.horizontal_closed line _).mp member).2
  exact east_escape_of_horizontal_misses ms P Q C D pNegative qPositive wide positive below
    levels insideLeft insideRight complete left right near far
    (miss near Hpositive nearSpan.2) (miss far Kpositive farSpan.2)

#print axioms west_landing_left_iff
#print axioms west_rebound_into_wedge
#print axioms x_at_height_of_west_rebound
#print axioms west_escape_of_horizontal_misses
#print axioms west_escape_above_cap_cuts
#print axioms west_escape_from_every_interior_source
#print axioms west_escape_for_tilt_and_cap_family

#print axioms east_escape_of_horizontal_misses
#print axioms trapping_bounds_height_from_both_horizontal_probes

#print axioms horizontal_landing_slope_gap
#print axioms escape_from_every_source_of_narrow_projected_caps

end OMA.S_mo_286155.ObtuseWestLaunchEscape
