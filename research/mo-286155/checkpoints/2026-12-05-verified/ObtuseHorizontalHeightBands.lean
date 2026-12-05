import ObtuseWestLaunchEscape

namespace OMA.S_mo_286155.ObtuseHorizontalHeightBands

open TrapezoidBase MirrorTipConventions ObtuseWestLaunchEscape
open MirrorEndpointEvents ObtuseWedgePhase ObtuseDirectTipAim ObtuseBelowTipMargin

/-- The source heights at which a westward rebound lands on a
given horizontal segment, including both tip equalities. -/
def westBand (p h : ℝ) (m : Mirror) : Set ℝ :=
  Set.Icc (westHeightCut p h (max m.startPoint.1 m.endPoint.1))
    (westHeightCut p h (min m.startPoint.1 m.endPoint.1))

/-- The source heights at which an eastward rebound lands on a
given horizontal segment, including both tip equalities. -/
def eastBand (q h : ℝ) (m : Mirror) : Set ℝ :=
  Set.Icc (eastHeightCut q h (min m.startPoint.1 m.endPoint.1))
    (eastHeightCut q h (max m.startPoint.1 m.endPoint.1))

theorem west_lands_iff_mem_band {p h y : ℝ} {m : Mirror}
    (pNegative : p<0) (line : base m h) :
    (westLanding p y h,h)∈m.closedSegment ↔ y∈westBand p h m := by
  have lower (endpoint : ℝ) : endpoint≤westLanding p y h ↔ y≤westHeightCut p h endpoint := by
    refine ⟨fun le => le_of_not_gt (fun above => le.not_gt ((west_landing_left_iff pNegative).mpr above)),
      fun le => le_of_not_gt (fun before => le.not_gt ((west_landing_left_iff pNegative).mp before))⟩
  have upper (endpoint : ℝ) : westLanding p y h≤endpoint ↔ westHeightCut p h endpoint≤y := by
    have denominator : 2*p<0 := by linarith only [pNegative]
    rw [westLanding,div_le_iff_of_neg denominator,westHeightCut,div_le_iff₀ (AcuteCapRates.denom_pos p)]
    constructor <;> intro inequality <;> linarith only [inequality]
  rw [ObtuseCornerReduction.horizontal_closed line]
  change (_≤westLanding p y h ∧ westLanding p y h≤_) ↔ (_≤y ∧ y≤_)
  rw [lower,upper,and_comm]

theorem east_lands_iff_mem_band {q h y : ℝ} {m : Mirror}
    (qPositive : 0<q) (line : base m h) :
    (eastLanding q y h,h)∈m.closedSegment ↔ y∈eastBand q h m := by
  have lower (endpoint : ℝ) : endpoint≤eastLanding q y h ↔ eastHeightCut q h endpoint≤y := by
    have denominator : 0<2*q := by linarith only [qPositive]
    rw [eastLanding,le_div_iff₀ denominator,eastHeightCut,div_le_iff₀ (AcuteCapRates.denom_pos q)]
    constructor <;> intro inequality <;> linarith only [inequality]
  have upper (endpoint : ℝ) : eastLanding q y h≤endpoint ↔ y≤eastHeightCut q h endpoint := by
    refine ⟨fun le => le_of_not_gt (fun above => le.not_gt ((east_landing_right_iff qPositive).mpr above)),
      fun le => le_of_not_gt (fun beyond => le.not_gt ((east_landing_right_iff qPositive).mp beyond))⟩
  rw [ObtuseCornerReduction.horizontal_closed line]
  change (_≤eastLanding q y h ∧ eastLanding q y h≤_) ↔ (_≤y ∧ y≤_)
  rw [lower,upper]

/-- Each horizontal probe can fail to escape only at source
heights covered by at least one cap in its corresponding chart. -/
theorem trapped_horizontal_probes_require_band_overlap {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) {p q H K x y : ℝ}
    (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (westTrapped : ¬EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩)
    (eastTrapped : ¬EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩) :
    y∈(westBand p H (ms C) ∪ westBand p K (ms D)) ∩
      (eastBand q H (ms C) ∪ eastBand q K (ms D)) := by
  constructor
  · by_contra absent
    apply westTrapped
    refine west_escape_of_horizontal_misses ms P Q C D pNegative qPositive wide positive below levels
      insideLeft insideRight complete left right near far ?_ ?_
    · exact fun member => absent (.inl ((west_lands_iff_mem_band pNegative near).mp member))
    · exact fun member => absent (.inr ((west_lands_iff_mem_band pNegative far).mp member))
  · by_contra absent
    apply eastTrapped
    refine east_escape_of_horizontal_misses ms P Q C D pNegative qPositive wide positive below levels
      insideLeft insideRight complete left right near far ?_ ?_
    · exact fun member => absent (.inl ((east_lands_iff_mem_band qPositive near).mp member))
    · exact fun member => absent (.inr ((east_lands_iff_mem_band qPositive far).mp member))

def tiltBand (m : Mirror) : Set ℝ :=
  Set.Icc (min m.startPoint.2 m.endPoint.2) (max m.startPoint.2 m.endPoint.2)

private theorem west_free_if_left_height_absent {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {q H K x y : ℝ} (below : y<H) (levels : H<K) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (absent : y∉tiltBand (ms P)) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩ := by
  let ray : Ray := ⟨(x,y),(-1,0)⟩
  have nonzero : ray.direction≠(0,0) := by
    intro zero
    have horizontal := congrArg Prod.fst zero
    norm_num [ray] at horizontal
  have altitude (t : ℝ) : (advance ray.origin ray.direction t).2=y := by simp [ray,advance]
  refine ⟨[],ray,.nil _,nonzero,?_⟩
  intro i t contact
  rcases complete i with rfl | rfl | rfl | rfl
  · have bounds := closed_height_bounds contact.2.1
    rw [altitude] at bounds
    exact absent bounds
  · have onLine := side_at_closed_point right contact.2.1
    rw [sideValue_advance] at onLine
    change x-q*y+t*(-1-q*0)=0 at onLine
    linarith only [onLine,insideRight,contact.1]
  · exact below.ne ((altitude t).symm.trans (level_at_closed_point near contact.2.1))
  · exact (below.trans levels).ne ((altitude t).symm.trans (level_at_closed_point far contact.2.1))

private theorem east_free_if_right_height_absent {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p H K x y : ℝ} (below : y<H) (levels : H<K) (insideLeft : p*y<x)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (near : base (ms C) H) (far : base (ms D) K)
    (absent : y∉tiltBand (ms Q)) :
    EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩ := by
  let ray : Ray := ⟨(x,y),(1,0)⟩
  have nonzero : ray.direction≠(0,0) := by
    intro zero
    have horizontal := congrArg Prod.fst zero
    norm_num [ray] at horizontal
  have altitude (t : ℝ) : (advance ray.origin ray.direction t).2=y := by simp [ray,advance]
  refine ⟨[],ray,.nil _,nonzero,?_⟩
  intro i t contact
  rcases complete i with rfl | rfl | rfl | rfl
  · have onLine := side_at_closed_point left contact.2.1
    rw [sideValue_advance] at onLine
    change x-p*y+t*(1-p*0)=0 at onLine
    linarith only [onLine,insideLeft,contact.1]
  · have bounds := closed_height_bounds contact.2.1
    rw [altitude] at bounds
    exact absent bounds
  · exact below.ne ((altitude t).symm.trans (level_at_closed_point near contact.2.1))
  · exact (below.trans levels).ne ((altitude t).symm.trans (level_at_closed_point far contact.2.1))

/-- A failed probe needs its first tilted segment at the source
height as well as a horizontal landing in the corresponding band. -/
theorem trapped_probes_require_tilt_and_cap_overlap {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) {p q H K x y : ℝ}
    (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (westTrapped : ¬EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩)
    (eastTrapped : ¬EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩) :
    y∈(tiltBand (ms P) ∩ (westBand p H (ms C) ∪ westBand p K (ms D))) ∩
      (tiltBand (ms Q) ∩ (eastBand q H (ms C) ∪ eastBand q K (ms D))) := by
  have caps := trapped_horizontal_probes_require_band_overlap ms P Q C D pNegative qPositive wide
    positive below levels insideLeft insideRight complete left right near far westTrapped eastTrapped
  have atLeft : y∈tiltBand (ms P) := by
    by_contra absent
    exact westTrapped (west_free_if_left_height_absent ms P Q C D below levels insideRight complete right near far absent)
  have atRight : y∈tiltBand (ms Q) := by
    by_contra absent
    exact eastTrapped (east_free_if_right_height_absent ms P Q C D below levels insideLeft complete left near far absent)
  exact ⟨⟨atLeft,caps.1⟩,⟨atRight,caps.2⟩⟩

/-- If the two sets of covered source heights have no common
interior height, every interior source has a horizontal escape.
Each set accounts for its initial tilted mirror, and the successful
orientation may vary with height. -/
theorem horizontal_escape_from_every_source_of_separate_bands {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) {p q H K : ℝ}
    (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (separate : Disjoint (Set.Ioo 0 H)
      ((tiltBand (ms P) ∩ (westBand p H (ms C) ∪ westBand p K (ms D))) ∩
        (tiltBand (ms Q) ∩ (eastBand q H (ms C) ∪ eastBand q K (ms D))))) :
    ∀ x y : ℝ, 0<y → y<H → p*y<x → x<q*y →
      EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩ ∨ EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩ := by
  intro x y positive below insideLeft insideRight
  by_contra! neither
  exact Set.disjoint_left.mp separate ⟨positive,below⟩
    (trapped_probes_require_tilt_and_cap_overlap ms P Q C D pNegative qPositive wide positive
      below levels insideLeft insideRight complete left right near far neither.1 neither.2)

private theorem west_landing_negative {p y h : ℝ} (steep : p≤ -1) (yPositive : 0<y)
    (hPositive : 0<h) : westLanding p y h<0 := by
  have pNegative : p<0 := by linarith only [steep]
  have sq : 1≤p*p := by nlinarith only [steep,sq_nonneg (p+1)]
  exact div_neg_of_pos_of_neg
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr sq) hPositive.le)
      (mul_pos (AcuteCapRates.denom_pos p) yPositive))
    (by linarith only [pNegative])

private theorem east_landing_positive {q y h : ℝ} (steep : 1≤q) (yPositive : 0<y)
    (hPositive : 0<h) : 0<eastLanding q y h := by
  have sq : 1≤q*q := by nlinarith only [steep,sq_nonneg (q-1)]
  exact div_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr sq) hPositive.le)
      (mul_pos (AcuteCapRates.denom_pos q) yPositive))
    (by linarith only [steep])

/-- For caps on opposite sides with separated source-height bands,
a single cutoff chooses an escaping probe for every interior point. -/
theorem horizontal_escape_by_height_for_opposite_caps {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) {p q H K : ℝ} (pSteep : p≤ -1) (qSteep : 1≤q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (nearWest : max (ms C).startPoint.1 (ms C).endPoint.1≤0)
    (farEast : 0≤min (ms D).startPoint.1 (ms D).endPoint.1)
    {cut : ℝ} (westBelow : westHeightCut p H (min (ms C).startPoint.1 (ms C).endPoint.1)≤cut)
    (eastAbove : cut<eastHeightCut q K (min (ms D).startPoint.1 (ms D).endPoint.1)) :
    ∀ x y : ℝ, 0<y → y<H → p*y<x → x<q*y →
      (y≤cut ∧ EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩) ∨
        (cut<y ∧ EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩) := by
  have pNegative : p<0 := by linarith only [pSteep]
  have qPositive : 0<q := by linarith only [qSteep]
  have wide : 1+p*q≤0 := by
    have first := mul_le_mul_of_nonneg_right pSteep qPositive.le
    linarith only [first,qSteep]
  intro x y positive below insideLeft insideRight
  have Hpositive := positive.trans below
  have Kpositive := Hpositive.trans levels
  by_cases low : y≤cut
  · refine .inl ⟨low,east_escape_of_horizontal_misses ms P Q C D pNegative qPositive wide positive
      below levels insideLeft insideRight complete left right near far ?_ ?_⟩
    · intro contact
      have landing := ((ObtuseCornerReduction.horizontal_closed near _).mp contact).2.trans nearWest
      exact (east_landing_positive qSteep positive Hpositive).not_ge landing
    · intro contact
      have atBand := (east_lands_iff_mem_band qPositive far).mp contact
      exact (low.trans_lt eastAbove).not_ge atBand.1
  · have high := lt_of_not_ge low
    refine .inr ⟨high,west_escape_of_horizontal_misses ms P Q C D pNegative qPositive wide positive
      below levels insideLeft insideRight complete left right near far ?_ ?_⟩
    · intro contact
      have atBand := (west_lands_iff_mem_band pNegative near).mp contact
      exact (westBelow.trans_lt high).not_ge atBand.2
    · intro contact
      have landing := farEast.trans ((ObtuseCornerReduction.horizontal_closed far _).mp contact).1
      exact (west_landing_negative pSteep positive Kpositive).not_ge landing

/-- This family permits both tilt slopes and both horizontal spans
to vary. Every interior source at or below height 77/100 escapes
east, and every higher interior source escapes west. -/
theorem horizontal_escape_for_split_height_family {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) {p q : ℝ} (pRange : -41/20≤p ∧ p≤ -39/20)
    (qRange : 39/20≤q ∧ q≤41/20)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (nearLow : -9/4≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (nearHigh : max (ms C).startPoint.1 (ms C).endPoint.1≤0)
    (farLow : 7/2≤min (ms D).startPoint.1 (ms D).endPoint.1) :
    1+p*q<0 ∧ ∀ x y : ℝ, 0<y → y<2 → p*y<x → x<q*y →
      (y≤77/100 ∧ EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩) ∨
        (77/100<y ∧ EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩) := by
  have pNegative : p<0 := by linarith only [pRange.2]
  have qPositive : 0<q := by linarith only [qRange.1]
  have wide : 1+p*q<0 := by
    have first := mul_le_mul_of_nonneg_right pRange.2 qPositive.le
    have second := mul_le_mul_of_nonpos_left qRange.1 (by norm_num : (-39/20:ℝ)≤0)
    linarith only [first,second]
  have pSquare : (39/20:ℝ)^2≤p*p := by
    have bound := (sq_le_sq₀ (by norm_num : (0:ℝ)≤39/20) (neg_nonneg.mpr pNegative.le)).mpr
      (show 39/20≤ -p by linarith only [pRange.2])
    simpa only [pow_two,neg_mul_neg] using bound
  have qSquare : q*q≤(41/20:ℝ)^2 := by
    have bound := (sq_le_sq₀ qPositive.le (by norm_num : (0:ℝ)≤41/20)).mpr qRange.2
    simpa only [pow_two] using bound
  have westBelow : westHeightCut p 2 (min (ms C).startPoint.1 (ms C).endPoint.1)≤77/100 := by
    rw [westHeightCut,div_le_iff₀ (AcuteCapRates.denom_pos p)]
    have endpoint := mul_le_mul_of_nonpos_left nearLow (show 2*p≤0 by linarith only [pNegative])
    linarith only [endpoint,pRange.1,pSquare]
  have eastAbove : 77/100<eastHeightCut q 3 (min (ms D).startPoint.1 (ms D).endPoint.1) := by
    rw [eastHeightCut,lt_div_iff₀ (AcuteCapRates.denom_pos q)]
    have endpoint := mul_le_mul_of_nonneg_left farLow (show 0≤2*q by linarith only [qPositive])
    linarith only [endpoint,qRange.1,qSquare]
  exact ⟨wide,horizontal_escape_by_height_for_opposite_caps ms P Q C D
    (by linarith only [pRange.2]) (by linarith only [qRange.1]) (by norm_num)
    complete left right near far nearHigh (by linarith only [farLow]) westBelow eastAbove⟩

/-- The two cap bands may touch at the cutoff if the right tilt
is absent at that height. At the shared boundary the eastward ray
then has a clear initial half-line. -/
theorem horizontal_escape_for_touching_cap_bands {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) {p q H K cut : ℝ} (pSteep : p≤ -1) (qSteep : 1≤q) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (nearWest : max (ms C).startPoint.1 (ms C).endPoint.1≤0)
    (farEast : 0≤min (ms D).startPoint.1 (ms D).endPoint.1)
    (westBelow : westHeightCut p H (min (ms C).startPoint.1 (ms C).endPoint.1)≤cut)
    (eastAbove : cut≤eastHeightCut q K (min (ms D).startPoint.1 (ms D).endPoint.1))
    (missingRight : cut∉tiltBand (ms Q)) :
    ∀ x y : ℝ, 0<y → y<H → p*y<x → x<q*y →
      EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩ ∨ EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩ := by
  have pNegative : p<0 := by linarith only [pSteep]
  have qPositive : 0<q := by linarith only [qSteep]
  have wide : 1+p*q≤0 := by
    have bound := mul_le_mul_of_nonneg_right pSteep qPositive.le
    linarith only [bound,qSteep]
  apply horizontal_escape_from_every_source_of_separate_bands ms P Q C D pNegative qPositive wide
    levels complete left right near far
  apply Set.disjoint_left.mpr
  intro y ⟨positive,below⟩ both
  have west : y≤cut := by
    rcases both.1.2 with atNear | atFar
    · exact atNear.2.trans westBelow
    · have member := (west_lands_iff_mem_band pNegative far).mpr atFar
      have bound := ((ObtuseCornerReduction.horizontal_closed far _).mp member).1
      exact ((west_landing_negative pSteep positive (positive.trans (below.trans levels))).not_ge
        (farEast.trans bound)).elim
  have east : cut≤y := by
    rcases both.2.2 with atNear | atFar
    · have member := (east_lands_iff_mem_band qPositive near).mpr atNear
      have bound := ((ObtuseCornerReduction.horizontal_closed near _).mp member).2
      exact ((east_landing_positive qSteep positive (positive.trans below)).not_ge
        (bound.trans nearWest)).elim
    · exact eastAbove.trans atFar.1
  exact missingRight (le_antisymm west east ▸ both.2.1)
#print axioms west_lands_iff_mem_band
#print axioms east_lands_iff_mem_band
#print axioms trapped_horizontal_probes_require_band_overlap
#print axioms trapped_probes_require_tilt_and_cap_overlap
#print axioms horizontal_escape_from_every_source_of_separate_bands
#print axioms horizontal_escape_by_height_for_opposite_caps
#print axioms horizontal_escape_for_split_height_family
#print axioms horizontal_escape_for_touching_cap_bands

end OMA.S_mo_286155.ObtuseHorizontalHeightBands
