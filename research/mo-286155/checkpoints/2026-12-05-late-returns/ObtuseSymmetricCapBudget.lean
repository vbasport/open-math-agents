import ObtuseFarFanCapWindows
import ObtuseAdaptiveApexScaled

namespace OMA.S_mo_286155.ObtuseSymmetricCapBudget

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseFarFanCapWindows ObtuseLeftNearLeftEscape
open AdaptiveApex MirrorInteriorLeg MirrorEndpointPerturbation ObtuseClosedTiltBridge

private noncomputable def positiveSpanWidth (c : ℝ) (m : Mirror) : ℝ :=
  max 0 (max m.startPoint.1 m.endPoint.1-max c (min m.startPoint.1 m.endPoint.1))

/-- Total horizontal span lying outside the central interval (-c,c).
The two parts can catch returns from the two reflected branches. -/
noncomputable def exteriorSpanWidth (c : ℝ) (m : Mirror) : ℝ :=
  positiveSpanWidth c m+positiveSpanWidth c (ObtuseCornerReduction.flip.mirror m)

private theorem separated_cap_width_le_total {c d : ℝ} (separated : 0≤c+d) (m : Mirror) :
    positiveSpanWidth c m+positiveSpanWidth d (ObtuseCornerReduction.flip.mirror m)≤max m.startPoint.1 m.endPoint.1-min m.startPoint.1 m.endPoint.1 := by
  let lo := min m.startPoint.1 m.endPoint.1
  let hi := max m.startPoint.1 m.endPoint.1
  have ordered : lo≤hi := (min_le_left _ _).trans (le_max_left _ _)
  have lowerBound : 0≤hi-lo := sub_nonneg.mpr ordered
  have first : max 0 (hi-max c lo)≤hi-lo :=
    max_le lowerBound (sub_le_sub_left (le_max_right _ _) _)
  have second : max 0 (-lo-max d (-hi))≤hi-lo :=
    max_le lowerBound (by linarith only [le_max_right d (-hi)])
  unfold positiveSpanWidth
  change max 0 (hi-max c lo)+
    max 0 (max (ObtuseCornerReduction.flip.point m.startPoint).1
      (ObtuseCornerReduction.flip.point m.endPoint).1-
      max d (min (ObtuseCornerReduction.flip.point m.startPoint).1
        (ObtuseCornerReduction.flip.point m.endPoint).1))≤hi-lo
  rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
  dsimp only [Prod.fst]
  rw [max_neg_neg,min_neg_neg]
  change max 0 (hi-max c lo)+max 0 (-lo-max d (-hi))≤hi-lo
  by_cases beyondPositive : hi≤c
  · rw [max_eq_left (sub_nonpos.mpr (beyondPositive.trans (le_max_left _ _))),zero_add]
    exact second
  by_cases beyondNegative : -lo≤d
  · rw [max_eq_left (sub_nonpos.mpr (beyondNegative.trans (le_max_left _ _))),add_zero]
    exact first
  have above : c<hi := lt_of_not_ge beyondPositive
  have below : d< -lo := lt_of_not_ge beyondNegative
  have cLo : lo≤c := by linarith only [below,separated]
  have dHi : -hi≤d := by linarith only [above,separated]
  rw [max_eq_left cLo,max_eq_left dHi,max_eq_right (sub_nonneg.mpr above.le),
    max_eq_right (sub_nonneg.mpr below.le)]
  linarith only [separated]

private theorem exterior_span_le_width {c : ℝ} (positive : 0≤c) (m : Mirror) :
    exteriorSpanWidth c m≤max m.startPoint.1 m.endPoint.1-min m.startPoint.1 m.endPoint.1 :=
  separated_cap_width_le_total (add_nonneg positive positive) m

private theorem two_intervals_width_allow_empty {A B a b c d : ℝ} (order : A≤B)
    (cover : Set.Icc A B ⊆ Set.Icc a b ∪ Set.Icc c d) :
    B-A≤max 0 (b-a)+max 0 (d-c) := by
  have Ain : A∈Set.Icc A B := ⟨le_rfl,order⟩
  have Bin : B∈Set.Icc A B := ⟨order,le_rfl⟩
  by_cases first : a≤b
  · by_cases second : c≤d
    · rw [max_eq_right (sub_nonneg.mpr first),max_eq_right (sub_nonneg.mpr second)]
      exact two_intervals_width order first second cover
    · have only (z : ℝ) (hz : z∈Set.Icc A B) : z∈Set.Icc a b := by
        rcases cover hz with left | right
        · exact left
        · exact (second (right.1.trans right.2)).elim
      linarith only [(only A Ain).1,(only B Bin).2,le_max_right 0 (b-a),le_max_left 0 (d-c)]
  · have only (z : ℝ) (hz : z∈Set.Icc A B) : z∈Set.Icc c d := by
      rcases cover hz with left | right
      · exact (first (left.1.trans left.2)).elim
      · exact right
    linarith only [(only A Ain).1,(only B Bin).2,le_max_left 0 (b-a),le_max_right 0 (d-c)]

private theorem slope_cover_width_with_minimum_landing {o : Point} {C D : Mirror}
    {H K A B c d : ℝ} (ordered : A≤B) (lower : o.2<H) (upper : o.2<K)
    (nearCut : c≤o.1+(H-o.2)*A) (farCut : d≤o.1+(K-o.2)*A)
    (cover : Set.Icc A B ⊆ horizontalSlopeSpan o C H ∪ horizontalSlopeSpan o D K) :
    B-A≤positiveSpanWidth c C/(H-o.2)+positiveSpanWidth d D/(K-o.2) := by
  let clipped := fun (m : Mirror) (h edge : ℝ) =>
    Set.Icc ((max edge (min m.startPoint.1 m.endPoint.1)-o.1)/(h-o.2))
        ((max m.startPoint.1 m.endPoint.1-o.1)/(h-o.2))
  have clip {ξ h edge : ℝ} {m : Mirror} (rise : o.2<h) (cut : edge≤o.1+(h-o.2)*A) (start : A≤ξ)
      (caught : ξ∈horizontalSlopeSpan o m h) : ξ∈clipped m h edge := by
    change (max edge (min m.startPoint.1 m.endPoint.1)-o.1)/(h-o.2)≤ξ ∧ _
    refine ⟨(div_le_iff₀ (sub_pos.mpr rise)).mpr ?_,caught.2⟩
    apply sub_le_iff_le_add.mpr
    have low := (div_le_iff₀ (sub_pos.mpr rise)).mp caught.1
    have advance := mul_le_mul_of_nonneg_left start (sub_nonneg.mpr rise.le)
    exact max_le (by nlinarith only [cut,advance]) (by linarith only [low])
  have total : Set.Icc A B ⊆ clipped C H c ∪ clipped D K d := by
    intro ξ h
    rcases cover h with near | far
    · exact .inl (clip lower nearCut h.1 near)
    · exact .inr (clip upper farCut h.1 far)
  have width (m : Mirror) (h edge : ℝ) (rise : o.2<h) :
      max 0 ((max m.startPoint.1 m.endPoint.1-o.1)/(h-o.2)-
        (max edge (min m.startPoint.1 m.endPoint.1)-o.1)/(h-o.2)) =
        positiveSpanWidth edge m/(h-o.2) := by
    rw [←sub_div,sub_sub_sub_cancel_right]
    unfold positiveSpanWidth
    by_cases nonneg : 0≤max m.startPoint.1 m.endPoint.1-max edge (min m.startPoint.1 m.endPoint.1)
    · rw [max_eq_right nonneg,max_eq_right (div_nonneg nonneg (sub_nonneg.mpr rise.le))]
    · have nonpos := (lt_of_not_ge nonneg).le
      rw [max_eq_left nonpos,max_eq_left (div_nonpos_of_nonpos_of_nonneg nonpos (sub_nonneg.mpr rise.le)),
        zero_div]
  have bound := two_intervals_width_allow_empty ordered total
  rwa [width C H c lower,width D K d upper] at bound

private theorem nonnegative_slope_cover_width {o : Point} {C D : Mirror} {H K A B : ℝ}
    (a0 : 0≤A) (ordered : A≤B) (lower : o.2<H) (upper : o.2<K)
    (cover : Set.Icc A B ⊆ horizontalSlopeSpan o (C) H ∪ horizontalSlopeSpan o D K) :
    B-A≤positiveSpanWidth o.1 C/(H-o.2)+positiveSpanWidth o.1 D/(K-o.2) :=
  slope_cover_width_with_minimum_landing ordered lower upper
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr lower.le) a0))
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr upper.le) a0)) cover

private theorem centered_virtual_x_nonnegative {m H y : ℝ}
    (pos : 0<m) (positive : 0<y) (below : y<H) :
    0≤(AcuteCapRates.turn m 0 (2*H-y)).1 := by
  have h : 0<2*H-y := by linarith only [below,positive]
  unfold AcuteCapRates.turn AcuteCapRates.kick
  simp only [sub_zero,zero_add]
  exact (div_pos (mul_pos (show 0<(2:ℝ) by norm_num) (mul_pos pos h))
    (AcuteCapRates.denom_pos m)).le

private theorem flip_preserves_trapping {n : ℕ} {ms : Fin n → Mirror} {x y : ℝ}
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips
      (fun i => ObtuseCornerReduction.flip.mirror (ms i)) ⟨(-x,y),v⟩ := by
  rintro ⟨v,moving,escape⟩
  have nonzero : (-v.1,v.2)≠((0,0) : Point) := by
    intro zero
    apply moving
    have vx : -v.1=0 := congrArg Prod.fst zero
    have vy : v.2=0 := congrArg Prod.snd zero
    exact Prod.ext (neg_eq_zero.mp vx) vy
  apply trapped
  refine ⟨(-v.1,v.2),nonzero,?_⟩
  apply (MirrorTipFrame.map_tip_escape_iff ObtuseCornerReduction.flip ms ⟨(x,y),(-v.1,v.2)⟩).mp
  change EscapesWithReflectingTips (fun i => ObtuseCornerReduction.flip.mirror (ms i))
    ⟨ObtuseCornerReduction.flip.point (x,y),ObtuseCornerReduction.flip.vector (-v.1,v.2)⟩
  simpa only [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector,Prod.fst,Prod.snd,
    neg_neg,Prod.eta] using escape

/-- In the centered symmetric case, the two projected return branches
use opposite sides of each horizontal mirror. Their demands add,
using only the exterior portions of the horizontal spans. -/
theorem trapped_centered_symmetric_requires_two_branch_budget {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {m H K y : ℝ} (steep : 1≤m) (square : 3≤m*m)
    (positive : 0<y) (below : y<H) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-m) 0) (right : side (ms Q) m 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(0,y),v⟩) :
    let U := K-y
    let L := m*U
    let R := m*K
    let o := AcuteCapRates.turn m 0 (2*H-y)
    2*(rightReturnSlope m U R-rightReturnSlope m U L)≤
      exteriorSpanWidth o.1 (ms C)/(H-o.2)+exteriorSpanWidth o.1 (ms D)/(K-o.2) := by
  let U := K-y
  let L := m*U
  let R := m*K
  let o := AcuteCapRates.turn m 0 (2*H-y)
  have mPos := zero_lt_one.trans_le steep
  have neg := neg_neg_of_pos mPos
  have wide : 1+(-m)*m<0 := by nlinarith only [square]
  have up : 0<U := sub_pos.mpr (below.trans levels)
  have insideLeft : (-m)*y<0 := mul_neg_of_neg_of_pos neg positive
  have insideRight : 0<m*y := mul_pos mPos positive
  have ordered : L≤R := mul_le_mul_of_nonneg_left
    (by dsimp only [U]; linarith only [positive]) mPos.le
  have ordered' : -(-m)*(K-y)≤m*K-0 := by simpa only [neg_neg,sub_zero] using ordered
  obtain ⟨slopes,cover⟩ := trapped_right_branch_slope_spans_cover ms P Q C D neg steep wide
    positive below levels insideLeft insideRight complete left right near far leftDisjoint rightDisjoint
    trapped ordered'
  simp only [neg_neg,sub_zero] at slopes cover
  have nearPos : o.2<H := reflected_source_below_lower steep below insideRight
  have farPos := nearPos.trans levels
  have ox : 0≤o.1 := centered_virtual_x_nonnegative mPos positive below
  have start : 0≤rightReturnSlope m U L := by
    have formula : (AcuteCapRates.turn m L (-U)).1 =
        m*(m*m-3)*U/(1+m*m) := by
      dsimp only [L,AcuteCapRates.turn,AcuteCapRates.kick]
      field_simp [(AcuteCapRates.denom_pos m).ne']
      ring
    unfold rightReturnSlope
    rw [formula]
    exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg mPos.le (sub_nonneg.mpr square)) up.le)
      (AcuteCapRates.denom_pos m).le)
      (right_return_up_of_steep steep up (mul_pos mPos up)).le
  have positiveBranch := nonnegative_slope_cover_width start slopes nearPos farPos cover
  let frame := ObtuseCornerReduction.flip
  let mirrors : Fin n → Mirror := fun i => frame.mirror (ms i)
  have swapped : ∀ i, i=Q ∨ i=P ∨ i=C ∨ i=D := by
    intro i
    rcases complete i with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have mirroredTrap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips mirrors ⟨(0,y),v⟩ := by
    simpa only [neg_zero] using flip_preserves_trapping trapped
  have flippedRight : side (mirrors P) m 0 := by simpa only [neg_neg] using ObtuseCornerReduction.flip_line left
  obtain ⟨_,flipped⟩ := trapped_right_branch_slope_spans_cover mirrors Q P C D neg steep wide
    positive below levels insideLeft insideRight swapped (ObtuseCornerReduction.flip_line right)
    flippedRight (ObtuseCornerReduction.flip_base near) (ObtuseCornerReduction.flip_base far)
    ((MirrorFrame.map_disjoint frame (ms Q) (ms D)).mpr rightDisjoint)
    ((MirrorFrame.map_disjoint frame (ms P) (ms D)).mpr leftDisjoint) mirroredTrap ordered'
  simp only [neg_neg,sub_zero] at flipped
  have negativeBranch := nonnegative_slope_cover_width start slopes nearPos farPos flipped
  have total := add_le_add positiveBranch negativeBranch
  unfold exteriorSpanWidth
  change 2*(rightReturnSlope m U R-rightReturnSlope m U L)≤
    (positiveSpanWidth o.1 (ms C)+positiveSpanWidth o.1 (mirrors C))/(H-o.2)+
    (positiveSpanWidth o.1 (ms D)+positiveSpanWidth o.1 (mirrors D))/(K-o.2)
  rw [add_div,add_div]
  linarith only [total]

/-- An upper bound on the total of the two horizontal widths in
return-slope coordinates suffices for escape if it is below the
combined demand of the two branches. -/
theorem escape_of_small_centered_two_branch_budget {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {m H K y : ℝ} (steep : 1≤m) (square : 3≤m*m)
    (positive : 0<y) (below : y<H) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-m) 0) (right : side (ms Q) m 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment) :
    let U := K-y
    let L := m*U
    let R := m*K
    let o := AcuteCapRates.turn m 0 (2*H-y)
    (max (ms C).startPoint.1 (ms C).endPoint.1-min (ms C).startPoint.1 (ms C).endPoint.1)/(H-o.2)+
      (max (ms D).startPoint.1 (ms D).endPoint.1-min (ms D).startPoint.1 (ms D).endPoint.1)/(K-o.2)<
      2*(rightReturnSlope m U R-rightReturnSlope m U L) →
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(0,y),v⟩ := by
  let o := AcuteCapRates.turn m 0 (2*H-y)
  dsimp only
  intro insufficient
  by_contra trapped
  have necessary := trapped_centered_symmetric_requires_two_branch_budget ms P Q C D steep square
    positive below levels complete left right near far leftDisjoint rightDisjoint trapped
  have pos := zero_lt_one.trans_le steep
  have oy : o.2<H := reflected_source_below_lower steep below (mul_pos pos positive)
  have ox : 0≤o.1 := centered_virtual_x_nonnegative pos positive below
  have nearBound := div_le_div_of_nonneg_right (exterior_span_le_width ox (ms C))
    (sub_nonneg.mpr oy.le)
  have farBound := div_le_div_of_nonneg_right (exterior_span_le_width ox (ms D))
    (sub_nonneg.mpr (oy.trans levels).le)
  exact insufficient.not_ge (necessary.trans (add_le_add nearBound farBound))

/-- The full-width version of the two-branch test on a symmetric
layout with cap heights 2 and 3 and source (0,39/20). -/
theorem escape_with_two_centered_return_branches {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) 2 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1 -
      min (ms C).startPoint.1 (ms C).endPoint.1≤3/5)
    (farWidth : max (ms D).startPoint.1 (ms D).endPoint.1 -
      min (ms D).startPoint.1 (ms D).endPoint.1≤9/5) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(0,39/20),v⟩ := by
  apply escape_of_small_centered_two_branch_budget ms P Q C D (m:=2) (H:=2) (K:=3) (y:=39/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    complete left right near far leftDisjoint rightDisjoint
  norm_num [rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
  linarith only [nearWidth,farWidth]

/-- The first slope in a rightward return branch gives the leftmost
potential landing at each horizontal level. -/
noncomputable def rightBranchMinimumLanding (p q H K x y h : ℝ) : ℝ :=
  let o := AcuteCapRates.turn q x (2*H-y)
  o.1+(h-o.2)*rightReturnSlope q (K-y) (-p*(K-y))

/-- The two return slope lengths, with the left branch expressed in
the horizontally reflected frame. -/
noncomputable def twoBranchSlopeLength (p q K x y : ℝ) : ℝ :=
  (rightReturnSlope q (K-y) (q*K-x)-rightReturnSlope q (K-y) (-p*(K-y)))+
  (rightReturnSlope (-p) (K-y) ((-p)*K+x)-rightReturnSlope (-p) (K-y) (q*(K-y)))

/-- Charge a horizontal mirror's width at the greater of its two
slope magnifications, using the higher of the two virtual sources. -/
noncomputable def twoBranchCapWidthBudget (p q H K x y : ℝ) (C D : Mirror) : ℝ :=
  let M := max (AcuteCapRates.turn q x (2*H-y)).2 (AcuteCapRates.turn (-p) (-x) (2*H-y)).2
  (max C.startPoint.1 C.endPoint.1-min C.startPoint.1 C.endPoint.1)/(H-M)+
  (max D.startPoint.1 D.endPoint.1-min D.startPoint.1 D.endPoint.1)/(K-M)

private theorem trapped_two_branch_slope_covers {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (leftSteep : 1≤ -p) (rightSteep : 1≤q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    (rightAvailable : -p*(K-y)≤q*K-x) (leftAvailable : q*(K-y)≤(-p)*K+x) :
    let U := K-y
    let L := rightReturnSlope q U (-p*U)
    let R := rightReturnSlope q U (q*K-x)
    let L' := rightReturnSlope (-p) U (q*U)
    let R' := rightReturnSlope (-p) U ((-p)*K+x)
    let o := AcuteCapRates.turn q x (2*H-y)
    let o' := AcuteCapRates.turn (-p) (-x) (2*H-y)
    let mirrors := fun i => ObtuseCornerReduction.flip.mirror (ms i)
    (L≤R ∧ Set.Icc L R ⊆ horizontalSlopeSpan o (ms C) H ∪ horizontalSlopeSpan o (ms D) K) ∧
      (L'≤R' ∧ Set.Icc L' R' ⊆ horizontalSlopeSpan o' (mirrors C) H ∪ horizontalSlopeSpan o' (mirrors D) K) := by
  let U := K-y
  let A := rightReturnSlope q U (-p*U)
  let B := rightReturnSlope q U (q*K-x)
  let A' := rightReturnSlope (-p) U (q*U)
  let B' := rightReturnSlope (-p) U ((-p)*K+x)
  let o := AcuteCapRates.turn q x (2*H-y)
  let o' := AcuteCapRates.turn (-p) (-x) (2*H-y)
  let frame := ObtuseCornerReduction.flip
  let mirrors : Fin n → Mirror := fun i => frame.mirror (ms i)
  have pNeg := neg_pos.mp (zero_lt_one.trans_le leftSteep)
  have qPos := zero_lt_one.trans_le rightSteep
  have swapped : ∀ i, i=Q ∨ i=P ∨ i=C ∨ i=D := by
    intro i
    rcases complete i with eq | eq | eq | eq
    · exact .inr (.inl eq)
    · exact .inl eq
    · exact .inr (.inr (.inl eq))
    · exact .inr (.inr (.inr eq))
  obtain ⟨order,cover⟩ := trapped_right_branch_slope_spans_cover ms P Q C D pNeg rightSteep wide
    positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped rightAvailable
  have available : -(-q)*(K-y)≤(-p)*K-(-x) := by simpa only [neg_neg,sub_neg_eq_add] using leftAvailable
  obtain ⟨order',cover'⟩ := trapped_right_branch_slope_spans_cover mirrors Q P C D
    (neg_neg_of_pos qPos) leftSteep (by nlinarith only [wide])
    positive below levels (by nlinarith only [insideRight]) (by nlinarith only [insideLeft])
    swapped (ObtuseCornerReduction.flip_line right) (ObtuseCornerReduction.flip_line left)
    (ObtuseCornerReduction.flip_base near) (ObtuseCornerReduction.flip_base far)
    ((MirrorFrame.map_disjoint frame (ms Q) (ms D)).mpr rightDisjoint)
    ((MirrorFrame.map_disjoint frame (ms P) (ms D)).mpr leftDisjoint)
    (flip_preserves_trapping trapped) available
  change A≤B at order
  change Set.Icc A B ⊆ horizontalSlopeSpan o (ms C) H ∪ horizontalSlopeSpan o (ms D) K at cover
  simp only [neg_neg,sub_neg_eq_add] at order' cover'
  change A'≤B' at order'
  change Set.Icc A' B' ⊆ horizontalSlopeSpan o' (mirrors C) H ∪
    horizontalSlopeSpan o' (mirrors D) K at cover'
  exact ⟨⟨order,cover⟩,⟨order',cover'⟩⟩

/-- Charge the usable portions of both caps at the larger slope
magnification. The far width may be reduced by a gap between
the usable portions. -/
private theorem combined_cover_width_le_budget
    {o o' : Point} {H K A B A' B' g : ℝ} {C D : Mirror}
    (order : A≤B) (order' : A'≤B') (oBelow : o.2<H) (o'Below : o'.2<H) (levels : H<K)
    (cover : Set.Icc A B ⊆ horizontalSlopeSpan o C H ∪ horizontalSlopeSpan o D K)
    (cover' : Set.Icc A' B' ⊆ horizontalSlopeSpan o' (ObtuseCornerReduction.flip.mirror C) H ∪
      horizontalSlopeSpan o' (ObtuseCornerReduction.flip.mirror D) K) :
    let c := fun h => o.1+(h-o.2)*A
    let c' := fun h => o'.1+(h-o'.2)*A'
    let M := max o.2 o'.2
    positiveSpanWidth (c H) C+positiveSpanWidth (c' H) (ObtuseCornerReduction.flip.mirror C)≤
      max C.startPoint.1 C.endPoint.1-min C.startPoint.1 C.endPoint.1 →
    positiveSpanWidth (c K) D+positiveSpanWidth (c' K) (ObtuseCornerReduction.flip.mirror D)≤
      max D.startPoint.1 D.endPoint.1-min D.startPoint.1 D.endPoint.1-g →
    (B-A)+(B'-A')≤
      (max C.startPoint.1 C.endPoint.1-min C.startPoint.1 C.endPoint.1)/(H-M)+
      (max D.startPoint.1 D.endPoint.1-min D.startPoint.1 D.endPoint.1-g)/(K-M) := by
  let c := fun h => o.1+(h-o.2)*A
  let c' := fun h => o'.1+(h-o'.2)*A'
  let M := max o.2 o'.2
  dsimp only
  intro nearBound farBound
  have lBudget := slope_cover_width_with_minimum_landing order oBelow (oBelow.trans levels)
    (c:=c H) (d:=c K) le_rfl le_rfl cover
  have rBudget := slope_cover_width_with_minimum_landing order' o'Below (o'Below.trans levels)
    (c:=c' H) (d:=c' K) le_rfl le_rfl cover'
  have total := add_le_add lBudget rBudget
  have capped (h W : ℝ) (above : M<h) (m : Mirror)
      (width : positiveSpanWidth (c h) m+positiveSpanWidth (c' h) (ObtuseCornerReduction.flip.mirror m)≤W) :
      positiveSpanWidth (c h) m/(h-o.2)+positiveSpanWidth (c' h) (ObtuseCornerReduction.flip.mirror m)/(h-o'.2)≤
        W/(h-M) := by
    have hPos := sub_pos.mpr above
    have first := div_le_div_of_nonneg_left
      (show 0≤positiveSpanWidth (c h) m from le_max_left _ _) hPos
      (sub_le_sub_left (le_max_left o.2 o'.2) h)
    have second := div_le_div_of_nonneg_left
      (show 0≤positiveSpanWidth (c' h) (ObtuseCornerReduction.flip.mirror m) from le_max_left _ _) hPos
      (sub_le_sub_left (le_max_right o.2 o'.2) h)
    have bound : positiveSpanWidth (c h) m/(h-o.2)+positiveSpanWidth (c' h) (ObtuseCornerReduction.flip.mirror m)/(h-o'.2)≤
        (positiveSpanWidth (c h) m+positiveSpanWidth (c' h) (ObtuseCornerReduction.flip.mirror m))/(h-M) := by
      rw [add_div]
      exact add_le_add first second
    exact bound.trans (div_le_div_of_nonneg_right width hPos.le)
  have under : M<H := max_lt oBelow o'Below
  have used := add_le_add (capped H _ under C nearBound) (capped K _ (under.trans levels) D farBound)
  linarith only [total,used]

/-- When the two branch landing ranges are separated at both caps,
their slope demands add. The tilts and source can be asymmetric. -/
theorem trapped_two_branches_requires_separated_cap_budget {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (leftSteep : 1≤ -p) (rightSteep : 1≤q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    (rightAvailable : -p*(K-y)≤q*K-x) (leftAvailable : q*(K-y)≤(-p)*K+x)
    (nearSeparated : 0≤rightBranchMinimumLanding p q H K x y H+
      rightBranchMinimumLanding (-q) (-p) H K (-x) y H)
    (farSeparated : 0≤rightBranchMinimumLanding p q H K x y K+
      rightBranchMinimumLanding (-q) (-p) H K (-x) y K) :
    twoBranchSlopeLength p q K x y≤twoBranchCapWidthBudget p q H K x y (ms C) (ms D) := by
  obtain ⟨⟨order,cover⟩,⟨order',cover'⟩⟩ := trapped_two_branch_slope_covers ms P Q C D
    leftSteep rightSteep wide positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped rightAvailable leftAvailable
  have oBelow := reflected_source_below_lower rightSteep below insideRight
  have o'Below := reflected_source_below_lower leftSteep below (show -x<(-p)*y by nlinarith only [insideLeft])
  have use := combined_cover_width_le_budget order order' oBelow o'Below levels cover cover'
    (g:=0) (by simpa only [rightBranchMinimumLanding,neg_neg] using separated_cap_width_le_total nearSeparated (ms C))
    (by simpa only [rightBranchMinimumLanding,neg_neg,sub_zero] using separated_cap_width_le_total farSeparated (ms D))
  simpa only [twoBranchSlopeLength,twoBranchCapWidthBudget,sub_zero] using use

/-- If the separated branches need more slope width than the caps
can cover, an escaping launch exists. -/
theorem escape_of_small_separated_cap_budget {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (leftSteep : 1≤ -p) (rightSteep : 1≤q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (rightAvailable : -p*(K-y)≤q*K-x) (leftAvailable : q*(K-y)≤(-p)*K+x)
    (nearSeparated : 0≤rightBranchMinimumLanding p q H K x y H+
      rightBranchMinimumLanding (-q) (-p) H K (-x) y H)
    (farSeparated : 0≤rightBranchMinimumLanding p q H K x y K+
      rightBranchMinimumLanding (-q) (-p) H K (-x) y K)
    (insufficient : twoBranchCapWidthBudget p q H K x y (ms C) (ms D)<twoBranchSlopeLength p q K x y) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  exact insufficient.not_ge (trapped_two_branches_requires_separated_cap_budget ms P Q C D
    leftSteep rightSteep wide positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped rightAvailable leftAvailable nearSeparated farSeparated)

/-- The off-center source (1/10,39/20) with unequal slopes -2 and
21/10 satisfies the separated-branch escape test. -/
theorem escape_with_two_asymmetric_return_branches {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) (21/10:ℝ) 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1 -
      min (ms C).startPoint.1 (ms C).endPoint.1≤3/5)
    (farWidth : max (ms D).startPoint.1 (ms D).endPoint.1 -
      min (ms D).startPoint.1 (ms D).endPoint.1≤9/5) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(1/10,39/20),v⟩ := by
  apply escape_of_small_separated_cap_budget ms P Q C D (p:= -2) (q:=21/10)
    (H:=2) (K:=3) (x:=1/10) (y:=39/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    complete left right near far leftDisjoint rightDisjoint (by norm_num) (by norm_num)
  · norm_num [rightBranchMinimumLanding,rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
  · norm_num [rightBranchMinimumLanding,rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
  · have highest : max (AcuteCapRates.turn (21/10) (1/10) (2*2-39/20)).2
        (AcuteCapRates.turn (-(-2)) (-(1/10)) (2*2-39/20)).2 = -(13141/10820:ℝ) := by
      rw [max_eq_left]
      · norm_num [AcuteCapRates.turn,AcuteCapRates.kick]
      · norm_num [AcuteCapRates.turn,AcuteCapRates.kick]
    unfold twoBranchCapWidthBudget twoBranchSlopeLength
    rw [highest]
    norm_num [rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
    linarith only [nearWidth,farWidth]

/-- For symmetric slopes of magnitude at least square-root three,
the two landing ranges are separated even when the source is not
centered. The two minimum slopes are equal, and the sum of their
projected landing coordinates is independent of x. -/
theorem symmetric_branch_minima_separated {m H K x y h : ℝ}
    (steep : 1≤m) (square : 3≤m*m) (positive : 0<y) (below : y<H) (levels : H<K)
    (target : 0<h) :
    0≤rightBranchMinimumLanding (-m) m H K x y h+
      rightBranchMinimumLanding (-m) m H K (-x) y h := by
  let U := K-y
  let Y := 2*H-y
  let o := AcuteCapRates.turn m x Y
  let o' := AcuteCapRates.turn m (-x) Y
  let s := rightReturnSlope m U (m*U)
  have pos := zero_lt_one.trans_le steep
  have yPos : 0<Y := by dsimp only [Y]; linarith only [below,positive]
  have up : 0<U := sub_pos.mpr (below.trans levels)
  have xSum : o.1+o'.1=4*m*Y/(1+m*m) := by
    dsimp only [o,o',AcuteCapRates.turn,AcuteCapRates.kick]
    field_simp [(AcuteCapRates.denom_pos m).ne']
    ring
  have ySum : o.2+o'.2=2*(1-m*m)*Y/(1+m*m) := by
    dsimp only [o,o',AcuteCapRates.turn,AcuteCapRates.kick]
    field_simp [(AcuteCapRates.denom_pos m).ne']
    ring
  have xNonneg : 0≤o.1+o'.1 := by
    rw [xSum]
    positivity
  have yNonpos : o.2+o'.2≤0 := by
    rw [ySum]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [square]) yPos.le)
      (AcuteCapRates.denom_pos m).le
  have slopeNonneg : 0≤s := by
    have rate : (AcuteCapRates.turn m (m*U) (-U)).1=m*(m*m-3)*U/(1+m*m) := by
      dsimp only [AcuteCapRates.turn,AcuteCapRates.kick]
      field_simp [(AcuteCapRates.denom_pos m).ne']
      ring
    unfold s rightReturnSlope
    rw [rate]
    exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg pos.le (sub_nonneg.mpr square)) up.le)
      (AcuteCapRates.denom_pos m).le)
      (right_return_up_of_steep steep up (mul_pos pos up)).le
  unfold rightBranchMinimumLanding
  simp only [neg_neg]
  change 0≤o.1+(h-o.2)*s+(o'.1+(h-o'.2)*s)
  have gain := mul_nonneg (show 0≤2*h-(o.2+o'.2) by linarith only [target,yNonpos]) slopeNonneg
  nlinarith only [xNonneg,gain]

/-- The full horizontal length swept by the projected return
landings on the rightward branch at height h. -/
noncomputable def rightBranchProjectedWidth (p q H K x y h : ℝ) : ℝ :=
  (h-(AcuteCapRates.turn q x (2*H-y)).2)*
    (rightReturnSlope q (K-y) (q*K-x)-rightReturnSlope q (K-y) (-p*(K-y)))

/-- Width available to the separated branches after the upper mirror
has paid for the horizontal gap between their landing ranges. -/
noncomputable def twoBranchBudgetAfterFarGap (p q H K x y : ℝ) (C D : Mirror) : ℝ :=
  let M := max (AcuteCapRates.turn q x (2*H-y)).2 (AcuteCapRates.turn (-p) (-x) (2*H-y)).2
  let gap := rightBranchMinimumLanding p q H K x y K+
    rightBranchMinimumLanding (-q) (-p) H K (-x) y K
  (max C.startPoint.1 C.endPoint.1-min C.startPoint.1 C.endPoint.1)/(H-M)+
  (max D.startPoint.1 D.endPoint.1-min D.startPoint.1 D.endPoint.1-gap)/(K-M)

private theorem far_edge_reaches_branch_of_short_near {o : Point} {C D : Mirror} {H K A B : ℝ}
    (order : A≤B) (oBelow : o.2<H) (levels : H<K)
    (cover : Set.Icc A B ⊆ horizontalSlopeSpan o C H ∪ horizontalSlopeSpan o D K)
    (short : max C.startPoint.1 C.endPoint.1-min C.startPoint.1 C.endPoint.1<(H-o.2)*(B-A)) :
    o.1+(K-o.2)*A≤max D.startPoint.1 D.endPoint.1 := by
  have insideA : A∈Set.Icc A B := ⟨le_rfl,order⟩
  have insideB : B∈Set.Icc A B := ⟨order,le_rfl⟩
  have upper (s : ℝ) (above : A≤s) (hit : s∈horizontalSlopeSpan o D K) :
      o.1+(K-o.2)*A≤max D.startPoint.1 D.endPoint.1 := by
    have positive := sub_pos.mpr (oBelow.trans levels)
    have edge := (le_div_iff₀ positive).mp hit.2
    have grows := mul_le_mul_of_nonneg_left above positive.le
    nlinarith only [edge,grows]
  rcases cover insideA with nearA | farA
  · rcases cover insideB with nearB | farB
    · have first := (div_le_iff₀ (sub_pos.mpr oBelow)).mp nearA.1
      have last := (le_div_iff₀ (sub_pos.mpr oBelow)).mp nearB.2
      linarith only [short,first,last]
    · exact upper B order farB
  · exact upper A le_rfl farA

private theorem separated_cap_width_eq_sub_gap {c d : ℝ} {m : Mirror}
    (separated : 0≤c+d)
    (leftSpan : min m.startPoint.1 m.endPoint.1≤ -d)
    (rightSpan : c≤max m.startPoint.1 m.endPoint.1) :
    positiveSpanWidth c m+positiveSpanWidth d (ObtuseCornerReduction.flip.mirror m)=
      max m.startPoint.1 m.endPoint.1-min m.startPoint.1 m.endPoint.1-(c+d) := by
  let lo := min m.startPoint.1 m.endPoint.1
  let hi := max m.startPoint.1 m.endPoint.1
  change max 0 (hi-max c lo)+
    max 0 (max (ObtuseCornerReduction.flip.point m.startPoint).1
      (ObtuseCornerReduction.flip.point m.endPoint).1-
      max d (min (ObtuseCornerReduction.flip.point m.startPoint).1
        (ObtuseCornerReduction.flip.point m.endPoint).1))=hi-lo-(c+d)
  rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
  dsimp only [Prod.fst]
  rw [max_neg_neg,min_neg_neg]
  change max 0 (hi-max c lo)+max 0 (-lo-max d (-hi))=hi-lo-(c+d)
  have left : lo≤c := by linarith only [leftSpan,separated]
  have right : -hi≤d := by linarith only [rightSpan,separated]
  rw [max_eq_left left,max_eq_left right,max_eq_right (sub_nonneg.mpr rightSpan),
    max_eq_right (show 0≤ -lo-d by linarith only [leftSpan])]
  ring

/-- When neither branch fits entirely on the lower mirror, a trap
requires the upper mirror to reach both return ranges. The gap
between the ranges must be deducted from its useful width. -/
theorem trapped_short_lower_requires_far_gap {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (leftSteep : 1≤ -p) (rightSteep : 1≤q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    (rightAvailable : -p*(K-y)≤q*K-x) (leftAvailable : q*(K-y)≤(-p)*K+x)
    (nearSeparated : 0≤rightBranchMinimumLanding p q H K x y H+
      rightBranchMinimumLanding (-q) (-p) H K (-x) y H)
    (farSeparated : 0≤rightBranchMinimumLanding p q H K x y K+
      rightBranchMinimumLanding (-q) (-p) H K (-x) y K)
    (nearShortRight : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1<rightBranchProjectedWidth p q H K x y H)
    (nearShortLeft : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1<rightBranchProjectedWidth (-q) (-p) H K (-x) y H) :
    min (ms D).startPoint.1 (ms D).endPoint.1≤ -rightBranchMinimumLanding (-q) (-p) H K (-x) y K ∧
      rightBranchMinimumLanding p q H K x y K≤max (ms D).startPoint.1 (ms D).endPoint.1 ∧
      twoBranchSlopeLength p q K x y≤twoBranchBudgetAfterFarGap p q H K x y (ms C) (ms D) := by
  obtain ⟨⟨order,cover⟩,⟨order',cover'⟩⟩ := trapped_two_branch_slope_covers ms P Q C D
    leftSteep rightSteep wide positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped rightAvailable leftAvailable
  have oBelow := reflected_source_below_lower rightSteep below insideRight
  have o'Below := reflected_source_below_lower leftSteep below (show -x<(-p)*y by nlinarith only [insideLeft])
  have rightSpan : rightBranchMinimumLanding p q H K x y K≤max (ms D).startPoint.1 (ms D).endPoint.1 :=
    far_edge_reaches_branch_of_short_near order oBelow levels cover nearShortRight
  have mirroredWidth :
      max (ObtuseCornerReduction.flip.mirror (ms C)).startPoint.1
          (ObtuseCornerReduction.flip.mirror (ms C)).endPoint.1 -
        min (ObtuseCornerReduction.flip.mirror (ms C)).startPoint.1
          (ObtuseCornerReduction.flip.mirror (ms C)).endPoint.1 =
        max (ms C).startPoint.1 (ms C).endPoint.1-min (ms C).startPoint.1 (ms C).endPoint.1 := by
    change max (ObtuseCornerReduction.flip.point (ms C).startPoint).1
        (ObtuseCornerReduction.flip.point (ms C).endPoint).1-
      min (ObtuseCornerReduction.flip.point (ms C).startPoint).1
        (ObtuseCornerReduction.flip.point (ms C).endPoint).1=_
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
    dsimp only [Prod.fst]
    rw [max_neg_neg,min_neg_neg]
    ring
  have reflectedSpan := far_edge_reaches_branch_of_short_near order' o'Below levels cover' (by
    rw [mirroredWidth]
    simpa only [rightBranchProjectedWidth,neg_neg,sub_neg_eq_add] using nearShortLeft)
  have leftSpan : min (ms D).startPoint.1 (ms D).endPoint.1≤ -rightBranchMinimumLanding (-q) (-p) H K (-x) y K := by
    change _≤max (ObtuseCornerReduction.flip.point (ms D).startPoint).1
      (ObtuseCornerReduction.flip.point (ms D).endPoint).1 at reflectedSpan
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point,max_neg_neg] at reflectedSpan
    simp only [rightBranchMinimumLanding,neg_neg] 
    linarith only [reflectedSpan]
  refine ⟨leftSpan,rightSpan,?_⟩
  have farBound := separated_cap_width_eq_sub_gap farSeparated leftSpan rightSpan
  have use := combined_cover_width_le_budget order order' oBelow o'Below levels cover cover'
    (g:=rightBranchMinimumLanding p q H K x y K+rightBranchMinimumLanding (-q) (-p) H K (-x) y K)
    (by simpa only [rightBranchMinimumLanding,neg_neg] using separated_cap_width_le_total nearSeparated (ms C))
    (by simpa only [rightBranchMinimumLanding,neg_neg] using farBound.le)
  simpa only [twoBranchSlopeLength,twoBranchBudgetAfterFarGap] using use

/-- A width budget that falls short after charging the mandatory
gap gives an escape. -/
theorem escape_of_small_cap_budget_after_far_gap {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (leftSteep : 1≤ -p) (rightSteep : 1≤q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (rightAvailable : -p*(K-y)≤q*K-x) (leftAvailable : q*(K-y)≤(-p)*K+x)
    (nearSeparated : 0≤rightBranchMinimumLanding p q H K x y H+
      rightBranchMinimumLanding (-q) (-p) H K (-x) y H)
    (farSeparated : 0≤rightBranchMinimumLanding p q H K x y K+
      rightBranchMinimumLanding (-q) (-p) H K (-x) y K)
    (nearShortRight : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1<rightBranchProjectedWidth p q H K x y H)
    (nearShortLeft : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1<rightBranchProjectedWidth (-q) (-p) H K (-x) y H)
    (insufficient : twoBranchBudgetAfterFarGap p q H K x y (ms C) (ms D)<twoBranchSlopeLength p q K x y) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  exact insufficient.not_ge (trapped_short_lower_requires_far_gap ms P Q C D
    leftSteep rightSteep wide positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped rightAvailable leftAvailable nearSeparated farSeparated
    nearShortRight nearShortLeft).2.2

/-- Charging the upper mirror for the gap between the two returns
allows a far width of 7 in the off-center asymmetric example. -/
theorem escape_with_short_lower_and_wider_shared_upper {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) (21/10:ℝ) 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1≤3/5)
    (farWidth : max (ms D).startPoint.1 (ms D).endPoint.1-
      min (ms D).startPoint.1 (ms D).endPoint.1≤7) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(1/10,39/20),v⟩ := by
  apply escape_of_small_cap_budget_after_far_gap ms P Q C D (p:= -2) (q:=21/10)
    (H:=2) (K:=3) (x:=1/10) (y:=39/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    complete left right near far leftDisjoint rightDisjoint (by norm_num) (by norm_num)
  · norm_num [rightBranchMinimumLanding,rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
  · norm_num [rightBranchMinimumLanding,rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
  · norm_num [rightBranchProjectedWidth,rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
    linarith only [nearWidth]
  · norm_num [rightBranchProjectedWidth,rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
    linarith only [nearWidth]
  · have highest : max (AcuteCapRates.turn (21/10) (1/10) (2*2-39/20)).2
        (AcuteCapRates.turn (-(-2)) (-(1/10)) (2*2-39/20)).2 = -(13141/10820:ℝ) := by
      rw [max_eq_left]
      · norm_num [AcuteCapRates.turn,AcuteCapRates.kick]
      · norm_num [AcuteCapRates.turn,AcuteCapRates.kick]
    unfold twoBranchBudgetAfterFarGap twoBranchSlopeLength
    rw [highest]
    norm_num [rightBranchMinimumLanding,rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
    linarith only [nearWidth,farWidth]

/-- The largest slope in the rightward return branch gives its
outermost potential landing at height h. -/
noncomputable def rightBranchMaximumLanding (q H K x y h : ℝ) : ℝ :=
  let o := AcuteCapRates.turn q x (2*H-y)
  o.1+(h-o.2)*rightReturnSlope q (K-y) (q*K-x)

private theorem far_edge_reaches_outer_landing {o : Point} {C D : Mirror} {H K A B : ℝ}
    (ordered : A≤B) (below : o.2<H) (levels : H<K)
    (cover : Set.Icc A B ⊆ horizontalSlopeSpan o C H ∪ horizontalSlopeSpan o D K)
    (miss : max C.startPoint.1 C.endPoint.1<o.1+(H-o.2)*B) :
    o.1+(K-o.2)*B≤max D.startPoint.1 D.endPoint.1 := by
  rcases cover (show B∈Set.Icc A B from ⟨ordered,le_rfl⟩) with near | far
  · have edge := (le_div_iff₀ (sub_pos.mpr below)).mp near.2
    linarith only [edge,miss]
  · have edge := (le_div_iff₀ (sub_pos.mpr (below.trans levels))).mp far.2
    linarith only [edge]

/-- The lower mirror has to contain the central interval of the
far-corner projections. If its width leaves too little room for a
return at one side, the upper mirror has to reach that outer landing.
Each side gives a separate constraint. -/
theorem trapped_lower_projection_forces_far_outer_edges {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (leftSteep : 1≤ -p) (rightSteep : 1≤q) (wide : 1+p*q<0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    (rightAvailable : -p*(K-y)≤q*K-x) (leftAvailable : q*(K-y)≤(-p)*K+x) :
    let lowerWidth := max (ms C).startPoint.1 (ms C).endPoint.1-min (ms C).startPoint.1 (ms C).endPoint.1
    let lowProjection := ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim p H K x y
    let highProjection := ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim q H K x y
    (lowerWidth≤rightBranchMaximumLanding q H K x y H-lowProjection →
      rightBranchMaximumLanding q H K x y K≤max (ms D).startPoint.1 (ms D).endPoint.1) ∧
    (lowerWidth≤rightBranchMaximumLanding (-p) H K (-x) y H+highProjection →
      min (ms D).startPoint.1 (ms D).endPoint.1≤ -rightBranchMaximumLanding (-p) H K (-x) y K) := by
  dsimp only
  obtain ⟨⟨order,cover⟩,⟨order',cover'⟩⟩ := trapped_two_branch_slope_covers ms P Q C D
    leftSteep rightSteep wide positive below levels insideLeft insideRight complete left right near far
    leftDisjoint rightDisjoint trapped rightAvailable leftAvailable
  obtain ⟨low,high⟩ := ObtuseCornerLaunchEscape.trapped_lower_span_strictly_covers_far_projections_any_upper_span
    ms P Q C D (by linarith only [leftSteep]) (by linarith only [rightSteep]) wide.le
    positive below levels insideLeft insideRight complete left right near far leftDisjoint rightDisjoint trapped
  have oBelow := reflected_source_below_lower rightSteep below insideRight
  have o'Below := reflected_source_below_lower leftSteep below (show -x<(-p)*y by linarith only [insideLeft])
  constructor
  · intro width
    apply far_edge_reaches_outer_landing order oBelow levels cover
    change _<rightBranchMaximumLanding q H K x y H
    linarith only [width,low]
  · intro width
    have reflectedMax (m : Mirror) :
        max (ObtuseCornerReduction.flip.mirror m).startPoint.1
            (ObtuseCornerReduction.flip.mirror m).endPoint.1 =
          -min m.startPoint.1 m.endPoint.1 := by
      change max (ObtuseCornerReduction.flip.point m.startPoint).1
        (ObtuseCornerReduction.flip.point m.endPoint).1=_
      rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point]
      exact max_neg_neg _ _
    have missed : max (ObtuseCornerReduction.flip.mirror (ms C)).startPoint.1
        (ObtuseCornerReduction.flip.mirror (ms C)).endPoint.1 <
      rightBranchMaximumLanding (-p) H K (-x) y H := by
      rw [reflectedMax]
      linarith only [width,high]
    have edge : rightBranchMaximumLanding (-p) H K (-x) y K≤
        max (ObtuseCornerReduction.flip.mirror (ms D)).startPoint.1
          (ObtuseCornerReduction.flip.mirror (ms D)).endPoint.1 := by
      simpa only [rightBranchMaximumLanding,sub_neg_eq_add] using
        far_edge_reaches_outer_landing order' o'Below levels cover' (by
          simpa only [rightBranchMaximumLanding,sub_neg_eq_add] using missed)
    rw [reflectedMax] at edge
    linarith only [edge]

/-- The compulsory central span greatly limits how much an off-center
lower mirror can contribute to the outer returns. The width bounds
here hold regardless of the horizontal placement of either mirror. -/
theorem escape_of_off_center_caps_by_outer_landings {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) (21/10:ℝ) 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1≤18/5)
    (farWidth : max (ms D).startPoint.1 (ms D).endPoint.1-
      min (ms D).startPoint.1 (ms D).endPoint.1≤391/50) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(1/10,39/20),v⟩ := by
  by_contra trapped
  obtain ⟨rightEdge,leftEdge⟩ := trapped_lower_projection_forces_far_outer_edges
    ms P Q C D (p:= -2) (q:=21/10) (H:=2) (K:=3) (x:=1/10) (y:=39/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) complete left right near far leftDisjoint rightDisjoint
    trapped (by norm_num) (by norm_num)
  have rightBound := rightEdge (nearWidth.trans (by
    norm_num [rightBranchMaximumLanding,ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim,
      rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]))
  have leftBound := leftEdge (nearWidth.trans (by
    norm_num [rightBranchMaximumLanding,ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim,
      rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]))
  have rightRequired : (77113/19110:ℝ)≤max (ms D).startPoint.1 (ms D).endPoint.1 := by
    have edge : rightBranchMaximumLanding (21/10) 2 3 (1/10) (39/20) 3=77113/19110 := by
      norm_num [rightBranchMaximumLanding,rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
    rwa [edge] at rightBound
  have leftRequired : min (ms D).startPoint.1 (ms D).endPoint.1≤ -(2086/551:ℝ) := by
    have edge : rightBranchMaximumLanding 2 2 3 (-(1/10)) (39/20) 3=2086/551 := by
      norm_num [rightBranchMaximumLanding,rightReturnSlope,AcuteCapRates.turn,AcuteCapRates.kick]
    rwa [show -(-2:ℝ)=2 by norm_num,edge] at leftBound
  linarith only [rightRequired,leftRequired,farWidth]

/-- The outer branch contains a rational interval on which the
upper bounce clears the lower mirror on both legs, the left reflection
points outward, and the right crossing is above 2.15. -/
private theorem off_center_outer_branch_guards {ξ : ℝ}
    (lo : (6199/1000:ℝ)≤ξ) (hi : ξ≤(31/5:ℝ)) :
    let v := rightReflectedSourceRay (21/10) (3-39/20) (1/10) (2*2-39/20) ξ
    let r := rightFarDescent (21/10) (3-39/20) (1/10) (2*2-39/20) 3 ξ
    let w := AcuteCapRates.turn (-2) r.direction.1 r.direction.2
    0<v.direction.2 ∧ (3643/1050:ℝ)<xAtHeight v 2 ∧ (3643/1050:ℝ)<xAtHeight r 2 ∧
      tiltHeight (-2) r<0 ∧ (43/20:ℝ)<tiltHeight (21/10) r ∧
      w≠(0,0) ∧ (21/10:ℝ)*(21/10)*|w.2|≤(21/10:ℝ)*w.1 := by
  let v := rightReflectedSourceRay (21/10) (3-39/20) (1/10) (2*2-39/20) ξ
  let r := rightFarDescent (21/10) (3-39/20) (1/10) (2*2-39/20) 3 ξ
  let w := AcuteCapRates.turn (-2) r.direction.1 r.direction.2
  let A : ℝ := 400*ξ+341
  let X : ℝ := (341*ξ-441)/541
  let Y : ℝ := 21*A/10820
  have aPos : 0<A := by dsimp [A]; linarith only [lo]
  have yPos : 0<Y := by dsimp [Y]; positivity
  have origin : v.origin=((8951/5410:ℝ),-(13141/10820:ℝ)) := by
    apply Prod.ext <;> norm_num [v,rightReflectedSourceRay,AcuteCapRates.turn,AcuteCapRates.kick]
  have dir : v.direction=(X,Y) := by
    apply Prod.ext <;>
      norm_num [v,X,Y,A,rightReflectedSourceRay,AcuteCapRates.turn,AcuteCapRates.kick] <;> ring
  have upX : xAtHeight v 2=(358210*ξ-165039)/(210*A) := by
    unfold xAtHeight
    rw [origin,dir]
    dsimp only [Prod.fst,Prod.snd,X,Y,A]
    dsimp [A] at aPos
    field_simp [aPos.ne']; ring
  have farX : xAtHeight v 3=(426410*ξ-253239)/(210*A) := by
    unfold xAtHeight
    rw [origin,dir]
    dsimp only [Prod.fst,Prod.snd,X,Y,A]
    dsimp [A] at aPos
    field_simp [aPos.ne']; ring
  have downOrigin : r.origin=((426410*ξ-253239)/(210*A),3) := by
    change (xAtHeight v 3,3)=_
    rw [farX]
  have downDir : r.direction=(X,-Y) := by
    change (v.direction.1,-v.direction.2)=_
    rw [dir]
  have downX : xAtHeight r 2=(164870*ξ-113813)/(70*A) := by
    unfold xAtHeight
    rw [downOrigin,downDir]
    dsimp only [Prod.fst,Prod.snd,X,Y,A]
    dsimp [A] at aPos
    field_simp [aPos.ne']; ring
  have leftDen : 0<4990*ξ+11571 := by linarith only [lo]
  have rightDen : 0<244600*ξ+62181 := by linarith only [lo]
  have leftRate : X-(-2)*(-Y)= -(4990*ξ+11571)/5410 := by
    dsimp [X,Y,A]
    ring
  have rightRate : X-(21/10)*(-Y)=(244600*ξ+62181)/108200 := by
    dsimp [X,Y,A]
    ring
  have leftHeight : tiltHeight (-2) r=-(631010*ξ-517839)/(20*(4990*ξ+11571)) := by
    unfold tiltHeight tiltTime sideValue
    rw [downOrigin,downDir]
    dsimp only [Prod.fst,Prod.snd]
    rw [leftRate]
    field_simp [aPos.ne',leftDen.ne']
    dsimp only [Y,A]
    ring
  have rightHeight : tiltHeight (21/10) r=(631010*ξ-517839)/(244600*ξ+62181) := by
    unfold tiltHeight tiltTime sideValue
    rw [downOrigin,downDir]
    dsimp only [Prod.fst,Prod.snd]
    rw [rightRate]
    field_simp [aPos.ne',rightDen.ne']
    dsimp only [Y,A]
    ring
  have turned : w=(3*(4505*ξ+182)/13525,(56763-2080*ξ)/54100) := by
    change AcuteCapRates.turn (-2) r.direction.1 r.direction.2=_
    rw [downDir]
    apply Prod.ext <;> norm_num [X,Y,A,AcuteCapRates.turn,AcuteCapRates.kick] <;> ring
  change 0<v.direction.2 ∧ _<xAtHeight v 2 ∧ _<xAtHeight r 2 ∧
    tiltHeight (-2) r<0 ∧ _<tiltHeight (21/10) r ∧
    w≠(0,0) ∧ (21/10:ℝ)*(21/10)*|w.2|≤(21/10:ℝ)*w.1
  rw [dir,upX,downX,leftHeight,rightHeight,turned]
  refine ⟨yPos,?_,?_,?_,?_,?_,?_⟩
  · apply (lt_div_iff₀ (mul_pos (by norm_num) aPos)).mpr
    dsimp [A]
    linarith only [lo]
  · apply (lt_div_iff₀ (mul_pos (by norm_num) aPos)).mpr
    dsimp [A]
    linarith only [lo]
  · apply (div_lt_iff₀ (mul_pos (by norm_num) leftDen)).mpr
    linarith only [lo]
  · apply (lt_div_iff₀ rightDen).mpr
    linarith only [lo]
  · intro eq
    have hor := congrArg Prod.fst eq
    dsimp only [Prod.fst] at hor
    linarith only [lo,hor]
  · have positive : 0<(56763-2080*ξ)/54100 := by linarith only [hi]
    simp only [abs_of_pos positive]
    linarith only [lo]

/-- One outer launch in the asymmetric example forces the next
tilted reflection after the upper horizontal bounce. The left
reflection would send the ray into the exterior escape cone,
so the right mirror must reach the specified contact height. -/
theorem off_center_trap_requires_right_tilt_extent_after_far {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) (21/10:ℝ) 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1≤18/5)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(1/10,39/20),v⟩) :
    (3394423/1578701:ℝ)≤max (ms Q).startPoint.2 (ms Q).endPoint.2 := by
  obtain ⟨low,high⟩ := ObtuseCornerLaunchEscape.trapped_lower_span_strictly_covers_far_projections_any_upper_span
    ms P Q C D (p:= -2) (q:=21/10) (H:=2) (K:=3) (x:=1/10) (y:=39/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) complete left right near far leftDisjoint rightDisjoint trapped
  have lowProjection : ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim (-2) 2 3 (1/10) (39/20)= -(4/21:ℝ) := by
    norm_num [ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim]
  have lowerEdge := lowProjection ▸ low
  have nearEdge : max (ms C).startPoint.1 (ms C).endPoint.1<(3643/1050:ℝ) := by
    linarith only [nearWidth,lowerEdge]
  let ξ : ℝ := (21/10)*3-1/10
  have launch : ξ∈Set.Icc (-(-2:ℝ)*(3-39/20)) ((21/10)*3-1/10) := by
    constructor <;> norm_num [ξ]
  obtain ⟨up,upPast,downPast,leftBelow,_,outward⟩ := off_center_outer_branch_guards
    (ξ:=ξ) (by norm_num [ξ]) (by norm_num [ξ])
  have blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(1/10,39/20),(ξ,3-39/20)⟩ :=
    fun escape => trapped ⟨_,by norm_num [ξ],escape⟩
  have missUp : ξ∉rightCapWindow (21/10) (3-39/20) (1/10) (2*2-39/20) 2 (ms C) :=
    fun caught => (nearEdge.trans upPast).not_ge ((rightCapWindow_iff_landing up).mp caught).2
  have missDown : HorizontalMiss (ms C) 2 (rightFarDescent (21/10) (3-39/20) (1/10) (2*2-39/20) 3 ξ) :=
    .inr (.inr (.inr (nearEdge.trans downPast)))
  have needed := right_extent_required_of_outward_left_return ms P Q C D
    (p:= -2) (q:=21/10) (H:=2) (K:=3) (x:=1/10) (y:=39/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    complete left right near far low high launch blockedLaunch missUp missDown leftBelow outward
  have rightHeight : tiltHeight (21/10) (rightFarDescent (21/10) (3-39/20) (1/10) (2*2-39/20) 3 ξ)=
      (3394423/1578701:ℝ) := by
    norm_num [ξ,rightFarDescent,rightReflectedSourceRay,xAtHeight,
      tiltHeight,tiltTime,sideValue,AcuteCapRates.turn,AcuteCapRates.kick]
  exact rightHeight ▸ needed

/-- In this example the upper mirror may be arbitrarily long and
in any horizontal position. A right tilted mirror ending at or
below height 2.15 guarantees escape for any left segment length. -/
theorem escape_of_off_center_caps_at_any_upper_width {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) (21/10:ℝ) 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1≤18/5)
    (rightTop : max (ms Q).startPoint.2 (ms Q).endPoint.2≤43/20) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(1/10,39/20),v⟩ := by
  by_contra trapped
  have needed := off_center_trap_requires_right_tilt_extent_after_far ms P Q C D
    complete left right near far leftDisjoint rightDisjoint nearWidth trapped
  linarith only [needed,rightTop]

/-- At the off-center source, the low right tilt gives an open fan of
escaping launches even when the upper mirror's width is arbitrary. -/
theorem off_center_caps_escape_fan_at_any_upper_width {ms : Fin 4 → Mirror}
    (geo : Layout ms (-2) (21/10) 2 3)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearWidth : max (ms 2).startPoint.1 (ms 2).endPoint.1-
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤183/50)
    (rightTop : max (ms 1).startPoint.2 (ms 1).endPoint.2≤43/20) :
    EscapeFan ms (1/10,39/20) := by
  by_contra noFan
  obtain ⟨leftProj,rightProj⟩ := ReflectingCornerEscapeFan.near_far_projection_bounds_of_no_fan
    geo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) disjoint noFan
  have lVal : (1/10:ℝ)+(2-39/20)*((-2)*3-1/10)/(3-39/20)= -(4/21) := by norm_num
  have rVal : (1/10:ℝ)+(2-39/20)*((21/10)*3-1/10)/(3-39/20)=83/210 := by norm_num
  rw [lVal] at leftProj
  rw [rVal] at rightProj
  have nearEnd : max (ms 2).startPoint.1 (ms 2).endPoint.1<(3643/1050:ℝ) := by
    linarith only [nearWidth,leftProj]
  have spanLeft : min (ms 2).startPoint.1 (ms 2).endPoint.1<
      ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim (-2) 2 3 (1/10) (39/20) := by
    have val : ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim (-2) 2 3 (1/10) (39/20)= -(4/21) := by
      norm_num [ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim]
    rwa [val]
  have spanRight : ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim (21/10) 2 3 (1/10) (39/20)<
      max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    have val : ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim (21/10) 2 3 (1/10) (39/20)=83/210 := by
      norm_num [ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim]
    rwa [val]
  apply noFan
  refine ⟨(31/5,3-39/20),(-1,0),1/1000,by norm_num,?_,?_⟩
  · norm_num [orientedArea]
  intro u hu
  let ξ : ℝ := 31/5-u
  have lower : (6199/1000:ℝ)≤ξ := by dsimp [ξ]; linarith only [hu.2]
  have upper : ξ≤(31/5:ℝ) := by dsimp [ξ]; linarith only [hu.1]
  have direction : advance (31/5,3-39/20) (-1,0) u=(ξ,3-39/20) := by
    apply Prod.ext <;> dsimp [advance,ξ] <;> ring
  rw [direction]
  by_contra blockedLaunch
  obtain ⟨up,upPast,downPast,leftBelow,crossHigh,outward⟩ := off_center_outer_branch_guards lower upper
  have launch : ξ∈Set.Icc (-(-2:ℝ)*(3-39/20)) ((21/10)*3-1/10) := by
    constructor
    · linarith only [lower]
    · linarith only [upper]
  have missUp : ξ∉rightCapWindow (21/10) (3-39/20) (1/10) (2*2-39/20) 2 (ms 2) :=
    fun caught => (nearEnd.trans upPast).not_ge ((rightCapWindow_iff_landing up).mp caught).2
  have missDown : HorizontalMiss (ms 2) 2 (rightFarDescent (21/10) (3-39/20) (1/10) (2*2-39/20) 3 ξ) :=
    .inr (.inr (.inr (nearEnd.trans downPast)))
  have need := right_extent_required_of_outward_left_return ms 0 1 2 3
    (p:= -2) (q:=21/10) (H:=2) (K:=3) (x:=1/10) (y:=39/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) geo.heights (by norm_num) (by norm_num)
    index_values geo.left geo.right geo.near geo.far
    spanLeft spanRight launch blockedLaunch missUp missDown leftBelow outward
  exact (crossHigh.trans_le need).not_ge rightTop

/-- An interval of ordinary launch angles escapes under either tip
convention in the off-center example, for any upper mirror width. -/
theorem off_center_caps_common_escape_interval_at_any_upper_width {ms : Fin 4 → Mirror}
    (geo : Layout ms (-2) (21/10) 2 3)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearWidth : max (ms 2).startPoint.1 (ms 2).endPoint.1-
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤183/50)
    (rightTop : max (ms 1).startPoint.2 (ms 1).endPoint.2≤43/20) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(1/10,39/20),(h,h*v)⟩ ∧ Escapes ms ⟨(1/10,39/20),(h,h*v)⟩) := by
  exact common_escape_interval_of_fan (source_outside_layout geo (by norm_num) (by norm_num) (by norm_num))
    disjoint (off_center_caps_escape_fan_at_any_upper_width geo disjoint nearWidth rightTop)

/-- The supporting lines, source, and launch offset from the upper corner. -/
private structure LateParameters where
  p : ℝ
  q : ℝ
  H : ℝ
  K : ℝ
  x : ℝ
  y : ℝ
  offset : ℝ

private def ParametersClose (center : LateParameters) (ε : ℝ) (a : LateParameters) : Prop :=
  |a.p-center.p|<ε ∧ |a.q-center.q|<ε ∧ |a.H-center.H|<ε ∧ |a.K-center.K|<ε ∧
    |a.x-center.x|<ε ∧ |a.y-center.y|<ε ∧ |a.offset-center.offset|<ε

private noncomputable def lateLaunchX (a : LateParameters) : ℝ := a.q*a.K-a.x-a.offset

private noncomputable def lateInitialReturn (a : LateParameters) : Ray :=
  rightReflectedSourceRay a.q (a.K-a.y) a.x (2*a.H-a.y) (lateLaunchX a)

private noncomputable def lateFirstDescent (a : LateParameters) : Ray :=
  rightFarDescent a.q (a.K-a.y) a.x (2*a.H-a.y) a.K (lateLaunchX a)

private noncomputable def lateSecondRise (a : LateParameters) : Ray := tiltedRebound a.q (lateFirstDescent a)
private noncomputable def lateSecondDescent (a : LateParameters) : Ray := horizontalRebound a.K (lateSecondRise a)
private noncomputable def lateThirdRise (a : LateParameters) : Ray := tiltedRebound a.q (lateSecondDescent a)
private noncomputable def lateThirdDescent (a : LateParameters) : Ray := horizontalRebound a.K (lateThirdRise a)
private noncomputable def lateHighTiltRebound (a : LateParameters) : Ray := tiltedRebound a.p (lateThirdRise a)

private noncomputable def lateFirstTiltHeight (a : LateParameters) : ℝ :=
  a.H-(a.K-a.y)*((a.q*a.H-(a.x+(a.H-a.y)/(a.K-a.y)*lateLaunchX a))/(lateLaunchX a+a.q*(a.K-a.y)))

private noncomputable def lateExteriorTurn (a : LateParameters) : Point :=
  AcuteCapRates.turn a.p (lateFirstDescent a).direction.1 (lateFirstDescent a).direction.2

private def LateGeometryChecks (a : LateParameters) : Prop :=
  a.p<0 ∧ 0<a.q ∧ 1+a.p*a.q<0 ∧ 0<a.y ∧ a.y<a.H ∧ a.H<a.K ∧
    a.p*a.y<a.x ∧ a.x<a.q*a.y ∧ -a.p*(a.K-a.y)<lateLaunchX a

private def LateReturnChecks (a : LateParameters) : Prop :=
  let v := lateInitialReturn a
  let d₁ := lateFirstDescent a
  let a₂ := lateSecondRise a
  let d₂ := lateSecondDescent a
  let a₃ := lateThirdRise a
  let d₃ := lateThirdDescent a
  let e := lateHighTiltRebound a
  let w := lateExteriorTurn a
  let rightLimit := (11/10:ℝ)+ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim a.p a.H a.K a.x a.y
  let leftLimit := ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim a.q a.H a.K a.x a.y-(11/10:ℝ)
  LateGeometryChecks a ∧
  0<v.direction.2 ∧
  rightLimit<xAtHeight v a.H ∧
  rightLimit<xAtHeight d₁ a.H ∧
  tiltHeight a.p d₁<0 ∧
  0<w.2 ∧ a.q*w.2<w.1 ∧
  a.H<a₂.origin.2 ∧
  0<sideValue a.p a₂.direction ∧ sideValue a.q a₂.direction<0 ∧
  0<sideValue a.q d₂.direction ∧
  0<tiltTime a.q d₂ ∧ tiltTime a.q d₂<tiltTime a.p d₂ ∧
  rightLimit<xAtHeight d₂ a.H ∧
  lateFirstTiltHeight a<tiltHeight a.q d₂ ∧ tiltHeight a.q d₂<a₂.origin.2 ∧
  rightLimit<xAtHeight a₃ a.H ∧ 0<a₃.direction.2 ∧
  a.K<e.origin.2 ∧
  0<sideValue a.p e.direction ∧ sideValue a.q e.direction<0 ∧
  tiltTime a.q d₃<0 ∧ xAtHeight d₃ a.H<leftLimit

private noncomputable def lateCenter : LateParameters :=
  ⟨-(21/10),2,2,3,-(1/10),39/20,0⟩

macro "late_eval" : tactic => `(tactic| norm_num [lateCenter,LateGeometryChecks,lateLaunchX,
  ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim,lateInitialReturn,lateFirstDescent,lateSecondRise,
  lateSecondDescent,lateThirdRise,lateThirdDescent,lateHighTiltRebound,lateFirstTiltHeight,lateExteriorTurn,
  rightReflectedSourceRay,rightFarDescent,tiltedRebound,horizontalRebound,
  xAtHeight,tiltTime,tiltHeight,sideValue,AcuteCapRates.turn,AcuteCapRates.kick])

private def LateReturnBounds (a : LateParameters) : Prop :=
  (207/25:ℝ)<xAtHeight (lateSecondRise a) a.K-xAtHeight (lateThirdRise a) a.K ∧
    (11/4:ℝ)<tiltHeight a.p (lateThirdDescent a)

noncomputable section

private def lateRadiusRat : ℚ := 1/1000000
private noncomputable def lateRadius : ℝ := (lateRadiusRat : ℝ)

private structure RationalBounds where
  lo : ℚ
  hi : ℚ

private def RationalBounds.Contains (b : RationalBounds) (x : ℝ) : Prop :=
  (b.lo:ℝ)≤x ∧ x≤(b.hi:ℝ)

private def RationalBounds.add (a b : RationalBounds) : RationalBounds :=
  ⟨a.lo+b.lo,a.hi+b.hi⟩

private def RationalBounds.neg (a : RationalBounds) : RationalBounds := ⟨-a.hi,-a.lo⟩

private def RationalBounds.mul (a b : RationalBounds) : RationalBounds :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
    max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

private def RationalBounds.inv (a : RationalBounds) : RationalBounds := ⟨a.hi⁻¹,a.lo⁻¹⟩

/-- Outward rounding keeps rational denominators small during a sweep
of many boxes. -/
private def RationalBounds.rounded (a : RationalBounds) : RationalBounds :=
  ⟨((a.lo*1000000000000).floor:ℚ)/1000000000000,
    ((a.hi*1000000000000).ceil:ℚ)/1000000000000⟩

private theorem RationalBounds.rounded_contains {a : RationalBounds} {x : ℝ}
    (h : a.Contains x) : a.rounded.Contains x := by
  have pos : 0<(1000000000000:ℚ) := by norm_num
  have lo : a.rounded.lo≤a.lo := (div_le_iff₀ pos).mpr (Rat.floor_le _)
  have hi : a.hi≤a.rounded.hi := (le_div_iff₀ pos).mpr Rat.le_ceil
  exact ⟨(Rat.cast_le.mpr lo).trans h.1,h.2.trans (Rat.cast_le.mpr hi)⟩

private theorem scaled_between {l h x : ℝ} (k : ℝ) (low : l≤x) (high : x≤h) :
    min (k*l) (k*h)≤k*x ∧ k*x≤max (k*l) (k*h) := by
  rcases le_total 0 k with pos | neg
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left low pos),
      (mul_le_mul_of_nonneg_left high pos).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left high neg),
      (mul_le_mul_of_nonpos_left low neg).trans (le_max_left _ _)⟩

private theorem RationalBounds.mul_contains {a b : RationalBounds} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x*y) := by
  unfold RationalBounds.Contains at hx hy ⊢
  simp only [RationalBounds.mul,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  have xl := scaled_between (a.lo:ℝ) hy.1 hy.2
  have xh := scaled_between (a.hi:ℝ) hy.1 hy.2
  have sides := scaled_between y hx.1 hx.2
  rw [mul_comm y (a.lo:ℝ),mul_comm y (a.hi:ℝ),mul_comm y x] at sides
  exact ⟨(le_min ((min_le_left _ _).trans xl.1) ((min_le_right _ _).trans xh.1)).trans sides.1,
    sides.2.trans (max_le (xl.2.trans (le_max_left _ _)) (xh.2.trans (le_max_right _ _)))⟩

private theorem RationalBounds.inv_contains {a : RationalBounds} {x : ℝ}
    (hx : a.Contains x) (sign : 0<a.lo ∨ a.hi<0) : a.inv.Contains x⁻¹ := by
  unfold RationalBounds.Contains at hx ⊢
  simp only [RationalBounds.inv,Rat.cast_inv]
  rcases sign with pos | neg
  · have lPos : 0<(a.lo:ℝ) := by exact_mod_cast pos
    have xPos := lPos.trans_le hx.1
    have hPos := xPos.trans_le hx.2
    exact ⟨(inv_le_inv₀ hPos xPos).mpr hx.2,(inv_le_inv₀ xPos lPos).mpr hx.1⟩
  · have hNeg : (a.hi:ℝ)<0 := by exact_mod_cast neg
    have xNeg := hx.2.trans_lt hNeg
    have lNeg := hx.1.trans_lt xNeg
    exact ⟨(inv_le_inv_of_neg hNeg xNeg).mpr hx.2,(inv_le_inv_of_neg xNeg lNeg).mpr hx.1⟩

private structure ParameterBox where
  p : RationalBounds
  q : RationalBounds
  H : RationalBounds
  K : RationalBounds
  x : RationalBounds
  y : RationalBounds
  offset : RationalBounds

private def ParameterBox.Contains (b : ParameterBox) (a : LateParameters) : Prop :=
  b.p.Contains a.p ∧ b.q.Contains a.q ∧ b.H.Contains a.H ∧ b.K.Contains a.K ∧
    b.x.Contains a.x ∧ b.y.Contains a.y ∧ b.offset.Contains a.offset

private def RationalBounds.around (c : ℚ) : RationalBounds := ⟨c-lateRadiusRat,c+lateRadiusRat⟩

private def lateRadiusBox : ParameterBox :=
  ⟨.around (-(21/10)),.around 2,.around 2,.around 3,.around (-(1/10)),.around (39/20),.around 0⟩

private theorem contains_around {c : ℚ} {x : ℝ} (close : |x-(c:ℝ)|<lateRadius) :
    (RationalBounds.around c).Contains x := by
  have data := abs_lt.mp close
  unfold RationalBounds.Contains RationalBounds.around
  push_cast
  change (c:ℝ)-lateRadius≤x ∧ x≤(c:ℝ)+lateRadius
  exact ⟨by linarith only [data.1],by linarith only [data.2]⟩

private theorem lateRadiusBox_contains {a : LateParameters} (h : ParametersClose lateCenter lateRadius a) :
    lateRadiusBox.Contains a := by
  rcases h with ⟨p,q,H,K,x,y,offset⟩
  refine ⟨contains_around ?_,contains_around ?_,contains_around ?_,contains_around ?_,
    contains_around ?_,contains_around ?_,contains_around ?_⟩
  all_goals first | simpa [lateCenter] using p | simpa [lateCenter] using q |
    simpa [lateCenter] using H | simpa [lateCenter] using K | simpa [lateCenter] using x |
    simpa [lateCenter] using y | simpa [lateCenter] using offset

/-- Rational interval data with a proof of containment when all
reciprocals used in its construction have a fixed sign. -/
private structure Enclosure (box : ParameterBox) (f : LateParameters → ℝ) where
  bounds : RationalBounds
  valid : Bool
  contains : valid=true → ∀ a, box.Contains a → bounds.Contains (f a)

private def enclosedNat {box : ParameterBox} (n : ℕ) : Enclosure box (fun _ => (n:ℝ)) :=
  ⟨⟨n,n⟩,true,fun _ _ _ => by simp [RationalBounds.Contains]⟩

private def enclosedZero {box : ParameterBox} : Enclosure box (fun _ => (0:ℝ)) :=
  ⟨⟨0,0⟩,true,fun _ _ _ => by norm_num [RationalBounds.Contains]⟩

private def enclosedOne {box : ParameterBox} : Enclosure box (fun _ => (1:ℝ)) :=
  ⟨⟨1,1⟩,true,fun _ _ _ => by norm_num [RationalBounds.Contains]⟩

private def enclosedInput {box : ParameterBox} (f : LateParameters → ℝ) (bounds : RationalBounds)
    (select : ∀ a, box.Contains a → bounds.Contains (f a)) : Enclosure box f :=
  ⟨bounds,true,fun _ => select⟩

private def enclosedAdd {box : ParameterBox} {f g : LateParameters → ℝ} (a : Enclosure box f) (b : Enclosure box g) :
    Enclosure box (fun z => f z+g z) := by
  refine ⟨a.bounds.add b.bounds,a.valid && b.valid,?_⟩
  intro valid x close
  rcases (Bool.and_eq_true _ _).mp valid with ⟨av,bv⟩
  have fa := a.contains av x close
  have gb := b.contains bv x close
  simpa only [RationalBounds.Contains,RationalBounds.add,Rat.cast_add] using
    And.intro (add_le_add fa.1 gb.1) (add_le_add fa.2 gb.2)

private def enclosedNeg {box : ParameterBox} {f : LateParameters → ℝ} (a : Enclosure box f) :
    Enclosure box (fun z => -f z) := by
  refine ⟨a.bounds.neg,a.valid,?_⟩
  intro valid x close
  have fa := a.contains valid x close
  simpa only [RationalBounds.Contains,RationalBounds.neg,Rat.cast_neg] using
    And.intro (neg_le_neg fa.2) (neg_le_neg fa.1)

private def enclosedSub {box : ParameterBox} {f g : LateParameters → ℝ} (a : Enclosure box f) (b : Enclosure box g) :
    Enclosure box (fun z => f z-g z) :=
  let add := enclosedAdd a (enclosedNeg b)
  ⟨add.bounds,add.valid,fun valid x close => by
    simpa only [sub_eq_add_neg] using add.contains valid x close⟩

private def enclosedMul {box : ParameterBox} {f g : LateParameters → ℝ} (a : Enclosure box f) (b : Enclosure box g) :
    Enclosure box (fun z => f z*g z) := by
  refine ⟨(a.bounds.mul b.bounds).rounded,a.valid && b.valid,?_⟩
  intro valid x close
  rcases (Bool.and_eq_true _ _).mp valid with ⟨av,bv⟩
  exact RationalBounds.rounded_contains
    (RationalBounds.mul_contains (a.contains av x close) (b.contains bv x close))

private def enclosedInv {box : ParameterBox} {f : LateParameters → ℝ} (a : Enclosure box f) :
    Enclosure box (fun z => (f z)⁻¹) := by
  refine ⟨a.bounds.inv.rounded,a.valid && decide (0<a.bounds.lo ∨ a.bounds.hi<0),?_⟩
  intro valid x close
  rcases (Bool.and_eq_true _ _).mp valid with ⟨av,sign⟩
  exact RationalBounds.rounded_contains
    (RationalBounds.inv_contains (a.contains av x close) (of_decide_eq_true sign))

private def enclosedDiv {box : ParameterBox} {f g : LateParameters → ℝ} (a : Enclosure box f) (b : Enclosure box g) :
    Enclosure box (fun z => f z/g z) :=
  let product := enclosedMul a (enclosedInv b)
  ⟨product.bounds,product.valid,fun valid x close => by
    simpa only [div_eq_mul_inv] using product.contains valid x close⟩

private structure ReturnCertificate (box : ParameterBox) (P : LateParameters → Prop) where
  valid : Bool
  holds : valid=true → ∀ a, box.Contains a → P a

private def ReturnCertificate.and {box : ParameterBox} {P Q : LateParameters → Prop}
    (l : ReturnCertificate box P) (r : ReturnCertificate box Q) :
    ReturnCertificate box (fun a => P a ∧ Q a) :=
  ⟨l.valid && r.valid,fun valid a close =>
    ⟨l.holds ((Bool.and_eq_true _ _).mp valid).1 a close,r.holds ((Bool.and_eq_true _ _).mp valid).2 a close⟩⟩

private def enclosed_lt {box : ParameterBox} {f g : LateParameters → ℝ} (l : Enclosure box f) (r : Enclosure box g) :
    ReturnCertificate box (fun a => f a<g a) := by
  refine ⟨l.valid && r.valid && decide (l.bounds.hi<r.bounds.lo),?_⟩
  intro ordered a close
  rcases (Bool.and_eq_true _ _).mp ordered with ⟨valid,order⟩
  rcases (Bool.and_eq_true _ _).mp valid with ⟨lv,rv⟩
  have strict : (l.bounds.hi:ℝ)<(r.bounds.lo:ℝ) := Rat.cast_lt.mpr (of_decide_eq_true order)
  exact ((l.contains lv a close).2.trans_lt strict).trans_le (r.contains rv a close).1

private def enclosedP (box : ParameterBox) : Enclosure box LateParameters.p :=
  enclosedInput _ box.p (fun _ h => h.1)

private def enclosedQ (box : ParameterBox) : Enclosure box LateParameters.q :=
  enclosedInput _ box.q (fun _ h => h.2.1)

private def enclosedH (box : ParameterBox) : Enclosure box LateParameters.H :=
  enclosedInput _ box.H (fun _ h => h.2.2.1)

private def enclosedK (box : ParameterBox) : Enclosure box LateParameters.K :=
  enclosedInput _ box.K (fun _ h => h.2.2.2.1)

private def enclosedX (box : ParameterBox) : Enclosure box LateParameters.x :=
  enclosedInput _ box.x (fun _ h => h.2.2.2.2.1)

private def enclosedY (box : ParameterBox) : Enclosure box LateParameters.y :=
  enclosedInput _ box.y (fun _ h => h.2.2.2.2.2.1)

private def enclosedOffset (box : ParameterBox) : Enclosure box LateParameters.offset :=
  enclosedInput _ box.offset (fun _ h => h.2.2.2.2.2.2)

private def enclosedLaunchX (box : ParameterBox) : Enclosure box lateLaunchX :=
  enclosedSub (enclosedSub (enclosedMul (enclosedQ box) (enclosedK box)) (enclosedX box)) (enclosedOffset box)

private def enclosedRise (box : ParameterBox) : Enclosure box (fun a => a.K-a.y) :=
  enclosedSub (enclosedK box) (enclosedY box)

private def enclosedLowerRise (box : ParameterBox) : Enclosure box (fun a => a.H-a.y) :=
  enclosedSub (enclosedH box) (enclosedY box)

private def enclosedVirtualHeight (box : ParameterBox) : Enclosure box (fun a => 2*a.H-a.y) :=
  enclosedSub (enclosedMul (enclosedNat 2) (enclosedH box)) (enclosedY box)

private structure EnclosedPoint (box : ParameterBox) (f : LateParameters → Point) where
  x : Enclosure box (fun a => (f a).1)
  y : Enclosure box (fun a => (f a).2)

private structure EnclosedRay (box : ParameterBox) (r : LateParameters → Ray) where
  origin : EnclosedPoint box (fun a => (r a).origin)
  direction : EnclosedPoint box (fun a => (r a).direction)

private def enclosedTurn {box : ParameterBox} {q x y : LateParameters → ℝ} (eq : Enclosure box q) (ex : Enclosure box x) (ey : Enclosure box y) :
    EnclosedPoint box (fun a => AcuteCapRates.turn (q a) (x a) (y a)) :=
  let expression := enclosedDiv (enclosedMul (enclosedNat 2) (enclosedSub (enclosedMul eq ey) ex))
    (enclosedAdd enclosedOne (enclosedMul eq eq))
  let kick : Enclosure box (fun a => AcuteCapRates.kick (q a) (x a) (y a)) :=
    ⟨expression.bounds,expression.valid,fun valid a close => by
      simpa only [AcuteCapRates.kick,Nat.cast_ofNat] using expression.contains valid a close⟩
  ⟨enclosedAdd ex kick,enclosedSub ey (enclosedMul eq kick)⟩

private def enclosedSide {box : ParameterBox} {q : LateParameters → ℝ} {z : LateParameters → Point}
    (eq : Enclosure box q) (ez : EnclosedPoint box z) : Enclosure box (fun a => sideValue (q a) (z a)) :=
  enclosedSub ez.x (enclosedMul eq ez.y)

private def enclosedXAtHeight {box : ParameterBox} {r : LateParameters → Ray} {h : LateParameters → ℝ}
    (er : EnclosedRay box r) (eh : Enclosure box h) : Enclosure box (fun a => xAtHeight (r a) (h a)) :=
  enclosedAdd er.origin.x (enclosedMul (enclosedDiv (enclosedSub eh er.origin.y) er.direction.y) er.direction.x)

private def enclosedTiltTime {box : ParameterBox} {r : LateParameters → Ray} {q : LateParameters → ℝ}
    (er : EnclosedRay box r) (eq : Enclosure box q) : Enclosure box (fun a => tiltTime (q a) (r a)) :=
  enclosedDiv (enclosedNeg (enclosedSide eq er.origin)) (enclosedSide eq er.direction)

private def enclosedTiltHeight {box : ParameterBox} {r : LateParameters → Ray} {q : LateParameters → ℝ}
    (er : EnclosedRay box r) (eq : Enclosure box q) : Enclosure box (fun a => tiltHeight (q a) (r a)) :=
  enclosedAdd er.origin.y (enclosedMul (enclosedTiltTime er eq) er.direction.y)

private def enclosedTiltRebound {box : ParameterBox} {r : LateParameters → Ray} {q : LateParameters → ℝ}
    (er : EnclosedRay box r) (eq : Enclosure box q) : EnclosedRay box (fun a => tiltedRebound (q a) (r a)) :=
  let height := enclosedTiltHeight er eq
  ⟨⟨enclosedMul eq height,height⟩,enclosedTurn eq er.direction.x er.direction.y⟩

private def enclosedHorizontalRebound {box : ParameterBox} {r : LateParameters → Ray} {h : LateParameters → ℝ}
    (er : EnclosedRay box r) (eh : Enclosure box h) : EnclosedRay box (fun a => horizontalRebound (h a) (r a)) :=
  ⟨⟨enclosedXAtHeight er eh,eh⟩,⟨er.direction.x,enclosedNeg er.direction.y⟩⟩

private def enclosedInitialReturn (box : ParameterBox) : EnclosedRay box lateInitialReturn :=
  ⟨enclosedTurn (enclosedQ box) (enclosedX box) (enclosedVirtualHeight box),
    enclosedTurn (enclosedQ box) (enclosedLaunchX box) (enclosedNeg (enclosedRise box))⟩

private def enclosedFirstDescent (box : ParameterBox) : EnclosedRay box lateFirstDescent :=
  enclosedHorizontalRebound (enclosedInitialReturn box) (enclosedK box)

private def enclosedSecondRise (box : ParameterBox) : EnclosedRay box lateSecondRise :=
  enclosedTiltRebound (enclosedFirstDescent box) (enclosedQ box)

private def enclosedSecondDescent (box : ParameterBox) : EnclosedRay box lateSecondDescent :=
  enclosedHorizontalRebound (enclosedSecondRise box) (enclosedK box)

private def enclosedThirdRise (box : ParameterBox) : EnclosedRay box lateThirdRise :=
  enclosedTiltRebound (enclosedSecondDescent box) (enclosedQ box)

private def enclosedThirdDescent (box : ParameterBox) : EnclosedRay box lateThirdDescent :=
  enclosedHorizontalRebound (enclosedThirdRise box) (enclosedK box)

private def enclosedHighTiltRebound (box : ParameterBox) : EnclosedRay box lateHighTiltRebound :=
  enclosedTiltRebound (enclosedThirdRise box) (enclosedP box)

private def enclosedExteriorTurn (box : ParameterBox) : EnclosedPoint box lateExteriorTurn :=
  enclosedTurn (enclosedP box) (enclosedFirstDescent box).direction.x (enclosedFirstDescent box).direction.y

private def enclosedFirstTiltHeight (box : ParameterBox) : Enclosure box lateFirstTiltHeight :=
  enclosedSub (enclosedH box) (enclosedMul (enclosedRise box) (enclosedDiv
    (enclosedSub (enclosedMul (enclosedQ box) (enclosedH box))
      (enclosedAdd (enclosedX box) (enclosedMul (enclosedDiv (enclosedLowerRise box) (enclosedRise box)) (enclosedLaunchX box))))
    (enclosedAdd (enclosedLaunchX box) (enclosedMul (enclosedQ box) (enclosedRise box)))))

private def enclosedProjection {box : ParameterBox} {k : LateParameters → ℝ} (ek : Enclosure box k) :
    Enclosure box (fun a => ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim (k a) a.H a.K a.x a.y) :=
  enclosedAdd (enclosedMul ek (enclosedH box)) (enclosedDiv (enclosedMul (enclosedSub (enclosedK box) (enclosedH box))
    (enclosedSub (enclosedX box) (enclosedMul ek (enclosedY box)))) (enclosedRise box))

private def lateReturnCertificate (box : ParameterBox) :
    ReturnCertificate box (fun a => LateReturnChecks a ∧ LateReturnBounds a) := by
  let width := enclosedDiv (enclosedNat (box:=box) 11) (enclosedNat 10)
  let rightLimit := enclosedAdd width (enclosedProjection (enclosedP box))
  let leftLimit := enclosedSub (enclosedProjection (enclosedQ box)) width
  unfold LateReturnChecks LateGeometryChecks LateReturnBounds
  dsimp only
  repeat' apply ReturnCertificate.and
  · exact enclosed_lt (enclosedP box) enclosedZero
  · exact enclosed_lt enclosedZero (enclosedQ box)
  · exact enclosed_lt (enclosedAdd enclosedOne (enclosedMul (enclosedP box) (enclosedQ box))) enclosedZero
  · exact enclosed_lt enclosedZero (enclosedY box)
  · exact enclosed_lt (enclosedY box) (enclosedH box)
  · exact enclosed_lt (enclosedH box) (enclosedK box)
  · exact enclosed_lt (enclosedMul (enclosedP box) (enclosedY box)) (enclosedX box)
  · exact enclosed_lt (enclosedX box) (enclosedMul (enclosedQ box) (enclosedY box))
  · exact enclosed_lt (enclosedMul (enclosedNeg (enclosedP box)) (enclosedRise box)) (enclosedLaunchX box)
  · exact enclosed_lt enclosedZero (enclosedInitialReturn box).direction.y
  · exact enclosed_lt rightLimit (enclosedXAtHeight (enclosedInitialReturn box) (enclosedH box))
  · exact enclosed_lt rightLimit (enclosedXAtHeight (enclosedFirstDescent box) (enclosedH box))
  · exact enclosed_lt (enclosedTiltHeight (enclosedFirstDescent box) (enclosedP box)) enclosedZero
  · exact enclosed_lt enclosedZero (enclosedExteriorTurn box).y
  · exact enclosed_lt (enclosedMul (enclosedQ box) (enclosedExteriorTurn box).y) (enclosedExteriorTurn box).x
  · exact enclosed_lt (enclosedH box) (enclosedSecondRise box).origin.y
  · exact enclosed_lt enclosedZero (enclosedSide (enclosedP box) (enclosedSecondRise box).direction)
  · exact enclosed_lt (enclosedSide (enclosedQ box) (enclosedSecondRise box).direction) enclosedZero
  · exact enclosed_lt enclosedZero (enclosedSide (enclosedQ box) (enclosedSecondDescent box).direction)
  · exact enclosed_lt enclosedZero (enclosedTiltTime (enclosedSecondDescent box) (enclosedQ box))
  · exact enclosed_lt (enclosedTiltTime (enclosedSecondDescent box) (enclosedQ box)) (enclosedTiltTime (enclosedSecondDescent box) (enclosedP box))
  · exact enclosed_lt rightLimit (enclosedXAtHeight (enclosedSecondDescent box) (enclosedH box))
  · exact enclosed_lt (enclosedFirstTiltHeight box) (enclosedTiltHeight (enclosedSecondDescent box) (enclosedQ box))
  · exact enclosed_lt (enclosedTiltHeight (enclosedSecondDescent box) (enclosedQ box)) (enclosedSecondRise box).origin.y
  · exact enclosed_lt rightLimit (enclosedXAtHeight (enclosedThirdRise box) (enclosedH box))
  · exact enclosed_lt enclosedZero (enclosedThirdRise box).direction.y
  · exact enclosed_lt (enclosedK box) (enclosedHighTiltRebound box).origin.y
  · exact enclosed_lt enclosedZero (enclosedSide (enclosedP box) (enclosedHighTiltRebound box).direction)
  · exact enclosed_lt (enclosedSide (enclosedQ box) (enclosedHighTiltRebound box).direction) enclosedZero
  · exact enclosed_lt (enclosedTiltTime (enclosedThirdDescent box) (enclosedQ box)) enclosedZero
  · exact enclosed_lt (enclosedXAtHeight (enclosedThirdDescent box) (enclosedH box)) leftLimit
  · exact enclosed_lt (enclosedDiv (enclosedNat 207) (enclosedNat 25))
      (enclosedSub (enclosedXAtHeight (enclosedSecondRise box) (enclosedK box))
        (enclosedXAtHeight (enclosedThirdRise box) (enclosedK box)))
  · exact enclosed_lt (enclosedDiv (enclosedNat 11) (enclosedNat 4))
      (enclosedTiltHeight (enclosedThirdDescent box) (enclosedP box))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem late_return_at_radius {a : LateParameters}
    (close : ParametersClose lateCenter lateRadius a) : LateReturnChecks a ∧ LateReturnBounds a :=
  (lateReturnCertificate lateRadiusBox).holds (by decide +kernel) a (lateRadiusBox_contains close)

private def lateHeightParameters (y offset : ℝ) : LateParameters :=
  ⟨-(21/10),2,2,3,-(1/10),y,offset⟩

private def lateHeightBox (lo hi : ℚ) : ParameterBox :=
  ⟨⟨-(21/10),-(21/10)⟩,⟨2,2⟩,⟨2,2⟩,⟨3,3⟩,⟨-(1/10),-(1/10)⟩,⟨lo,hi⟩,⟨0,lateRadiusRat⟩⟩

private theorem lateHeightBox_contains {lo hi : ℚ} {y offset : ℝ}
    (height : (lo:ℝ)≤y ∧ y≤(hi:ℝ)) (start : 0≤offset) (finish : offset≤lateRadius) :
    (lateHeightBox lo hi).Contains (lateHeightParameters y offset) := by
  refine ⟨?_,?_,?_,?_,?_,height,?_⟩ <;>
    norm_num [lateHeightBox,lateHeightParameters,RationalBounds.Contains,lateRadius,lateRadiusRat] at *
  exact ⟨start,finish⟩

private def lateHeightBandCertified (lo hi : ℚ) : ℕ → Bool
  | 0 => (lateReturnCertificate (lateHeightBox lo hi)).valid
  | depth+1 =>
    if (lateReturnCertificate (lateHeightBox lo hi)).valid then true
    else
      let mid := (lo+hi)/2
      lateHeightBandCertified lo mid depth && lateHeightBandCertified mid hi depth

private theorem lateHeightBand_sound (depth : ℕ) {lo hi : ℚ} {y offset : ℝ}
    (certified : lateHeightBandCertified lo hi depth=true)
    (height : (lo:ℝ)≤y ∧ y≤(hi:ℝ)) (start : 0≤offset) (finish : offset≤lateRadius) :
    LateReturnChecks (lateHeightParameters y offset) ∧ LateReturnBounds (lateHeightParameters y offset) := by
  induction depth generalizing lo hi with
  | zero =>
    exact (lateReturnCertificate (lateHeightBox lo hi)).holds certified _
      (lateHeightBox_contains height start finish)
  | succ depth ih =>
    simp only [lateHeightBandCertified] at certified
    split at certified
    · rename_i valid
      exact (lateReturnCertificate (lateHeightBox lo hi)).holds valid _
        (lateHeightBox_contains height start finish)
    · obtain ⟨left,right⟩ := (Bool.and_eq_true _ _).mp certified
      rcases le_total y (↑((lo+hi)/2):ℝ) with leMid | geMid
      · exact ih left ⟨height.1,leMid⟩
      · exact ih right ⟨geMid,height.2⟩

private def LateHeightRange (lo hi : ℚ) : Prop :=
  ∀ {y offset : ℝ}, (lo:ℝ)≤y → y≤(hi:ℝ) → 0≤offset → offset≤lateRadius →
    LateReturnChecks (lateHeightParameters y offset) ∧ LateReturnBounds (lateHeightParameters y offset)

private theorem LateHeightRange.join {lo mid hi : ℚ}
    (left : LateHeightRange lo mid) (right : LateHeightRange mid hi) : LateHeightRange lo hi := by
  intro y offset low high start finish
  rcases le_total y (mid:ℝ) with leMid | geMid
  · exact left low leMid start finish
  · exact right geMid high start finish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem lateHeight_1900_1910 : LateHeightRange (1900/1000) (1910/1000) := by
  intro y offset low high start finish
  exact lateHeightBand_sound 4 (lo:=1900/1000) (hi:=1910/1000) (by decide +kernel) ⟨low,high⟩ start finish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem lateHeight_1910_1920 : LateHeightRange (1910/1000) (1920/1000) := by
  intro y offset low high start finish
  exact lateHeightBand_sound 3 (lo:=1910/1000) (hi:=1920/1000) (by decide +kernel) ⟨low,high⟩ start finish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem lateHeight_1920_1930 : LateHeightRange (1920/1000) (1930/1000) := by
  intro y offset low high start finish
  exact lateHeightBand_sound 4 (lo:=1920/1000) (hi:=1930/1000) (by decide +kernel) ⟨low,high⟩ start finish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem lateHeight_1930_1940 : LateHeightRange (1930/1000) (1940/1000) := by
  intro y offset low high start finish
  exact lateHeightBand_sound 4 (lo:=1930/1000) (hi:=1940/1000) (by decide +kernel) ⟨low,high⟩ start finish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem lateHeight_1940_1945 : LateHeightRange (1940/1000) (1945/1000) := by
  intro y offset low high start finish
  exact lateHeightBand_sound 4 (lo:=1940/1000) (hi:=1945/1000) (by decide +kernel) ⟨low,high⟩ start finish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem lateHeight_1945_1948 : LateHeightRange (1945/1000) (1948/1000) := by
  intro y offset low high start finish
  exact lateHeightBand_sound 5 (lo:=1945/1000) (hi:=1948/1000) (by decide +kernel) ⟨low,high⟩ start finish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem lateHeight_1948_1949 : LateHeightRange (1948/1000) (1949/1000) := by
  intro y offset low high start finish
  exact lateHeightBand_sound 4 (lo:=1948/1000) (hi:=1949/1000) (by decide +kernel) ⟨low,high⟩ start finish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem lateHeight_1949_1950 : LateHeightRange (1949/1000) (1950/1000) := by
  intro y offset low high start finish
  exact lateHeightBand_sound 5 (lo:=1949/1000) (hi:=1950/1000) (by decide +kernel) ⟨low,high⟩ start finish

private theorem lateHeightBand_checked {y offset : ℝ}
    (lo : (19/10:ℝ)≤y) (hi : y≤39/20) (start : 0≤offset) (finish : offset≤lateRadius) :
    LateReturnChecks (lateHeightParameters y offset) ∧ LateReturnBounds (lateHeightParameters y offset) := by
  have first : LateHeightRange (1900/1000) (1940/1000) :=
    LateHeightRange.join (LateHeightRange.join lateHeight_1900_1910 lateHeight_1910_1920)
      (LateHeightRange.join lateHeight_1920_1930 lateHeight_1930_1940)
  have last : LateHeightRange (1940/1000) (1950/1000) :=
    LateHeightRange.join (LateHeightRange.join lateHeight_1940_1945 lateHeight_1945_1948)
      (LateHeightRange.join lateHeight_1948_1949 lateHeight_1949_1950)
  have band : LateHeightRange (1900/1000) (1950/1000) := LateHeightRange.join first last
  exact band (y:=y) (offset:=offset) (by norm_num; exact lo) (by norm_num; exact hi) start finish

end

private theorem late_return_contact_bounds {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n) (a : LateParameters)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) a.p 0) (right : side (ms Q) a.q 0)
    (near : base (ms C) a.H) (far : base (ms D) a.K)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1≤11/10)
    (low : min (ms C).startPoint.1 (ms C).endPoint.1<
      ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim a.p a.H a.K a.x a.y)
    (high : ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim a.q a.H a.K a.x a.y<
      max (ms C).startPoint.1 (ms C).endPoint.1)
    (forward : 0≤a.offset) (checks : LateReturnChecks a)
    (blockedLaunch : ¬EscapesWithReflectingTips ms ⟨(a.x,a.y),(lateLaunchX a,a.K-a.y)⟩) :
    tiltHeight a.p (lateThirdDescent a)≤max (ms P).startPoint.2 (ms P).endPoint.2 ∧
      min (ms D).startPoint.1 (ms D).endPoint.1≤xAtHeight (lateThirdRise a) a.K ∧
      xAtHeight (lateSecondRise a) a.K≤max (ms D).startPoint.1 (ms D).endPoint.1 := by
  rcases checks with ⟨⟨pNeg,qPos,wide,positive,below,levels,insideL,insideR,launchLow⟩,
    up,upPast,downPast,leftBelow,turnUp,turnEast,secondAboveNear,
    secondLeft,secondRight,thirdRate,thirdTime,beforeLeft,downTwoPast,bottomCheck,thirdHigh,
    upThreePast,risesThree,escapeHigh,escapeLeft,escapeRight,downThreeNoRight,downThreePast⟩
  have fan : lateLaunchX a∈Set.Icc (-a.p*(a.K-a.y)) (a.q*a.K-a.x) :=
    ⟨launchLow.le,sub_le_self _ forward⟩
  have nearHi : max (ms C).startPoint.1 (ms C).endPoint.1<
      (11/10:ℝ)+ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim a.p a.H a.K a.x a.y := by
    linarith only [low,nearWidth]
  have nearLo : ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim a.q a.H a.K a.x a.y-(11/10:ℝ)<
      min (ms C).startPoint.1 (ms C).endPoint.1 := by
    linarith only [high,nearWidth]
  have order := pNeg.trans qPos
  have bottom := right_bottom_required_of_lower_return ms P Q C D
    pNeg qPos wide positive below levels insideL insideR
    complete left right near far low high fan blockedLaunch
  have Qbottom := bottom.trans bottomCheck.le
  have missUp : lateLaunchX a∉rightCapWindow a.q (a.K-a.y) a.x (2*a.H-a.y) a.H (ms C) :=
    fun hit => (nearHi.trans upPast).not_ge ((rightCapWindow_iff_landing up).mp hit).2
  have missDown : HorizontalMiss (ms C) a.H (lateFirstDescent a) :=
    .inr (.inr (.inr (nearHi.trans downPast)))
  have outward : lateExteriorTurn a≠(0,0) ∧ a.q*a.q*|(lateExteriorTurn a).2|≤a.q*(lateExteriorTurn a).1 := by
    constructor
    · exact fun eq => turnUp.ne' (congrArg Prod.snd eq)
    · rw [abs_of_pos turnUp]
      nlinarith only [mul_le_mul_of_nonneg_left turnEast.le qPos.le]
  obtain ⟨t,first,blocked⟩ := right_contact_required_of_outward_left_return ms P Q C D
    pNeg qPos wide positive below levels insideL insideR
    complete left right near far low high fan blockedLaunch missUp missDown leftBelow outward
  change ClosedFirst ms (lateFirstDescent a) Q t at first
  have qBound := ((tilted_contact_exact right).mp first.1).2.2.2.2
  have Qtop := thirdHigh.le.trans qBound
  let a₂ := lateSecondRise a
  have h₂ : 0<a₂.origin.2 := (positive.trans below).trans secondAboveNear
  have inside₂ : MovesInsideWedge a.p a.q a₂ := by
    refine ⟨?_,?_,secondLeft,secondRight⟩
    · change 0≤a.q*a₂.origin.2-a.p*a₂.origin.2
      rw [←sub_mul]
      exact mul_nonneg (sub_nonneg.mpr order.le) h₂.le
    · change a.q*a₂.origin.2-a.q*a₂.origin.2≤0
      simp
  have blocked₂ : ¬EscapesWithReflectingTips ms a₂ := by
    change ¬EscapesWithReflectingTips ms (tiltedRebound a.q (lateFirstDescent a))
    exact (afterHit_eq_tiltedRebound right first.1) ▸ blocked
  have miss₂ : HorizontalMiss (ms C) a.H a₂ :=
    .inr (.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr secondAboveNear.le)
      (moves_inside_wedge_rises order inside₂).le))
  obtain ⟨_,far2,blockedDown2⟩ := blocked_inside_requires_upper_rebound
    order complete left right near far inside₂ miss₂ blocked₂
  let d₂ := lateSecondDescent a
  let τ := tiltTime a.q d₂
  have thirdHit : ClosedContact d₂ (ms Q) τ :=
    (tilted_contact_exact right).mpr ⟨thirdRate.ne',rfl,thirdTime,
      Qbottom,Qtop⟩
  have thirdFirst : ClosedFirst ms d₂ Q τ := by
    refine ⟨thirdHit,?_⟩
    intro i s early hit
    rcases complete i with rfl | rfl | rfl | rfl
    · have time := ((tilted_contact_exact left).mp hit).2.1
      exact (beforeLeft.trans_le time.symm.le).not_gt early
    · exact early.ne (((tilted_contact_exact right).mp hit).2.1)
    · exact (nearHi.trans downTwoPast).not_ge ((horizontal_contact_exact near).mp hit).2.2.2.2
    · have late := ((horizontal_contact_exact far).mp hit).2.1 ▸ hit.1
      change 0<(a.K-a.K)/d₂.direction.2 at late
      simp at late
  let a₃ := lateThirdRise a
  have blocked₃ : ¬EscapesWithReflectingTips ms a₃ := by
    intro escape
    exact blockedDown2 (reflect_and_escape thirdFirst ((afterHit_eq_tiltedRebound right thirdHit).symm ▸ escape))
  have miss₃ : HorizontalMiss (ms C) a.H a₃ :=
    .inr (.inr (.inr (nearHi.trans upThreePast)))
  have highLeft (s : ℝ) (hit : ClosedFirst ms a₃ P s) :
      EscapesWithReflectingTips ms (afterHit a₃ (ms P) s) := by
    rw [afterHit_eq_tiltedRebound left hit.1]
    apply inside_above_upper_escapes order levels complete left right near far escapeHigh.le
    refine ⟨?_,?_,escapeLeft,escapeRight⟩
    · change a.p*(lateHighTiltRebound a).origin.2-a.p*(lateHighTiltRebound a).origin.2≥0
      simp
    · change a.p*(lateHighTiltRebound a).origin.2-a.q*(lateHighTiltRebound a).origin.2≤0
      rw [←sub_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr order.le)
        (positive.trans (below.trans (levels.trans escapeHigh))).le
  have noRight (s : ℝ) (hit : ClosedFirst ms a₃ Q s) :
      EscapesWithReflectingTips ms (afterHit a₃ (ms Q) s) := by
    have atSupport : sideValue a.q a₃.origin=0 := by
      change a.q*tiltHeight a.q d₂-a.q*tiltHeight a.q d₂=0
      simp
    have time := ((tilted_contact_exact right).mp hit.1).2.1 ▸ hit.1.1
    exact (show ¬0<tiltTime a.q a₃ by simp [tiltTime,atSupport]) time |>.elim
  obtain ⟨far3,_,blockedDown3⟩ := blocked_requires_upper_rebound complete near far
    (fun zero => risesThree.ne' (congrArg Prod.snd zero)) miss₃ highLeft noRight blocked₃
  refine ⟨?_,far3,far2⟩
  by_contra! lowTop
  let d₃ := lateThirdDescent a
  apply blockedDown3
  have direction : d₃.direction≠(0,0) :=
    fun zero => (neg_lt_zero.mpr risesThree).ne (congrArg Prod.snd zero)
  refine ⟨[],d₃,.nil _,direction,?_⟩
  intro i s hit
  rcases complete i with rfl | rfl | rfl | rfl
  · exact lowTop.not_ge ((tilted_contact_exact left).mp hit).2.2.2.2
  · exact downThreeNoRight.not_gt (((tilted_contact_exact right).mp hit).2.1 ▸ hit.1)
  · exact (downThreePast.trans nearLo).not_ge ((horizontal_contact_exact near).mp hit).2.2.2.1
  · have time := ((horizontal_contact_exact far).mp hit).2.1 ▸ hit.1
    change 0<(a.K-a.K)/d₃.direction.2 at time
    simp at time

/-- In the horizontally reflected off-center layout, a narrow lower
mirror forces a later crossing of the left tilt above height 2.75.
It also forces both displayed upper-mirror landings. -/
private theorem reflected_off_center_late_tilt {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-(21/10):ℝ) 0) (right : side (ms Q) 2 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1≤11/10)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(-(1/10),39/20),v⟩) :
    (586280/213111:ℝ)≤max (ms P).startPoint.2 (ms P).endPoint.2 ∧
      min (ms D).startPoint.1 (ms D).endPoint.1≤ -(13034/2911:ℝ) ∧
      (10586/2781:ℝ)≤max (ms D).startPoint.1 (ms D).endPoint.1 := by
  obtain ⟨low,high⟩ := ObtuseCornerLaunchEscape.trapped_lower_span_strictly_covers_far_projections_any_upper_span
    ms P Q C D (p:= -(21/10)) (q:=2) (H:=2) (K:=3) (x:= -(1/10)) (y:=39/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) complete left right near far leftDisjoint rightDisjoint trapped
  have blockedLaunch : ¬EscapesWithReflectingTips ms
      ⟨(lateCenter.x,lateCenter.y),(lateLaunchX lateCenter,lateCenter.K-lateCenter.y)⟩ :=
    fun escape => trapped ⟨_,by late_eval,escape⟩
  have checks : LateReturnChecks lateCenter := by
    unfold LateReturnChecks
    late_eval
  obtain ⟨height,endLo,endHi⟩ := late_return_contact_bounds ms P Q C D lateCenter
    complete left right near far nearWidth low high (by late_eval) checks blockedLaunch
  have h : tiltHeight lateCenter.p (lateThirdDescent lateCenter)=(586280/213111:ℝ) := by late_eval
  have lo : xAtHeight (lateThirdRise lateCenter) lateCenter.K= -(13034/2911:ℝ) := by late_eval
  have hi : xAtHeight (lateSecondRise lateCenter) lateCenter.K=(10586/2781:ℝ) := by late_eval
  exact ⟨h ▸ height,lo ▸ endLo,hi ▸ endHi⟩

/-- For a lower width at most 1.1, the late return forces a higher
right tilted contact and two well-separated upper contacts. -/
theorem off_center_trap_requires_late_right_contact_and_far_width {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) (21/10:ℝ) 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1≤11/10)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(1/10,39/20),v⟩) :
    (586280/213111:ℝ)≤max (ms Q).startPoint.2 (ms Q).endPoint.2 ∧
      (13034/2911+10586/2781:ℝ)≤max (ms D).startPoint.1 (ms D).endPoint.1-
        min (ms D).startPoint.1 (ms D).endPoint.1 := by
  let F := ObtuseCornerReduction.flip
  let mirrors : Fin n → Mirror := fun i => F.mirror (ms i)
  have swapped : ∀ i, i=Q ∨ i=P ∨ i=C ∨ i=D := by
    intro i
    rcases complete i with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have flipHi (i : Fin n) : max (mirrors i).startPoint.1 (mirrors i).endPoint.1 =
      -min (ms i).startPoint.1 (ms i).endPoint.1 := by
    change max (ObtuseCornerReduction.flip.point (ms i).startPoint).1
      (ObtuseCornerReduction.flip.point (ms i).endPoint).1=_
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point,max_neg_neg]
  have flipLo (i : Fin n) : min (mirrors i).startPoint.1 (mirrors i).endPoint.1 =
      -max (ms i).startPoint.1 (ms i).endPoint.1 := by
    change min (ObtuseCornerReduction.flip.point (ms i).startPoint).1
      (ObtuseCornerReduction.flip.point (ms i).endPoint).1=_
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point,min_neg_neg]
  obtain ⟨height,lo,hi⟩ := reflected_off_center_late_tilt mirrors Q P C D swapped
    (ObtuseCornerReduction.flip_line right)
    (by simpa only [neg_neg] using ObtuseCornerReduction.flip_line left)
    (ObtuseCornerReduction.flip_base near) (ObtuseCornerReduction.flip_base far)
    ((MirrorFrame.map_disjoint F (ms Q) (ms D)).mpr rightDisjoint)
    ((MirrorFrame.map_disjoint F (ms P) (ms D)).mpr leftDisjoint)
    (by rw [flipHi,flipLo]; linarith only [nearWidth])
    (flip_preserves_trapping trapped)
  rw [flipLo] at lo
  rw [flipHi] at hi
  change _≤max (ObtuseCornerReduction.flip.point (ms Q).startPoint).2
    (ObtuseCornerReduction.flip.point (ms Q).endPoint).2 at height
  simp only [ObtuseCornerReduction.flip_point] at height
  exact ⟨height,by linarith only [lo,hi]⟩

/-- The later contacts yield an escape when either the right mirror
ends by 2.75 or the upper mirror is at most 8.28 units wide. -/
theorem escape_of_off_center_caps_by_late_return {n : ℕ}
    (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) (21/10:ℝ) 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (leftDisjoint : Disjoint (ms P).closedSegment (ms D).closedSegment)
    (rightDisjoint : Disjoint (ms Q).closedSegment (ms D).closedSegment)
    (nearWidth : max (ms C).startPoint.1 (ms C).endPoint.1-
      min (ms C).startPoint.1 (ms C).endPoint.1≤11/10)
    (short : max (ms Q).startPoint.2 (ms Q).endPoint.2≤11/4 ∨
      max (ms D).startPoint.1 (ms D).endPoint.1-min (ms D).startPoint.1 (ms D).endPoint.1≤207/25) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(1/10,39/20),v⟩ := by
  by_contra trapped
  obtain ⟨height,width⟩ := off_center_trap_requires_late_right_contact_and_far_width ms P Q C D
    complete left right near far leftDisjoint rightDisjoint nearWidth trapped
  rcases short with low | narrow
  · linarith only [low,height]
  · linarith only [narrow,width]

private theorem reflected_late_escape_fan {ms : Fin 4 → Mirror} (a : LateParameters)
    {ε : ℝ} (pos : 0<ε)
    (stable : ∀ u : ℝ, 0≤u → u<ε →
      LateReturnChecks {a with offset := u} ∧ LateReturnBounds {a with offset := u})
    (geo : Layout ms a.p a.q a.H a.K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearWidth : max (ms 2).startPoint.1 (ms 2).endPoint.1-
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤11/10)
    (short : max (ms 0).startPoint.2 (ms 0).endPoint.2≤11/4 ∨
      max (ms 3).startPoint.1 (ms 3).endPoint.1-min (ms 3).startPoint.1 (ms 3).endPoint.1≤207/25) :
    EscapeFan ms (a.x,a.y) := by
  have center := (stable 0 le_rfl pos).1.1
  rcases center with ⟨pNeg,qPos,wide,positive,below,levels,insideL,insideR,_⟩
  by_contra noFan
  obtain ⟨lo,hi⟩ := ReflectingCornerEscapeFan.near_far_projection_bounds_of_no_fan
    geo pNeg qPos wide.le positive below insideL insideR disjoint noFan
  have project (q : ℝ) : a.x+(a.H-a.y)*(q*a.K-a.x)/(a.K-a.y)=
      ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim q a.H a.K a.x a.y := by
    unfold ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim
    field_simp [(sub_pos.mpr (below.trans levels)).ne']
    ring
  rw [project] at lo hi
  apply noFan
  refine ⟨(a.q*a.K-a.x,a.K-a.y),(-1,0),ε,pos,?_,?_⟩
  · have margin := sub_pos.mpr (below.trans levels)
    simpa [orientedArea] using margin.ne'
  intro u hu
  let b := {a with offset := u}
  have direction : advance (a.q*a.K-a.x,a.K-a.y) (-1,0) u=(lateLaunchX b,b.K-b.y) := by
    apply Prod.ext <;> dsimp [advance,b,lateLaunchX] <;> ring
  rw [direction]
  by_contra blocked
  have forward : 0≤b.offset := hu.1.le
  obtain ⟨checks,farSeparation,tall⟩ := stable u hu.1.le hu.2
  obtain ⟨height,leftEnd,rightEnd⟩ := late_return_contact_bounds ms 0 1 2 3 b
    index_values geo.left geo.right geo.near geo.far nearWidth lo hi forward checks blocked
  rcases short with low | width
  · exact (tall.trans_le height).not_ge low
  · linarith only [farSeparation,leftEnd,rightEnd,width]

private theorem late_return_common_interval {ms : Fin 4 → Mirror} (a : LateParameters)
    {ε : ℝ} (pos : 0<ε)
    (stable : ∀ u : ℝ, 0≤u → u<ε →
      LateReturnChecks {a with offset := u} ∧ LateReturnBounds {a with offset := u})
    (geo : Layout ms (-a.q) (-a.p) a.H a.K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearWidth : max (ms 2).startPoint.1 (ms 2).endPoint.1-
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤11/10)
    (short : max (ms 1).startPoint.2 (ms 1).endPoint.2≤11/4 ∨
        max (ms 3).startPoint.1 (ms 3).endPoint.1-min (ms 3).startPoint.1 (ms 3).endPoint.1≤207/25) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(-a.x,a.y),(h,h*v)⟩ ∧ Escapes ms ⟨(-a.x,a.y),(h,h*v)⟩) := by
  obtain ⟨_,_,_,_,below,_,insideL,insideR,_⟩ := (stable 0 le_rfl pos).1.1
  have sourceLeft : (-a.q)*a.y< -a.x := by
    change a.x<a.q*a.y at insideR
    nlinarith only [insideR]
  have sourceRight : -a.x<(-a.p)*a.y := by
    change a.p*a.y<a.x at insideL
    nlinarith only [insideL]
  apply common_escape_interval_of_fan (source_outside_layout geo sourceLeft sourceRight below) disjoint
  apply ReflectingCornerEscapeFan.unflip_fan
  rw [neg_neg]
  let mirrors := fun i : Fin 4 => ObtuseCornerReduction.flip.mirror (ms (ObtuseApexAllSpans.swap i))
  have flipped : Layout mirrors a.p a.q a.H a.K := by
    simpa only [neg_neg] using ReflectingCornerEscapeFan.flipped_layout geo
  have width (i : Fin 4) :
      max (ObtuseCornerReduction.flip.mirror (ms i)).startPoint.1
          (ObtuseCornerReduction.flip.mirror (ms i)).endPoint.1-
        min (ObtuseCornerReduction.flip.mirror (ms i)).startPoint.1
          (ObtuseCornerReduction.flip.mirror (ms i)).endPoint.1 =
        max (ms i).startPoint.1 (ms i).endPoint.1-min (ms i).startPoint.1 (ms i).endPoint.1 := by
    change max (ObtuseCornerReduction.flip.point (ms i).startPoint).1
        (ObtuseCornerReduction.flip.point (ms i).endPoint).1-
      min (ObtuseCornerReduction.flip.point (ms i).startPoint).1
        (ObtuseCornerReduction.flip.point (ms i).endPoint).1=_
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point,max_neg_neg,min_neg_neg]
    ring
  have narrow : max (mirrors 2).startPoint.1 (mirrors 2).endPoint.1-
      min (mirrors 2).startPoint.1 (mirrors 2).endPoint.1≤11/10 := by
    change max (ObtuseCornerReduction.flip.mirror (ms 2)).startPoint.1
        (ObtuseCornerReduction.flip.mirror (ms 2)).endPoint.1-
      min (ObtuseCornerReduction.flip.mirror (ms 2)).startPoint.1
        (ObtuseCornerReduction.flip.mirror (ms 2)).endPoint.1≤11/10
    rwa [width]
  apply reflected_late_escape_fan a pos stable flipped (ReflectingCornerEscapeFan.flipped_disjoint disjoint) narrow
  rcases short with height | span
  · left
    change max (ObtuseCornerReduction.flip.point (ms 1).startPoint).2
      (ObtuseCornerReduction.flip.point (ms 1).endPoint).2≤11/4
    simpa only [ObtuseCornerReduction.flip_point] using height
  · right
    change max (ObtuseCornerReduction.flip.mirror (ms 3)).startPoint.1
        (ObtuseCornerReduction.flip.mirror (ms 3)).endPoint.1-
      min (ObtuseCornerReduction.flip.mirror (ms 3)).startPoint.1
        (ObtuseCornerReduction.flip.mirror (ms 3)).endPoint.1≤207/25
    rwa [width]

/-- A checked radius for the late-return escape result. The two
tilts, two horizontal levels, and source coordinates may each
vary by less than one millionth in the normalized coordinates. -/
theorem off_center_common_escape_interval_within_one_millionth :
    ∀ p q H K x y : ℝ,
      |p-(-2)|<(1/1000000:ℝ) → |q-21/10|<(1/1000000:ℝ) → |H-2|<(1/1000000:ℝ) → |K-3|<(1/1000000:ℝ) → |x-1/10|<(1/1000000:ℝ) → |y-39/20|<(1/1000000:ℝ) →
      ∀ {ms : Fin 4 → Mirror}, Layout ms p q H K →
      (∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) →
      max (ms 2).startPoint.1 (ms 2).endPoint.1-min (ms 2).startPoint.1 (ms 2).endPoint.1≤11/10 →
      (max (ms 1).startPoint.2 (ms 1).endPoint.2≤11/4 ∨
        max (ms 3).startPoint.1 (ms 3).endPoint.1-min (ms 3).startPoint.1 (ms 3).endPoint.1≤207/25) →
      ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
        EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have pos : 0<lateRadius := by norm_num [lateRadius,lateRadiusRat]
  intro p q H K x y nearP nearQ nearH nearK nearX nearY ms geo disjoint nearWidth short
  let a : LateParameters := ⟨-q,-p,H,K,-x,y,0⟩
  have close : ParametersClose lateCenter lateRadius a := by
    dsimp [ParametersClose,lateCenter,a]
    have radius : lateRadius=(1/1000000:ℝ) := by norm_num [lateRadius,lateRadiusRat]
    rw [radius]
    refine ⟨?_,?_,nearH,nearK,?_,nearY,by norm_num⟩
    · rw [show -q-(-(21/10:ℝ))= -(q-21/10) by ring,abs_neg]
      exact nearQ
    · rw [show -p-2= -(p-(-2)) by ring,abs_neg]
      exact nearP
    · rw [show -x-(-(1/10:ℝ))= -(x-1/10) by ring,abs_neg]
      exact nearX
  have stable (u : ℝ) (start : 0≤u) (finish : u<lateRadius) :
      LateReturnChecks {a with offset := u} ∧ LateReturnBounds {a with offset := u} := by
    rcases close with ⟨nearP,nearQ,nearH,nearK,nearX,nearY,_⟩
    apply late_return_at_radius
    refine ⟨nearP,nearQ,nearH,nearK,nearX,nearY,?_⟩
    simpa [lateCenter,abs_of_nonneg start] using finish
  have layout : Layout ms (-a.q) (-a.p) a.H a.K := by simpa only [a,neg_neg] using geo
  simpa only [a,neg_neg] using late_return_common_interval a pos stable layout disjoint nearWidth short

/-- The certified late return gives an open interval of escape
throughout a height band on the original supporting lines. -/
theorem off_center_common_escape_interval_on_height_band {ms : Fin 4 → Mirror} {y : ℝ}
    (lo : (19/10:ℝ)≤y) (hi : y≤39/20)
    (geo : Layout ms (-2) (21/10) 2 3)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearWidth : max (ms 2).startPoint.1 (ms 2).endPoint.1-
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤11/10)
    (short : max (ms 1).startPoint.2 (ms 1).endPoint.2≤11/4 ∨
      max (ms 3).startPoint.1 (ms 3).endPoint.1-min (ms 3).startPoint.1 (ms 3).endPoint.1≤207/25) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(1/10,y),(h,h*v)⟩ ∧ Escapes ms ⟨(1/10,y),(h,h*v)⟩) := by
  let a := lateHeightParameters y 0
  have pos : 0<lateRadius := by norm_num [lateRadius,lateRadiusRat]
  have stable (u : ℝ) (start : 0≤u) (finish : u<lateRadius) :
      LateReturnChecks {a with offset := u} ∧ LateReturnBounds {a with offset := u} :=
    lateHeightBand_checked lo hi start finish.le
  have layout : Layout ms (-a.q) (-a.p) a.H a.K := by
    simpa only [a,lateHeightParameters,neg_neg] using geo
  simpa only [a,lateHeightParameters,neg_neg] using late_return_common_interval a pos stable layout disjoint nearWidth short

/-- The late-return escape result persists when the four supporting
lines and the source position are perturbed independently. -/
theorem off_center_common_escape_interval_near_supports_and_source :
    ∃ ε>0, ∀ p q H K x y : ℝ,
      |p-(-2)|<ε → |q-21/10|<ε → |H-2|<ε → |K-3|<ε → |x-1/10|<ε → |y-39/20|<ε →
      ∀ {ms : Fin 4 → Mirror}, Layout ms p q H K →
      (∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) →
      max (ms 2).startPoint.1 (ms 2).endPoint.1-min (ms 2).startPoint.1 (ms 2).endPoint.1≤11/10 →
      (max (ms 1).startPoint.2 (ms 1).endPoint.2≤11/4 ∨
        max (ms 3).startPoint.1 (ms 3).endPoint.1-min (ms 3).startPoint.1 (ms 3).endPoint.1≤207/25) →
      ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
        EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  exact ⟨1/1000000,by norm_num,off_center_common_escape_interval_within_one_millionth⟩

/-- A rectangle of source positions on the original supporting lines. -/
theorem off_center_common_escape_interval_near_source :
    ∃ ε>0, ∀ x y : ℝ, |x-1/10|<ε → |y-39/20|<ε → ∀ {ms : Fin 4 → Mirror},
      Layout ms (-2) (21/10) 2 3 →
      (∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) →
      max (ms 2).startPoint.1 (ms 2).endPoint.1-min (ms 2).startPoint.1 (ms 2).endPoint.1≤11/10 →
      (max (ms 1).startPoint.2 (ms 1).endPoint.2≤11/4 ∨
        max (ms 3).startPoint.1 (ms 3).endPoint.1-min (ms 3).startPoint.1 (ms 3).endPoint.1≤207/25) →
      ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
        EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  obtain ⟨ε,pos,family⟩ := off_center_common_escape_interval_near_supports_and_source
  refine ⟨ε,pos,?_⟩
  intro x y nearX nearY ms
  exact family (-2) (21/10) 2 3 x y (by simpa using pos) (by simpa using pos)
    (by simpa using pos) (by simpa using pos) nearX nearY (ms:=ms)

/-- The source-height interval at the original horizontal position. -/
theorem off_center_common_escape_interval_near_source_height :
    ∃ ε>0, ∀ y : ℝ, |y-39/20|<ε → ∀ {ms : Fin 4 → Mirror},
      Layout ms (-2) (21/10) 2 3 →
      (∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) →
      max (ms 2).startPoint.1 (ms 2).endPoint.1-min (ms 2).startPoint.1 (ms 2).endPoint.1≤11/10 →
      (max (ms 1).startPoint.2 (ms 1).endPoint.2≤11/4 ∨
        max (ms 3).startPoint.1 (ms 3).endPoint.1-min (ms 3).startPoint.1 (ms 3).endPoint.1≤207/25) →
      ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
        EscapesWithReflectingTips ms ⟨(1/10,y),(h,h*v)⟩ ∧ Escapes ms ⟨(1/10,y),(h,h*v)⟩) := by
  obtain ⟨ε,pos,region⟩ := off_center_common_escape_interval_near_source
  refine ⟨ε,pos,?_⟩
  intro y nearY ms
  exact region (1/10) y (by simpa using pos) nearY (ms:=ms)

/-- The central-height instance of the source-height interval. -/
theorem off_center_common_escape_interval_by_late_return {ms : Fin 4 → Mirror}
    (geo : Layout ms (-2) (21/10) 2 3)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearWidth : max (ms 2).startPoint.1 (ms 2).endPoint.1-
      min (ms 2).startPoint.1 (ms 2).endPoint.1≤11/10)
    (short : max (ms 1).startPoint.2 (ms 1).endPoint.2≤11/4 ∨
      max (ms 3).startPoint.1 (ms 3).endPoint.1-min (ms 3).startPoint.1 (ms 3).endPoint.1≤207/25) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(1/10,39/20),(h,h*v)⟩ ∧ Escapes ms ⟨(1/10,39/20),(h,h*v)⟩) := by
  obtain ⟨ε,pos,family⟩ := off_center_common_escape_interval_near_source_height
  exact family (39/20) (by simpa using pos) geo disjoint nearWidth short

#print axioms off_center_common_escape_interval_on_height_band
#print axioms off_center_common_escape_interval_within_one_millionth
#print axioms off_center_common_escape_interval_near_supports_and_source
#print axioms off_center_common_escape_interval_near_source
#print axioms off_center_common_escape_interval_near_source_height
#print axioms off_center_common_escape_interval_by_late_return

#print axioms off_center_trap_requires_late_right_contact_and_far_width
#print axioms escape_of_off_center_caps_by_late_return

#print axioms off_center_caps_escape_fan_at_any_upper_width
#print axioms off_center_caps_common_escape_interval_at_any_upper_width

#print axioms off_center_trap_requires_right_tilt_extent_after_far
#print axioms escape_of_off_center_caps_at_any_upper_width

#print axioms trapped_lower_projection_forces_far_outer_edges
#print axioms escape_of_off_center_caps_by_outer_landings

#print axioms escape_of_small_cap_budget_after_far_gap
#print axioms escape_with_short_lower_and_wider_shared_upper
#print axioms trapped_short_lower_requires_far_gap
#print axioms symmetric_branch_minima_separated
#print axioms escape_of_small_separated_cap_budget
#print axioms escape_with_two_asymmetric_return_branches
#print axioms trapped_two_branches_requires_separated_cap_budget
#print axioms escape_of_small_centered_two_branch_budget
#print axioms escape_with_two_centered_return_branches
#print axioms trapped_centered_symmetric_requires_two_branch_budget

end OMA.S_mo_286155.ObtuseSymmetricCapBudget
