import ObtuseCapLandingSpread

namespace OMA.S_mo_286155.ObtuseCornerWordCells

open MirrorTipConventions MirrorWordUnfold ObtuseReturnBranchDomain
open ObtuseUpwardCapFrequency TrapezoidBase ObtuseWedgePhase ObtuseRotatingRepeatBound

private theorem reverse_word_velocity {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {a b : Ray} (path : ClosedFollows ms word a b) :
    (wordLinear (word.reverse.map ms)).apply a.direction=b.direction := by
  induction path with
  | nil => simp [wordLinear,identity,Orthogonal.apply]
  | @hit i t word a b first tail ih =>
    rw [List.reverse_cons,List.map_append,word_apply_append]
    have single : (wordLinear ([i].map ms)).apply a.direction=reflected (ms i) a.direction := by
      simp only [List.map_cons,List.map_nil,wordLinear,comp_apply]
      rw [show identity.apply a.direction=a.direction by simp [identity,Orthogonal.apply],mirror_apply]
    rw [single]
    exact ih

/-- A test of the velocity after the prefix, dotted with the given
normal. Its angular-moment coefficient is zero. -/
noncomputable def incidenceForm {n : ℕ} (ms : Fin n → Mirror)
    (prior : List (Fin n)) (normal : Point) : AffineForm :=
  let A := wordLinear (prior.reverse.map ms)
  ⟨normal.1*A.sign*A.b-normal.2*A.sign*A.a,normal.1*A.a+normal.2*A.b,0⟩

theorem incidence_form_value {n : ℕ} {ms : Fin n → Mirror} {prior : List (Fin n)}
    {H u J : ℝ} {b : Ray} (path : ClosedFollows ms prior (downwardRay H u J) b)
    (normal : Point) : (incidenceForm ms prior normal).eval u J=dot normal b.direction := by
  rw [←reverse_word_velocity path]
  dsimp [incidenceForm,AffineForm.eval,downwardRay,Orthogonal.apply,dot]
  ring

/-- The word contains the indicated mirror arrival after `depth`, with
the incoming velocity strictly positive in the specified normal. -/
def HasArrival {n : ℕ} (ms : Fin n → Mirror) (target : Fin n) (normal : Point)
    (depth : ℕ) (word : List (Fin n)) (u : ℝ) : Prop :=
  ∃ prior tail, word=prior++target::tail ∧ depth<prior.length ∧
    0<(incidenceForm ms prior normal).eval u 0

def CornerQualified {n : ℕ} (ms : Fin n → Mirror) (P Q C : Fin n) (p q : ℝ)
    (depth : ℕ) (word : List (Fin n)) (u : ℝ) : Prop :=
  HasArrival ms C (0,-1) depth word u ∨
    (HasArrival ms P (-1,p) depth word u ∧ HasArrival ms Q (1,-q) depth word u)

private theorem arrival_of_indexed_word {n : ℕ} {ms : Fin n → Mirror}
    {r : ℕ → Ray} {i : ℕ → Fin n} {t : ℕ → ℝ}
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    {H u J : ℝ} (initial : r 0=downwardRay H u J) {depth j count : ℕ}
    (after : depth<j) (within : j<count) {k : Fin n} (contact : i j=k)
    {normal : Point} (incidence : 0<dot normal (r j).direction) :
    HasArrival ms k normal depth ((List.range' 0 count).map i) u := by
  let prior := (List.range' 0 j).map i
  let tail := (List.range' (j+1) (count-j-1)).map i
  have split : (List.range' 0 count).map i=prior++k::tail := by
    have indices : List.range' 0 count=List.range' 0 j++List.range' j (count-j) := by
      have joined := List.range'_append_1 (s:=0) (m:=j) (n:=count-j)
      rw [Nat.zero_add,show j+(count-j)=count by omega] at joined
      exact joined.symm
    rw [indices,List.map_append,show count-j=(count-j-1)+1 by omega,List.range'_succ,List.map_cons,contact]
  have path := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps 0 j
  rw [Nat.zero_add,initial] at path
  have atLaunch := incidence_form_value path normal
  have same : (incidenceForm ms prior normal).eval u 0=
      (incidenceForm ms prior normal).eval u J := by simp [incidenceForm,AffineForm.eval]
  refine ⟨prior,tail,split,by simpa [prior] using after,?_⟩
  rwa [same,atLaunch]

private theorem corner_qualified_of_shorter_block {n : ℕ} {ms : Fin n → Mirror}
    {r : ℕ → Ray} {i : ℕ → Fin n} {t : ℕ → ℝ}
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    {L u J : ℝ} (initial : r 0=downwardRay L u J) {P Q C : Fin n} {p q : ℝ} {depth stop count : ℕ}
    (earlier : stop<count)
    (pattern : (∃ j, depth<j ∧ j≤stop ∧ i j=C ∧ (r j).direction.2<0) ∨
      ((∃ j, depth<j ∧ j≤stop ∧ i j=P ∧ sideValue p (r j).direction<0) ∧
       (∃ j, depth<j ∧ j≤stop ∧ i j=Q ∧ 0<sideValue q (r j).direction))) :
    CornerQualified ms P Q C p q depth ((List.range' 0 count).map i) u := by
  rcases pattern with ⟨j,after,within,atC,down⟩ | ⟨⟨j,afterJ,withinJ,atP,inwardP⟩,⟨k,afterK,withinK,atQ,inwardQ⟩⟩
  · exact .inl (arrival_of_indexed_word steps initial after (within.trans_lt earlier) atC
      (by simp [dot]; linarith only [down]))
  · refine .inr ⟨arrival_of_indexed_word steps initial afterJ (withinJ.trans_lt earlier) atP ?_,
      arrival_of_indexed_word steps initial afterK (withinK.trans_lt earlier) atQ ?_⟩
    · dsimp [dot,sideValue] at inwardP ⊢
      linarith only [inwardP]
    · dsimp [dot,sideValue] at inwardQ ⊢
      linarith only [inwardQ]

/-- A trapped downward launch has a physical word of the prescribed
depth with one of the necessary signed arrival patterns in its late
block. The same depth bound works across the whole launch chart. -/
theorem trapped_has_bounded_corner_word {n : ℕ} (ms : Fin n → Mirror) {P Q C D : Fin n}
    {p q H K : ℝ} (ordered : p<q) (levels : H<K) (upper : 0<K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ B : ℕ, ∀ depth : ℕ, ∀ L u J : ℝ, ¬EscapesWithReflectingTips ms (downwardRay L u J) →
      ∃ word, word.length=depth+B+1 ∧ WordGuard ms L u J [] word ∧
        CornerQualified ms P Q C p q depth word u := by
  obtain ⟨B,pressure⟩ := uniform_inward_tilts_or_downward_lower ms ordered levels upper
    left right near far complete disjoint
  refine ⟨B,?_⟩
  intro depth L u J trapped
  have moving : (downwardRay L u J).direction≠(0,0) := by
    intro zero
    have y := congrArg Prod.snd zero
    norm_num [downwardRay] at y
  obtain ⟨r,i,t,initial,steps⟩ := ObtuseReflectingSwitchDepth.closed_infinite_path moving trapped
  let count := depth+B+1
  let word := (List.range' 0 count).map i
  have physical := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps 0 count
  rw [Nat.zero_add,initial] at physical
  refine ⟨word,by simp [word,count],(launch_word_guard_iff ms L u J word).mpr ⟨_,physical⟩,?_⟩
  exact corner_qualified_of_shorter_block steps initial (Nat.lt_succ_self (depth+B))
    (pressure r i t (by rwa [initial]) steps depth)

/-- The first-contact guards and all three arrival signs at every
bounded prefix define one finite partition of the launch chart. -/
noncomputable def boundedCornerForms {n : ℕ} (ms : Fin n → Mirror) (L p q : ℝ) (count : ℕ) :
    List AffineForm := boundedWordForms ms L count ++
      (words n count).flatMap fun prior =>
        [(0,-1),(-1,p),(1,-q)].map (incidenceForm ms prior)

theorem qualified_words_constant_on_corner_cells {n : ℕ} (ms : Fin n → Mirror) {P Q C : Fin n}
    {L p q u J v M : ℝ} {depth count : ℕ}
    (signs : SameSigns (boundedCornerForms ms L p q count) u J v M)
    (word : List (Fin n)) (size : word.length≤count) :
    (WordGuard ms L u J [] word ∧ CornerQualified ms P Q C p q depth word u) ↔
      (WordGuard ms L v M [] word ∧ CornerQualified ms P Q C p q depth word v) := by
  have physicalSigns : SameSigns (boundedWordForms ms L count) u J v M := by
    intro f member
    exact signs f (List.mem_append_left _ member)
  have physical := bounded_words_constant_on_sign_cells ms physicalSigns word size
  rw [←launch_word_guard_iff,←launch_word_guard_iff] at physical
  have sameArrival (k : Fin n) (normal : Point)
      (normalIn : normal∈[(0,-1),(-1,p),(1,-q)]) :
      HasArrival ms k normal depth word u ↔ HasArrival ms k normal depth word v := by
    unfold HasArrival
    apply exists_congr
    intro prior
    apply exists_congr
    intro tail
    apply and_congr_right
    intro split
    have fits : prior.length≤count := by
      rw [split,List.length_append,List.length_cons] at size
      omega
    have member : incidenceForm ms prior normal∈boundedCornerForms ms L p q count := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨prior,mem_words count prior fits,List.mem_map_of_mem normalIn⟩
    refine and_congr_right (fun _ => ?_)
    simpa [incidenceForm,AffineForm.eval] using (signs _ member).1
  exact and_congr physical (or_congr (sameArrival C (0,-1) (by simp))
    (and_congr (sameArrival P (-1,p) (by simp)) (sameArrival Q (1,-q) (by simp))))

/-- If a representative has no physical word with the required arrival
pattern, its entire corner sign cell consists of escaping launches. -/
theorem escape_on_corner_cell_of_no_qualified_word {n : ℕ} (ms : Fin n → Mirror) {P Q C D : Fin n}
    {p q H K : ℝ} (ordered : p<q) (levels : H<K) (upper : 0<K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ B : ℕ, ∀ depth : ℕ, ∀ L u J v M : ℝ,
      SameSigns (boundedCornerForms ms L p q (depth+B+1)) u J v M →
      (∀ word : List (Fin n), word.length=depth+B+1 →
        ¬(WordGuard ms L u J [] word ∧ CornerQualified ms P Q C p q depth word u)) →
      EscapesWithReflectingTips ms (downwardRay L v M) := by
  obtain ⟨B,bounds⟩ := trapped_has_bounded_corner_word ms ordered levels upper left right near far
    complete disjoint
  refine ⟨B,?_⟩
  intro depth L u J v M signs excluded
  by_contra trapped
  obtain ⟨word,size,physical,corner⟩ := bounds depth L v M trapped
  exact excluded word size ((qualified_words_constant_on_corner_cells ms signs word size.le).mpr
    ⟨physical,corner⟩)

private noncomputable def onSource (o : Point) (f : AffineForm) : MirrorSlopeCells.Affine :=
  ⟨f.constant+f.offset*o.1,f.slope+f.offset*o.2⟩

private theorem on_source_value (o : Point) (f : AffineForm) (u : ℝ) :
    (onSource o f).eval u=f.eval u (o.1+o.2*u) := by
  dsimp [onSource,MirrorSlopeCells.Affine.eval,AffineForm.eval]
  ring

/-- The finite list of angle cuts for a source held fixed in space. -/
noncomputable def fixedSourceCornerCuts (o : Point) (forms : List AffineForm) : List ℝ :=
  forms.flatMap fun f => (onSource o f).cuts

theorem fixed_source_signs_between (o : Point) (forms : List AffineForm) {u v : ℝ} (order : u≤v)
    (avoids : ∀ cut∈fixedSourceCornerCuts o forms, cut<u ∨ v<cut) :
    SameSigns forms u (o.1+o.2*u) v (o.1+o.2*v) := by
  intro f member
  have value := MirrorSlopeCells.sign_between (onSource o f) u v
    (fun cut listed => avoids cut (List.mem_flatMap.mpr ⟨f,member,listed⟩)) order
  rw [on_source_value,on_source_value] at value
  exact ⟨value.2,value.1⟩

/-- One regular representative whose qualified words are all excluded
certifies an open interval of escaping directions at the same source. -/
theorem open_escape_interval_of_no_qualified_word {n : ℕ} (ms : Fin n → Mirror) {P Q C D : Fin n}
    {p q H K : ℝ} (ordered : p<q) (levels : H<K) (upper : 0<K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ B : ℕ, ∀ (depth : ℕ) (o : Point) (u : ℝ),
      u∉fixedSourceCornerCuts o (boundedCornerForms ms o.2 p q (depth+B+1)) →
      (∀ word : List (Fin n), word.length=depth+B+1 →
        ¬(WordGuard ms o.2 u (o.1+o.2*u) [] word ∧ CornerQualified ms P Q C p q depth word u)) →
      ∃ ε>0, ∀ v, |v-u|<ε → EscapesWithReflectingTips ms ⟨o,(v,-1)⟩ := by
  obtain ⟨B,certifies⟩ := escape_on_corner_cell_of_no_qualified_word ms ordered levels upper
    left right near far complete disjoint
  refine ⟨B,?_⟩
  intro depth o u regular excluded
  let forms := boundedCornerForms ms o.2 p q (depth+B+1)
  let cuts := fixedSourceCornerCuts o forms
  obtain ⟨ε,positive,clear⟩ := MirrorSlopeCells.cut_clearance cuts u regular
  refine ⟨ε,positive,?_⟩
  intro v close
  have signs : SameSigns forms u (o.1+o.2*u) v (o.1+o.2*v) := by
    rcases le_total u v with forward | back
    · apply fixed_source_signs_between o forms forward
      intro cut listed
      by_contra! between
      have margin := clear cut listed
      rw [abs_of_nonpos (sub_nonpos.mpr between.1)] at margin
      rw [abs_of_nonneg (sub_nonneg.mpr forward)] at close
      linarith only [margin,close,between.2]
    · have reverse : SameSigns forms v (o.1+o.2*v) u (o.1+o.2*u) := by
        apply fixed_source_signs_between o forms back
        intro cut listed
        by_contra! between
        have margin := clear cut listed
        rw [abs_of_nonneg (sub_nonneg.mpr between.2)] at margin
        rw [abs_of_nonpos (sub_nonpos.mpr back)] at close
        linarith only [margin,close,between.1]
      intro f listed
      exact ⟨(reverse f listed).1.symm,(reverse f listed).2.symm⟩
  have escape := certifies depth o.2 u (o.1+o.2*u) v (o.1+o.2*v) signs excluded
  simpa [downwardRay] using escape

/-- In the angular-width certificate it suffices to cover steep returns
whose preceding block satisfies the signed corner-arrival requirement. -/
theorem escape_from_pruned_steep_landing_cover {n : ℕ} (ms : Fin n → Mirror)
    (height : Fin n → Option ℝ) {P Q C D : Fin n} {p q H K : ℝ}
    (ordered : p<q) (levels : H<K) (upper : 0<K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ B A : ℕ, ∃ η>0, ∃ δ>0, ∀ (o : Point) (depth : ℕ) {lo hi M : ℝ}, lo<hi →
      (∀ u, lo<u → u<hi → |u|≤M) → ∀ windows : List (ObtuseCapLandingSpread.LandingWindow n),
      (∀ g∈windows, 2≤g.word.length ∧ g.low≤g.high) →
      (windows.map (fun g => g.slopeWidth δ M)).sum<hi-lo →
      (∀ u, lo<u → u<hi → ∀ (word : List (Fin n)) (a : Ray),
        depth+B+2≤word.length → word.length≤depth+B+A+1 →
        ClosedFollows ms word ⟨o,(u,-1)⟩ a → CornerQualified ms P Q C p q depth word u →
        (∃ i, height i=some a.origin.2) → a.direction.2 < -(η*length₁ (u,-1)) →
        ∃ g∈windows, g.Reached ms o u) →
      ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(u,-1)⟩ := by
  have different := ObtuseFourReturns.distinct_layout ms P Q C D p q H K levels ordered
    complete left right near far
  obtain ⟨B,pressure⟩ := uniform_inward_tilts_or_downward_lower ms ordered levels upper
    left right near far complete disjoint
  obtain ⟨η,positive,A,steep⟩ := uniform_steep_upward_caps ms height upper shape different disjoint
  obtain ⟨δ,gapPos,gap⟩ := MirrorSeparation.finite ms different disjoint
  refine ⟨B,A,η,positive,δ,gapPos,?_⟩
  intro o depth lo hi M width slopeBound windows valid small certificate
  apply ObtuseCapLandingSpread.escape_of_small_landing_window_cover ms o width gapPos gap
    slopeBound windows valid small
  intro u loU hiU trapped
  have moving : (⟨o,(u,-1)⟩ : Ray).direction≠(0,0) := by
    intro zero
    have y := congrArg Prod.snd zero
    norm_num at y
  obtain ⟨r,i,t,initial,steps⟩ := ObtuseReflectingSwitchDepth.closed_infinite_path moving trapped
  have motion : (r 0).direction≠(0,0) := by rwa [initial]
  obtain ⟨j,after,within,cap,up⟩ := steep r i t motion steps (depth+B)
  let word := (List.range' 0 (j+1)).map i
  have size : word.length=j+1 := by simp [word]
  have path := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps 0 (j+1)
  rw [Nat.zero_add,initial] at path
  have inChart : r 0=downwardRay o.2 u (o.1+o.2*u) := by simp [initial,downwardRay]
  have qualifies : CornerQualified ms P Q C p q depth word u :=
    corner_qualified_of_shorter_block steps inChart (after.trans (Nat.lt_succ_self j))
      (pressure r i t motion steps depth)
  have landing : (∃ k, height k=some (r (j+1)).origin.2) ∧
      (r (j+1)).direction.2 < -(η*length₁ (u,-1)) := by
    cases tag : height (i j) with
    | none => simp [tag] at cap
    | some h =>
      have profile := shape (i j)
      rw [tag] at profile
      have level : (r (j+1)).origin.2=h := by
        rw [(steps j).2]
        exact ObtuseDirectTipAim.level_at_closed_point profile.1 (steps j).1.1.2.1
      refine ⟨⟨i j,level.symm ▸ tag⟩,?_⟩
      have turn := reflected_base profile.1 (r j).direction.1 (r j).direction.2
      rw [Prod.eta] at turn
      rw [initial] at up
      rw [(steps j).2]
      change (reflected (ms (i j)) (r j).direction).2 < _
      rw [turn]
      exact neg_lt_neg up
  exact certificate u loU hiU word (r (j+1)) (by rw [size]; omega) (by rw [size]; omega)
    path qualifies landing.1 landing.2

#print axioms incidence_form_value
#print axioms trapped_has_bounded_corner_word
#print axioms qualified_words_constant_on_corner_cells
#print axioms escape_on_corner_cell_of_no_qualified_word
#print axioms open_escape_interval_of_no_qualified_word
#print axioms escape_from_pruned_steep_landing_cover

end OMA.S_mo_286155.ObtuseCornerWordCells
