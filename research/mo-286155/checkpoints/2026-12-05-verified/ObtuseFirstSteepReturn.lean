import ObtuseCornerWordCells

namespace OMA.S_mo_286155.ObtuseFirstSteepReturn

open MirrorTipConventions MirrorWordUnfold ObtuseReturnBranchDomain ObtuseCornerWordCells
open TrapezoidBase ObtuseRotatingRepeatBound

/-- Cut forms for the two affine inequalities equivalent to the absolute-value
bound on the outgoing vertical speed. -/
private noncomputable def exitForm {n : ℕ} (ms : Fin n → Mirror) (η sign : ℝ)
    (word : List (Fin n)) : AffineForm :=
  let f := incidenceForm ms word (0,-1)
  ⟨f.constant-η, f.slope-sign*η, f.offset⟩

private theorem exit_signs_iff {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {word : List (Fin n)} {u η : ℝ} {a : Ray} (size : 0 ≤ η)
    (path : ClosedFollows ms word ⟨o,(u,-1)⟩ a) :
    (0 < (exitForm ms η 1 word).eval u (o.1+o.2*u) ∧
     0 < (exitForm ms η (-1) word).eval u (o.1+o.2*u)) ↔
    a.direction.2 < -(η*length₁ (u,-1)) := by
  have chart : (⟨o,(u,-1)⟩ : Ray) = downwardRay o.2 u (o.1+o.2*u) := by
    simp [downwardRay]
  have incidence := incidence_form_value (chart ▸ path) (0,-1)
  have eval (sign : ℝ) : (exitForm ms η sign word).eval u (o.1+o.2*u) =
      -a.direction.2-η*(1+sign*u) := by
    change (incidenceForm ms word (0,-1)).eval u (o.1+o.2*u) = dot (0,-1) a.direction at incidence
    simp only [dot, zero_mul, zero_add, neg_one_mul] at incidence
    unfold exitForm AffineForm.eval at *
    dsimp only []
    nlinarith only [incidence]
  rw [eval 1,eval (-1)]
  simp only [length₁, abs_neg, abs_one, one_mul, neg_one_mul]
  rcases le_total 0 u with positive | negative
  · rw [abs_of_nonneg positive]
    constructor
    · exact fun both => by linarith only [both.1]
    · intro down
      have delta := mul_nonneg size positive
      exact ⟨by linarith only [down], by nlinarith only [down,delta]⟩
  · rw [abs_of_nonpos negative]
    constructor
    · exact fun both => by linarith only [both.2]
    · intro down
      have delta := mul_nonpos_of_nonneg_of_nonpos size negative
      exact ⟨by nlinarith only [down,delta], by linarith only [down]⟩

/-- The physical first-contact and signed-arrival tests for a return in the
specified range of reflection counts. Both final speed tests must pass. -/
def eligible {n : ℕ} (ms : Fin n → Mirror) (height : Fin n → Option ℝ)
    (P Q C : Fin n) (p q : ℝ) (o : Point) (depth lowCount highCount : ℕ)
    (η u : ℝ) (word : List (Fin n)) : Prop :=
  lowCount ≤ word.length ∧ word.length ≤ highCount ∧
  (∃ i h, word.getLast? = some i ∧ height i = some h) ∧
  (WordGuard ms o.2 u (o.1+o.2*u) [] word ∧ CornerQualified ms P Q C p q depth word u) ∧
  (0 < (exitForm ms η 1 word).eval u (o.1+o.2*u) ∧
   0 < (exitForm ms η (-1) word).eval u (o.1+o.2*u))

private theorem end_on_mirror {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {i : Fin n} (path : ClosedFollows ms word r a) (last : word.getLast? = some i) :
    a.origin ∈ (ms i).closedSegment := by
  obtain ⟨prior,rfl⟩ := List.getLast?_eq_some_iff.mp last
  clear last
  induction prior generalizing r with
  | nil =>
    cases path with
    | hit first tail =>
      cases tail
      exact first.1.2.1
  | cons _ prior ih =>
    cases path with
    | hit _ tail => exact ih tail

/-- Eligibility is equivalent to an actual reflecting-tip trajectory with
the specified signed arrivals and a steep return to a horizontal segment. -/
theorem eligible_iff_physical {n : ℕ} {ms : Fin n → Mirror} {height : Fin n → Option ℝ}
    {P Q C : Fin n} {p q : ℝ} {o : Point} {depth lowCount highCount : ℕ}
    {η u : ℝ} {word : List (Fin n)} (size : 0 ≤ η)
    (flat : ∀ i h, height i = some h → base (ms i) h) :
    eligible ms height P Q C p q o depth lowCount highCount η u word ↔
      lowCount ≤ word.length ∧ word.length ≤ highCount ∧ CornerQualified ms P Q C p q depth word u ∧
      ∃ a, ClosedFollows ms word ⟨o,(u,-1)⟩ a ∧ a.direction.2 < -(η*length₁ (u,-1)) ∧
        ∃ i, word.getLast? = some i ∧ height i = some a.origin.2 ∧ a.origin ∈ (ms i).closedSegment := by
  have chart : (⟨o,(u,-1)⟩ : Ray) = downwardRay o.2 u (o.1+o.2*u) := by simp [downwardRay]
  rw [eligible,launch_word_guard_iff,←chart]
  constructor
  · rintro ⟨lo,hi,⟨i,h,last,tag⟩,⟨⟨a,path⟩,qualifies⟩,exit⟩
    have contact := end_on_mirror path last
    have level := ObtuseDirectTipAim.level_at_closed_point (flat i h tag) contact
    exact ⟨lo,hi,qualifies,a,path,(exit_signs_iff size path).mp exit,i,last,level.symm ▸ tag,contact⟩
  · rintro ⟨lo,hi,qualifies,a,path,down,i,last,tag,_⟩
    exact ⟨lo,hi,⟨i,a.origin.2,last,tag⟩,⟨⟨a,path⟩,qualifies⟩,(exit_signs_iff size path).mpr down⟩

private def byLength {n : ℕ} (a b : List (Fin n)) : Bool := decide (a.length ≤ b.length)

/-- Select a shortest eligible word at this angle. The first-contact guards
are evaluated at the angle itself, including when it aims through a tip. -/
noncomputable def firstSteepReturn {n : ℕ} (ms : Fin n → Mirror) (height : Fin n → Option ℝ)
    (P Q C : Fin n) (p q : ℝ) (o : Point) (depth lowCount highCount : ℕ) (η u : ℝ) :
    Option (List (Fin n)) := by
  classical
  exact ((words n highCount).mergeSort byLength).find? fun word =>
    decide (eligible ms height P Q C p q o depth lowCount highCount η u word)

theorem first_return_none_iff {n : ℕ} {ms : Fin n → Mirror} {height : Fin n → Option ℝ}
    {P Q C : Fin n} {p q : ℝ} {o : Point} {depth lowCount highCount : ℕ} {η u : ℝ} :
    firstSteepReturn ms height P Q C p q o depth lowCount highCount η u = none ↔
      ∀ word, ¬eligible ms height P Q C p q o depth lowCount highCount η u word := by
  classical
  rw [firstSteepReturn,List.find?_eq_none]
  simp only [List.mem_mergeSort,decide_eq_true_eq]
  exact ⟨fun none word yes => none word (mem_words _ _ yes.2.1) yes, fun absent word _ => absent word⟩

theorem first_return_earliest {n : ℕ} {ms : Fin n → Mirror} {height : Fin n → Option ℝ}
    {P Q C : Fin n} {p q : ℝ} {o : Point} {depth lowCount highCount : ℕ}
    {η u : ℝ} {word : List (Fin n)}
    (found : firstSteepReturn ms height P Q C p q o depth lowCount highCount η u = some word) :
    eligible ms height P Q C p q o depth lowCount highCount η u word ∧
      ∀ earlier, eligible ms height P Q C p q o depth lowCount highCount η u earlier →
        word.length ≤ earlier.length := by
  classical
  rw [firstSteepReturn,List.find?_eq_some_iff_append] at found
  obtain ⟨good,before,after,order,excluded⟩ := found
  refine ⟨of_decide_eq_true good,?_⟩
  intro earlier yes
  have member : earlier ∈ (words n highCount).mergeSort byLength :=
    List.mem_mergeSort.mpr (mem_words highCount earlier yes.2.1)
  rw [order,List.mem_append,List.mem_cons] at member
  rcases member with short | rfl | later
  · have rejected := excluded _ short
    simp [yes] at rejected
  · exact le_rfl
  · have trans (a b c : List (Fin n)) (ab : byLength a b) (bc : byLength b c) : byLength a c := by
      simp only [byLength,decide_eq_true_eq] at ab bc ⊢
      exact ab.trans bc
    have total (a b : List (Fin n)) : byLength a b || byLength b a := by
      simp only [byLength,Bool.or_eq_true,decide_eq_true_eq]
      exact le_total _ _
    have sorted : ((words n highCount).mergeSort byLength).Pairwise (fun a b => a.length ≤ b.length) := by
      simpa only [byLength,decide_eq_true_eq] using List.pairwise_mergeSort trans total (words n highCount)
    rw [order] at sorted
    exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 earlier later

/-- Within one selected return word, the launch-angle width is controlled by
the width of the final mirror and the total number of preceding flights. -/
theorem first_return_width_bound {n : ℕ} {ms : Fin n → Mirror} {height : Fin n → Option ℝ}
    {P Q C : Fin n} {p q : ℝ} {o : Point} {depth lowCount highCount : ℕ}
    {η u v δ M : ℝ} {word : List (Fin n)} {i : Fin n}
    (size : 0 ≤ η) (flat : ∀ i h, height i = some h → base (ms i) h)
    (gap : ∀ i j, i ≠ j → ∀ a ∈ (ms i).closedSegment, ∀ b ∈ (ms j).closedSegment,
      δ ≤ MirrorSeparation.distance a b)
    (last : word.getLast? = some i) (uBound : |u| ≤ M) (vBound : |v| ≤ M)
    (first : firstSteepReturn ms height P Q C p q o depth lowCount highCount η u = some word)
    (second : firstSteepReturn ms height P Q C p q o depth lowCount highCount η v = some word) :
    ((word.length : ℝ)-1)*δ*|u-v| ≤ 2*(1+M)^2*|(ms i).endPoint.1-(ms i).startPoint.1| := by
  obtain ⟨_,_,_,a,pathA,_,j,lastA,tagA,onA⟩ :=
    (eligible_iff_physical size flat).mp (first_return_earliest first).1
  obtain ⟨_,_,_,b,pathB,_,k,lastB,tagB,onB⟩ :=
    (eligible_iff_physical size flat).mp (first_return_earliest second).1
  have jEq := Option.some.inj (lastA.symm.trans last)
  have kEq := Option.some.inj (lastB.symm.trans last)
  subst j k
  have level := Option.some.inj (tagA.symm.trans tagB)
  have nonempty : word ≠ [] := by
    intro empty
    simp [empty] at last
  have onA' : (a.origin.1,a.origin.2) ∈ (ms i).closedSegment := by simpa only [Prod.eta] using onA
  have onB' : (b.origin.1,b.origin.2) ∈ (ms i).closedSegment := by simpa only [Prod.eta] using onB
  have boundA := (ObtuseCornerReduction.horizontal_closed (flat i _ tagA) _).mp onA'
  have boundB := (ObtuseCornerReduction.horizontal_closed (flat i _ tagB) _).mp onB'
  have span : |b.origin.1-a.origin.1| ≤ |(ms i).endPoint.1-(ms i).startPoint.1| := by
    rcases le_total (ms i).startPoint.1 (ms i).endPoint.1 with east | west
    · rw [min_eq_left east,max_eq_right east] at boundA boundB
      rw [abs_of_nonneg (sub_nonneg.mpr east)]
      exact abs_le.mpr ⟨by linarith only [boundA.2,boundB.1],by linarith only [boundA.1,boundB.2]⟩
    · rw [min_eq_right west,max_eq_left west] at boundA boundB
      rw [abs_of_nonpos (sub_nonpos.mpr west)]
      exact abs_le.mpr ⟨by linarith only [boundA.2,boundB.1],by linarith only [boundA.1,boundB.2]⟩
  exact (ObtuseCapLandingSpread.horizontal_landing_window_bound gap nonempty pathA pathB level uBound vBound).trans
    (mul_le_mul_of_nonneg_left span (by positivity))

/-- The fixed-source cut forms for the entire first-return search, including
the terminal velocity inequalities omitted from the landing-only search. -/
noncomputable def firstReturnForms {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (p q η : ℝ) (highCount : ℕ) : List AffineForm :=
  boundedCornerForms ms o.2 p q highCount ++
    (words n highCount).flatMap fun word => [exitForm ms η 1 word,exitForm ms η (-1) word]

/-- The two terminal vertical-speed forms for a return word. -/
noncomputable def returnSpeedForms {n : ℕ} (ms : Fin n → Mirror) (η : ℝ)
    (word : List (Fin n)) : List AffineForm :=
  [exitForm ms η 1 word,exitForm ms η (-1) word]

/-- Only the forms along this return word are needed for its eligibility. -/
noncomputable def returnWordForms {n : ℕ} (ms : Fin n → Mirror) (o : Point) (p q η : ℝ)
    (word : List (Fin n)) : List AffineForm :=
  localCornerForms ms o.2 p q word ++ returnSpeedForms ms η word

theorem eligible_constant_on_word_cells {n : ℕ} {ms : Fin n → Mirror}
    {height : Fin n → Option ℝ} {P Q C : Fin n} {p q η u v : ℝ} {o : Point}
    {depth lowCount highCount : ℕ} {word : List (Fin n)}
    (signs : SameSigns (returnWordForms ms o p q η word) u (o.1+o.2*u) v (o.1+o.2*v)) :
    eligible ms height P Q C p q o depth lowCount highCount η u word ↔
      eligible ms height P Q C p q o depth lowCount highCount η v word := by
  have body := qualified_word_constant_on_local_cells (P := P) (Q := Q) (C := C) (depth := depth) ms word
    (fun f member => signs f (List.mem_append_left _ member))
  have positive := (signs (exitForm ms η 1 word) (List.mem_append_right _ (by simp [returnSpeedForms]))).1
  have negative := (signs (exitForm ms η (-1) word) (List.mem_append_right _ (by simp [returnSpeedForms]))).1
  simp only [eligible,body,positive,negative]

theorem first_return_constant_on_sign_cells {n : ℕ} {ms : Fin n → Mirror}
    {height : Fin n → Option ℝ} {P Q C : Fin n} {p q η u v : ℝ} {o : Point}
    {depth lowCount highCount : ℕ}
    (signs : SameSigns (firstReturnForms ms o p q η highCount) u (o.1+o.2*u) v (o.1+o.2*v)) :
    firstSteepReturn ms height P Q C p q o depth lowCount highCount η u =
      firstSteepReturn ms height P Q C p q o depth lowCount highCount η v := by
  classical
  have agree (word : List (Fin n)) :
      eligible ms height P Q C p q o depth lowCount highCount η u word ↔
        eligible ms height P Q C p q o depth lowCount highCount η v word := by
    by_cases size : word.length ≤ highCount
    · have guard := qualified_words_constant_on_corner_cells (P := P) (Q := Q) (C := C) (depth := depth) ms
        (fun form member => signs form (List.mem_append_left _ member)) word size
      have terminal (f : AffineForm) (listed : f ∈ [exitForm ms η 1 word,exitForm ms η (-1) word]) :=
        (signs f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨word,mem_words _ _ size,listed⟩))).1
      simp only [eligible,guard,terminal _ (by simp : exitForm ms η 1 word ∈ _),
        terminal _ (by simp : exitForm ms η (-1) word ∈ _)]
    · simp [eligible,size]
  have decisions : (fun word => decide (eligible ms height P Q C p q o depth lowCount highCount η u word)) =
      (fun word => decide (eligible ms height P Q C p q o depth lowCount highCount η v word)) := by
    funext word
    by_cases good : eligible ms height P Q C p q o depth lowCount highCount η u word
    · simp only [decide_eq_true good, decide_eq_true ((agree word).mp good)]
    · simp only [decide_eq_false good, decide_eq_false (fun yes => good ((agree word).mpr yes))]
  unfold firstSteepReturn
  rw [decisions]

/-- One search result serves every launch in an open interval between the
cuts. At a cut the result is evaluated separately using the same guards. -/
theorem first_return_constant_between_cuts {n : ℕ} {ms : Fin n → Mirror}
    {height : Fin n → Option ℝ} {P Q C : Fin n} {p q η u v lo hi : ℝ} {o : Point}
    {depth lowCount highCount : ℕ}
    (cutFree : ∀ r ∈ fixedSourceCornerCuts o (firstReturnForms ms o p q η highCount),
      r ≤ lo ∨ hi ≤ r)
    (insideU : u ∈ Set.Ioo lo hi) (insideV : v ∈ Set.Ioo lo hi) :
    firstSteepReturn ms height P Q C p q o depth lowCount highCount η u =
      firstSteepReturn ms height P Q C p q o depth lowCount highCount η v := by
  rcases le_total u v with order | order
  · exact first_return_constant_on_sign_cells (fixed_source_signs_between o _ order
      (fun r member => (cutFree r member).imp (fun low => low.trans_lt insideU.1)
        (fun high => insideV.2.trans_le high)))
  · symm
    exact first_return_constant_on_sign_cells (fixed_source_signs_between o _ order
      (fun r member => (cutFree r member).imp (fun low => low.trans_lt insideV.1)
        (fun high => insideU.2.trans_le high)))

/-- If two probes in one cut-free interval are wider apart than any eligible
return word allows, the interval has no eligible return. -/
theorem first_return_empty_between_wide_probes {n : ℕ} {ms : Fin n → Mirror}
    {height : Fin n → Option ℝ} {P Q C : Fin n} {p q η u v lo hi δ M : ℝ} {o : Point}
    {depth lowCount highCount : ℕ} (size : 0 ≤ η)
    (flat : ∀ i h, height i = some h → base (ms i) h)
    (gap : ∀ i j, i ≠ j → ∀ a ∈ (ms i).closedSegment, ∀ b ∈ (ms j).closedSegment,
      δ ≤ MirrorSeparation.distance a b)
    (cutFree : ∀ r ∈ fixedSourceCornerCuts o (firstReturnForms ms o p q η highCount),
      r ≤ lo ∨ hi ≤ r)
    (insideU : u ∈ Set.Ioo lo hi) (insideV : v ∈ Set.Ioo lo hi) (uBound : |u| ≤ M) (vBound : |v| ≤ M)
    (wide : ∀ (word : List (Fin n)) i h, lowCount ≤ word.length → word.length ≤ highCount →
      word.getLast? = some i → height i = some h →
      2*(1+M)^2*|(ms i).endPoint.1-(ms i).startPoint.1| < ((word.length : ℝ)-1)*δ*|u-v|) :
    ∀ w ∈ Set.Ioo lo hi, firstSteepReturn ms height P Q C p q o depth lowCount highCount η w = none := by
  intro w insideW
  rw [first_return_constant_between_cuts cutFree insideW insideU]
  cases found : firstSteepReturn ms height P Q C p q o depth lowCount highCount η u with
  | none => rfl
  | some word =>
    have other : firstSteepReturn ms height P Q C p q o depth lowCount highCount η v = some word :=
      (first_return_constant_between_cuts cutFree insideV insideU).trans found
    obtain ⟨lower,upper,⟨i,h,last,tag⟩,_⟩ := (first_return_earliest found).1
    exact ((wide word i h lower upper last tag).not_ge
      (first_return_width_bound size flat gap last uBound vBound found other)).elim

/-- A nonescaping downward launch has an eligible return in the bounded
search. An empty search at any angle therefore certifies a physical escape. -/
theorem escape_of_empty_first_return {n : ℕ} (ms : Fin n → Mirror) (height : Fin n → Option ℝ)
    {P Q C D : Fin n} {p q H K : ℝ} (ordered : p < q) (levels : H < K) (upper : 0 < K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i = P ∨ i = Q ∨ i = C ∨ i = D)
    (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0 ≤ h ∧ h ≤ K
      | none => ∃ p, side (ms i) p 0)
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ B A : ℕ, ∃ η > 0, ∀ (o : Point) (depth : ℕ) (u : ℝ),
      firstSteepReturn ms height P Q C p q o depth (depth+B+2) (depth+B+A+1) η u = none →
      EscapesWithReflectingTips ms ⟨o,(u,-1)⟩ := by
  obtain ⟨B,A,η,positive,returning⟩ := trapped_has_pruned_steep_contact ms height ordered levels upper
    left right near far complete shape disjoint
  have flat (i : Fin n) (h : ℝ) (tag : height i = some h) : base (ms i) h := by
    have profile := shape i
    rw [tag] at profile
    exact profile.1
  refine ⟨B,A,η,positive,?_⟩
  intro o depth u none
  by_contra trapped
  obtain ⟨word,a,lo,hi,path,qualifies,landing,down⟩ := returning o depth u trapped
  exact (first_return_none_iff.mp none) word
    ((eligible_iff_physical positive.le flat).mpr ⟨lo,hi,qualifies,a,path,down,landing⟩)

#print axioms eligible_iff_physical
#print axioms first_return_earliest
#print axioms first_return_width_bound
#print axioms first_return_constant_on_sign_cells
#print axioms first_return_constant_between_cuts
#print axioms first_return_empty_between_wide_probes
#print axioms escape_of_empty_first_return

end OMA.S_mo_286155.ObtuseFirstSteepReturn
