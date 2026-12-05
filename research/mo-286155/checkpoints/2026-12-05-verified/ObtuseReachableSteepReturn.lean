import ObtuseFirstSteepReturn

namespace OMA.S_mo_286155.ObtuseReachableSteepReturn

open MirrorTipConventions MirrorWordUnfold ObtuseReturnBranchDomain
open ObtuseReflectingEndpointNeighborhood ObtuseCornerWordCells ObtuseFirstSteepReturn
open TrapezoidBase MirrorSlopePaths

private noncomputable def nextIndex {n : ℕ} (ms : Fin n → Mirror) (H u J : ℝ)
    (prior : List (Fin n)) : Option (Fin n) := by
  classical
  exact (List.finRange n).find? fun i => decide (FirstGuard (copy ms prior) H u J prior.getLast? i)

private theorem next_index_of_guard {n : ℕ} {ms : Fin n → Mirror} {H u J : ℝ}
    {prior : List (Fin n)} {r : Ray} {i : Fin n}
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClosedFollows ms prior (downwardRay H u J) r)
    (guard : FirstGuard (copy ms prior) H u J prior.getLast? i) : nextIndex ms H u J prior = some i := by
  classical
  cases found : nextIndex ms H u J prior with
  | none =>
    unfold nextIndex at found
    exact ((List.find?_eq_none.mp found) i (List.mem_finRange i) (decide_eq_true guard)).elim
  | some j =>
    unfold nextIndex at found
    have selected := List.find?_some found
    have other : FirstGuard (copy ms prior) H u J prior.getLast? j := of_decide_eq_true selected
    obtain ⟨_,state⟩ := exists_closed_checkpoint path
    obtain ⟨s,first⟩ := (first_guard_iff state).mp guard
    obtain ⟨t,second⟩ := (first_guard_iff state).mp other
    have sameTime : s = t := le_antisymm
      (le_of_not_gt (fun later => first.2 j t later second.1))
      (le_of_not_gt (fun later => second.2 i s later first.1))
    subst t
    have sameIndex : j = i := by
      by_contra distinct
      exact Set.disjoint_left.mp (disjoint j i distinct) second.1.2.1 first.1.2.1
    rw [sameIndex]

private noncomputable def traceSuffix {n : ℕ} (ms : Fin n → Mirror) (H u J : ℝ) :
    ℕ → List (Fin n) → List (Fin n)
  | 0, _ => []
  | fuel+1, prior =>
    match nextIndex ms H u J prior with
    | none => []
    | some i => i :: traceSuffix ms H u J fuel (prior++[i])

/-- Trace up to the supplied number of physical first contacts. -/
noncomputable def contactTrace {n : ℕ} (ms : Fin n → Mirror) (o : Point) (u : ℝ)
    (fuel : ℕ) : List (Fin n) := traceSuffix ms o.2 u (o.1+o.2*u) fuel []

private theorem trace_length_le {n : ℕ} (ms : Fin n → Mirror) (H u J : ℝ) (fuel : ℕ)
    (prior : List (Fin n)) : (traceSuffix ms H u J fuel prior).length ≤ fuel := by
  induction fuel generalizing prior with
  | zero => simp [traceSuffix]
  | succ fuel ih =>
    rw [traceSuffix]
    split
    · simp
    · simpa only [List.length_cons,Nat.succ_le_succ_iff] using ih _

private theorem trace_sound {n : ℕ} (ms : Fin n → Mirror) (H u J : ℝ)
    (fuel : ℕ) (prior : List (Fin n)) :
    let trace := traceSuffix ms H u J fuel prior
    WordGuard ms H u J prior trace ∧ (trace.length < fuel →
      ∀ i, ¬FirstGuard (copy ms (prior++trace)) H u J (prior++trace).getLast? i) := by
  classical
  induction fuel generalizing prior with
  | zero => simp [traceSuffix,WordGuard]
  | succ fuel ih =>
    dsimp only
    rw [traceSuffix]
    cases found : nextIndex ms H u J prior with
    | none =>
      unfold nextIndex at found
      refine ⟨trivial,fun _ i unavailable => ?_⟩
      exact (List.find?_eq_none.mp found) i (List.mem_finRange i)
        (decide_eq_true (by simpa only [List.append_nil] using unavailable))
    | some i =>
      unfold nextIndex at found
      have chosen := List.find?_some found
      obtain ⟨tailGuard,clear⟩ := ih (prior++[i])
      refine ⟨⟨of_decide_eq_true chosen,tailGuard⟩,fun short => ?_⟩
      have shortTail : (traceSuffix ms H u J fuel (prior++[i])).length < fuel := by
        simpa only [List.length_cons,Nat.succ_lt_succ_iff] using short
      simpa only [List.append_assoc,List.singleton_append] using clear shortTail

/-- Failure to use the full trace budget means the ray has reached a clear
outgoing half-line. This test needs no return-frequency bounds. -/
theorem escape_of_short_contact_trace {n : ℕ} {ms : Fin n → Mirror} {o : Point} {u : ℝ} {fuel : ℕ}
    (short : (contactTrace ms o u fuel).length < fuel) : EscapesWithReflectingTips ms ⟨o,(u,-1)⟩ := by
  obtain ⟨path,clear⟩ := trace_sound ms o.2 u (o.1+o.2*u) fuel []
  have certificate : ClearWordGuard ms o.2 u (o.1+o.2*u) (contactTrace ms o u fuel) :=
    ⟨path,by simpa only [contactTrace,List.nil_append] using clear short⟩
  simpa only [downwardRay,add_sub_cancel_right] using escapes_of_clear_word_guard certificate

private theorem guarded_word_is_prefix {n : ℕ} {ms : Fin n → Mirror} {H u J : ℝ}
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {fuel : ℕ} {prior word : List (Fin n)} {r : Ray} (size : word.length ≤ fuel)
    (path : ClosedFollows ms prior (downwardRay H u J) r) (guard : WordGuard ms H u J prior word) :
    ∃ tail, traceSuffix ms H u J fuel prior = word++tail := by
  induction word generalizing fuel prior r with
  | nil => exact ⟨_,rfl⟩
  | cons i word ih =>
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      obtain ⟨_,state⟩ := exists_closed_checkpoint path
      obtain ⟨_,first⟩ := (first_guard_iff state).mp guard.1
      obtain ⟨tail,eq⟩ := ih (by simpa using size) (append_first path first) guard.2
      refine ⟨tail,?_⟩
      rw [traceSuffix,next_index_of_guard disjoint path guard.1]
      exact congrArg (i :: ·) eq

private theorem trace_eq_of_guarded_clear {n : ℕ} {ms : Fin n → Mirror} {H u J : ℝ}
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {fuel : ℕ} {prior word : List (Fin n)} {r : Ray} (size : word.length ≤ fuel)
    (path : ClosedFollows ms prior (downwardRay H u J) r) (guard : WordGuard ms H u J prior word)
    (clear : ∀ i, ¬FirstGuard (copy ms (prior++word)) H u J (prior++word).getLast? i) :
    traceSuffix ms H u J fuel prior = word := by
  classical
  induction word generalizing fuel prior r with
  | nil =>
    have stop : nextIndex ms H u J prior = none := by
      unfold nextIndex
      apply List.find?_eq_none.mpr
      intro i _ found
      exact (by simpa only [List.append_nil] using clear i :
        ¬FirstGuard (copy ms prior) H u J prior.getLast? i) (of_decide_eq_true found)
    cases fuel <;> simp [traceSuffix,stop]
  | cons i word ih =>
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      obtain ⟨_,state⟩ := exists_closed_checkpoint path
      obtain ⟨_,first⟩ := (first_guard_iff state).mp guard.1
      have tail := ih (by simpa using size) (append_first path first) guard.2
        (by simpa only [List.append_assoc,List.singleton_append] using clear)
      rw [traceSuffix,next_index_of_guard disjoint path guard.1]
      exact congrArg (i :: ·) tail

/-- A verified escaping word is exactly what the bounded trace records
once the budget includes all of its reflections. -/
theorem contact_trace_eq_of_clear_word {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {u : ℝ} {fuel : ℕ} {word : List (Fin n)}
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (size : word.length ≤ fuel) (certificate : ClearWordGuard ms o.2 u (o.1+o.2*u) word) :
    contactTrace ms o u fuel = word := by
  exact trace_eq_of_guarded_clear disjoint size (.nil _) certificate.1
    (by simpa only [List.nil_append] using certificate.2)

/-- Prefixes of a traced word in increasing reflection count. -/
def returnPrefixes {n : ℕ} (trace : List (Fin n)) : List (List (Fin n)) :=
  (List.range (trace.length+1)).map fun k => trace.take k

/-- This search tests only prefixes of the realized word, in increasing
reflection count. Its finite guards continue to include transverse tips. -/
noncomputable def reachableSteepReturn {n : ℕ} (ms : Fin n → Mirror) (height : Fin n → Option ℝ)
    (P Q C : Fin n) (p q : ℝ) (o : Point) (depth lowCount highCount : ℕ) (η u : ℝ) :
    Option (List (Fin n)) := by
  classical
  exact (returnPrefixes (contactTrace ms o u highCount)).find? fun word =>
    decide (eligible ms height P Q C p q o depth lowCount highCount η u word)

theorem return_candidate_count_le {n : ℕ} (ms : Fin n → Mirror) (o : Point) (u : ℝ) (highCount : ℕ) :
    (returnPrefixes (contactTrace ms o u highCount)).length ≤ highCount+1 := by
  simpa [returnPrefixes,contactTrace] using trace_length_le ms o.2 u (o.1+o.2*u) highCount []

theorem reachable_return_eligible {n : ℕ} {ms : Fin n → Mirror} {height : Fin n → Option ℝ}
    {P Q C : Fin n} {p q η u : ℝ} {o : Point} {depth lowCount highCount : ℕ} {word : List (Fin n)}
    (found : reachableSteepReturn ms height P Q C p q o depth lowCount highCount η u = some word) :
    eligible ms height P Q C p q o depth lowCount highCount η u word := by
  classical
  unfold reachableSteepReturn at found
  have selected := List.find?_some found
  exact of_decide_eq_true selected

/-- The linear-sized list of realized prefixes gives the same absence test
as the search over all words of the bounded length. -/
theorem reachable_return_none_iff {n : ℕ} {ms : Fin n → Mirror} {height : Fin n → Option ℝ}
    {P Q C : Fin n} {p q η u : ℝ} {o : Point} {depth lowCount highCount : ℕ}
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    reachableSteepReturn ms height P Q C p q o depth lowCount highCount η u = none ↔
      firstSteepReturn ms height P Q C p q o depth lowCount highCount η u = none := by
  classical
  rw [first_return_none_iff,reachableSteepReturn,List.find?_eq_none]
  simp only [decide_eq_true_eq]
  refine ⟨fun empty word yes => ?_,fun none word _ => none word⟩
  obtain ⟨tail,eq⟩ := guarded_word_is_prefix disjoint yes.2.1 (.nil _) yes.2.2.2.1.1
  have traceEq : contactTrace ms o u highCount = word++tail := eq
  have listed : word ∈ returnPrefixes (contactTrace ms o u highCount) := by
    rw [returnPrefixes,traceEq]
    refine List.mem_map.mpr ⟨word.length,List.mem_range.mpr ?_,?_⟩
    · simp only [List.length_append]
      omega
    · rw [List.take_append_of_le_length le_rfl,List.take_length]
  exact empty word listed yes

private noncomputable def nextForms {n : ℕ} (ms : Fin n → Mirror) (H : ℝ) (prior : List (Fin n)) :
    List AffineForm :=
  if h : 0 < n then localWordForms ms H prior [⟨0,h⟩] else []

private theorem next_forms_eq {n : ℕ} (ms : Fin n → Mirror) (H : ℝ)
    (prior : List (Fin n)) (i : Fin n) : nextForms ms H prior = localWordForms ms H prior [i] := by
  rw [nextForms,dif_pos (Nat.zero_lt_of_lt i.isLt)]
  rfl

private theorem next_constant_on_sign_cells {n : ℕ} (ms : Fin n → Mirror)
    {H u J v K : ℝ} {prior : List (Fin n)}
    (signs : SameSigns (nextForms ms H prior) u J v K) :
    nextIndex ms H u J prior = nextIndex ms H v K prior := by
  classical
  have agree (i : Fin n) : FirstGuard (copy ms prior) H u J prior.getLast? i ↔
      FirstGuard (copy ms prior) H v K prior.getLast? i := by
    have localSigns : SameSigns (localWordForms ms H prior [i]) u J v K := next_forms_eq ms H prior i ▸ signs
    simpa only [WordGuard,and_true] using word_guard_constant_on_local_cells ms prior [i] localSigns
  unfold nextIndex
  congr 1
  funext i
  by_cases available : FirstGuard (copy ms prior) H u J prior.getLast? i
  · simp only [decide_eq_true available,decide_eq_true ((agree i).mp available)]
  · simp only [decide_eq_false available,decide_eq_false (fun yes => available ((agree i).mpr yes))]

private noncomputable def traceForms {n : ℕ} (ms : Fin n → Mirror) (H : ℝ)
    (prior trace : List (Fin n)) : List AffineForm :=
  localWordForms ms H prior trace ++ nextForms ms H (prior++trace)

private theorem trace_forms_cons {n : ℕ} (ms : Fin n → Mirror) (H : ℝ)
    (prior : List (Fin n)) (i : Fin n) (tail : List (Fin n)) :
    traceForms ms H prior (i::tail) = nextForms ms H prior ++ traceForms ms H (prior++[i]) tail := by
  unfold traceForms
  rw [next_forms_eq ms H prior i]
  simp only [localWordForms,List.append_nil,List.append_assoc,List.singleton_append]

private theorem trace_constant_on_sign_cells {n : ℕ} (ms : Fin n → Mirror)
    {H u J v K : ℝ} (fuel : ℕ) (prior : List (Fin n))
    (signs : SameSigns (traceForms ms H prior (traceSuffix ms H u J fuel prior)) u J v K) :
    traceSuffix ms H u J fuel prior = traceSuffix ms H v K fuel prior := by
  induction fuel generalizing prior with
  | zero => rfl
  | succ fuel ih =>
    rw [traceSuffix] at signs ⊢
    cases next : nextIndex ms H u J prior with
    | none =>
      have scene : SameSigns (nextForms ms H prior) u J v K := by
        simpa only [next,traceForms,localWordForms,List.nil_append,List.append_nil] using signs
      rw [traceSuffix,←next_constant_on_sign_cells ms scene,next]
    | some i =>
      rw [next,trace_forms_cons] at signs
      have same := next_constant_on_sign_cells ms (prior := prior)
        (fun f member => signs f (List.mem_append_left _ member))
      rw [traceSuffix,←same,next]
      exact congrArg (i :: ·) (ih (prior++[i]) (fun f member => signs f (List.mem_append_right _ member)))

private theorem local_word_forms_append {n : ℕ} (ms : Fin n → Mirror) (H : ℝ)
    (prior word tail : List (Fin n)) :
    localWordForms ms H prior (word++tail) =
      localWordForms ms H prior word ++ localWordForms ms H (prior++word) tail := by
  induction word generalizing prior with
  | nil => simp [localWordForms]
  | cons i word ih => simp only [List.cons_append,localWordForms,ih,List.append_assoc,List.nil_append]

private theorem local_corner_forms_mono {n : ℕ} (ms : Fin n → Mirror) (H p q : ℝ)
    {word tail : List (Fin n)} {form : AffineForm}
    (member : form ∈ localCornerForms ms H p q word) :
    form ∈ localCornerForms ms H p q (word++tail) := by
  unfold localCornerForms at member ⊢
  rcases List.mem_append.mp member with guard | arrival
  · apply List.mem_append_left
    rw [local_word_forms_append]
    exact List.mem_append_left _ guard
  · obtain ⟨i,inside,hit⟩ := List.mem_flatMap.mp arrival
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr ?_,?_⟩
    · have lt := List.mem_range.mp inside
      rw [List.length_append]
      omega
    · rwa [List.take_append_of_le_length (List.mem_range.mp inside).le]

/-- Cuts need only preserve the realized trace and the return tests on its
prefixes. The final scene is included for rays that run out of contacts. -/
noncomputable def reachableReturnForms {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (p q η u : ℝ) (highCount : ℕ) : List AffineForm :=
  let trace := contactTrace ms o u highCount
  (localCornerForms ms o.2 p q trace ++ nextForms ms o.2 trace) ++
    (returnPrefixes trace).flatMap (returnSpeedForms ms η)

private theorem find_congr_on_mem {α : Type*} {xs : List α} {p q : α → Bool}
    (agrees : ∀ x ∈ xs, p x = q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.find?_cons,agrees x List.mem_cons_self,
      ih (fun y member => agrees y (List.mem_cons_of_mem _ member))]

theorem reachable_return_constant_on_local_cells {n : ℕ} {ms : Fin n → Mirror}
    {height : Fin n → Option ℝ} {P Q C : Fin n} {p q η u v : ℝ} {o : Point}
    {depth lowCount highCount : ℕ}
    (signs : SameSigns (reachableReturnForms ms o p q η u highCount) u (o.1+o.2*u) v (o.1+o.2*v)) :
    reachableSteepReturn ms height P Q C p q o depth lowCount highCount η u =
      reachableSteepReturn ms height P Q C p q o depth lowCount highCount η v := by
  classical
  have same : contactTrace ms o u highCount = contactTrace ms o v highCount := by
    apply trace_constant_on_sign_cells ms highCount []
    intro f member
    simp only [traceForms,List.nil_append] at member
    rcases List.mem_append.mp member with guard | finalScene
    · exact signs f (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ guard)))
    · exact signs f (List.mem_append_left _ (List.mem_append_right _ finalScene))
  unfold reachableSteepReturn
  rw [←same]
  apply find_congr_on_mem
  intro word listed
  obtain ⟨k,_,eq⟩ := List.mem_map.mp listed
  have traceSplit : contactTrace ms o u highCount = word++(contactTrace ms o u highCount).drop k := by
    rw [←eq,List.take_append_drop]
  have covered (f : AffineForm) (member : f ∈ returnWordForms ms o p q η word) :
      f ∈ reachableReturnForms ms o p q η u highCount := by
    rcases List.mem_append.mp member with corner | speed
    · have mono : f ∈ localCornerForms ms o.2 p q (contactTrace ms o u highCount) :=
        traceSplit.symm ▸ local_corner_forms_mono ms o.2 p q corner
      exact List.mem_append_left _ (List.mem_append_left _ mono)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨word,listed,speed⟩)
  have stable := eligible_constant_on_word_cells (height := height) (P := P) (Q := Q) (C := C)
    (depth := depth) (lowCount := lowCount) (highCount := highCount) (word := word)
    (fun f member => signs f (covered f member))
  by_cases good : eligible ms height P Q C p q o depth lowCount highCount η u word
  · simp only [decide_eq_true good,decide_eq_true (stable.mp good)]
  · simp only [decide_eq_false good,decide_eq_false (fun yes => good (stable.mpr yes))]

/-- An empty reachable-prefix search at a sample gives a physical escape
at every slope between the same local cuts. -/
theorem escape_interval_of_empty_reachable_return {n : ℕ} (ms : Fin n → Mirror) (height : Fin n → Option ℝ)
    {P Q C D : Fin n} {p q H K : ℝ} (ordered : p < q) (levels : H < K) (upper : 0 < K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i = P ∨ i = Q ∨ i = C ∨ i = D)
    (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0 ≤ h ∧ h ≤ K
      | none => ∃ p, side (ms i) p 0)
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ B A : ℕ, ∃ η > 0, ∀ (o : Point) (depth : ℕ) (u lo hi : ℝ),
      let highCount := depth+B+A+1
      u ∈ Set.Ioo lo hi →
      (∀ r ∈ fixedSourceCornerCuts o (reachableReturnForms ms o p q η u highCount), r ≤ lo ∨ hi ≤ r) →
      reachableSteepReturn ms height P Q C p q o depth (depth+B+2) highCount η u = none →
      ∀ v ∈ Set.Ioo lo hi, EscapesWithReflectingTips ms ⟨o,(v,-1)⟩ := by
  obtain ⟨B,A,η,positive,escapes⟩ := escape_of_empty_first_return ms height ordered levels upper
    left right near far complete shape disjoint
  refine ⟨B,A,η,positive,?_⟩
  intro o depth u lo hi highCount insideU cuts none v insideV
  apply escapes o depth v
  apply (reachable_return_none_iff disjoint).mp
  let forms := reachableReturnForms ms o p q η u highCount
  have signs : SameSigns forms u (o.1+o.2*u) v (o.1+o.2*v) := by
    rcases le_total u v with order | order
    · exact fixed_source_signs_between o forms order (fun r member =>
        (cuts r member).imp (·.trans_lt insideU.1) (insideV.2.trans_le ·))
    · have reverse := fixed_source_signs_between o forms order (fun r member =>
        (cuts r member).imp (·.trans_lt insideV.1) (insideU.2.trans_le ·))
      intro f member
      exact ⟨(reverse f member).1.symm,(reverse f member).2.symm⟩
  exact (reachable_return_constant_on_local_cells signs).symm.trans none

#print axioms return_candidate_count_le
#print axioms escape_of_short_contact_trace
#print axioms contact_trace_eq_of_clear_word
#print axioms reachable_return_eligible
#print axioms reachable_return_none_iff
#print axioms reachable_return_constant_on_local_cells
#print axioms escape_interval_of_empty_reachable_return

end OMA.S_mo_286155.ObtuseReachableSteepReturn
