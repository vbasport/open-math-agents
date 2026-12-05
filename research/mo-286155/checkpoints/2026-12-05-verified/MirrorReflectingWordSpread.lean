import ObtuseReflectingEndpointNeighborhood
import ObtuseSignedCapRecurrence

namespace OMA.S_mo_286155.MirrorReflectingWordSpread

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open ObtuseReflectingEndpointNeighborhood ObtuseSignedCapRecurrence

private theorem no_immediate_repeat {m : Mirror} {r : Ray} {t : ℝ}
    (here : r.origin∈m.closedSegment) : ¬ClosedContact r m t := by
  intro contact
  have onLine := MirrorSeparation.on_support contact.2.1
  rw [Mirror.signedSide_advance,MirrorSeparation.on_support here,zero_add] at onLine
  exact contact.2.2 ((mul_eq_zero.mp onLine).resolve_left contact.1.ne')

private theorem duration {n : ℕ} {ms : Fin n → Mirror} {r : Ray} {t δ E : ℝ}
    {i j : Fin n} (denominator : 0<2*(1+E))
    (gap : ∀ i j, i≠j → ∀ z ∈ (ms i).closedSegment,
      ∀ w ∈ (ms j).closedSegment, δ≤MirrorSeparation.distance z w)
    (energy : dot r.direction r.direction=E)
    (here : r.origin∈(ms i).closedSegment) (contact : ClosedContact r (ms j) t) :
    δ/(2*(1+E))≤t := by
  have different : i≠j := fun same => no_immediate_repeat (same ▸ here) contact
  have distance := gap i j different _ here _ contact.2.1
  rw [ObtuseReturnPressure.flight_distance _ _ _ contact.1.le] at distance
  have speed := ObtusePhaseTermination.speed_bound energy
  exact (div_le_iff₀ denominator).mpr (distance.trans
    (mul_le_mul_of_nonneg_left (by linarith only [speed.1,speed.2]) contact.1.le))

private theorem unfold_with_time_bound {n : ℕ} {ms : Fin n → Mirror} {δ E : ℝ}
    (gapPos : 0<δ) (denominator : 0<2*(1+E))
    (gap : ∀ i j, i≠j → ∀ z ∈ (ms i).closedSegment,
      ∀ w ∈ (ms j).closedSegment, δ≤MirrorSeparation.distance z w)
    {word : List (Fin n)} {r z : Ray} (path : ClosedFollows ms word r z)
    (energy : dot r.direction r.direction=E) (countFirst : Bool)
    (onMirror : countFirst=true → ∃ j, r.origin∈(ms j).closedSegment) :
    ∃ t : ℝ, 0≤t ∧ ((word.length:ℝ)-(if countFirst then 0 else 1))*(δ/(2*(1+E)))≤t ∧
      wordPoint (word.map ms) z.origin=advance r.origin r.direction t := by
  let c := δ/(2*(1+E))
  induction path generalizing countFirst with
  | nil r =>
    refine ⟨0,le_rfl,?_,by simp [wordPoint,advance]⟩
    cases countFirst
    · simpa using (div_pos gapPos denominator).le
    · simp
  | @hit i t rest r stop first _ ih =>
    have nextEnergy := (ObtuseReturnPressure.conserve_motion (ms i) r.direction).trans energy
    obtain ⟨τ,τnonneg,τlong,τpath⟩ := ih nextEnergy true (fun _ => ⟨i,first.1.2.1⟩)
    have cost : (rest.length:ℝ)*c≤τ := by simpa [c] using τlong
    refine ⟨t+τ,add_nonneg first.1.1.le τnonneg,?_,?_⟩
    · cases countFirst
      · have step := first.1.1
        simp [List.length_cons,Nat.cast_succ]
        linarith only [cost,step]
      · obtain ⟨j,previous⟩ := onMirror rfl
        have step : c≤t := duration denominator gap energy previous first.1
        simp only [List.length_cons,Nat.cast_succ,if_true,sub_zero]
        nlinarith only [cost,step]
    · rw [List.map_cons,wordPoint,τpath,ObtuseTwoGlue.image_advance]
      change advance (ObtuseTwoGlue.image (ms i) (advance r.origin r.direction t))
        (reflected (ms i) (reflected (ms i) r.direction)) τ=_
      rw [ObtuseTwoGlue.image_fixes_closed (ms i) _ first.1.2.1,mirror_involution]
      apply Prod.ext <;> dsimp only [advance] <;> ring

private theorem final_on_mirror {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r z : Ray} (path : ClosedFollows ms word r z) (nonempty : word≠[]) :
    ∃ j, z.origin∈(ms j).closedSegment := by
  induction path with
  | nil => exact (nonempty rfl).elim
  | @hit i _ rest _ _ first tail ih =>
    by_cases empty : rest=[]
    · subst rest
      cases tail
      exact ⟨i,first.1.2.1⟩
    · exact ih empty

private noncomputable def difference (a b : Point) : Point := (a.1-b.1,a.2-b.2)

private theorem word_preserves_energy (word : List Mirror) (v : Point) :
    dot ((wordLinear word).apply v) ((wordLinear word).apply v)=dot v v := by
  induction word with
  | nil => simp [wordLinear,identity,Orthogonal.apply]
  | cons m tail ih =>
    simp only [wordLinear,comp_apply,mirror_apply]
    exact (ObtuseReturnPressure.conserve_motion _ _).trans ih

private theorem unfolded_difference_bound (word : List Mirror) (a b : Point) (R : ℝ)
    (aBox : |a.1|≤R ∧ |a.2|≤R) (bBox : |b.1|≤R ∧ |b.2|≤R) :
    let d := difference (wordPoint word a) (wordPoint word b)
    |d.1|≤1+8*R*R ∧ |d.2|≤1+8*R*R := by
  have x : |a.1-b.1|≤2*R := (abs_sub _ _).trans (by linarith only [aBox.1,bBox.1])
  have y : |a.2-b.2|≤2*R := (abs_sub _ _).trans (by linarith only [aBox.2,bBox.2])
  have square {u : ℝ} (bound : |u|≤2*R) : u*u≤(2*R)*(2*R) := by
    have prod := mul_le_mul bound bound (abs_nonneg _) ((abs_nonneg u).trans bound)
    simpa only [←abs_mul,abs_of_nonneg (mul_self_nonneg u)] using prod
  have energy : dot (difference a b) (difference a b)≤8*R*R := by
    dsimp only [dot,difference]
    nlinarith only [square x,square y]
  let d := difference (wordPoint word a) (wordPoint word b)
  have linear : d=(wordLinear word).apply (difference a b) := by
    dsimp only [d]
    rw [word_affine word a,word_affine word b]
    apply Prod.ext <;> dsimp only [difference,advance,Orthogonal.apply] <;> ring
  have speed := ObtusePhaseTermination.speed_bound (rfl : dot d d=dot d d)
  have bound : dot d d≤8*R*R := by rwa [linear,word_preserves_energy]
  exact ⟨by linarith only [speed.1,bound],by linarith only [speed.2,bound]⟩

/-- The angular separation of two launches sharing a reflecting-tip
word of length k is bounded by a constant divided by k-1. Here the
determinant measures angular separation at the given velocity scales. -/
theorem shared_word_bound {n : ℕ} (ms : Fin n → Mirror)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (u : Point) (M : ℝ) (nonneg : 0≤M) :
    ∃ A>0, ∀ (s v : Point), |v.1|+|v.2|≤M →
      ∀ (word : List (Fin n)) (p q : Ray), word≠[] →
      ClosedFollows ms word ⟨s,u⟩ p → ClosedFollows ms word ⟨s,v⟩ q →
      ((word.length:ℝ)-1)*|u.1*v.2-u.2*v.1|≤A := by
  obtain ⟨δ,δPos,gap⟩ := MirrorSeparation.finite ms different disjoint
  obtain ⟨R,_,box⟩ := UnboundedCell.closed_mirror_box ms (0,0)
  let c := δ/(2*(1+dot u u))
  let D := 1+8*R*R
  have den : 0<2*(1+dot u u) := by dsimp [dot]; nlinarith [mul_self_nonneg u.1,mul_self_nonneg u.2]
  have cPos : 0<c := div_pos δPos den
  have dPos : 0<D := by dsimp [D]; nlinarith [mul_self_nonneg R]
  refine ⟨D*(1+M)/c,div_pos (mul_pos dPos (by linarith only [nonneg])) cPos,?_⟩
  intro s v vBound word p q nonempty pu qv
  obtain ⟨t,tPos,count,pLoc⟩ := unfold_with_time_bound δPos den gap pu rfl false (by simp)
  obtain ⟨_,τ,_,_,qLoc⟩ := closed_unfolded qv
  obtain ⟨i,pHit⟩ := final_on_mirror pu nonempty
  obtain ⟨j,qHit⟩ := final_on_mirror qv nonempty
  have bound := unfolded_difference_bound (word.map ms) p.origin q.origin R
    (by simpa using box i _ pHit) (by simpa using box j _ qHit)
  dsimp only at bound
  rw [pLoc,qLoc] at bound
  let d := difference (advance s u t) (advance s v τ)
  have step : t*(u.1*v.2-u.2*v.1)=d.1*v.2-d.2*v.1 := by dsimp [d,difference,advance]; ring
  have travel : t*|u.1*v.2-u.2*v.1|≤D*(1+M) := by
    rw [←abs_of_nonneg tPos,←abs_mul,step]
    calc
      _ ≤ |d.1*v.2|+|d.2*v.1| := abs_sub _ _
      _ ≤ D*|v.2|+D*|v.1| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right bound.1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right bound.2 (abs_nonneg _))
      _ ≤ D*(1+M) := by
        rw [←mul_add,add_comm |v.2| |v.1|]
        exact mul_le_mul_of_nonneg_left (by linarith only [vBound]) dPos.le
  have lower : ((word.length:ℝ)-1)*c≤t := by simpa [c] using count
  apply (le_div_iff₀ cPos).mpr
  have product := (mul_le_mul_of_nonneg_right lower (abs_nonneg (u.1*v.2-u.2*v.1))).trans travel
  simpa only [mul_assoc,mul_comm c |u.1*v.2-u.2*v.1|] using product

/-- Noncollinear launches cannot share arbitrarily long physical
reflecting-tip words, even when their trajectories reflect at tips. -/
theorem separates_noncollinear_directions {n : ℕ} (ms : Fin n → Mirror)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (s u v : Point) (noncollinear : u.1*v.2-u.2*v.1≠0) :
    ∃ k : ℕ, ∀ word : List (Fin n), k≤word.length →
      ¬∃ a b, ClosedFollows ms word ⟨s,u⟩ a ∧ ClosedFollows ms word ⟨s,v⟩ b := by
  obtain ⟨A,_,bound⟩ := shared_word_bound ms different disjoint u (|v.1|+|v.2|)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have positive := abs_pos.mpr noncollinear
  obtain ⟨k,large⟩ := exists_nat_gt (A/|u.1*v.2-u.2*v.1|)
  refine ⟨k+1,?_⟩
  intro word length
  rintro ⟨a,b,first,second⟩
  have nonempty : word≠[] := by
    intro empty
    simp [empty] at length
  have castLength : (k:ℝ)+1≤(word.length:ℝ) := by exact_mod_cast length
  have wider : A/|u.1*v.2-u.2*v.1|<(word.length:ℝ)-1 := by linarith only [large,castLength]
  exact ((div_lt_iff₀ positive).mp wider).not_ge (bound s v le_rfl word a b nonempty first second)

/-- A specified initial word and nonempty repetition block are realized
by an infinite reflecting-tip path from the launch state. -/
def RealizesRepetition {n : ℕ} (ms : Fin n → Mirror) (before block : List (Fin n)) (launch : Ray) : Prop :=
  block≠[] ∧ ∃ orbit : ℕ → Ray, ClosedFollows ms before launch (orbit 0) ∧
    ∀ k, ClosedFollows ms block (orbit k) (orbit (k+1))

private theorem repeated_prefix {n : ℕ} {ms : Fin n → Mirror} {before block : List (Fin n)}
    {launch : Ray} (word : RealizesRepetition ms before block launch) (k : ℕ) :
    ∃ z, ClosedFollows ms (before++(List.replicate k block).flatten) launch z := by
  obtain ⟨_,orbit,entry,loops⟩ := word
  refine ⟨orbit k,?_⟩
  induction k with
  | zero => simpa using entry
  | succ k ih => simpa [List.replicate_succ',List.flatten_append,←List.append_assoc] using
      append_itinerary ih (loops k)

/-- At a fixed nonzero horizontal component, each pair of words permits
at most one vertical component that realizes the repetition. -/
theorem repetition_parameter_unique {n : ℕ} {ms : Fin n → Mirror}
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {s : Point} {h u v : ℝ} (axis : h≠0) {before block : List (Fin n)}
    (first : RealizesRepetition ms before block ⟨s,(h,u)⟩)
    (second : RealizesRepetition ms before block ⟨s,(h,v)⟩) : u=v := by
  by_contra unequal
  have noncollinear : (h,u).1*(h,v).2-(h,u).2*(h,v).1≠0 := by
    change h*v-u*h≠0
    rw [show h*v-u*h=h*(v-u) by ring]
    exact mul_ne_zero axis (sub_ne_zero.mpr (Ne.symm unequal))
  obtain ⟨k,separates⟩ := separates_noncollinear_directions ms different disjoint
    s (h,u) (h,v) noncollinear
  have size : ∀ j, j≤(List.replicate j block).flatten.length := by
    have positive := List.length_pos_iff.mpr first.1
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [List.replicate_succ',List.flatten_append,List.length_append]
      change j+1≤(List.replicate j block).flatten.length+(block++[]).length
      simpa only [List.append_nil] using Nat.add_le_add ih positive
  have enough : k≤(before++(List.replicate k block).flatten).length := by
    rw [List.length_append]
    exact (size k).trans (Nat.le_add_left _ _)
  obtain ⟨a,pathA⟩ := repeated_prefix first k
  obtain ⟨b,pathB⟩ := repeated_prefix second k
  exact separates _ enough ⟨a,b,pathA,pathB⟩

private noncomputable def repetitionCandidate {n : ℕ} (ms : Fin n → Mirror)
    (s : Point) (h : ℝ) (before block : List (Fin n)) : Option ℝ := by
  classical
  exact if found : ∃ v, RealizesRepetition ms before block ⟨s,(h,v)⟩ then
    some (Classical.choose found) else none

/-- Candidates for repetitions whose initial and repeating words both
have length at most the given depth. -/
noncomputable def repetitionCandidates {n : ℕ} (ms : Fin n → Mirror)
    (s : Point) (h : ℝ) (depth : ℕ) : List ℝ :=
  (words n depth).flatMap fun before =>
    (words n depth).filterMap (repetitionCandidate ms s h before)

/-- A sequence of finite lists covers all eventually periodic launch
parameters, including any periodic trajectories reflecting at tips. -/
theorem repeating_covered_by_candidates {n : ℕ} {ms : Fin n → Mirror}
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {s : Point} {h v : ℝ} (axis : h≠0) (periodic : RepeatsWithReflectingTips ms ⟨s,(h,v)⟩) :
    ∃ k, v∈repetitionCandidates ms s h k := by
  obtain ⟨before,block,orbit,nonempty,start,loops⟩ := periodic
  have realizes : RealizesRepetition ms before block ⟨s,(h,v)⟩ := ⟨nonempty,orbit,start,loops⟩
  let k := max before.length block.length
  refine ⟨k,List.mem_flatMap.mpr ⟨before,mem_words k before (le_max_left _ _),?_⟩⟩
  apply List.mem_filterMap.mpr
  refine ⟨block,mem_words k block (le_max_right _ _),?_⟩
  have found : ∃ u, RealizesRepetition ms before block ⟨s,(h,u)⟩ := ⟨v,realizes⟩
  unfold repetitionCandidate
  rw [dif_pos found]
  exact congrArg some (repetition_parameter_unique different disjoint axis (Classical.choose_spec found) realizes)

/-- In every open angular interval there is a launch which escapes
or follows an infinite reflecting-tip itinerary that never becomes periodic. -/
theorem escapes_or_nonperiodic_in_interval {n : ℕ} (ms : Fin n → Mirror)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (s : Point) {h lo hi : ℝ} (axis : h≠0) (width : lo<hi) :
    ∃ v, lo<v ∧ v<hi ∧ (EscapesWithReflectingTips ms ⟨s,(h,v)⟩ ∨
      (¬RepeatsWithReflectingTips ms ⟨s,(h,v)⟩ ∧
        ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨s,(h,v)⟩ ∧
          ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))) := by
  obtain ⟨v,lower,upper,avoids⟩ := MirrorWordAvoidance.avoid_finite_lists
    (repetitionCandidates ms s h) lo hi width
  refine ⟨v,lower,upper,?_⟩
  by_cases exits : EscapesWithReflectingTips ms ⟨s,(h,v)⟩
  · exact .inl exits
  refine .inr ⟨?_,ObtuseReflectingSwitchDepth.closed_infinite_path ?_ exits⟩
  · intro repeats
    obtain ⟨k,member⟩ := repeating_covered_by_candidates different disjoint axis repeats
    exact avoids k member
  · intro zero
    exact axis (congrArg Prod.fst zero)

#print axioms shared_word_bound
#print axioms separates_noncollinear_directions
#print axioms repetition_parameter_unique
#print axioms repeating_covered_by_candidates
#print axioms escapes_or_nonperiodic_in_interval

end OMA.S_mo_286155.MirrorReflectingWordSpread
