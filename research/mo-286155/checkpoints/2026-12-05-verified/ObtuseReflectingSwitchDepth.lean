import ObtuseReflectingHorizontalAlignment

namespace OMA.S_mo_286155.ObtuseReflectingSwitchDepth

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions
open ObtuseReflectingTiltRuns ObtuseReflectingHorizontalAlignment

/-- With only horizontal hits between successive inward visits to one
tilt, there is a uniform bound on the number of returns at any speed. -/
theorem indexed_one_tilt_bound (k : ℝ) (nonzero : k≠0) :
    ∃ B : ℕ, ∀ {n : ℕ} {ms : Fin n → Mirror} (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ (visits : ℕ → ℕ) (N : ℕ),
      (∀ j<N, visits j<visits (j+1)) →
      (∀ j≤N, side (ms (i (visits j))) k 0) →
      (∀ j≤N, 0<k*sideValue k (r (visits j)).direction) →
      (∀ j<N, ∀ b, visits j<b → b<visits (j+1) → ∃ h, base (ms (i b)) h) →
      N≤B := by
  obtain ⟨B,limit⟩ := ObtuseUniformTiltSwitch.downward_run_bound k nonzero
  refine ⟨B+1,?_⟩
  intro n ms r i t steps visits N ordered sideLine inward between
  have turn (j : ℕ) (early : j<N) :
      (r (visits (j+1))).direction.2<0 ∧
      (r (visits (j+1))).direction=
        ((AcuteCapRates.turn k (r (visits j)).direction.1 (r (visits j)).direction.2).1,
          -(AcuteCapRates.turn k (r (visits j)).direction.1 (r (visits j)).direction.2).2) := by
    let start := visits j+1
    let count := visits (j+1)-start
    have last : start+count=visits (j+1) := Nat.add_sub_of_le (ordered j early)
    have path := indexed_closed_block r i t steps start count
    have flat (b : Fin n) (mem : b∈(List.range' start count).map i) : ∃ h, base (ms b) h := by
      obtain ⟨l,inside,rfl⟩ := List.mem_map.mp mem
      have range := List.mem_range'.mp inside
      exact between j early l (by omega) (by omega)
    rw [last] at path
    rw [show r start=afterHit (r (visits j)) (ms (i (visits j))) (t (visits j)) from
      (steps (visits j)).2] at path
    exact reflecting_same_support_return (sideLine j early.le) path flat
      (inward j early.le) (inward (j+1) early)
  cases N with
  | zero => exact Nat.zero_le _
  | succ N =>
    let v (j : ℕ) := (r (visits (j+1))).direction
    have down (j : ℕ) (below : j≤N) : (v j).2<0 :=
      (turn j (Nat.lt_succ_of_le below)).1
    have changes (j : ℕ) (below : j<N) :
        v (j+1)=((AcuteCapRates.turn k (v j).1 (v j).2).1,
          -(AcuteCapRates.turn k (v j).1 (v j).2).2) :=
      (turn (j+1) (Nat.succ_lt_succ below)).2
    exact Nat.succ_le_succ (limit v N down changes)

private def countUntil (tag : ℕ → Bool) (n : ℕ) : ℕ := (List.range n).countP tag

private theorem countUntil_succ (tag : ℕ → Bool) (n : ℕ) :
    countUntil tag (n+1)=countUntil tag n+(if tag n then 1 else 0) := by
  simp [countUntil,List.range_succ,List.countP_cons]

private theorem countUntil_constant {tag : ℕ → Bool} {a b : ℕ} (order : a≤b)
    (none : ∀ j, a≤j → j<b → ¬tag j) :
    countUntil tag b=countUntil tag a := by
  induction b with
  | zero =>
    have same : a=0 := Nat.eq_zero_of_le_zero order
    rw [same]
  | succ b ih =>
    by_cases within : a≤b
    · rw [countUntil_succ,if_neg (none b within (Nat.lt_succ_self b)),Nat.add_zero]
      exact ih within (fun j low high => none j low (high.trans (Nat.lt_succ_self b)))
    · have same : a=b+1 := by omega
      rw [same]

private theorem enumerate_tags (tag : ℕ → Bool)
    (cofinal : ∀ a, ∃ b≥a, tag b) :
    ∃ visits : ℕ → ℕ,
      (∀ j, tag (visits j)) ∧ (∀ j, visits j<visits (j+1)) ∧
      (∀ j b, visits j<b → b<visits (j+1) → ¬tag b) ∧
      (∀ j, countUntil tag (visits j)=j) := by
  let first (a : ℕ) := Nat.find (cofinal a)
  have valid (a : ℕ) : a≤first a ∧ tag (first a) := Nat.find_spec (cofinal a)
  have least (a b : ℕ) (low : a≤b) (high : b<first a) : ¬tag b :=
    fun marked => Nat.find_min (cofinal a) high ⟨low,marked⟩
  let visits : ℕ → ℕ := Nat.rec (first 0) (fun _ previous => first (previous+1))
  have marked (j : ℕ) : tag (visits j) := by
    cases j with
    | zero => exact (valid 0).2
    | succ j => exact (valid (visits j+1)).2
  have ordered (j : ℕ) : visits j<visits (j+1) := (valid (visits j+1)).1
  have skipped (j b : ℕ) (low : visits j<b) (high : b<visits (j+1)) : ¬tag b :=
    least (visits j+1) b low high
  refine ⟨visits,marked,ordered,skipped,?_⟩
  intro j
  induction j with
  | zero => exact countUntil_constant (valid 0).1 (least 0)
  | succ j ih =>
    rw [countUntil_constant (ordered j) (fun b low high => skipped j b low high)]
    rw [countUntil_succ,if_pos (marked j),ih]

/-- A bound on the number of tilted visits needed to change
from either inclined support to the other one. -/
private theorem mixed_support_budget (p q : ℝ) (pneg : p<0) (qpos : 0<q) :
    ∃ L : ℕ, ∀ {n : ℕ} {ms : Fin n → Mirror} {P Q : Fin n}
      (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      side (ms P) p 0 → side (ms Q) q 0 →
      (∀ j, (i j=P → 0<p*sideValue p (r j).direction) ∧
        (i j=Q → 0<q*sideValue q (r j).direction)) →
      ∀ visits : ℕ → ℕ,
      (∀ j, visits j<visits (j+1)) →
      (∀ j, i (visits j)=P ∨ i (visits j)=Q) →
      (∀ j b, visits j<b → b<visits (j+1) → ∃ h, base (ms (i b)) h) →
      ∀ a, ∃ b, a<b ∧ b≤a+L ∧ i (visits b)≠i (visits a) := by
  obtain ⟨BP,preventsP⟩ := indexed_one_tilt_bound p pneg.ne
  obtain ⟨BQ,preventsQ⟩ := indexed_one_tilt_bound q qpos.ne'
  let L := max BP BQ + 1
  refine ⟨L,?_⟩
  intro n ms P Q r i t steps pLine qLine inward visits increasing applies flat a
  by_contra! same
  let streak (j : ℕ) := visits (a+j)
  have sameTilt (j : ℕ) (early : j≤L) : i (streak j)=i (visits a) := by
    cases j with
    | zero => rfl
    | succ j =>
      exact same (a+(j+1)) (by omega) (Nat.add_le_add_left early a)
  have moves (j : ℕ) (_ : j<L) : streak j<streak (j+1) := by
    simpa only [streak,Nat.add_assoc] using increasing (a+j)
  have between (j : ℕ) (_ : j<L) (b : ℕ) (lo : streak j<b) (hi : b<streak (j+1)) :
      ∃ h, base (ms (i b)) h := by
    apply flat (a+j) b lo
    simpa only [streak,Nat.add_assoc] using hi
  rcases applies a with left | right
  · have allP (j : ℕ) (early : j≤L) : i (streak j)=P := (sameTilt j early).trans left
    have length := preventsP r i t steps streak L moves
      (fun j early => (allP j early).symm ▸ pLine)
      (fun j early => (inward (streak j)).1 (allP j early)) between
    exact (Nat.lt_succ_of_le (le_max_left BP BQ)).not_ge length
  · have allQ (j : ℕ) (early : j≤L) : i (streak j)=Q := (sameTilt j early).trans right
    have length := preventsQ r i t steps streak L moves
      (fun j early => (allQ j early).symm ▸ qLine)
      (fun j early => (inward (streak j)).2 (allQ j early)) between
    exact (Nat.lt_succ_of_le (le_max_right BP BQ)).not_ge length

private theorem alternating_choices {α : Type*} (value : ℕ → α) {L : ℕ}
    (canChange : ∀ a, ∃ b, a<b ∧ b≤a+L ∧ value b≠value a) :
    ∃ chosen : ℕ → ℕ, (∀ j, chosen j≤j*L) ∧
      ∀ j, chosen j<chosen (j+1) ∧ value (chosen (j+1))≠value (chosen j) := by
  choose next advances within different using canChange
  let chosen : ℕ → ℕ := Nat.rec 0 (fun _ prior => next prior)
  refine ⟨chosen,?_,fun j => ⟨advances (chosen j),different (chosen j)⟩⟩
  intro j
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    change next (chosen j)≤(j+1)*L
    rw [Nat.succ_mul]
    exact (within (chosen j)).trans (Nat.add_le_add_right ih L)

/-- A bound on total reflection depth at fixed tilt count turns a
bounded same-tilt run into a uniform bound for any number of
alternations between the two tilted mirrors. -/
theorem uniform_reflecting_switch_depth {n : ℕ} {ms : Fin n → Mirror} {source : Point}
    {P Q C D : Fin n} {p q H K : ℝ} (pneg : p<0) (qpos : 0<q)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (depth : ∀ N : ℕ, ∃ B : ℕ, ∀ {v : Point} {a : Ray} {word : List (Fin n)},
      ClosedFollows ms word ⟨source,v⟩ a →
      word.countP (fun j => decide (j=P ∨ j=Q))≤N → word.length≤B)
    (incidence : ∀ {v : Point} {a : Ray} {j : Fin n} {time : ℝ} {word : List (Fin n)},
      ClosedFollows ms word ⟨source,v⟩ a → ClosedFirst ms a j time →
      (j=P → 0<p*sideValue p a.direction) ∧ (j=Q → 0<q*sideValue q a.direction)) :
    ∀ S : ℕ, ∃ B : ℕ, ∀ {v : Point} (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      r 0=⟨source,v⟩ →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∃ switches : ℕ → ℕ, (∀ j≤S, switches j≤B ∧ (i (switches j)=P ∨ i (switches j)=Q)) ∧
        ∀ j<S, switches j<switches (j+1) ∧ i (switches (j+1))≠i (switches j) := by
  obtain ⟨L,changeWithin⟩ := mixed_support_budget p q pneg qpos
  intro S
  obtain ⟨B,depthForS⟩ := depth (S*L)
  refine ⟨B,?_⟩
  intro v r i t origin steps
  let tagged (j : ℕ) := decide (i j=P ∨ i j=Q)
  have path (a : ℕ) : ClosedFollows ms ((List.range a).map i) ⟨source,v⟩ (r a) := by
    simpa only [origin,Nat.zero_add,List.range_eq_range'] using indexed_closed_block r i t steps 0 a
  have countOfWord (a : ℕ) :
      ((List.range a).map i).countP (fun j => decide (j=P ∨ j=Q))=countUntil tagged a := by
    simp only [List.countP_map,countUntil,tagged,Function.comp_def]
  have cofinal (a : ℕ) : ∃ b≥a, tagged b := by
    by_contra! none
    obtain ⟨limit,depthForA⟩ := depth (countUntil tagged a)
    let b := max a (limit+1)
    have fixed := countUntil_constant (tag := tagged) (le_max_left a (limit+1))
      (fun j lo _ => none j lo)
    have impossible := depthForA (path b) (by rw [countOfWord,fixed])
    exact (Nat.lt_of_succ_le (le_max_right a (limit+1))).not_ge
      (by simpa only [List.length_map,List.length_range] using impossible)
  obtain ⟨visits,taggedVisit,ordered,skipped,count⟩ := enumerate_tags tagged cofinal
  have names (j : ℕ) : i (visits j)=P ∨ i (visits j)=Q := by
    simpa only [tagged,decide_eq_true_eq] using taggedVisit j
  have flat (j b : ℕ) (after : visits j<b) (before : b<visits (j+1)) : ∃ h, base (ms (i b)) h := by
    have untagged : ¬(i b=P ∨ i b=Q) := by
      simpa only [tagged,decide_eq_true_eq] using skipped j b after before
    rcases complete (i b) with namedP | namedQ | namedC | namedD
    · exact (untagged (.inl namedP)).elim
    · exact (untagged (.inr namedQ)).elim
    · exact ⟨H,namedC.symm ▸ nearLine⟩
    · exact ⟨K,namedD.symm ▸ farLine⟩
  have changeNext := changeWithin r i t steps pLine qLine
    (fun j => incidence (path j) (steps j).1) visits ordered names flat
  obtain ⟨chosen,byOrdinal,alternating⟩ := alternating_choices (fun j => i (visits j)) changeNext
  have maxVisit : visits (S*L)≤B := by
    simpa only [List.length_map,List.length_range] using
      depthForS (path (visits (S*L))) (by rw [countOfWord,count])
  have monotone : StrictMono visits := strictMono_nat_of_lt_succ ordered
  refine ⟨fun j => visits (chosen j),?_,?_⟩
  · intro j early
    have ordinal : chosen j≤S*L := (byOrdinal j).trans (Nat.mul_le_mul_right L early)
    exact ⟨(monotone.monotone ordinal).trans maxVisit,names (chosen j)⟩
  · intro j _
    exact ⟨monotone (alternating j).1,(alternating j).2⟩

/-- Every prescribed number of alternating tilted hits occurs within
a finite reflection depth shared by all infinite rays in this wedge. -/
theorem uniform_switch_depth_in_closed_wedge {ms : Fin 4 → Mirror} {source : Point}
    {p q H K clearance : ℝ} (geo : MirrorInteriorLeg.Layout ms p q H K)
    (pneg : p<0) (qpos : 0<q) (sourceBelow : source.2<H)
    (sourceInside : 0≤sideValue p source ∧ sideValue q source≤0)
    (inWedge : ∀ i z, z∈(ms i).closedSegment → 0≤sideValue p z ∧ sideValue q z≤0)
    (clearancePos : 0<clearance)
    (leftGap : p*H+clearance≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightGap : max (ms 2).startPoint.1 (ms 2).endPoint.1≤q*H-clearance) :
    ∀ S : ℕ, ∃ B : ℕ, ∀ {v : Point} (r : ℕ → Ray) (i : ℕ → Fin 4) (t : ℕ → ℝ),
      r 0=⟨source,v⟩ →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∃ switches : ℕ → ℕ, (∀ j≤S, switches j≤B ∧ (i (switches j)=0 ∨ i (switches j)=1)) ∧
        ∀ j<S, switches j<switches (j+1) ∧ i (switches (j+1))≠i (switches j) := by
  apply uniform_reflecting_switch_depth pneg qpos MirrorInteriorLeg.index_values geo.left geo.right
    geo.near geo.far
    (uniform_length_in_closed_wedge geo pneg qpos sourceBelow sourceInside inWedge
      clearancePos leftGap rightGap)
  intro v a j time word path first
  constructor <;> intro name <;> subst j
  · exact closed_wedge_inward_incidence geo.left pneg.ne
      (mul_nonpos_of_nonpos_of_nonneg pneg.le sourceInside.1)
      (fun i z member => mul_nonpos_of_nonpos_of_nonneg pneg.le (inWedge i z member).1)
      path first.1
  · exact closed_wedge_inward_incidence geo.right qpos.ne'
      (mul_nonpos_of_nonneg_of_nonpos qpos.le sourceInside.2)
      (fun i z member => mul_nonpos_of_nonneg_of_nonpos qpos.le (inWedge i z member).2)
      path first.1

/-- A moving ray that cannot escape has a full sequence of actual
first contacts, including contacts at reflecting endpoints. -/
theorem closed_infinite_path {n : ℕ} {ms : Fin n → Mirror} {start : Ray}
    (moving : start.direction≠(0,0)) (trapped : ¬EscapesWithReflectingTips ms start) :
    ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=start ∧
      ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j) := by
  classical
  let State := {a : Ray // a.direction≠(0,0) ∧ ¬EscapesWithReflectingTips ms a}
  have contact (s : State) : ∃ i t, ClosedFirst ms s.val i t := by
    apply ReflectingBranchCertificate.exists_first_of_contact
    by_contra none
    exact s.property.2 ⟨[],s.val,.nil _,s.property.1,fun j t hit => none ⟨j,t,hit⟩⟩
  choose i t first using contact
  let next (s : State) : State := ⟨afterHit s.val (ms (i s)) (t s),by
    constructor
    · intro zero
      have energy := ObtuseReturnPressure.conserve_motion (ms (i s)) s.val.direction
      change reflected (ms (i s)) s.val.direction=(0,0) at zero
      rw [zero] at energy
      have pos := ObtusePhaseTermination.energy_positive s.property.1
      simp [dot] at energy
      exact pos.ne energy
    · intro tail
      exact s.property.2 (ObtuseDirectTipEscape.reflect_and_escape (first s) tail)⟩
  let path : ℕ → State := Nat.rec ⟨start,moving,trapped⟩ (fun _ s => next s)
  exact ⟨fun j => (path j).val,fun j => i (path j),fun j => t (path j),rfl,
    fun j => ⟨first (path j),rfl⟩⟩

open MirrorWordUnfold MirrorEndpointEvents MirrorSlopeCells

private theorem first_agrees_at_depth {n : ℕ} {ms : Fin n → Mirror} {source : Point}
    {h u : ℝ} {depth : ℕ} (axis : h≠0) (regular : u∉endpointSlopes ms source depth)
    {prefixWord : List (Fin n)} {a : Ray} (path : Follows ms prefixWord ⟨source,(h,h*u)⟩ a)
    (size : prefixWord.length≤depth) (i : Fin n) (t : ℝ) :
    ClosedFirst ms a i t ↔ First ms a i t := by
  have agree (j : Fin n) (s : ℝ) : ClosedContact a (ms j) s ↔ Hit a (ms j) s := by
    refine ⟨?_,closed_contact_of_hit⟩
    intro closed
    by_contra absent
    exact regular (endpoint_slope_mem_of_prefix size axis path closed.1
      (reaches_endpoint_if_skipped closed absent))
  constructor
  · intro first
    exact ⟨(agree i t).mp first.1,fun j s early hit => first.2 j s early ((agree j s).mpr hit)⟩
  · intro first
    exact ⟨(agree i t).mpr first.1,fun j s early hit => first.2 j s early ((agree j s).mp hit)⟩

/-- The finite endpoint list at one depth suffices to compare every
word up to that depth under the two reflection rules. -/
theorem follows_agree_to_depth {n : ℕ} {ms : Fin n → Mirror} {source : Point}
    {h u : ℝ} {depth : ℕ} (axis : h≠0) (regular : u∉endpointSlopes ms source depth)
    {word : List (Fin n)} {a : Ray} (size : word.length≤depth) :
    ClosedFollows ms word ⟨source,(h,h*u)⟩ a ↔ Follows ms word ⟨source,(h,h*u)⟩ a := by
  have continued {prefixWord word : List (Fin n)} {a b : Ray}
      (before : Follows ms prefixWord ⟨source,(h,h*u)⟩ a)
      (fits : prefixWord.length+word.length≤depth) :
      ClosedFollows ms word a b ↔ Follows ms word a b := by
    constructor
    · intro closed
      induction closed generalizing prefixWord with
      | nil => exact .nil _
      | @hit i t rest a b first tail ih =>
        have same := (first_agrees_at_depth axis regular before (by omega) i t).mp first
        exact .hit same (ih (follows_append before (.hit same (.nil _))) (by simp at fits ⊢; omega))
    · intro interior
      induction interior generalizing prefixWord with
      | nil => exact .nil _
      | @hit i t rest a b first tail ih =>
        have same := (first_agrees_at_depth axis regular before (by omega) i t).mpr first
        exact .hit same (ih (follows_append before (.hit first (.nil _))) (by simp at fits ⊢; omega))
  exact continued (.nil _) (by simpa using size)

/-- Between consecutive cuts of one finite list, every direction
in the positive-horizontal chart has the same feasible reflecting-tip
words up to the selected depth. -/
theorem finite_closed_word_test {n : ℕ} (ms : Fin n → Mirror) (source : Point)
    (depth : ℕ) {u v : ℝ} (order : u≤v)
    (empty : ∀ x∈critical source ms depth ++ endpointSlopes ms source depth, x<u ∨ v<x)
    {word : List (Fin n)} (size : word.length≤depth) :
    (∃ a, ClosedFollows ms word ⟨source,(1,u)⟩ a) ↔
      (∃ a, ClosedFollows ms word ⟨source,(1,v)⟩ a) := by
  have uRegular : u∉endpointSlopes ms source depth := fun member =>
    (empty u (List.mem_append_right _ member)).elim (lt_irrefl u) (not_lt_of_ge order)
  have vRegular : v∉endpointSlopes ms source depth := fun member =>
    (empty v (List.mem_append_right _ member)).elim (not_lt_of_ge order) (lt_irrefl v)
  have atU (a : Ray) := follows_agree_to_depth one_ne_zero uRegular (a := a) size
  have atV (a : Ray) := follows_agree_to_depth one_ne_zero vRegular (a := a) size
  simp only [one_mul] at atU atV
  simp_rw [atU,atV]
  exact finite_word_test source ms depth u v order (fun x mem => empty x (List.mem_append_left _ mem))
    word size

/-- A finite cut list carries a common prefix with the specified
number of switches on any slope interval without a cut that contains
a nonescaping ray. The bound and cut list work across the entire chart. -/
theorem finite_angular_switch_cells {n : ℕ} {ms : Fin n → Mirror} {source : Point} {P Q : Fin n}
    (S : ℕ)
    (bounded : ∃ B : ℕ, ∀ {v : Point} (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      r 0=⟨source,v⟩ →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∃ switches : ℕ → ℕ, (∀ j≤S, switches j≤B ∧ (i (switches j)=P ∨ i (switches j)=Q)) ∧
        ∀ j<S, switches j<switches (j+1) ∧ i (switches (j+1))≠i (switches j)) :
    ∃ depth : ℕ, ∀ {u v : ℝ}, u≤v →
      (∀ x∈critical source ms depth ++ endpointSlopes ms source depth, x<u ∨ v<x) →
      ¬EscapesWithReflectingTips ms ⟨source,(1,u)⟩ →
      ∃ (word : List (Fin n)) (switches : ℕ → ℕ), word.length=depth ∧
        (∀ j≤S, word[switches j]? = some P ∨ word[switches j]? = some Q) ∧
        (∀ j<S, switches j<switches (j+1) ∧ word[switches (j+1)]? ≠ word[switches j]?) ∧
        ∀ w, u≤w → w≤v → ∃ a, ClosedFollows ms word ⟨source,(1,w)⟩ a := by
  obtain ⟨B,uniform⟩ := bounded
  let depth := B+1
  let cuts := critical source ms depth ++ endpointSlopes ms source depth
  refine ⟨depth,?_⟩
  intro u v order empty trapped
  have moving : ((1:ℝ),u)≠(0,0) := fun still => one_ne_zero (congrArg Prod.fst still)
  obtain ⟨r,i,t,initial,trace⟩ := closed_infinite_path moving trapped
  obtain ⟨switches,arrivals,alternating⟩ := uniform r i t initial trace
  let word := (List.range depth).map i
  have path : ClosedFollows ms word ⟨source,(1,u)⟩ (r depth) := by
    simpa only [word,initial,Nat.zero_add,List.range_eq_range'] using indexed_closed_block r i t trace 0 depth
  have length : word.length=depth := by simp [word]
  have atIndex (j : ℕ) (early : j≤S) : word[switches j]?=some (i (switches j)) := by
    have inside : switches j<depth := Nat.lt_succ_of_le (arrivals j early).1
    simp [word,inside]
  refine ⟨word,switches,length,?_,?_,?_⟩
  · intro j early
    rw [atIndex j early]
    rcases (arrivals j early).2 with left | right
    · exact .inl (congrArg some left)
    · exact .inr (congrArg some right)
  · intro j early
    obtain ⟨advance,changed⟩ := alternating j early
    rw [atIndex j early.le,atIndex (j+1) early]
    exact ⟨advance,fun eq => changed (Option.some.inj eq)⟩
  · intro w uw wv
    have noCut : ∀ x∈cuts, x<u ∨ w<x := fun x member =>
      (empty x member).imp id (wv.trans_lt ·)
    exact (finite_closed_word_test ms source depth uw noCut length.le).mp ⟨_,path⟩

/-- Outside a countable union of finite exceptional lists, a
nonescaping slope has a nonrepeating itinerary. Its prescribed
alternations can be seen in a common prefix throughout a neighborhood. -/
theorem regular_trapped_switch_neighborhood {n : ℕ} {ms : Fin n → Mirror}
    {source : Point} {P Q : Fin n} (S : ℕ)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (bounded : ∃ B : ℕ, ∀ {v : Point} (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      r 0=⟨source,v⟩ →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∃ switches : ℕ → ℕ, (∀ j≤S, switches j≤B ∧ (i (switches j)=P ∨ i (switches j)=Q)) ∧
        ∀ j<S, switches j<switches (j+1) ∧ i (switches (j+1))≠i (switches j)) :
    ∃ depth : ℕ, ∀ u : ℝ,
      (∀ k, u∉(critical source ms k ++ endpointSlopes ms source k) ++ MirrorWordAvoidance.slopes ms k) →
      ¬EscapesWithReflectingTips ms ⟨source,(1,u)⟩ →
      ¬RepeatsWithReflectingTips ms ⟨source,(1,u)⟩ ∧
        ∃ (ε : ℝ) (word : List (Fin n)) (switches : ℕ → ℕ), 0<ε ∧ word.length=depth ∧
          (∀ j≤S, word[switches j]? = some P ∨ word[switches j]? = some Q) ∧
          (∀ j<S, switches j<switches (j+1) ∧ word[switches (j+1)]? ≠ word[switches j]?) ∧
          ∀ w, |w-u|<ε → ∃ a, ClosedFollows ms word ⟨source,(1,w)⟩ a := by
  obtain ⟨depth,cells⟩ := finite_angular_switch_cells S bounded
  refine ⟨depth,?_⟩
  intro u avoids trapped
  have regular (k : ℕ) : u∉endpointSlopes ms source k := fun member =>
    avoids k (List.mem_append_left _ (List.mem_append_right _ member))
  have aperiodic := MirrorWordAvoidance.nonrepeating_of_avoids ms source u different disjoint
    (fun k member => avoids k (List.mem_append_right _ member))
  have agreed := repetition_agrees (h := (1:ℝ)) one_ne_zero regular
  rw [one_mul] at agreed
  refine ⟨fun repeated => aperiodic (agreed.mp repeated),?_⟩
  let cuts := critical source ms depth ++ endpointSlopes ms source depth
  have noCut : u∉cuts := fun member => avoids depth (List.mem_append_left _ member)
  have apart (x : ℝ) (mem : x∈cuts) : x<u ∨ u<x :=
    lt_or_gt_of_ne (fun eq => noCut (eq ▸ mem))
  obtain ⟨word,switches,length,visits,changes,common⟩ := cells le_rfl apart trapped
  have atU := common u le_rfl le_rfl
  obtain ⟨ε,pos,clear⟩ := cut_clearance cuts u noCut
  refine ⟨ε,word,switches,pos,length,visits,changes,?_⟩
  intro w nearby
  rcases le_total u w with order | order
  · have empty (x : ℝ) (mem : x∈cuts) : x<u ∨ w<x := by
      by_contra! between
      have distance := clear x mem
      rw [abs_of_nonpos (sub_nonpos.mpr between.1)] at distance
      rw [abs_of_nonneg (sub_nonneg.mpr order)] at nearby
      linarith only [distance,nearby,between.2]
    exact (finite_closed_word_test ms source depth order empty length.le).mp atU
  · have empty (x : ℝ) (mem : x∈cuts) : x<w ∨ u<x := by
      by_contra! between
      have distance := clear x mem
      rw [abs_of_nonneg (sub_nonneg.mpr between.2)] at distance
      rw [abs_of_nonpos (sub_nonpos.mpr order)] at nearby
      linarith only [distance,nearby,between.1]
    exact (finite_closed_word_test ms source depth order empty length.le).mpr atU

/-- For disjoint segments in a bounded slope chart, a cut-free
interval containing a trapped launch has width of order at most the
inverse depth. This applies without the inward-incidence hypotheses. -/
theorem cut_free_trapped_angular_width {n : ℕ} (ms : Fin n → Mirror)
    (M : ℝ) (nonnegative : 0≤M)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ A : ℝ, 0<A ∧ ∀ (source : Point) {u v : ℝ} {depth : ℕ},
      |u|≤M → |v|≤M → u≤v → 0<depth →
      (∀ x∈critical source ms depth ++ endpointSlopes ms source depth, x<u ∨ v<x) →
      ¬EscapesWithReflectingTips ms ⟨source,(1,u)⟩ →
      ((depth:ℝ)-1)*(v-u)≤A := by
  obtain ⟨A,positive,width⟩ := MirrorWordSpread.shared_word_bound ms M nonnegative different disjoint
  refine ⟨A,positive,?_⟩
  intro source u v depth uBound vBound order depthPos empty trapped
  have moving : ((1:ℝ),u)≠(0,0) := fun still => one_ne_zero (congrArg Prod.fst still)
  obtain ⟨r,i,t,initial,trace⟩ := closed_infinite_path moving trapped
  let word := (List.range depth).map i
  have length : word.length=depth := by simp [word]
  have nonempty : word≠[] := by
    intro nil
    rw [nil,List.length_nil] at length
    omega
  have path : ClosedFollows ms word ⟨source,(1,u)⟩ (r depth) := by
    simpa only [word,initial,Nat.zero_add,List.range_eq_range'] using indexed_closed_block r i t trace 0 depth
  obtain ⟨stop,other⟩ := (finite_closed_word_test ms source depth order empty length.le).mp ⟨_,path⟩
  have uRegular : u∉endpointSlopes ms source depth := fun member =>
    (empty u (List.mem_append_right _ member)).elim (lt_irrefl u) (not_lt_of_ge order)
  have vRegular : v∉endpointSlopes ms source depth := fun member =>
    (empty v (List.mem_append_right _ member)).elim (not_lt_of_ge order) (lt_irrefl v)
  have uOpen := (follows_agree_to_depth one_ne_zero uRegular length.le).mp (by simpa using path)
  have vOpen := (follows_agree_to_depth one_ne_zero vRegular length.le).mp (by simpa using other)
  have result := width source u v uBound vBound word (r depth) stop nonempty
    (by simpa only [one_mul] using uOpen) (by simpa only [one_mul] using vOpen)
  rwa [length,abs_sub_comm u v,abs_of_nonneg (sub_nonneg.mpr order)] at result

#print axioms indexed_one_tilt_bound
#print axioms uniform_reflecting_switch_depth
#print axioms uniform_switch_depth_in_closed_wedge
#print axioms closed_infinite_path
#print axioms finite_closed_word_test
#print axioms finite_angular_switch_cells
#print axioms regular_trapped_switch_neighborhood
#print axioms cut_free_trapped_angular_width

end OMA.S_mo_286155.ObtuseReflectingSwitchDepth
