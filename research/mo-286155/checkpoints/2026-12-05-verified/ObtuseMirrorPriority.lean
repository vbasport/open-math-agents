import ObtuseEndpointOnlyCells

namespace OMA.S_mo_286155.ObtuseMirrorPriority

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open MirrorSlopeSigns MirrorSlopePaths MirrorSlopeCells ObtusePrefixSlopeCells ObtuseEndpointOnlyCells
open ObtuseReflectingEndpointNeighborhood

private theorem insert_priority {α : Type*} (earlier : α → α → Prop)
    (irrefl : ∀ a, ¬earlier a a) (pivot : α) (items : List α)
    (ordered : items.Pairwise fun a b => ¬earlier b a)
    (shortcut : ∀ a∈items, ∀ b∈items, earlier a pivot → earlier pivot b → earlier a b) :
    ∃ result : List α, result.Perm (pivot::items) ∧ result.Pairwise fun a b => ¬earlier b a := by
  classical
  induction items with
  | nil => exact ⟨[pivot],List.Perm.refl _,by simp⟩
  | cons first rest ih =>
    have ⟨against,sorted⟩ := List.pairwise_cons.mp ordered
    by_cases place : earlier pivot first
    · refine ⟨pivot::first::rest,List.Perm.refl _,List.pairwise_cons.mpr ⟨?_,ordered⟩⟩
      intro a member back
      have contradiction := shortcut a member first (by simp) back place
      rcases List.mem_cons.mp member with rfl | later
      · exact irrefl _ contradiction
      · exact against a later contradiction
    · obtain ⟨out,perm,short⟩ := ih sorted
        (fun a ha b hb => shortcut a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      refine ⟨first::out,(List.Perm.cons first perm).trans (List.Perm.swap pivot first rest),
        List.pairwise_cons.mpr ⟨?_,short⟩⟩
      intro a mem
      rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | later
      · exact place
      · exact against a later

private theorem choose_minimum {α : Type*} (right : α → ℝ) (items : List α)
    (nonempty : items≠[]) : ∃ p∈items, ∀ a∈items, right p≤right a := by
  induction items with
  | nil => exact (nonempty rfl).elim
  | cons first rest ih =>
    by_cases empty : rest=[]
    · subst rest
      refine ⟨first,by simp,fun a ha => ?_⟩
      have equal : a=first := by simpa using ha
      rw [equal]
    · obtain ⟨p,mem,minimum⟩ := ih empty
      rcases le_total (right first) (right p) with order | order
      · refine ⟨first,by simp,fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | later
        · exact le_rfl
        · exact order.trans (minimum a later)
      · refine ⟨p,List.mem_cons_of_mem _ mem,fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | later
        · exact order
        · exact minimum a later

private theorem priority_of_shortcuts {α : Type*} [DecidableEq α] (earlier : α → α → Prop)
    (right : α → ℝ) (irrefl : ∀ a, ¬earlier a a)
    (shortcut : ∀ p a b, right p≤right a → right p≤right b → earlier a p → earlier p b → earlier a b)
    (items : List α) :
    ∃ result : List α, result.Perm items ∧ result.Pairwise fun a b => ¬earlier b a := by
  have sort (size : ℕ) :
      ∀ items : List α, items.length=size →
        ∃ result : List α, result.Perm items ∧ result.Pairwise fun a b => ¬earlier b a := by
    induction size using Nat.strong_induction_on with
    | h size ih =>
      intro items length
      by_cases empty : items=[]
      · subst items
        exact ⟨[],List.Perm.refl _,by simp⟩
      obtain ⟨p,mem,minimum⟩ := choose_minimum right items empty
      let rest := items.erase p
      have extract : items.Perm (p::rest) := List.perm_cons_erase mem
      have smaller : rest.length<size := by
        have count := extract.length_eq
        simp only [List.length_cons,length] at count
        omega
      obtain ⟨sorted,perm,good⟩ := ih rest.length smaller rest rfl
      have inOriginal (a : α) (inside : a∈sorted) : a∈items :=
        (extract.mem_iff.mpr (List.mem_cons_of_mem _ (perm.mem_iff.mp inside)))
      obtain ⟨result,insert,ordered⟩ := insert_priority earlier irrefl p sorted good
        (fun a ha b hb => shortcut p a b (minimum a (inOriginal a ha)) (minimum b (inOriginal b hb)))
      exact ⟨result,insert.trans ((List.Perm.cons _ perm).trans extract.symm),ordered⟩
  exact sort items.length items rfl

private noncomputable def affineCap (f : Affine) (hi : ℝ) : ℝ :=
  if f.rate<0 then min hi (-f.offset/f.rate) else hi

private theorem affine_cap_bounds {f : Affine} {sample hi : ℝ}
    (fits : sample≤hi) (valid : 0≤f.eval sample) :
    sample≤affineCap f hi ∧ affineCap f hi≤hi ∧
      (∀ x, sample≤x → x≤affineCap f hi → 0≤f.eval x) ∧
      ∀ x, x≤hi → 0≤f.eval x → x≤affineCap f hi := by
  unfold affineCap
  split
  next declining =>
    have equivalence (x : ℝ) : 0≤f.eval x ↔ x≤ -f.offset/f.rate := by
      rw [le_div_iff_of_neg declining]
      dsimp [Affine.eval]
      constructor <;> intro h <;> linarith only [h]
    exact ⟨le_min fits ((equivalence sample).mp valid),min_le_left _ _,
      fun x _ inside => (equivalence x).mpr (inside.trans (min_le_right _ _)),
      fun x inside value => le_min inside ((equivalence x).mp value)⟩
  next nonnegative =>
    exact ⟨fits,le_rfl,fun x after _ => valid.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left after (le_of_not_gt nonnegative)) _),
      fun _ bound _ => bound⟩

private noncomputable def signedTipForm (o p : Point) (sign : ℝ) : Affine :=
  ⟨sign*(p.2-o.2),sign*(o.1-p.1)⟩

private theorem signed_tip_eval (o p : Point) (sign u : ℝ) :
    (signedTipForm o p sign).eval u=sign*(p.2-o.2-u*(p.1-o.1)) := by
  dsimp [signedTipForm,Affine.eval]
  ring

/-- A mirror reached in a bounded chart has a largest slope that
reaches it within the chart. The extremal contact can be a tip. -/
theorem last_contact_slope {o : Point} {m : Mirror} {lo hi u : ℝ}
    (inChart : u∈Set.Icc lo hi)
    (contact : ClosedContact ⟨o,(1,u)⟩ m (time o m u)) :
    ∃ right∈Set.Icc lo hi, ClosedContact ⟨o,(1,right)⟩ m (time o m right) ∧
      ∀ x∈Set.Icc lo hi, ClosedContact ⟨o,(1,x)⟩ m (time o m x) → x≤right := by
  have build (p q : Affine) (first : 0≤p.eval u) (second : 0≤q.eval u)
      (tests : ∀ x, ClosedContact ⟨o,(1,x)⟩ m (time o m x) ↔ 0≤p.eval x ∧ 0≤q.eval x) :
      ∃ right∈Set.Icc lo hi, ClosedContact ⟨o,(1,right)⟩ m (time o m right) ∧
        ∀ x∈Set.Icc lo hi, ClosedContact ⟨o,(1,x)⟩ m (time o m x) → x≤right := by
    obtain ⟨pLow,pHigh,pBelow,pAbove⟩ := affine_cap_bounds inChart.2 first
    obtain ⟨qLow,qHigh,qBelow,qAbove⟩ := affine_cap_bounds inChart.2 second
    let right := min (affineCap p hi) (affineCap q hi)
    have sampleBelow : u≤right := le_min pLow qLow
    refine ⟨right,⟨inChart.1.trans sampleBelow,(min_le_left _ _).trans pHigh⟩,
      (tests right).mpr ⟨pBelow _ sampleBelow (min_le_left _ _),qBelow _ sampleBelow (min_le_right _ _)⟩,
      fun x inside hit => ?_⟩
    obtain ⟨pPos,qPos⟩ := (tests x).mp hit
    exact le_min (pAbove _ inside.2 pPos) (qAbove _ inside.2 qPos)
  rcases (closed_contact_iff_oriented_tip_signs o m u).mp contact with ⟨pos,l,r⟩ | ⟨neg,r,l⟩
  · apply build (signedTipForm o m.startPoint (-1)) (signedTipForm o m.endPoint 1)
    · simpa only [signed_tip_eval,neg_one_mul,neg_nonneg,left] using l
    · simpa only [signed_tip_eval,one_mul,right] using r
    · intro x
      simp [closed_contact_iff_oriented_tip_signs,signed_tip_eval,left,right,pos,pos.not_gt]
  · apply build (signedTipForm o m.startPoint 1) (signedTipForm o m.endPoint (-1))
    · simpa only [signed_tip_eval,one_mul,left] using l
    · simpa only [signed_tip_eval,neg_one_mul,neg_nonneg,right] using r
    · intro x
      rw [closed_contact_iff_oriented_tip_signs,signed_tip_eval,signed_tip_eval]
      simp only [neg,neg.not_gt,false_and,false_or,true_and,one_mul,neg_one_mul,neg_nonneg,left,right,and_comm]

/-- Indicates that the source's launch at a slope reaches one
mirror of the unfolded scene at positive time. -/
def Present {n : ℕ} (o : Point) (M : Fin n → Mirror) (u : ℝ) (i : Fin n) : Prop :=
  ClosedContact ⟨o,(1,u)⟩ (M i) (time o (M i) u)

private def BeforeOnChart {n : ℕ} (o : Point) (M : Fin n → Mirror) (lo hi : ℝ) (i j : Fin n) : Prop :=
  ∃ x∈Set.Icc lo hi, Present o M x i ∧ Present o M x j ∧ time o (M i) x<time o (M j) x

private theorem earlier_at_shared_slope {n : ℕ} {o : Point} {M : Fin n → Mirror}
    (disjoint : ∀ i j, i≠j → Disjoint (M i).closedSegment (M j).closedSegment)
    {lo hi x : ℝ} {i j : Fin n} (witness : BeforeOnChart o M lo hi i j)
    (hitI : Present o M x i) (hitJ : Present o M x j) :
    time o (M i) x<time o (M j) x := by
  obtain ⟨u,_,uI,uJ,earlier⟩ := witness
  rcases le_total u x with forward | backward
  · exact (contact_order_constant o M disjoint forward (fun t low high =>
      ⟨closed_contact_slope_interval low high uI hitI,closed_contact_slope_interval low high uJ hitJ⟩)).mp earlier
  · exact (contact_order_constant o M disjoint backward (fun t low high =>
      ⟨closed_contact_slope_interval low high hitI uI,closed_contact_slope_interval low high hitJ uJ⟩)).mpr earlier

/-- One priority list orders all simultaneous contacts for every
slope in a bounded chart. Reaching an endpoint is included. -/
theorem common_mirror_priority {n : ℕ} (o : Point) (M : Fin n → Mirror) (lo hi : ℝ)
    (disjoint : ∀ i j, i≠j → Disjoint (M i).closedSegment (M j).closedSegment) :
    ∃ order : List (Fin n), order.Perm (List.finRange n) ∧
      order.Pairwise (fun i j => ∀ u∈Set.Icc lo hi, Present o M u i →
        Present o M u j → time o (M i) u≤time o (M j) u) := by
  classical
  let active (i : Fin n) := ∃ x∈Set.Icc lo hi, Present o M x i
  have extrema (i : Fin n) : ∃ right,
      active i → right∈Set.Icc lo hi ∧ Present o M right i ∧
        ∀ x∈Set.Icc lo hi, Present o M x i → x≤right := by
    by_cases hits : active i
    · obtain ⟨x,inside,contact⟩ := hits
      obtain ⟨right,hr,present,maximal⟩ := last_contact_slope inside contact
      exact ⟨right,fun _ => ⟨hr,present,maximal⟩⟩
    · exact ⟨lo,fun yes => (hits yes).elim⟩
  choose right certified using extrema
  let earlier := BeforeOnChart o M lo hi
  have irrefl (i : Fin n) : ¬earlier i i := by
    rintro ⟨x,_,_,_,same⟩
    exact (lt_irrefl _) same
  have shortcut (p a b : Fin n) (pa : right p≤right a) (pb : right p≤right b)
      (above : earlier a p) (below : earlier p b) : earlier a b := by
    have incoming := above
    have outgoing := below
    obtain ⟨x,xInside,atA,atP,_⟩ := incoming
    obtain ⟨y,yInside,atP',atB,_⟩ := outgoing
    obtain ⟨pInside,pHit,pMax⟩ := certified p ⟨x,xInside,atP⟩
    have aHit := (certified a ⟨x,xInside,atA⟩).2.1
    have bHit := (certified b ⟨y,yInside,atB⟩).2.1
    have shareA := closed_contact_slope_interval (pMax x xInside atP) pa atA aHit
    have shareB := closed_contact_slope_interval (pMax y yInside atP') pb atB bHit
    exact ⟨right p,pInside,shareA,shareB,
      (earlier_at_shared_slope disjoint above shareA pHit).trans (earlier_at_shared_slope disjoint below pHit shareB)⟩
  obtain ⟨order,perm,sorted⟩ := priority_of_shortcuts earlier right irrefl shortcut (List.finRange n)
  exact ⟨order,perm,sorted.imp (fun absent u inside first last =>
    le_of_not_gt (fun reversed => absent ⟨u,inside,last,first,reversed⟩))⟩

/-- Find the first physical hit by scanning a priority list from
the unfolded checkpoint. Entries encountered earlier can be skipped
when they miss the ray or their absolute time precedes the cursor. -/
theorem first_of_priority_scan {n : ℕ} {ms : Fin n → Mirror}
    {word before suffix : List (Fin n)} {o : Point} {u T : ℝ} {a : Ray} {i : Fin n}
    (state : ClosedCheckpoint ms word o 1 u a T)
    (covers : (before++i::suffix).Perm (List.finRange n))
    (sorted : (before++i::suffix).Pairwise (fun j k => Present o (copy ms word) u j →
      Present o (copy ms word) u k → time o (copy ms word j) u≤time o (copy ms word k) u))
    (skip : ∀ j∈before, Present o (copy ms word) u j → time o (copy ms word j) u≤T)
    (hit : Present o (copy ms word) u i) (later : T<time o (copy ms word i) u) :
    ClosedFirst ms a i (time o (copy ms word i) u-T) := by
  let t := time o (copy ms word i) u-T
  have atI : ClosedContact a (ms i) t := by
    apply (closed_chart_contact state (sub_pos.mpr later) i).mpr
    rw [show T+t=time o (copy ms word i) u by dsimp [t]; ring]
    exact hit
  refine ⟨atI,fun j s early competitor => ?_⟩
  have mapped := (closed_chart_contact state competitor.1 j).mp competitor
  have eq := (closed_chart_test.mp mapped).2.1
  have canonical : Present o (copy ms word) u j := by unfold Present; rw [←eq]; exact mapped
  have reached : j∈before++i::suffix := covers.mem_iff.mpr (List.mem_finRange _)
  rcases List.mem_append.mp reached with passed | remaining
  · have ruledOut := skip j passed canonical
    linarith only [ruledOut,eq,competitor.1]
  · have inner := (List.pairwise_append.mp sorted).2.1
    rcases List.mem_cons.mp remaining with rfl | behind
    · change s<t at early
      dsimp [t] at early
      linarith only [early,eq]
    · have ordered := (List.pairwise_cons.mp inner).1 j behind hit canonical
      change s<t at early
      dsimp [t] at early
      linarith only [early,ordered,eq]

/-- Once the current checkpoint is on a mirror in the priority
list, the next hit is the first present mirror after it. -/
theorem first_after_previous_in_priority {n : ℕ} {ms : Fin n → Mirror}
    {word before between after : List (Fin n)} {o : Point} {u T : ℝ} {a : Ray} {j i : Fin n}
    (state : ClosedCheckpoint ms word o 1 u a T) (last : some j=word.getLast?) (unequal : j≠i)
    (disjoint : ∀ p q, p≠q → Disjoint (ms p).closedSegment (ms q).closedSegment)
    (covers : (before++j::(between++i::after)).Perm (List.finRange n))
    (sorted : (before++j::(between++i::after)).Pairwise (fun p q => Present o (copy ms word) u p →
      Present o (copy ms word) u q → time o (copy ms word p) u≤time o (copy ms word q) u))
    (missing : ∀ k∈between, ¬Present o (copy ms word) u k)
    (present : Present o (copy ms word) u i) :
    ClosedFirst ms a i (time o (copy ms word i) u-T) := by
  have previous := state.previous_hit j last
  have eq := (closed_chart_test.mp previous).2.1
  have previousPresent : Present o (copy ms word) u j := by unfold Present; rw [←eq]; exact previous
  have tail := (List.pairwise_append.mp sorted).2.1
  have beforePrevious := (List.pairwise_append.mp sorted).2.2
  have beforeTarget := (List.pairwise_cons.mp tail).1 i
    (List.mem_append_right _ (by simp)) previousPresent present
  have unfoldedDisjoint : Disjoint (copy ms word j).closedSegment (copy ms word i).closedSegment :=
    (MirrorFrame.map_disjoint (frame (word.map ms)) (ms j) (ms i)).mpr (disjoint j i unequal)
  have avoidTie : time o (copy ms word j) u≠time o (copy ms word i) u := by
    intro equal
    have onI := present.2.1
    rw [←equal] at onI
    exact Set.disjoint_left.mp unfoldedDisjoint previousPresent.2.1 onI
  have later : T<time o (copy ms word i) u := eq.symm ▸ lt_of_le_of_ne beforeTarget avoidTie
  have split : before++j::(between++i::after)=(before++j::between)++i::after := by
    simp only [List.append_assoc,List.cons_append]
  rw [split] at covers sorted
  apply first_of_priority_scan state covers sorted _ present later
  intro k passed hit
  rcases List.mem_append.mp passed with earlier | later
  · have comparison := beforePrevious
      k earlier j (List.mem_cons_self ..) hit previousPresent
    exact comparison.trans_eq eq.symm
  · rcases List.mem_cons.mp later with rfl | skipped
    · exact eq.symm.le
    · exact (missing k skipped hit).elim

/-- An outgoing ray is clear if no present mirror follows the
previous reflection in the priority list. -/
theorem clear_after_previous_in_priority {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {u T : ℝ} {a : Ray} {j : Fin n}
    (state : ClosedCheckpoint ms word o 1 u a T) (last : some j=word.getLast?)
    (covers : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun p q => Present o (copy ms word) u p →
      Present o (copy ms word) u q → time o (copy ms word p) u≤time o (copy ms word q) u))
    (missing : ∀ k∈after, ¬Present o (copy ms word) u k) :
    ∀ k s, ¬ClosedContact a (ms k) s := by
  intro k s contact
  have previous := state.previous_hit j last
  have previousTime := (closed_chart_test.mp previous).2.1
  have previousPresent : Present o (copy ms word) u j := by
    unfold Present
    rw [←previousTime]
    exact previous
  have mapped := (closed_chart_contact state contact.1 k).mp contact
  have eq := (closed_chart_test.mp mapped).2.1
  have present : Present o (copy ms word) u k := by
    unfold Present
    rw [←eq]
    exact mapped
  have reached : k∈before++j::after := covers.mem_iff.mpr (List.mem_finRange _)
  rcases List.mem_append.mp reached with earlier | remaining
  · have order := (List.pairwise_append.mp sorted).2.2
      k earlier j (List.mem_cons_self ..) present previousPresent
    linarith only [order,eq,previousTime,contact.1]
  · rcases List.mem_cons.mp remaining with rfl | beyond
    · linarith only [eq,previousTime,contact.1]
    · exact missing k beyond present

#print axioms clear_after_previous_in_priority
#print axioms first_after_previous_in_priority
#print axioms first_of_priority_scan
#print axioms common_mirror_priority
#print axioms last_contact_slope

end OMA.S_mo_286155.ObtuseMirrorPriority
