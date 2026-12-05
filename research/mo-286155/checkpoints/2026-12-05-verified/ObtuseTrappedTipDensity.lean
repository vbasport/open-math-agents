import ObtuseReflectingStateClosure

namespace OMA.S_mo_286155.ObtuseTrappedTipDensity

open MirrorTipConventions MirrorWordUnfold MirrorEndpointEvents MirrorClearPath
open MirrorWordAvoidance MirrorWordSpread MirrorSeparation

/-- A launch reaches its first transverse tip before the
specified number of reflections. The itinerary is physical
under the reflecting-tip rule up to and including the hit. -/
def FirstTipBefore {n : ℕ} (ms : Fin n → Mirror) (r : Ray) (depth : ℕ) : Prop :=
  ∃ word a i t, word.length<depth ∧ FirstEndpoint ms r word a i t

theorem first_tip_before_reflects {n : ℕ} {ms : Fin n → Mirror} {r : Ray} {depth : ℕ}
    (event : FirstTipBefore ms r depth) :
    ∃ word a i t, word.length<depth ∧ ClosedFollows ms (word++[i]) r (afterHit a (ms i) t) ∧
      (advance a.origin a.direction t=(ms i).startPoint ∨ advance a.origin a.direction t=(ms i).endPoint) := by
  obtain ⟨word,a,i,t,early,tip⟩ := event
  exact ⟨word,a,i,t,early,first_endpoint_reflects_with_tips tip,tip.endpoint⟩

private theorem trapped_gives_no_clear_escape {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    (trapped : ¬EscapesWithReflectingTips ms r) : ¬ClearEscape ms r := by
  rintro ⟨_,_,path,moving,final⟩
  exact trapped (both_escape_of_clear_prefix path moving final).1

/-- The geometric bound on a common reflection word also bounds
the width of any trapped slope interval without an actual first
reflecting tip through a prescribed depth. -/
theorem quantitative_first_reflecting_tip {n : ℕ} (ms : Fin n → Mirror)
    (M : ℝ) (nonnegative : 0≤M)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ A>0, ∀ o : Point, (∀ k, o∉(ms k).closedSegment) →
      ∀ {a b : ℝ} {depth : ℕ}, a≤b → |a|≤M → |b|≤M →
      (∀ u, a≤u → u≤b → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) →
      A<((depth:ℝ)-1)*(b-a) → ∃ u, a≤u ∧ u≤b ∧ FirstTipBefore ms ⟨o,(1,u)⟩ depth := by
  obtain ⟨A,pos,bound⟩ := shared_word_bound ms M nonnegative different disjoint
  refine ⟨A,pos,fun o outside a b depth ordered aBound bBound trapped wide => ?_⟩
  have separate (word : List (Fin n)) (size : word.length=depth) :
      ¬∃ s z, Follows ms word ⟨o,(1,a)⟩ s ∧ Follows ms word ⟨o,(1,b)⟩ z := by
    rintro ⟨s,z,left,right⟩
    have nonempty : word≠[] := by
      intro empty
      have zero : depth=0 := by simpa [empty] using size.symm
      rw [zero] at wide
      push_cast at wide
      nlinarith only [wide,ordered,pos]
    have narrow := bound o a b aBound bBound word s z nonempty left right
    rw [size,abs_of_nonpos (sub_nonpos.mpr ordered),neg_sub] at narrow
    exact wide.not_ge narrow
  exact first_endpoint_of_separation ms o ordered depth outside disjoint
    (fun u low high => trapped_gives_no_clear_escape (trapped u low high)) separate

private theorem subinterval_avoiding_list (xs : List ℝ) {lo hi : ℝ} (width : lo<hi) :
    ∃ a b, lo<a ∧ a<b ∧ b<hi ∧ ∀ u, a≤u → u≤b → u∉xs := by
  induction xs with
  | nil =>
    refine ⟨(2*lo+hi)/3,(lo+2*hi)/3,by linarith,by linarith,by linarith,by simp⟩
  | cons first rest ih =>
    obtain ⟨a,b,left,inside,right,avoids⟩ := ih
    let mid := (a+b)/2
    have leftHalf : a<mid := by dsimp [mid]; linarith only [inside]
    have rightHalf : mid<b := by dsimp [mid]; linarith only [inside]
    by_cases after : mid≤first
    · let endPoint := (a+mid)/2
      have fit : a<endPoint := by dsimp [endPoint]; linarith only [leftHalf]
      have before : endPoint<mid := by dsimp [endPoint]; linarith only [leftHalf]
      refine ⟨a,endPoint,left,fit,(before.trans rightHalf).trans right,fun u lower upper member => ?_⟩
      rcases List.mem_cons.mp member with rfl | old
      · exact (before.trans_le after).not_ge upper
      · exact avoids u lower (upper.trans (before.trans rightHalf).le) old
    · let startPoint := (mid+b)/2
      have fit : startPoint<b := by dsimp [startPoint]; linarith only [rightHalf]
      have later : mid<startPoint := by dsimp [startPoint]; linarith only [rightHalf]
      refine ⟨startPoint,b,left.trans (leftHalf.trans later),fit,right,fun u lower upper member => ?_⟩
      rcases List.mem_cons.mp member with rfl | old
      · exact ((lt_of_not_ge after).trans later).not_ge lower
      · exact avoids u ((leftHalf.trans later).le.trans lower) upper old

/-- Every trapped open interval contains launches whose first
actual reflecting tip occurs after any prescribed finite horizon. -/
theorem first_reflecting_tip_arbitrarily_late_in_interval {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) (horizon : ℕ) :
    ∃ u, lo<u ∧ u<hi ∧ ∃ word a i t, horizon<word.length ∧
      FirstEndpoint ms ⟨o,(1,u)⟩ word a i t := by
  obtain ⟨a,b,left,inside,right,avoids⟩ := subinterval_avoiding_list (endpointSlopes ms o horizon) width
  obtain ⟨depth,separate⟩ := separates_slopes ms different disjoint o a b inside.ne
  obtain ⟨u,lower,upper,word,z,i,t,_,event⟩ := first_endpoint_of_separation ms o inside.le depth
    outside disjoint (fun u low high => trapped_gives_no_clear_escape
      (trapped u (left.trans_le low) (high.trans_lt right))) (fun w length => separate w length.ge)
  refine ⟨u,left.trans_le lower,upper.trans_lt right,word,z,i,t,?_ ,event⟩
  by_contra! early
  exact avoids u lower upper (first_endpoint_slope_mem early event)

private theorem one_label_has_dense_late_witnesses {α : Type*} (labels : List α)
    (reaches : α → ℕ → ℝ → Prop)
    (monotone : ∀ label {early late u}, early≤late → reaches label late u → reaches label early u)
    {lo hi : ℝ} (width : lo<hi)
    (covered : ∀ a b, lo≤a → a<b → b≤hi → ∀ depth,
      ∃ label∈labels, ∃ u, a<u ∧ u<b ∧ reaches label depth u) :
    ∃ label∈labels, ∃ lower upper, lo≤lower ∧ lower<upper ∧ upper≤hi ∧
      ∀ a b, lower≤a → a<b → b≤upper → ∀ depth, ∃ u, a<u ∧ u<b ∧ reaches label depth u := by
  induction labels generalizing lo hi with
  | nil =>
    obtain ⟨label,impossible,_⟩ := covered lo hi le_rfl width le_rfl 0
    exact (List.not_mem_nil impossible).elim
  | cons first rest ih =>
    by_cases dense : ∀ a b, lo≤a → a<b → b≤hi → ∀ depth, ∃ u, a<u ∧ u<b ∧ reaches first depth u
    · exact ⟨first,List.mem_cons_self,lo,hi,le_rfl,width,le_rfl,dense⟩
    push Not at dense
    obtain ⟨left,right,loLeft,ordered,rightHi,stop,absent⟩ := dense
    have remaining (a b : ℝ) (aLeft : left≤a) (ab : a<b) (bRight : b≤right) (depth : ℕ) :
        ∃ label∈rest, ∃ u, a<u ∧ u<b ∧ reaches label depth u := by
      obtain ⟨label,listed,u,au,ub,event⟩ :=
        covered a b (loLeft.trans aLeft) ab (bRight.trans rightHi) (max depth stop)
      have other : label≠first := by
        intro same
        subst label
        exact absent u (aLeft.trans_lt au) (ub.trans_le bRight)
          (monotone first (le_max_right _ _) event)
      exact ⟨label,(List.mem_cons.mp listed).resolve_left other,u,au,ub,monotone label (le_max_left _ _) event⟩
    obtain ⟨label,listed,lower,upper,lowerEdge,positive,upperEdge,answer⟩ := ih ordered remaining
    exact ⟨label,List.mem_cons_of_mem _ listed,lower,upper,loLeft.trans lowerEdge,positive,
      upperEdge.trans rightHi,answer⟩

/-- In a trapped launch interval, some fixed physical tip accounts
for arbitrarily late first reflecting tips densely on a subinterval. -/
theorem one_tip_has_dense_late_contacts {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) :
    ∃ (j : Fin n) (tip : Bool) (lower upper : ℝ), lo≤lower ∧ lower<upper ∧ upper≤hi ∧
      ∀ a b, lower≤a → a<b → b≤upper → ∀ depth : ℕ, ∃ u, a<u ∧ u<b ∧
        ∃ word z t, depth<word.length ∧ FirstEndpoint ms ⟨o,(1,u)⟩ word z j t ∧
          advance z.origin z.direction t=(if tip then (ms j).endPoint else (ms j).startPoint) := by
  let labels := (List.finRange n).flatMap (fun i => [(i,false),(i,true)])
  let reaches (label : Fin n × Bool) (depth : ℕ) (u : ℝ) :=
    ∃ word z t, depth<word.length ∧ FirstEndpoint ms ⟨o,(1,u)⟩ word z label.1 t ∧
      advance z.origin z.direction t=(if label.2 then (ms label.1).endPoint else (ms label.1).startPoint)
  have monotone (label : Fin n × Bool) {early late : ℕ} {u : ℝ} (ordered : early≤late)
      (found : reaches label late u) : reaches label early u := by
    obtain ⟨word,z,t,after,event,point⟩ := found
    exact ⟨word,z,t,ordered.trans_lt after,event,point⟩
  have covered (a b : ℝ) (left : lo≤a) (interval : a<b) (right : b≤hi) (depth : ℕ) :
      ∃ label∈labels, ∃ u, a<u ∧ u<b ∧ reaches label depth u := by
    obtain ⟨u,loU,uHi,word,z,j,t,late,event⟩ := first_reflecting_tip_arbitrarily_late_in_interval ms o interval
      outside different disjoint (fun u mid high => trapped u (left.trans_lt mid) (high.trans_le right)) depth
    rcases event.endpoint with first | last
    · refine ⟨(j,false),List.mem_flatMap.mpr ⟨j,by simp,by simp⟩,
        u,loU,uHi,word,z,t,late,event,?_⟩
      simpa only [Bool.false_eq_true,if_false] using first
    · refine ⟨(j,true),List.mem_flatMap.mpr ⟨j,by simp,by simp⟩,
        u,loU,uHi,word,z,t,late,event,?_⟩
      simpa only [if_true] using last
  obtain ⟨⟨j,tip⟩,_,lower,upper,left,ordered,right,dense⟩ :=
    one_label_has_dense_late_witnesses labels reaches @monotone width covered
  exact ⟨j,tip,lower,upper,left,ordered,right,dense⟩

open MirrorEndpointPerturbation ObtuseReflectingEndpointNeighborhood
open ObtuseReflectingStateClosure ObtuseGenericSourceClosedTrace MirrorDoubleTip ObtuseFarTargetSource

private theorem one_sided_closed_interval {u a b σ δ : ℝ}
    (lower : a<u) (upper : u<b) (side : σ≠0) (pos : 0<δ) :
    ∃ left right, a<left ∧ left<right ∧ right<b ∧
      ∀ v, left≤v → v≤right → |v-u|<δ ∧ 0<σ*(v-u) := by
  let r := min δ (min (u-a) (b-u))/2
  have radius : 0<min δ (min (u-a) (b-u)) :=
    lt_min pos (lt_min (sub_pos.mpr lower) (sub_pos.mpr upper))
  have rPos : 0<r := half_pos radius
  have small : r<min δ (min (u-a) (b-u)) := half_lt_self radius
  have delta : r<δ := small.trans_le (min_le_left _ _)
  have lo : r<u-a := (small.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hi : r<b-u := (small.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  rcases lt_or_gt_of_ne side with neg | posSide
  · refine ⟨u-r,u-r/2,by linarith only [lo],by linarith only [rPos],
      by linarith only [rPos,upper],fun v low high => ?_⟩
    have before : v-u<0 := by linarith only [high,rPos]
    exact ⟨by rw [abs_of_neg before]; linarith only [low,delta],mul_pos_of_neg_of_neg neg before⟩
  · refine ⟨u+r/2,u+r,by linarith only [rPos,lower],by linarith only [rPos],
      by linarith only [hi],fun v low high => ?_⟩
    have after : 0<v-u := by linarith only [low,rPos]
    exact ⟨by rw [abs_of_pos after]; linarith only [high,delta],mul_pos posSide after⟩

private theorem nested_slope_witness {lo hi : ℝ} (width : lo<hi) (requirement : ℕ → ℝ → Prop)
    (refineInterval : ∀ k a b, lo≤a → a<b → b≤hi →
      ∃ left right, a<left ∧ left<right ∧ right<b ∧
        ∀ u, left≤u → u≤right → requirement k u) :
    ∃ u, lo<u ∧ u<hi ∧ ∀ k, requirement k u := by
  classical
  let Interval := {p : Point // lo≤p.1 ∧ p.1<p.2 ∧ p.2≤hi}
  have refineOne (k : ℕ) (ab : Interval) :
      ∃ next : Interval, ab.val.1<next.val.1 ∧ next.val.2<ab.val.2 ∧
        ∀ u, next.val.1≤u → u≤next.val.2 → requirement k u := by
    obtain ⟨left,right,aLeft,positive,rightB,valid⟩ :=
      refineInterval k ab.val.1 ab.val.2 ab.property.1 ab.property.2.1 ab.property.2.2
    exact ⟨⟨(left,right),ab.property.1.trans aLeft.le,positive,rightB.le.trans ab.property.2.2⟩,
      aLeft,rightB,valid⟩
  choose next low high valid using refineOne
  let sequence : ℕ → Interval := Nat.rec ⟨(lo,hi),le_rfl,width,le_rfl⟩ next
  let L (k : ℕ) := (sequence k).val.1
  let R (k : ℕ) := (sequence k).val.2
  have increasing : Monotone L := monotone_nat_of_le_succ (fun k => (low k (sequence k)).le)
  have decreasing : Antitone R := antitone_nat_of_succ_le (fun k => (high k (sequence k)).le)
  let u := sSup (Set.range L)
  have left (k : ℕ) : L k≤u := by
    have upper : BddAbove (Set.range L) := ⟨hi,fun value ⟨j,eq⟩ => eq ▸
      ((sequence j).property.2.1.le.trans (sequence j).property.2.2)⟩
    exact le_csSup upper ⟨k,rfl⟩
  have right (k : ℕ) : u≤R k := by
    have nonempty : (Set.range L).Nonempty := ⟨L 0,⟨0,rfl⟩⟩
    apply csSup_le nonempty
    rintro _ ⟨j,rfl⟩
    rcases le_total j k with before | after
    · exact (increasing before).trans (sequence k).property.2.1.le
    · exact (sequence j).property.2.1.le.trans (decreasing after)
  exact ⟨u,(low 0 (sequence 0)).trans_le (left 1),(right 1).trans_lt (high 0 (sequence 0)),
    fun k => valid k (sequence k) u (left (k+1)) (right (k+1))⟩

/-- At a source off the double-tip rays, every trapped interval
contains a subinterval where nonrepeating rays that accumulate at
one fixed tip along interior reflection points are dense. -/
theorem nonrepeating_trapped_ray_approaches_one_tip {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬ObtuseFarTargetSource.OnSourceRay o pair)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) :
    ∃ (i : Fin n) (tip : Bool) (lower upper : ℝ), lo≤lower ∧ lower<upper ∧ upper≤hi ∧
      ∀ left right, lower≤left → left<right → right≤upper → ∃ u, left<u ∧ u<right ∧
        (∀ k, u∉endpointSlopes ms o k) ∧
        ¬RepeatsWithReflectingTips ms ⟨o,(1,u)⟩ ∧ ∀ depth : ℕ,
          ∃ word z, depth<word.length ∧ word.getLast?=some i ∧
            Follows ms word ⟨o,(1,u)⟩ z ∧ ClosedFollows ms word ⟨o,(1,u)⟩ z ∧
            distance z.origin (if tip then (ms i).endPoint else (ms i).startPoint)<1/((depth:ℝ)+1) := by
  obtain ⟨i,tip,lower,upper,loLower,lowerUpper,upperHi,dense⟩ :=
    one_tip_has_dense_late_contacts ms o width outside different disjoint trapped
  let target := if tip then (ms i).endPoint else (ms i).startPoint
  let cuts (k : ℕ) := endpointSlopes ms o k ++ MirrorWordAvoidance.slopes ms k
  let requirement (k : ℕ) (u : ℝ) := u∉cuts k ∧ ∃ word z, k<word.length ∧ word.getLast?=some i ∧
    Follows ms word ⟨o,(1,u)⟩ z ∧ distance z.origin target<1/((k:ℝ)+1)
  have refinement (k : ℕ) (a b : ℝ) (atLeft : lower≤a) (width : a<b) (atRight : b≤upper) :
      ∃ L R, a<L ∧ L<R ∧ R<b ∧ ∀ u, L≤u → u≤R → requirement k u := by
    obtain ⟨L,R,aL,LR,Rb,avoid⟩ := subinterval_avoiding_list (cuts k) width
    obtain ⟨u,left,right,word,a,t,late,event,position⟩ :=
      dense L R (atLeft.trans aL.le) LR (Rb.le.trans atRight) k
    let z := afterHit a (ms i) t
    have path : ClosedFollows ms (word++[i]) ⟨o,(1,u)⟩ z := first_endpoint_reflects_with_tips event
    have atTarget : z.origin=target := position
    obtain ⟨count,counted⟩ := closed_prefix_has_tip_count path
    have few := reflecting_prefix_has_at_most_one_tip
      (fun eq => one_ne_zero (congrArg Prod.fst eq)) (generic _) counted
    obtain ⟨σ,side,persists⟩ := one_tip_prefix_persists one_ne_zero outside disjoint counted few
    have small : 0<1/((k:ℝ)+1) := by positivity
    obtain ⟨δ,pos,near⟩ := same_word_state_persists path persists small
    obtain ⟨c,d,Lc,cd,dR,sideRule⟩ := one_sided_closed_interval left right side pos
    refine ⟨c,d,aL.trans Lc,cd,dR.trans Rb,fun v low high => ?_⟩
    obtain ⟨close,enter⟩ := sideRule v low high
    obtain ⟨state,followed,closeState⟩ := near v close enter
    refine ⟨avoid v (Lc.le.trans low) (high.trans dR.le),word++[i],state,
      by simp; omega,by simp,followed,?_⟩
    rw [←atTarget]
    have positionClose : distance state.origin z.origin≤rayDistance state z := by
      change distance state.origin z.origin≤distance state.origin z.origin+distance state.direction z.direction
      exact le_add_of_nonneg_right (by dsimp only [distance]; positivity)
    exact positionClose.trans_lt closeState
  refine ⟨i,tip,lower,upper,loLower,lowerUpper,upperHi,fun l r ll lr rr => ?_⟩
  obtain ⟨u,left,right,all⟩ := nested_slope_witness lr requirement
    (fun depth a b la ab br => refinement depth a b (ll.trans la) ab (br.trans rr))
  have regular (k : ℕ) : u∉endpointSlopes ms o k :=
    fun member => (all k).1 (List.mem_append_left _ member)
  have aperiodic := MirrorWordAvoidance.nonrepeating_of_avoids ms o u different disjoint
    (fun k member => (all k).1 (List.mem_append_right _ member))
  have agrees := repetition_agrees (h := (1:ℝ)) one_ne_zero regular
  rw [one_mul] at agrees
  refine ⟨u,left,right,regular,fun repeatPath => aperiodic (agrees.mp repeatPath),?_⟩
  intro k
  obtain ⟨word,z,late,last,followed,close⟩ := (all k).2
  have same := (follows_agrees_after_word (h := (1:ℝ)) one_ne_zero regular
    (word := word) (b := z) (Follows.nil ⟨o,((1:ℝ),1*u)⟩)).mpr
  rw [one_mul] at same
  exact ⟨word,z,late,last,followed,same followed,close⟩

private theorem closed_prefix_snoc {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {j : Fin n} {t : ℝ} (path : ClosedFollows ms word r a)
    (first : ClosedFirst ms a j t) :
    ClosedFollows ms (word++[j]) r (afterHit a (ms j) t) := by
  induction path with
  | nil => exact .hit first (.nil _)
  | hit step _ append => exact .hit step (append first)

private theorem clear_prefix_drop_last {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {j : Fin n} (path : ClearPrefix ms r (word++[j]) a) :
    ∃ b, ClearPrefix ms r word b := by
  generalize eq : word++[j]=w at path
  cases path with
  | nil => simp at eq
  | @next prior b i t head hit clear =>
    have same : word=prior := (List.append_left_inj _).mp (by
      have last : j=i := by simpa using congrArg List.getLast? eq
      simpa only [last] using eq)
    exact ⟨b,same.symm ▸ head⟩

private theorem same_word_same_state {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a b : Ray} (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (first : Follows ms word r a) (second : Follows ms word r b) : a=b := by
  induction first generalizing b with
  | nil => cases second; rfl
  | hit contact _ remaining =>
    cases second with
    | hit other rest =>
      have eq := (first_unique apart contact other).2
      subst eq
      exact remaining rest

/-- A first transverse tip contact beyond the depth cutoff, with
specified preceding and following mirrors. -/
def FirstTipTransitionAfter {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (before i : Fin n) (tip : Bool) (j : Fin n) (depth : ℕ) (u : ℝ) : Prop :=
  ∃ word z t τ, depth<word.length ∧ word.getLast?=some before ∧ FirstEndpoint ms ⟨o,(1,u)⟩ word z i t ∧
    advance z.origin z.direction t=(if tip then (ms i).endPoint else (ms i).startPoint) ∧
    ClosedFirst ms (afterHit z (ms i) t) j τ

/-- Every first transverse endpoint hit in the launch interval
belongs to the indicated collection of physical tips. -/
def RestrictsFirstEndpoints {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (lo hi : ℝ) (allowed : Fin n → Bool → Prop) : Prop :=
  ∀ {u : ℝ} {word : List (Fin n)} {z : Ray} {i : Fin n} {t : ℝ} {tip : Bool},
    lo<u → u<hi → FirstEndpoint ms ⟨o,(1,u)⟩ word z i t →
    advance z.origin z.direction t=(if tip then (ms i).endPoint else (ms i).startPoint) →
    allowed i tip

private theorem one_tip_transition_has_dense_late_contacts {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi) (allowed : Fin n → Bool → Prop)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩)
    (restrict : RestrictsFirstEndpoints ms o lo hi allowed) :
    ∃ (before i : Fin n) (tip : Bool) (j : Fin n) (lower upper : ℝ),
      allowed i tip ∧ lo≤lower ∧ lower<upper ∧ upper≤hi ∧
      ∀ a b, lower≤a → a<b → b≤upper → ∀ depth : ℕ, ∃ u, a<u ∧ u<b ∧
        FirstTipTransitionAfter ms o before i tip j depth u := by
  let labels := (List.finRange n).flatMap (fun before => (List.finRange n).flatMap
    (fun i => [false,true].flatMap (fun tip => (List.finRange n).map (fun j => (before,i,tip,j)))))
  let reaches (label : Fin n × Fin n × Bool × Fin n) :=
    fun depth u => allowed label.2.1 label.2.2.1 ∧
      FirstTipTransitionAfter ms o label.1 label.2.1 label.2.2.1 label.2.2.2 depth u
  have monotone (label : Fin n × Fin n × Bool × Fin n) {early late : ℕ} {u : ℝ} (hle : early≤late)
      (found : reaches label late u) : reaches label early u := by
    obtain ⟨keep,word,z,t,τ,after,last,event,point,continuation⟩ := found
    exact ⟨keep,word,z,t,τ,hle.trans_lt after,last,event,point,continuation⟩
  have covered (a b : ℝ) (left : lo≤a) (interval : a<b) (right : b≤hi) (depth : ℕ) :
      ∃ label∈labels, ∃ u, a<u ∧ u<b ∧ reaches label depth u := by
    obtain ⟨u,au,ub,word,z,i,t,late,event⟩ :=
      first_reflecting_tip_arbitrarily_late_in_interval ms o interval outside different disjoint
        (fun v av vb => trapped v (left.trans_lt av) (vb.trans_le right)) depth
    let after := afterHit z (ms i) t
    have atTip := first_endpoint_reflects_with_tips event
    have moving : z.direction≠(0,0) := by
      intro zero
      exact event.transverse (by simp [zero,Mirror.sideRate])
    have afterMoving : after.direction≠(0,0) := by
      intro zero
      have energy := ObtuseReturnPressure.conserve_motion (ms i) z.direction
      change reflected (ms i) z.direction=(0,0) at zero
      rw [zero] at energy
      have positive := ObtusePhaseTermination.energy_positive moving
      simp only [dot,zero_mul,add_zero] at energy
      exact positive.ne energy
    have contact : ∃ j τ, ClosedContact after (ms j) τ := by
      by_contra none
      exact trapped u (left.trans_lt au) (ub.trans_le right)
        ⟨word++[i],after,atTip,afterMoving,fun j τ hit => none ⟨j,τ,hit⟩⟩
    obtain ⟨j,τ,next⟩ := ReflectingBranchCertificate.exists_first_of_contact contact
    have nonempty : word≠[] := by
      intro empty
      simp [empty] at late
    let before := word.getLast nonempty
    have last : word.getLast?=some before := List.getLast?_eq_some_getLast nonempty
    rcases event.endpoint with start | stop
    · have position : advance z.origin z.direction t=
          (if false then (ms i).endPoint else (ms i).startPoint) := by simpa using start
      have allowedTip := restrict (left.trans_lt au) (ub.trans_le right) event position
      exact ⟨(before,i,false,j),by simp [labels],u,au,ub,allowedTip,
        word,z,t,τ,late,last,event,position,next⟩
    · have position : advance z.origin z.direction t=
          (if true then (ms i).endPoint else (ms i).startPoint) := by simpa using stop
      have allowedTip := restrict (left.trans_lt au) (ub.trans_le right) event position
      exact ⟨(before,i,true,j),by simp [labels],u,au,ub,allowedTip,
        word,z,t,τ,late,last,event,position,next⟩
  obtain ⟨⟨before,i,tip,j⟩,_,lower,upper,left,ordered,right,dense⟩ :=
    one_label_has_dense_late_witnesses labels reaches @monotone width covered
  obtain ⟨_,_,_,allowedTip,_⟩ := dense lower upper le_rfl ordered le_rfl 0
  refine ⟨before,i,tip,j,lower,upper,allowedTip,left,ordered,right,?_⟩
  intro a b al ab bu depth
  obtain ⟨u,au,ub,_,event⟩ := dense a b al ab bu depth
  exact ⟨u,au,ub,event⟩

/-- At a late interior reflection, the ray comes from a specified
mirror, passes close to a specified physical tip, and continues
to a specified next mirror. -/
def ApproachesTipThenHits {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (before i : Fin n) (tip : Bool) (j : Fin n) (depth : ℕ) (u : ℝ) : Prop :=
  ∃ word z τ, depth<word.length ∧ word.getLast?=some before ∧ Follows ms (word++[i]) ⟨o,(1,u)⟩ z ∧
    ObtuseWedgePhase.First ms z j τ ∧
    distance z.origin (if tip then (ms i).endPoint else (ms i).startPoint)<1/((depth:ℝ)+1)

private def openSlopeInterior (condition : ℝ → Prop) : Set ℝ :=
  {u | ∃ a b, a<u ∧ u<b ∧ ∀ v, a<v → v<b → condition v}

private theorem openSlopeInterior_open {condition : ℝ → Prop} {u : ℝ}
    (inside : u∈openSlopeInterior condition) :
    ∃ a b, a<u ∧ u<b ∧ ∀ v, a<v → v<b → v∈openSlopeInterior condition := by
  obtain ⟨a,b,lo,hi,valid⟩ := inside
  exact ⟨a,b,lo,hi,fun v av vb => ⟨a,b,av,vb,valid⟩⟩

/-- A trapped launch interval has a subinterval on which a dense
intersection of open stages consists of nonrepeating, tip-free rays.
In each such ray, arbitrarily late approaches to one fixed tip
have the same preceding and following mirrors. Openness and density are
expressed by interval refinements in the affine slope chart. -/
theorem trapped_interval_has_residual_tip_transition_with_allowed_tips {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi) (allowed : Fin n → Bool → Prop)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩)
    (restrict : RestrictsFirstEndpoints ms o lo hi allowed) :
    ∃ (before i : Fin n) (tip : Bool) (j : Fin n) (lower upper : ℝ) (stage : ℕ → Set ℝ),
      allowed i tip ∧ lo≤lower ∧ lower<upper ∧ upper≤hi ∧
      (∀ depth, ∃ u, lo<u ∧ u<hi ∧ FirstTipTransitionAfter ms o before i tip j depth u) ∧
      (∀ k u, u∈stage k → ∃ a b, a<u ∧ u<b ∧ ∀ v, a<v → v<b → v∈stage k) ∧
      (∀ a b, lower≤a → a<b → b≤upper → ∀ k, ∃ u, a<u ∧ u<b ∧ u∈stage k) ∧
      (∀ a b, lower≤a → a<b → b≤upper → ∃ u, a<u ∧ u<b ∧ ∀ k, u∈stage k) ∧
      (∀ u, (∀ k, u∈stage k) → (∀ k, u∉endpointSlopes ms o k) ∧
        ¬RepeatsWithReflectingTips ms ⟨o,(1,u)⟩ ∧
        ∀ depth : ℕ, ApproachesTipThenHits ms o before i tip j depth u) := by
  obtain ⟨before,i,tip,j,lower,upper,allowedTip,loLower,interval,upperHi,dense⟩ :=
    one_tip_transition_has_dense_late_contacts ms o width allowed outside different disjoint trapped restrict
  let target := if tip then (ms i).endPoint else (ms i).startPoint
  let cuts (k : ℕ) := endpointSlopes ms o k ++ MirrorWordAvoidance.slopes ms k
  let requirement (k : ℕ) (u : ℝ) := u∉cuts k ∧ ApproachesTipThenHits ms o before i tip j k u
  let stage (k : ℕ) := openSlopeInterior (requirement k)
  have refinement (k : ℕ) (a b : ℝ) (low : lower≤a) (width : a<b) (high : b≤upper) :
      ∃ l r, a<l ∧ l<r ∧ r<b ∧ ∀ u, l≤u → u≤r → requirement k u := by
    obtain ⟨L,R,aL,LR,Rb,avoid⟩ := subinterval_avoiding_list (cuts k) width
    obtain ⟨u,Lu,uR,word,z,t,τ,late,previous,event,position,next⟩ :=
      dense L R (low.trans aL.le) LR (Rb.le.trans high) k
    let middle := afterHit z (ms i) t
    have path := first_endpoint_reflects_with_tips event
    have full := closed_prefix_snoc path next
    obtain ⟨count,counted⟩ := closed_prefix_has_tip_count full
    have few := reflecting_prefix_has_at_most_one_tip
      (fun eq => one_ne_zero (congrArg Prod.fst eq)) (generic _) counted
    obtain ⟨σ,side,persists⟩ := one_tip_prefix_persists one_ne_zero outside disjoint counted few
    have middleAvailable : HoldsNear u (fun v => 0<σ*(v-u) →
        ∃ m, ClearPrefix ms ⟨o,(1,v)⟩ (word++[i]) m) := persists.imp (fun _ stable enter => by
      obtain ⟨last,path⟩ := stable enter
      exact clear_prefix_drop_last path)
    have small : 0<1/((k:ℝ)+1) := by positivity
    obtain ⟨δ,δPos,near⟩ := same_word_state_persists path middleAvailable small
    obtain ⟨ε,εPos,fullNear⟩ := persists
    obtain ⟨l,r,Ll,lr,rR,sideRule⟩ :=
      one_sided_closed_interval Lu uR side (lt_min δPos εPos)
    refine ⟨l,r,aL.trans Ll,lr,rR.trans Rb,fun v vl vr => ?_⟩
    obtain ⟨close,enter⟩ := sideRule v vl vr
    obtain ⟨m,middlePath,nearState⟩ := near v (close.trans_le (min_le_left _ _)) enter
    obtain ⟨last,lastPath⟩ := fullNear v (close.trans_le (min_le_right _ _)) enter
    obtain ⟨atMiddle,time,beforePath,first,_⟩ := MirrorSlopePaths.split_last lastPath.follows
    have same := same_word_same_state disjoint beforePath middlePath
    have atTarget : middle.origin=target := position
    have positionClose : distance m.origin middle.origin≤rayDistance m middle := by
      change distance m.origin middle.origin≤distance m.origin middle.origin+distance m.direction middle.direction
      exact le_add_of_nonneg_right (by dsimp [distance]; positivity)
    refine ⟨avoid v (Ll.le.trans vl) (vr.trans rR.le),word,m,time,late,previous,middlePath,same ▸ first,?_⟩
    change distance m.origin target<_
    rw [←atTarget]
    exact positionClose.trans_lt nearState
  have stageRefines (k : ℕ) (a b : ℝ) (low : lower≤a) (width : a<b) (high : b≤upper) :
      ∃ l r, a<l ∧ l<r ∧ r<b ∧ ∀ u, l≤u → u≤r → u∈stage k := by
    obtain ⟨L,R,aL,LR,Rb,valid⟩ := refinement k a b low width high
    let l := (2*L+R)/3
    let r := (L+2*R)/3
    have Ll : L<l := by dsimp [l]; linarith only [LR]
    have rR : r<R := by dsimp [r]; linarith only [LR]
    refine ⟨l,r,aL.trans Ll,by dsimp [l,r]; linarith only [LR],rR.trans Rb,fun u low high => ?_⟩
    exact ⟨L,R,Ll.trans_le low,high.trans_lt rR,fun v lv vh => valid v lv.le vh.le⟩
  refine ⟨before,i,tip,j,lower,upper,stage,allowedTip,loLower,interval,upperHi,?_,
    fun _ _ member => openSlopeInterior_open member,?_,?_,?_⟩
  · intro depth
    obtain ⟨u,loU,uHi,exactHit⟩ := dense lower upper le_rfl interval le_rfl depth
    exact ⟨u,loLower.trans_lt loU,uHi.trans_le upperHi,exactHit⟩
  · intro a b low width high k
    obtain ⟨l,r,al,lr,rb,valid⟩ := stageRefines k a b low width high
    exact ⟨l,al,lr.trans rb,valid l le_rfl lr.le⟩
  · intro a b al width bh
    exact nested_slope_witness width (fun k u => u∈stage k)
      (fun k c d ac cd db => stageRefines k c d (al.trans ac) cd (db.trans bh))
  · intro u all
    have requirements (k : ℕ) : requirement k u := by
      obtain ⟨a,b,au,ub,valid⟩ := all k
      exact valid u au ub
    have regular (k : ℕ) : u∉endpointSlopes ms o k :=
      fun member => (requirements k).1 (List.mem_append_left _ member)
    have aperiodic := MirrorWordAvoidance.nonrepeating_of_avoids ms o u different disjoint
      (fun k member => (requirements k).1 (List.mem_append_right _ member))
    have same := repetition_agrees (h := (1:ℝ)) one_ne_zero regular
    rw [one_mul] at same
    exact ⟨regular,fun repeatPath => aperiodic (same.mp repeatPath),fun depth => (requirements depth).2⟩

theorem trapped_interval_has_residual_tip_transition {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) :
    ∃ (before i : Fin n) (tip : Bool) (j : Fin n) (lower upper : ℝ) (stage : ℕ → Set ℝ),
      lo≤lower ∧ lower<upper ∧ upper≤hi ∧
      (∀ k u, u∈stage k → ∃ a b, a<u ∧ u<b ∧ ∀ v, a<v → v<b → v∈stage k) ∧
      (∀ a b, lower≤a → a<b → b≤upper → ∀ k, ∃ u, a<u ∧ u<b ∧ u∈stage k) ∧
      (∀ a b, lower≤a → a<b → b≤upper → ∃ u, a<u ∧ u<b ∧ ∀ k, u∈stage k) ∧
      (∀ u, (∀ k, u∈stage k) → (∀ k, u∉endpointSlopes ms o k) ∧
        ¬RepeatsWithReflectingTips ms ⟨o,(1,u)⟩ ∧
        ∀ depth : ℕ, ApproachesTipThenHits ms o before i tip j depth u) := by
  obtain ⟨before,i,tip,j,lower,upper,stage,_,low,positive,high,_,conditions⟩ :=
    trapped_interval_has_residual_tip_transition_with_allowed_tips ms o width (fun _ _ => True)
      outside different disjoint generic trapped (by intro; intros; trivial)
  exact ⟨before,i,tip,j,lower,upper,stage,low,positive,high,conditions⟩

#print axioms trapped_interval_has_residual_tip_transition_with_allowed_tips
#print axioms trapped_interval_has_residual_tip_transition

#print axioms nonrepeating_trapped_ray_approaches_one_tip
#print axioms one_tip_has_dense_late_contacts
#print axioms first_tip_before_reflects
#print axioms quantitative_first_reflecting_tip
#print axioms first_reflecting_tip_arbitrarily_late_in_interval

end OMA.S_mo_286155.ObtuseTrappedTipDensity
