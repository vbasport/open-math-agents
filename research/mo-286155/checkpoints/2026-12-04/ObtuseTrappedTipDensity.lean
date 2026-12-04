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

#print axioms nonrepeating_trapped_ray_approaches_one_tip
#print axioms one_tip_has_dense_late_contacts
#print axioms first_tip_before_reflects
#print axioms quantitative_first_reflecting_tip
#print axioms first_reflecting_tip_arbitrarily_late_in_interval

end OMA.S_mo_286155.ObtuseTrappedTipDensity
