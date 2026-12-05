import ObtuseJointTipPerturbation

namespace OMA.S_mo_286155.ObtuseJointEscapeWords

open MirrorEndpointPerturbation MirrorEndpointEvents MirrorClearPath MirrorTipConventions
open MirrorWordUnfold MirrorSlopePaths MirrorSlopeSigns MirrorEscapeStability ObtuseReflectingEndpointNeighborhood
open ObtuseJointTipPerturbation

/-- An unfolded time interval attached to one actual flight. -/
structure Flight {n : ℕ} where
  before : List (Fin n)
  target : Fin n
  lower : ℝ
  upper : ℝ

/-- The same exact reflecting path, with its ordered unfolded
flight windows and its finite list of tip sign conditions. -/
inductive RecordedPrefix {n : ℕ} (ms : Fin n → Mirror) (o : Point) (h u : ℝ) :
    List (Fin n) → Ray → ℝ → List (@Flight n) → List (ℝ × ℝ) → Prop where
  | nil : RecordedPrefix ms o h u [] ⟨o,(h,u)⟩ 0 [] []
  | interior {word : List (Fin n)} {a : Ray} {T t : ℝ} {i : Fin n}
      {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
      (past : RecordedPrefix ms o h u word a T flights tips)
      (first : ClosedFirst ms a i t) (hit : Hit a (ms i) t) :
      RecordedPrefix ms o h u (word++[i]) (afterHit a (ms i) t) (T+t)
        (⟨word,i,T,T+t⟩::flights) tips
  | tip {word : List (Fin n)} {a : Ray} {T t : ℝ} {i : Fin n}
      {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
      (past : RecordedPrefix ms o h u word a T flights tips)
      (first : ClosedFirst ms a i t) (tip : ¬Hit a (ms i) t) :
      RecordedPrefix ms o h u (word++[i]) (afterHit a (ms i) t) (T+t)
        (⟨word,i,T,T+t⟩::flights) ((T+t,tipFactor o (copy ms word i) h u (T+t))::tips)

theorem RecordedPrefix.follows {n : ℕ} {ms : Fin n → Mirror} {o : Point} {h u T : ℝ}
    {word : List (Fin n)} {a : Ray} {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (p : RecordedPrefix ms o h u word a T flights tips) : ClosedFollows ms word ⟨o,(h,u)⟩ a := by
  induction p with
  | nil => exact .nil _
  | interior _ first _ ih => exact append_first ih first
  | tip _ first _ ih => exact append_first ih first

theorem RecordedPrefix.checkpoint {n : ℕ} {ms : Fin n → Mirror} {o : Point} {h u T : ℝ}
    {word : List (Fin n)} {a : Ray} {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (p : RecordedPrefix ms o h u word a T flights tips) :
    ClosedCheckpoint ms word o h u a T := by
  induction p with
  | nil =>
    obtain ⟨S,state⟩ := exists_closed_checkpoint (ClosedFollows.nil (ms := ms) ⟨o,(h,u)⟩)
    rw [state.empty_time rfl] at state
    exact state
  | interior past first _ ih => exact checkpoint_next_mirror axis past.follows ih first
  | tip past first _ ih => exact checkpoint_next_mirror axis past.follows ih first

/-- The unfolded flight record has one entry for each exact tip. -/
theorem record_counted_prefix {n : ℕ} {ms : Fin n → Mirror} {o : Point} {h u : ℝ}
    {word : List (Fin n)} {a : Ray} {count : ℕ} (path : CountedTipPrefix ms ⟨o,(h,u)⟩ word a count) :
    ∃ T flights tips, RecordedPrefix ms o h u word a T flights tips ∧ tips.length=count := by
  induction path with
  | nil => exact ⟨0,[],[],.nil,rfl⟩
  | interior _ first hit ih =>
    obtain ⟨T,flights,tips,p,length⟩ := ih
    exact ⟨_,_,_,.interior p first hit,length⟩
  | tip _ first atTip ih =>
    obtain ⟨T,flights,tips,p,length⟩ := ih
    exact ⟨_,_,_,.tip p first atTip,by simp [length]⟩

/-- The chosen pivot avoids competitors during this flight. -/
def PivotClear (ms : Fin n → Mirror) (o : Point) (h u a b : ℝ)
    (flight : @Flight n) : Prop :=
  ∀ k, k≠flight.target → some k≠flight.before.getLast? →
    ∀ s, 0<s → flight.lower≤s → s≤flight.upper → a+s*b=0 →
      advance o (h,u) s∉(copy ms flight.before k).closedSegment

private theorem next_prefix_near_joint {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {h u a b T t : ℝ} {word : List (Fin n)} {ray : Ray} {i : Fin n}
    (axis : h≠0) (outside : ∀ k, o∉(ms k).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClosedFollows ms word ⟨o,(h,u)⟩ ray)
    (chart : ClosedCheckpoint ms word o h u ray T)
    (first : ClosedFirst ms ray i t)
    (pivot : PivotClear ms o h u a b ⟨word,i,T,T+t⟩)
    (previous : ∀ ε>0, HoldsNear 0 (fun e => 0<e →
      ∃ (z : Ray) (s : ℝ), |s-T|<ε ∧ ClearPrefix ms (shiftedLaunch o h u a b e) word z ∧
        ClosedCheckpoint ms word (shiftedLaunch o h u a b e).origin h (u+e*b) z s))
    (target : ∀ ε>0, HoldsNear 0 (fun e => 0<e →
      ∃ s, |s-(T+t)|<ε ∧ Hit (shiftedLaunch o h u a b e) (copy ms word i) s)) :
    ∀ γ>0, HoldsNear 0 (fun e => 0<e →
      ∃ (z : Ray) (s : ℝ), |s-(T+t)|<γ ∧ ClearPrefix ms (shiftedLaunch o h u a b e) (word++[i]) z ∧
        ClosedCheckpoint ms (word++[i]) (shiftedLaunch o h u a b e).origin h (u+e*b) z s) := by
  intro γ pos
  obtain ⟨d,dPos,clear⟩ := joint_scene_clear (copy ms word) (fun k => k=i ∨ some k=word.getLast?)
    (o := o) (h := h) (u := u) (a := a) (b := b) (lower := T) (upper := T+t) (by
      intro k other
      exact closed_window_clear outside disjoint path chart first k
        (fun same => other (.inl (Option.some.inj same))) (fun same => other (.inr same))) (by
      intro k other _ _
      exact pivot k (fun eq => other (.inl eq)) (fun eq => other (.inr eq)))
  let ε := min γ (min d (t/3))
  have epsPos : 0<ε := lt_min pos (lt_min dPos (by linarith only [first.1.1]))
  have epsSmall : ε≤d := (min_le_right _ _).trans (min_le_left _ _)
  have epsGap : ε≤t/3 := (min_le_right _ _).trans (min_le_right _ _)
  apply (((previous ε epsPos).and (target ε epsPos)).and clear).imp
  intro e ⟨⟨beforeRule,targetRule⟩,safe⟩ ePos
  obtain ⟨r,S,sNear,clearBefore,atS⟩ := beforeRule ePos
  obtain ⟨U,uNear,interior⟩ := targetRule ePos
  have ordered : S<U := by
    linarith only [(abs_lt.mp sNear).2,(abs_lt.mp uNear).1,epsGap,first.1.1]
  let F := frame (word.map ms)
  have actualHit : Hit r (ms i) (U-S) := by
    apply (MirrorFrame.map_hit_iff F _ _ _).mp
    change Hit ((frame (word.map ms)).ray r) (copy ms word i) (U-S)
    rw [atS.ray_eq]
    exact (shifted_hit atS.time_nonnegative).mpr
      ⟨sub_pos.mpr ordered,(show S+(U-S)=U by ring).symm ▸ interior⟩
  have next : ClosedFirst ms r i (U-S) := by
    refine ⟨closed_contact_of_hit actualHit,?_⟩
    intro k s early contact
    have mapped := (closed_chart_contact atS contact.1 k).mp contact
    by_cases atTarget : k=i
    · subst k
      have eq := closed_contact_time_unique mapped (closed_contact_of_hit interior)
      linarith only [eq,early]
    by_cases departed : some k=word.getLast?
    · have eq := closed_contact_time_unique mapped (atS.previous_hit k departed)
      linarith only [eq,contact.1]
    exact safe k (fun other => other.elim atTarget departed) (S+s)
      (by linarith only [(abs_lt.mp sNear).1,contact.1,epsSmall])
      (by linarith only [early,(abs_lt.mp uNear).2,epsSmall]) mapped
  have final := checkpoint_next_mirror axis (clear_prefix_follows_with_tips clearBefore) atS next
  rw [show S+(U-S)=U by ring] at final
  exact ⟨_,U,uNear.trans_le (min_le_left _ _),clear_extend clearBefore next actualHit,final⟩

/-- All first contacts of a finite word persist if its tip conditions
hold and the pivot misses the competing mirrors on each flight. -/
theorem joint_recorded_prefix_persists {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u a b T : ℝ} {word : List (Fin n)} {z : Ray}
    {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (outside : ∀ k, o∉(ms k).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : RecordedPrefix ms o h u word z T flights tips)
    (fits : ∀ p∈tips, 0<p.2*(a+p.1*b)) (safe : ∀ f∈flights, PivotClear ms o h u a b f) :
    ∀ γ>0, HoldsNear 0 (fun e => 0<e →
      ∃ (w : Ray) (s : ℝ), |s-T|<γ ∧ ClearPrefix ms (shiftedLaunch o h u a b e) word w ∧
        ClosedCheckpoint ms word (shiftedLaunch o h u a b e).origin h (u+e*b) w s) := by
  induction path with
  | nil =>
    intro γ positive
    refine ⟨1,zero_lt_one,?_⟩
    intro e _ _
    let w := shiftedLaunch o h u a b e
    have empty : ClosedFollows ms [] w w := .nil _
    obtain ⟨s,found⟩ := exists_closed_checkpoint empty
    refine ⟨w,s,?_,.nil,found⟩
    simpa only [found.empty_time rfl,sub_self,abs_zero] using positive
  | @interior word z T t i flights tips past first interior ih =>
    have chart := past.checkpoint axis
    have targetHit : Hit ⟨o,(h,u)⟩ (copy ms word i) (T+t) := by
      let F := frame (word.map ms)
      have inFrame := (MirrorFrame.map_hit_iff F z (ms i) t).mpr interior
      change Hit ((frame (word.map ms)).ray z) (copy ms word i) t at inFrame
      rw [chart.ray_eq] at inFrame
      exact ((shifted_hit chart.time_nonnegative).mp inFrame).2
    apply next_prefix_near_joint axis outside disjoint past.follows chart first (safe _ List.mem_cons_self)
      (ih fits (fun flight member => safe flight (List.mem_cons_of_mem _ member)))
    intro ε pos
    exact (joint_interior_hit_near targetHit pos).imp (fun _ choose _ => choose)
  | @tip word z T t i flights tips past first tip ih =>
    have chart := past.checkpoint axis
    have targetHit := (closed_chart_contact chart first.1.1 i).mp first.1
    have atTip : advance o (h,u) (T+t)=(copy ms word i).startPoint ∨
        advance o (h,u) (T+t)=(copy ms word i).endPoint := by
      rw [←closed_chart_point chart t]
      let F := frame (word.map ms)
      exact (reaches_endpoint_if_skipped first.1 tip).elim
        (fun eq => .inl (congrArg F.point eq)) (fun eq => .inr (congrArg F.point eq))
    apply next_prefix_near_joint axis outside disjoint past.follows chart first (safe _ List.mem_cons_self)
      (ih (fun p member => fits p (List.mem_cons_of_mem _ member))
        (fun flight member => safe flight (List.mem_cons_of_mem _ member)))
    intro ε pos
    apply (joint_tip_hit_criterion (a := a) (b := b) targetHit atTip axis pos).2.imp
    intro e rule positive
    apply (rule positive).2
    have head := fits (T+t,tipFactor o (copy ms word i) h u (T+t)) List.mem_cons_self
    simpa only [Prod.fst,Prod.snd,mul_comm b] using head

/-- A certified joint perturbation preserves escape if its pivot is
before the final flight and every finite flight keeps its first hits. -/
theorem joint_recorded_escape_persists {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u a b T : ℝ} {word : List (Fin n)} {z : Ray}
    {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (outside : ∀ k, o∉(ms k).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : RecordedPrefix ms o h u word z T flights tips)
    (fits : ∀ p∈tips, 0<p.2*(a+p.1*b)) (safe : ∀ f∈flights, PivotClear ms o h u a b f)
    (pivotBefore : ∀ s, a+s*b=0 → s<T)
    (finalClear : ∀ k t, ¬ClosedContact z (ms k) t) :
    HoldsNear 0 (fun e => 0<e → ∃ w,
      ClearPrefix ms (shiftedLaunch o h u a b e) word w ∧
      (∀ k t, ¬ClosedContact w (ms k) t) ∧
      EscapesWithReflectingTips ms (shiftedLaunch o h u a b e) ∧
      Escapes ms (shiftedLaunch o h u a b e)) := by
  let scene := copy ms word
  have chart := path.checkpoint axis
  obtain ⟨R,_,box⟩ := UnboundedCell.closed_mirror_box scene o
  let upper := R/|h|
  have timeBound (e s : ℝ) (k : Fin n) (positive : 0≤s)
      (member : advance (shiftedLaunch o h u a b e).origin (shiftedLaunch o h u a b e).direction s
        ∈(scene k).closedSegment) : s≤upper := by
    have x := (box k _ member).1
    change |o.1+s*h-o.1|≤R at x
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg positive] at x
    exact (le_div_iff₀ (abs_pos.mpr axis)).mpr x
  obtain ⟨δ,dPos,clear⟩ := joint_scene_clear scene (fun k => some k=word.getLast?)
    (lower := T) (upper := upper) (o := o) (h := h) (u := u) (a := a) (b := b) (by
      intro k other across s bound _ member
      rcases bound.lt_or_eq with later | eq
      · have positive := sub_pos.mpr later
        have hit : ClosedContact ⟨o,(h,u)⟩ (scene k) (T+(s-T)) := by
          rw [show T+(s-T)=s by ring]
          exact ⟨chart.time_nonnegative.trans_lt later,member,across⟩
        exact finalClear k (s-T) ((closed_chart_contact chart positive k).mpr hit)
      · rw [←eq] at member
        exact closed_chart_clearance_at_start outside disjoint path.follows chart k other member) (by
      intro k _ _ _ s _ bound _ pivot
      exact ((pivotBefore s pivot).not_ge bound).elim)
  have near := joint_recorded_prefix_persists axis outside disjoint path fits safe δ dPos
  apply (near.and clear).imp
  intro e nearby ePos
  obtain ⟨w,S,close,prefixPath,atS⟩ := nearby.1 ePos
  have noContact (k : Fin n) (τ : ℝ) : ¬ClosedContact w (ms k) τ := by
    intro contact
    have mapped := (closed_chart_contact atS contact.1 k).mp contact
    by_cases departed : some k=word.getLast?
    · have same := closed_contact_time_unique mapped (atS.previous_hit k departed)
      linarith only [same,contact.1]
    have bound := timeBound e (S+τ) k mapped.1.le mapped.2.1
    exact nearby.2 k departed (S+τ) (by linarith only [(abs_lt.mp close).1,contact.1])
      (by linarith only [bound,dPos]) mapped
  have moving : w.direction≠(0,0) := by
    intro stopped
    have speed := congrArg Ray.direction atS.ray_eq
    change (frame (word.map ms)).vector w.direction=(h,u+e*b) at speed
    rw [stopped,MirrorFrame.vector_zero] at speed
    exact axis (congrArg Prod.fst speed).symm
  exact ⟨w,prefixPath,noContact,both_escape_of_clear_prefix prefixPath moving noContact⟩

private structure FlightFacts {n : ℕ} (ms : Fin n → Mirror) (o : Point) (h u T : ℝ)
    (flights : List (@Flight n)) : Prop where
  bounds : ∀ f∈flights, f.lower<f.upper ∧ f.upper≤T
  starts : ∀ f∈flights, ∃ r, ClosedCheckpoint ms f.before o h u r f.lower
  separated : ∀ f∈flights, ∀ g∈flights, f=g ∨ f.upper≤g.lower ∨ g.upper≤f.lower
  successor : ∀ f∈flights, f.upper<T → ∃ g∈flights, g.lower=f.upper

private theorem FlightFacts.push {n : ℕ} {ms : Fin n → Mirror} {o : Point} {h u T t : ℝ}
    {word : List (Fin n)} {r : Ray} {i : Fin n} {flights : List (@Flight n)}
    (old : FlightFacts ms o h u T flights) (dt : 0<t)
    (chart : ClosedCheckpoint ms word o h u r T) :
    FlightFacts ms o h u (T+t) (⟨word,i,T,T+t⟩::flights) := by
  have further : T<T+t := lt_add_of_pos_right _ dt
  constructor
  · intro f member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨further,le_rfl⟩
    · exact ⟨(old.bounds f tail).1,(old.bounds f tail).2.trans further.le⟩
  · intro f member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨r,chart⟩
    · exact old.starts f tail
  · intro f fm g gm
    rcases List.mem_cons.mp fm with rfl | fp <;> rcases List.mem_cons.mp gm with rfl | gp
    · exact .inl rfl
    · exact .inr (.inr (old.bounds g gp).2)
    · exact .inr (.inl (old.bounds f fp).2)
    · exact old.separated f fp g gp
  · intro f member early
    rcases List.mem_cons.mp member with rfl | tail
    · exact (lt_irrefl _ early).elim
    · rcases (old.bounds f tail).2.lt_or_eq with before | atT
      · obtain ⟨g,inside,edge⟩ := old.successor f tail before
        exact ⟨g,List.mem_cons_of_mem _ inside,edge⟩
      · exact ⟨_,List.mem_cons_self,atT.symm⟩

private theorem RecordedPrefix.flight_facts {n : ℕ} {ms : Fin n → Mirror} {o : Point} {h u T : ℝ}
    {word : List (Fin n)} {z : Ray} {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (path : RecordedPrefix ms o h u word z T flights tips) :
    FlightFacts ms o h u T flights := by
  induction path with
  | nil => exact ⟨by simp,by simp,by simp,by simp⟩
  | interior past first _ ih => exact ih.push first.1.1 (past.checkpoint axis)
  | tip past first _ ih => exact ih.push first.1.1 (past.checkpoint axis)

private theorem RecordedPrefix.tip_facts {n : ℕ} {ms : Fin n → Mirror} {o : Point} {h u T : ℝ}
    {word : List (Fin n)} {z : Ray} {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (path : RecordedPrefix ms o h u word z T flights tips) :
    (∀ p∈tips, 0<p.1 ∧ p.1≤T ∧ p.2≠0 ∧ ∃ f∈flights, f.upper=p.1) ∧
      tips.Pairwise (fun last early => early.1<last.1) := by
  induction path with
  | nil => exact ⟨by simp,.nil⟩
  | @interior word z T t i flights tips past first _ ih =>
    refine ⟨?_,ih.2⟩
    intro p member
    obtain ⟨pos,within,nonzero,f,mem,atTime⟩ := ih.1 p member
    exact ⟨pos,within.trans (le_add_of_nonneg_right first.1.1.le),nonzero,
      f,List.mem_cons_of_mem _ mem,atTime⟩
  | @tip word z T t i flights tips past first _ ih =>
    have chart := past.checkpoint axis
    have target := (closed_chart_contact chart first.1.1 i).mp first.1
    have timeOrder : T<T+t := lt_add_of_pos_right _ first.1.1
    have dNz : lineRate (copy ms word i) h u≠0 := target.2.2
    have factor : tipFactor o (copy ms word i) h u (T+t)≠0 := by
      classical
      unfold tipFactor
      split
      · exact mul_ne_zero dNz axis
      · exact neg_ne_zero.mpr (mul_ne_zero dNz axis)
    refine ⟨?_,List.pairwise_cons.mpr ⟨fun p mem => (ih.1 p mem).2.1.trans_lt timeOrder,ih.2⟩⟩
    intro p member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨chart.time_nonnegative.trans_lt timeOrder,le_rfl,factor,_,List.mem_cons_self,rfl⟩
    · obtain ⟨pos,within,nonzero,f,mem,atTime⟩ := ih.1 p tail
      exact ⟨pos,within.trans timeOrder.le,nonzero,f,List.mem_cons_of_mem _ mem,atTime⟩

private theorem RecordedPrefix.clear_pivot_after_tip {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {h u T : ℝ} {word : List (Fin n)} {z : Ray} {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : RecordedPrefix ms o h u word z T flights tips)
    {p q : ℝ × ℝ} (hp : p∈tips) (hq : q∈tips) (ordered : p.1<q.1) :
    ∃ pivot, p.1<pivot ∧ pivot<q.1 ∧
      ∀ a b, (∀ s, a+s*b=0 → s=pivot) → ∀ f∈flights, PivotClear ms o h u a b f := by
  have facts := path.flight_facts axis
  obtain ⟨pPos,_,_,prev,prevMem,prevTime⟩ := (path.tip_facts axis).1 p hp
  have qBound := ((path.tip_facts axis).1 q hq).2.1
  have prevEarly : prev.upper<T := by rw [prevTime]; exact ordered.trans_le qBound
  obtain ⟨next,nextMem,nextStart⟩ := facts.successor prev prevMem prevEarly
  have start : next.lower=p.1 := nextStart.trans prevTime
  have forward : p.1<next.upper := start ▸ (facts.bounds next nextMem).1
  obtain ⟨r,checkpoint⟩ := facts.starts next nextMem
  obtain ⟨i,last⟩ : ∃ i, some i=next.before.getLast? := by
    rcases next.before.eq_nil_or_concat with empty | ⟨word,i,eq⟩
    · exact (pPos.ne' (start.symm.trans (checkpoint.empty_time empty))).elim
    · exact ⟨i,by rw [eq,List.concat_eq_append]; simp⟩
  let scene := copy ms next.before
  let F := frame (next.before.map ms)
  have sceneDifferent (i j : Fin n) (ne : i≠j) :
      MirrorSeparation.DistinctSupports (scene i) (scene j) :=
    (MirrorEndpointFrame.map_supports F (ms i) (ms j)).mpr (different i j ne)
  have sceneDisjoint (i j : Fin n) (ne : i≠j) : Disjoint (scene i).closedSegment (scene j).closedSegment :=
    (MirrorFrame.map_disjoint F (ms i) (ms j)).mpr (disjoint i j ne)
  have before : advance o (h,u) p.1∈(scene i).closedSegment := by
    rw [←start]
    exact (checkpoint.previous_hit i last).2.1
  obtain ⟨pivot,afterP,beforeBoth,misses⟩ := joint_pivot_can_miss_competitors
    scene sceneDifferent sceneDisjoint before (lt_min ordered forward)
  have beforeQ := beforeBoth.trans_le (min_le_left _ _)
  have beforeNext := beforeBoth.trans_le (min_le_right _ _)
  refine ⟨pivot,afterP,beforeQ,?_⟩
  intro a b pivotRule f inside k _ notPrevious s _ lo hi atPivot
  have exactPivot := pivotRule s atPivot
  rw [exactPivot] at lo hi ⊢
  rcases facts.separated f inside next nextMem with same | before | after
  · subst f
    exact misses k (fun same => notPrevious (same.symm ▸ last))
  · have pivotAfterStart : next.lower<pivot := by rw [start]; exact afterP
    exact (pivotAfterStart.not_ge (hi.trans before)).elim
  · exact (beforeNext.not_ge (after.trans lo)).elim

/-- Three successive-in-time tip conditions whose required sides
alternate, with the two outer conditions on the same side. -/
def AlternatingTipSigns (tips : List (ℝ × ℝ)) : Prop :=
  ∃ p∈tips, ∃ q∈tips, ∃ r∈tips,
    p.1<q.1 ∧ q.1<r.1 ∧ 0<p.2*r.2 ∧ p.2*q.2<0

private theorem exists_maximum_by {α : Type*} (items : List α)
    (key : α → ℝ) (valid : α → Prop) (found : ∃ x∈items, valid x) :
    ∃ x∈items, valid x ∧ ∀ y∈items, valid y → key y≤key x := by
  classical
  induction items with
  | nil =>
    obtain ⟨x,none,_⟩ := found
    simp at none
  | cons head tail ih =>
    by_cases inTail : ∃ x∈tail, valid x
    · obtain ⟨x,mem,ok,largest⟩ := ih inTail
      by_cases bestHead : valid head ∧ key x≤key head
      · refine ⟨head,List.mem_cons_self,bestHead.1,?_⟩
        intro y member works
        rcases List.mem_cons.mp member with rfl | inside
        · exact le_rfl
        · exact (largest y inside works).trans bestHead.2
      · refine ⟨x,List.mem_cons_of_mem _ mem,ok,?_⟩
        intro y member works
        rcases List.mem_cons.mp member with rfl | inside
        · exact (le_of_not_ge (fun ge => bestHead ⟨works,ge⟩))
        · exact largest y inside works
    · obtain ⟨x,mem,ok⟩ := found
      rcases List.mem_cons.mp mem with equal | inside
      · subst x
        refine ⟨head,List.mem_cons_self,ok,?_⟩
        intro y member works
        rcases List.mem_cons.mp member with rfl | within
        · exact le_rfl
        · exact (inTail ⟨y,within,works⟩).elim
      · exact (inTail ⟨x,inside,ok⟩).elim

private theorem equal_time_same_tip {tips : List (ℝ × ℝ)}
    (ordered : tips.Pairwise (fun newest older => older.1<newest.1))
    {p q : ℝ × ℝ} (hp : p∈tips) (hq : q∈tips) (time : p.1=q.1) : p=q := by
  induction tips with
  | nil => simp at hp
  | cons tip tail ih =>
    obtain ⟨early,ordered⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hp with rfl | pOld <;> rcases List.mem_cons.mp hq with rfl | qOld
    · rfl
    · exact ((early q qOld).ne time.symm).elim
    · exact ((early p pOld).ne time).elim
    · exact ih ordered pOld qOld

private theorem choose_joint_shift_without_alternation {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {word : List (Fin n)} {z : Ray} {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : RecordedPrefix ms o h u word z T flights tips) (noAlternation : ¬AlternatingTipSigns tips) :
    ∃ a b, a≠0 ∧ (∀ p∈tips, 0<p.2*(a+p.1*b)) ∧
      (∀ f∈flights, PivotClear ms o h u a b f) ∧ (∀ s, a+s*b=0 → s<T) := by
  have parallel (a : ℝ) (nz : a≠0) (fits : ∀ p∈tips, 0<p.2*a) :
      ∃ a b, a≠0 ∧ (∀ p∈tips, 0<p.2*(a+p.1*b)) ∧
        (∀ f∈flights, PivotClear ms o h u a b f) ∧ (∀ s, a+s*b=0 → s<T) := by
    refine ⟨a,0,nz,by simpa using fits,?_,?_⟩
    · intro f _ k _ _ s _ _ _ pivot
      exact (nz (by simpa using pivot)).elim
    · intro s pivot
      exact (nz (by simpa using pivot)).elim
  have facts := path.tip_facts axis
  cases tips with
  | nil => exact parallel 1 one_ne_zero (by simp)
  | cons latest earlier =>
    let tips := latest::earlier
    let b := latest.2
    have lastMem : latest∈tips := List.mem_cons_self
    have bNz : b≠0 := (facts.1 latest lastMem).2.2.1
    have sameLast : 0<latest.2*b := mul_self_pos.mpr bNz
    have nz (r : ℝ × ℝ) (mem : r∈tips) : r.2*b≠0 := mul_ne_zero (facts.1 r mem).2.2.1 bNz
    by_cases hasOpposite : ∃ p∈tips, p.2*b<0
    · have separated (p q : ℝ × ℝ) (hp : p∈tips) (hq : q∈tips)
          (opposite : p.2*b<0) (agree : 0<q.2*b) : p.1<q.1 := by
        by_contra! backwards
        rcases backwards.lt_or_eq with qBeforeP | equal
        · have pEarlier : p∈earlier := by
            rcases List.mem_cons.mp hp with rfl | tail
            · exact (lt_asymm opposite sameLast).elim
            · exact tail
          have pBeforeLast : p.1<latest.1 := (List.pairwise_cons.mp facts.2).1 p pEarlier
          have product := mul_neg_of_pos_of_neg agree opposite
          rw [show (q.2*b)*(p.2*b)=(b*b)*(q.2*p.2) by ring] at product
          have negative : q.2*p.2<0 := neg_of_mul_neg_right product (mul_self_nonneg b)
          exact noAlternation ⟨q,hq,p,hp,latest,lastMem,qBeforeP,pBeforeLast,agree,negative⟩
        · have same := equal_time_same_tip facts.2 hq hp equal
          rw [same] at agree
          exact lt_asymm opposite agree
      obtain ⟨p,hp,pSign,pLatest⟩ := exists_maximum_by tips (fun p => p.1)
        (fun p => p.2*b<0) hasOpposite
      obtain ⟨q,hq,qSign,qEarliest⟩ := exists_maximum_by tips (fun p => -p.1)
        (fun p => 0<p.2*b) ⟨latest,lastMem,sameLast⟩
      obtain ⟨pivot,afterP,beforeQ,clear⟩ := path.clear_pivot_after_tip axis different disjoint hp hq
        (separated p q hp hq pSign qSign)
      let a := -b*pivot
      have pPos := (facts.1 p hp).1
      have qBound := (facts.1 q hq).2.1
      have aNz : a≠0 := mul_ne_zero (neg_ne_zero.mpr bNz) (pPos.trans afterP).ne'
      have pivotRule (s : ℝ) (pivotEq : a+s*b=0) : s=pivot := by
        apply mul_right_cancel₀ bNz
        dsimp only [a] at pivotEq
        linarith only [pivotEq]
      refine ⟨a,b,aNz,?_,clear a b pivotRule,fun s eq => (pivotRule s eq).symm ▸ beforeQ.trans_le qBound⟩
      intro r mem
      rw [show r.2*(a+r.1*b)=(r.2*b)*(r.1-pivot) by dsimp only [a]; ring]
      rcases lt_or_gt_of_ne (nz r mem) with neg | pos
      · have early := pLatest r mem neg
        exact mul_pos_of_neg_of_neg neg (sub_neg.mpr (early.trans_lt afterP))
      · have late : q.1≤r.1 := neg_le_neg_iff.mp (qEarliest r mem pos)
        exact mul_pos pos (sub_pos.mpr (beforeQ.trans_le late))
    · apply parallel b bNz
      intro r mem
      have nonnegative : 0≤r.2*b := le_of_not_gt (fun neg => hasOpposite ⟨r,mem,neg⟩)
      exact lt_of_le_of_ne nonnegative (nz r mem).symm

/-- A finite sequence admits a common affine change of source and
slope at all of its tips precisely when their signs do not alternate
across three ordered contacts. -/
theorem affine_tip_conditions_iff_no_alternation {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {word : List (Fin n)} {z : Ray} {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : RecordedPrefix ms o h u word z T flights tips) :
    (∃ a b : ℝ, ∀ p∈tips, 0<p.2*(a+p.1*b)) ↔ ¬AlternatingTipSigns tips := by
  constructor
  · rintro ⟨a,b,fits⟩ ⟨p,hp,q,hq,r,hr,first,second,outer,inner⟩
    exact three_alternating_tip_conditions_impossible (a := a) (b := b) first second outer inner
      (by simpa only [mul_comm b] using fits p hp)
      (by simpa only [mul_comm b] using fits q hq)
      (by simpa only [mul_comm b] using fits r hr)
  · intro noAlternation
    obtain ⟨a,b,_,fits,_,_⟩ := choose_joint_shift_without_alternation axis different disjoint path noAlternation
    exact ⟨a,b,fits⟩

/-- An ordinary ray with the same word must satisfy the original
tip conditions whenever its oriented slope is sufficiently close.
Both source coordinates and its positive speed scale may vary. -/
theorem recorded_interior_word_requires_oriented_line_signs {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {word : List (Fin n)} {z : Ray}
    {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (path : RecordedPrefix ms o h u word z T flights tips) :
    HoldsNear u (fun v => ∀ (r w : Ray) (ρ : ℝ), 0<ρ → r.direction=(ρ*h,ρ*v) →
      Follows ms word r w → ∀ p∈tips,
        0<p.2*((r.origin.2-(r.origin.1-o.1)*(v/h)-o.2)+p.1*(v-u))) := by
  induction path with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | interior _ _ _ ih =>
    apply ih.imp
    intro v before r w ρ positive direction followed
    obtain ⟨c,_,prior,_,_⟩ := MirrorSlopePaths.split_last followed
    exact before r c ρ positive direction prior
  | @tip word z T t i flights tips past first endpoint ih =>
    have chart := past.checkpoint axis
    have target := (closed_chart_contact chart first.1.1 i).mp first.1
    have atTip : advance o (h,u) (T+t)=(copy ms word i).startPoint ∨
        advance o (h,u) (T+t)=(copy ms word i).endPoint := by
      rw [←closed_chart_point chart t]
      let F := frame (word.map ms)
      exact (reaches_endpoint_if_skipped first.1 endpoint).elim
        (fun eq => .inl (congrArg F.point eq)) (fun eq => .inr (congrArg F.point eq))
    apply (ih.and (joint_tip_sign_necessary_for_oriented_lines axis target atTip)).imp
    intro v rules r w ρ positive direction followed p member
    obtain ⟨c,s,prior,atTarget,_⟩ := MirrorSlopePaths.split_last followed
    rcases List.mem_cons.mp member with rfl | old
    · have launch : r=(⟨r.origin,(ρ*h,ρ*v)⟩ : Ray) := by
        cases r
        cases direction
        rfl
      obtain ⟨S,state⟩ := exists_checkpoint (launch ▸ prior)
      have mapped : Hit r (copy ms word i) (S+s) := launch.symm ▸ next_in_chart state atTarget
      exact rules.2 r ρ (S+s) positive direction mapped
    · exact rules.1 r c ρ positive direction prior p old

/-- An alternating triple rules out this ordinary mirror word for
all sufficiently close oriented slopes, at any source position. -/
theorem alternating_tip_signs_block_nearby_oriented_lines {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {word : List (Fin n)} {z : Ray}
    {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (path : RecordedPrefix ms o h u word z T flights tips)
    (alternates : AlternatingTipSigns tips) :
    HoldsNear u (fun v => ∀ (r w : Ray) (ρ : ℝ), 0<ρ → r.direction=(ρ*h,ρ*v) →
      ¬Follows ms word r w) := by
  obtain ⟨p,hp,q,hq,k,hk,first,second,outer,inner⟩ := alternates
  apply (recorded_interior_word_requires_oriented_line_signs axis path).imp
  intro v possible r w ρ positive direction followed
  have fits := possible r w ρ positive direction followed
  exact three_alternating_tip_conditions_impossible
    (a := r.origin.2-(r.origin.1-o.1)*(v/h)-o.2) (b := v-u) first second outer inner
    (by simpa only [mul_comm (v-u)] using fits p hp)
    (by simpa only [mul_comm (v-u)] using fits q hq)
    (by simpa only [mul_comm (v-u)] using fits k hk)

/-- In the fixed-horizontal-speed chart an ordinary ray with the
same word must satisfy all the central tip conditions. -/
theorem recorded_interior_word_requires_tip_signs {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {word : List (Fin n)} {z : Ray}
    {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (path : RecordedPrefix ms o h u word z T flights tips) :
    HoldsNear u (fun v => ∀ (y : ℝ) (w : Ray), Follows ms word ⟨(o.1,y),(h,v)⟩ w →
      ∀ p∈tips, 0<p.2*((y-o.2)+p.1*(v-u))) := by
  apply (recorded_interior_word_requires_oriented_line_signs axis path).imp
  intro v need y w followed
  simpa only [sub_self,zero_mul,sub_zero] using
    need ⟨(o.1,y),(h,v)⟩ w 1 zero_lt_one (by simp) followed

/-- An alternating triple rules out this ordinary mirror word for
nearby slopes in the fixed-horizontal-speed chart. -/
theorem alternating_tip_signs_block_interior_word {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {word : List (Fin n)} {z : Ray}
    {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (path : RecordedPrefix ms o h u word z T flights tips)
    (alternates : AlternatingTipSigns tips) :
    HoldsNear u (fun v => ∀ (y : ℝ) (w : Ray), ¬Follows ms word ⟨(o.1,y),(h,v)⟩ w) :=
  (alternating_tip_signs_block_nearby_oriented_lines axis path alternates).imp
    (fun v rule y w => rule ⟨(o.1,y),(h,v)⟩ w 1 zero_lt_one (by simp))

#print axioms recorded_interior_word_requires_oriented_line_signs
#print axioms alternating_tip_signs_block_nearby_oriented_lines

/-- A finite escape persists for a joint source and angle change
whenever its tip signs have no alternating triple. The entire
first-contact word and the clear last flight are preserved. -/
theorem joint_recorded_escape_without_alternating_tips {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {word : List (Fin n)} {z : Ray}
    {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : RecordedPrefix ms o h u word z T flights tips) (noAlternation : ¬AlternatingTipSigns tips)
    (finalClear : ∀ k t, ¬ClosedContact z (ms k) t) :
    ∃ a b, a≠0 ∧ HoldsNear 0 (fun e => 0<e → ∃ w,
      ClearPrefix ms (shiftedLaunch o h u a b e) word w ∧
      (∀ k t, ¬ClosedContact w (ms k) t) ∧
      EscapesWithReflectingTips ms (shiftedLaunch o h u a b e) ∧
      Escapes ms (shiftedLaunch o h u a b e)) := by
  obtain ⟨a,b,aNz,fits,safe,pivotBefore⟩ :=
    choose_joint_shift_without_alternation axis different disjoint path noAlternation
  exact ⟨a,b,aNz,joint_recorded_escape_persists axis outside disjoint path fits safe pivotBefore finalClear⟩

theorem two_tips_do_not_alternate {tips : List (ℝ × ℝ)} (budget : tips.length≤2) :
    ¬AlternatingTipSigns tips := by
  rintro ⟨p,hp,q,hq,r,hr,early,late,_,_⟩
  cases tips with
  | nil => simp at hp
  | cons head tail =>
    cases tail with
    | nil =>
      have pEq := List.mem_singleton.mp hp
      have qEq := List.mem_singleton.mp hq
      rw [pEq,qEq] at early
      exact (lt_irrefl _) early
    | cons next rest =>
      have empty : rest=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at budget; omega)
      subst rest
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hq hr
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
        linarith only [early,late]

/-- In a fixed horizontal chart, an escaping reflecting-tip word
can be approached by clear interior escapes with the same word
if and only if its exact tip conditions have no alternating triple. -/
theorem nearby_interior_escape_word_iff_no_alternation {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {word : List (Fin n)} {z : Ray}
    {flights : List (@Flight n)} {tips : List (ℝ × ℝ)}
    (axis : h≠0) (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : RecordedPrefix ms o h u word z T flights tips)
    (finalClear : ∀ k t, ¬ClosedContact z (ms k) t) :
    (∀ ε>0, ∃ (y v : ℝ) (w : Ray), y≠o.2 ∧ |y-o.2|+|v-u|<ε ∧
      ClearPrefix ms ⟨(o.1,y),(h,v)⟩ word w ∧
      (∀ k t, ¬ClosedContact w (ms k) t) ∧
      EscapesWithReflectingTips ms ⟨(o.1,y),(h,v)⟩ ∧ Escapes ms ⟨(o.1,y),(h,v)⟩) ↔
    ¬AlternatingTipSigns tips := by
  constructor
  · intro every alternates
    obtain ⟨δ,pos,blocked⟩ := alternating_tip_signs_block_interior_word axis path alternates
    obtain ⟨y,v,w,_,distance,valid,_,_,_⟩ := every δ pos
    have slope : |v-u|<δ := by linarith only [distance,abs_nonneg (y-o.2)]
    exact blocked v slope y w valid.follows
  · intro noAlternation ε pos
    obtain ⟨a,b,aNz,δ,dPos,near⟩ := joint_recorded_escape_without_alternating_tips axis outside different
      disjoint path noAlternation finalClear
    let L := 1+|a|+|b|
    have lPos : 0<L := by dsimp only [L]; positivity
    let e := min δ (ε/L)/2
    have ePos : 0<e := half_pos (lt_min dPos (div_pos pos lPos))
    have close : e<min δ (ε/L) := half_lt_self (lt_min dPos (div_pos pos lPos))
    have nearParameter : |e-0|<δ := by
      rw [sub_zero,abs_of_pos ePos]
      exact close.trans_le (min_le_left _ _)
    obtain ⟨w,valid,clear,closed,ordinary⟩ := near e nearParameter ePos
    refine ⟨o.2+e*a,u+e*b,w,?_,?_,valid,clear,closed,ordinary⟩
    · intro eq
      exact mul_ne_zero ePos.ne' aNz (by linarith only [eq])
    · rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos ePos]
      have scaled := (lt_div_iff₀ lPos).mp (close.trans_le (min_le_right _ _))
      dsimp only [L] at scaled
      nlinarith only [scaled,ePos]

#print axioms nearby_interior_escape_word_iff_no_alternation
#print axioms affine_tip_conditions_iff_no_alternation
#print axioms recorded_interior_word_requires_tip_signs
#print axioms alternating_tip_signs_block_interior_word
#print axioms joint_recorded_escape_without_alternating_tips

/-- Every finite escape with at most two actual tip reflections
persists under a simultaneous change of source and launch slope.
The two tips can occur at any positions in the finite itinerary. -/
theorem joint_escape_with_at_most_two_tips {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {z : Ray} {count : ℕ}
    (axis : h≠0) (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms ⟨o,(h,u)⟩ word z count) (budget : count≤2)
    (finalClear : ∀ k t, ¬ClosedContact z (ms k) t) :
    ∃ a b, a≠0 ∧ HoldsNear 0 (fun e => 0<e → ∃ w,
      ClearPrefix ms (shiftedLaunch o h u a b e) word w ∧
      (∀ k t, ¬ClosedContact w (ms k) t) ∧
      EscapesWithReflectingTips ms (shiftedLaunch o h u a b e) ∧
      Escapes ms (shiftedLaunch o h u a b e)) := by
  obtain ⟨T,flights,tips,record,length⟩ := record_counted_prefix path
  exact joint_recorded_escape_without_alternating_tips axis outside different disjoint record
    (two_tips_do_not_alternate (by rwa [length])) finalClear

private theorem counted_prefix_in_frame {n : ℕ} (F : MirrorFrame.Frame)
    {ms : Fin n → Mirror} {word : List (Fin n)} {r z : Ray} {count : ℕ}
    (path : CountedTipPrefix ms r word z count) :
    CountedTipPrefix (fun i => F.mirror (ms i)) (F.ray r) word (F.ray z) count := by
  have mapFirst {a : Ray} {i : Fin n} {t : ℝ} (first : ClosedFirst ms a i t) :
      ClosedFirst (fun j => F.mirror (ms j)) (F.ray a) i t :=
    ⟨(MirrorEndpointFrame.map_closed_contact F (ms i) a t).mpr first.1,
      fun j s earlier hit => first.2 j s earlier ((MirrorEndpointFrame.map_closed_contact F (ms j) a s).mp hit)⟩
  induction path with
  | nil => exact .nil
  | interior _ first hit ih =>
    rw [MirrorEndpointFrame.map_after_hit]
    exact .interior ih (mapFirst first) ((MirrorFrame.map_hit_iff F _ _ _).mpr hit)
  | tip _ first tip ih =>
    rw [MirrorEndpointFrame.map_after_hit]
    exact .tip ih (mapFirst first) (fun hit => tip ((MirrorFrame.map_hit_iff F _ _ _).mp hit))

open ObtuseReflectingStateClosure ObtuseGenericSourceClosedTrace

/-- In every launch direction, an escape with at most two tips has
clear escapes arbitrarily close in position and direction, with a
different source. -/
theorem clear_escapes_near_at_most_two_tip_escape {n : ℕ} {ms : Fin n → Mirror}
    {r z : Ray} {word : List (Fin n)} {count : ℕ}
    (moving : r.direction≠(0,0)) (outside : ∀ i, r.origin∉(ms i).closedSegment)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms r word z count) (budget : count≤2)
    (clear : ∀ k t, ¬ClosedContact z (ms k) t) :
    ∀ ε>0, ∃ w : Ray, w.origin≠r.origin ∧ rayDistance w r<ε ∧
      w.direction≠(0,0) ∧ ClearEscape ms w := by
  have inChart {ms : Fin n → Mirror} {o : Point} {h u : ℝ} {z : Ray}
      (axis : h≠0) (outside : ∀ i, o∉(ms i).closedSegment)
      (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
      (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
      (path : CountedTipPrefix ms ⟨o,(h,u)⟩ word z count)
      (clear : ∀ k t, ¬ClosedContact z (ms k) t) (ε : ℝ) (pos : 0<ε) :
      ∃ w : Ray, w.origin≠o ∧ rayDistance w ⟨o,(h,u)⟩<ε ∧
        w.direction≠(0,0) ∧ ClearEscape ms w := by
    obtain ⟨a,b,aNz,δ,dPos,near⟩ := joint_escape_with_at_most_two_tips axis outside different disjoint
      path budget clear
    let L := 1+|a|+|b|
    have lPos : 0<L := by dsimp only [L]; positivity
    let e := min δ (ε/L)/2
    have ePos : 0<e := half_pos (lt_min dPos (div_pos pos lPos))
    have closeLeft : e<δ := (half_lt_self (lt_min dPos (div_pos pos lPos))).trans_le (min_le_left _ _)
    have closeRight : e<ε/L := (half_lt_self (lt_min dPos (div_pos pos lPos))).trans_le (min_le_right _ _)
    obtain ⟨last,route,final,_,_⟩ := near e (by simpa [abs_of_pos ePos] using closeLeft) ePos
    have launchMoving : (shiftedLaunch o h u a b e).direction≠(0,0) :=
      fun stopped => axis (congrArg Prod.fst stopped)
    have finalMoving : last.direction≠(0,0) := by
      have velocities := (unfolded route.follows).1
      intro stopped
      rw [stopped] at velocities
      have zero : (wordLinear (word.map ms)).apply (0,0)=(0,0) := by simp [Orthogonal.apply]
      rw [zero] at velocities
      exact launchMoving velocities.symm
    refine ⟨shiftedLaunch o h u a b e,?_,?_,launchMoving,word,last,route,finalMoving,final⟩
    · intro eq
      have same := congrArg Prod.snd eq
      change o.2+e*a=o.2 at same
      exact mul_ne_zero ePos.ne' aNz (by linarith only [same])
    · change |o.1-o.1|+|o.2+e*a-o.2|+(|h-h|+|u+e*b-u|)<ε
      rw [sub_self,sub_self,add_sub_cancel_left,add_sub_cancel_left,abs_zero,zero_add,zero_add,
        abs_mul,abs_mul,abs_of_pos ePos]
      have scaled := (lt_div_iff₀ lPos).mp closeRight
      dsimp only [L] at scaled
      nlinarith only [scaled,ePos]
  intro ε pos
  by_cases horizontal : r.direction.1=0
  · let F := swapAxes
    let scene (i : Fin n) := F.mirror (ms i)
    have vertical : r.direction.2≠0 := fun zero => moving (Prod.ext horizontal zero)
    have mappedOutside (i : Fin n) : F.point r.origin∉(scene i).closedSegment :=
      fun member => outside i ((MirrorFrame.map_closedSegment F r.origin (ms i)).mp member)
    have mappedDifferent (i j : Fin n) (ne : i≠j) : MirrorSeparation.DistinctSupports (scene i) (scene j) :=
      (MirrorEndpointFrame.map_supports F (ms i) (ms j)).mpr (different i j ne)
    have mappedDisjoint (i j : Fin n) (ne : i≠j) :
        Disjoint (scene i).closedSegment (scene j).closedSegment :=
      (MirrorFrame.map_disjoint F (ms i) (ms j)).mpr (disjoint i j ne)
    have mappedPath : CountedTipPrefix scene ⟨F.point r.origin,(r.direction.2,r.direction.1)⟩ word (F.ray z) count := by
      have mapped := counted_prefix_in_frame F path
      change CountedTipPrefix scene ⟨F.point r.origin,swapAxes.vector r.direction⟩ word (F.ray z) count at mapped
      simpa only [swap_vector] using mapped
    have mappedClear (j : Fin n) (t : ℝ) : ¬ClosedContact (F.ray z) (scene j) t :=
      fun hit => clear j t ((MirrorEndpointFrame.map_closed_contact F (ms j) z t).mp hit)
    obtain ⟨w,changed,near,stillMoving,clearEscape⟩ := inChart vertical mappedOutside mappedDifferent mappedDisjoint
      mappedPath mappedClear ε pos
    let s : Ray := ⟨(w.origin.2,w.origin.1),(w.direction.2,w.direction.1)⟩
    have mappedBack : F.ray s=w := by
      change Ray.mk (swapAxes.point s.origin) (swapAxes.vector s.direction)=w
      rw [swap_point,swap_vector]
    have mappedOriginal : F.ray r=⟨F.point r.origin,(r.direction.2,r.direction.1)⟩ := by
      change Ray.mk (F.point r.origin) (swapAxes.vector r.direction)=_
      rw [swap_vector]
    rw [←mappedBack,←mappedOriginal,swap_ray_distance] at near
    have sourceChanged : s.origin≠r.origin := by
      intro eq
      apply changed
      rw [←mappedBack]
      exact congrArg F.point eq
    refine ⟨s,sourceChanged,near,?_,MirrorEndpointFrame.unmap_clear_escape F (mappedBack.symm ▸ clearEscape)⟩
    intro stopped
    exact stillMoving (Prod.ext (congrArg Prod.snd stopped) (congrArg Prod.fst stopped))
  · have original : (⟨r.origin,(r.direction.1,r.direction.2)⟩ : Ray)=r := by
      cases r
      simp
    exact original ▸ inChart horizontal outside different disjoint (original.symm ▸ path) clear ε pos

/-- In every launch direction, an escape with at most two tips has
common escapes arbitrarily close in position and direction, with a
different source. -/
theorem common_escapes_near_at_most_two_tip_escape {n : ℕ} {ms : Fin n → Mirror}
    {r z : Ray} {word : List (Fin n)} {count : ℕ}
    (moving : r.direction≠(0,0)) (outside : ∀ i, r.origin∉(ms i).closedSegment)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms r word z count) (budget : count≤2)
    (clear : ∀ k t, ¬ClosedContact z (ms k) t) :
    ∀ ε>0, ∃ w : Ray, w.origin≠r.origin ∧ rayDistance w r<ε ∧
      EscapesWithReflectingTips ms w ∧ Escapes ms w := by
  intro ε pos
  obtain ⟨w,changed,close,_,word,last,route,finalMoving,final⟩ :=
    clear_escapes_near_at_most_two_tip_escape moving outside different disjoint path budget clear ε pos
  exact ⟨w,changed,close,both_escape_of_clear_prefix route finalMoving final⟩

#print axioms RecordedPrefix.follows
#print axioms RecordedPrefix.checkpoint
#print axioms two_tips_do_not_alternate
#print axioms clear_escapes_near_at_most_two_tip_escape
#print axioms common_escapes_near_at_most_two_tip_escape
#print axioms joint_escape_with_at_most_two_tips
#print axioms record_counted_prefix
#print axioms joint_recorded_prefix_persists
#print axioms joint_recorded_escape_persists

end OMA.S_mo_286155.ObtuseJointEscapeWords
