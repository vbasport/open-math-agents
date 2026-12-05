import ObtuseDeepSourceNeighborhood

namespace OMA.S_mo_286155.MirrorJointClearEscape

open MirrorSeparation (distance)
open MirrorEndpointPerturbation MirrorEndpointEvents MirrorClearPath MirrorEscapeStability
open MirrorSlopePaths MirrorSlopeSigns MirrorTipConventions MirrorWordUnfold
open ObtuseReflectingEndpointNeighborhood ObtuseJointTipPerturbation ObtuseWedgePhase
open RaySegmentTest

private def Near (o : Point) (u : ℝ) (P : Point → ℝ → Prop) : Prop :=
  ∃ δ>0, ∀ p v, distance p o+|v-u|<δ → P p v

private theorem Near.imp {o : Point} {u : ℝ} {P Q : Point → ℝ → Prop}
    (near : Near o u P) (imply : ∀ p v, P p v → Q p v) : Near o u Q := by
  obtain ⟨δ,pos,holds⟩ := near
  exact ⟨δ,pos,fun p v close => imply p v (holds p v close)⟩

private theorem Near.and {o : Point} {u : ℝ} {P Q : Point → ℝ → Prop}
    (left : Near o u P) (right : Near o u Q) : Near o u (fun p v => P p v ∧ Q p v) := by
  obtain ⟨a,aPos,ha⟩ := left
  obtain ⟨b,bPos,hb⟩ := right
  exact ⟨min a b,lt_min aPos bPos,fun p v close =>
    ⟨ha p v (close.trans_le (min_le_left _ _)),hb p v (close.trans_le (min_le_right _ _))⟩⟩

private theorem Near.all {n : ℕ} {o : Point} {u : ℝ} {P : Fin n → Point → ℝ → Prop}
    (each : ∀ i, Near o u (P i)) : Near o u (fun p v => ∀ i, P i p v) := by
  classical
  choose r pos rule using each
  obtain ⟨δ,positive,small⟩ := MirrorSeparation.finite_min r pos
  exact ⟨δ,positive,fun p v close i => rule i p v (close.trans_le (small i))⟩

private def Tends (o : Point) (u : ℝ) (f : Point → ℝ → ℝ) : Prop :=
  ∀ ε>0, Near o u (fun p v => |f p v-f o u|<ε)

private theorem Tends.const (o : Point) (u c : ℝ) : Tends o u (fun _ _ => c) := by
  intro ε pos
  exact ⟨1,zero_lt_one,fun _ _ _ => by simpa only [sub_self,abs_zero] using pos⟩

private theorem Tends.x (o : Point) (u : ℝ) : Tends o u (fun p _ => p.1) := by
  intro ε pos
  refine ⟨ε,pos,fun p v close => ?_⟩
  dsimp only [distance] at close
  linarith only [close,abs_nonneg (p.2-o.2),abs_nonneg (v-u)]

private theorem Tends.y (o : Point) (u : ℝ) : Tends o u (fun p _ => p.2) := by
  intro ε pos
  refine ⟨ε,pos,fun p v close => ?_⟩
  dsimp only [distance] at close
  linarith only [close,abs_nonneg (p.1-o.1),abs_nonneg (v-u)]

private theorem Tends.slope (o : Point) (u : ℝ) : Tends o u (fun _ v => v) := by
  intro ε pos
  refine ⟨ε,pos,fun p v close => ?_⟩
  dsimp only [distance] at close
  linarith only [close,abs_nonneg (p.1-o.1),abs_nonneg (p.2-o.2)]

private theorem Tends.sub {o : Point} {u : ℝ} {f g : Point → ℝ → ℝ}
    (hf : Tends o u f) (hg : Tends o u g) : Tends o u (fun p v => f p v-g p v) := by
  intro ε pos
  apply ((hf (ε/2) (half_pos pos)).and (hg (ε/2) (half_pos pos))).imp
  intro p v bounds
  rw [show f p v-g p v-(f o u-g o u)=(f p v-f o u)-(g p v-g o u) by ring]
  exact (abs_sub _ _).trans_lt (by linarith only [bounds.1,bounds.2])

private theorem Tends.mul {o : Point} {u : ℝ} {f g : Point → ℝ → ℝ}
    (hf : Tends o u f) (hg : Tends o u g) : Tends o u (fun p v => f p v*g p v) := by
  intro ε pos
  let C := 1+|f o u|+|g o u|
  have cPos : 0<C := by dsimp [C]; positivity
  let η := min 1 (ε/C)
  have etaPos : 0<η := lt_min one_pos (div_pos pos cPos)
  apply ((hf η etaPos).and (hg η etaPos)).imp
  intro p v bounds
  have fBound : |f p v|≤1+|f o u| := by
    have fDiff := bounds.1.trans_le (min_le_left (1:ℝ) (ε/C))
    have triangle := abs_add_le (f p v-f o u) (f o u)
    rw [sub_add_cancel] at triangle
    linarith only [triangle,fDiff]
  have strict : |f p v*g p v-f o u*g o u|<(ε/C)*C := by
    rw [show f p v*g p v-f o u*g o u=f p v*(g p v-g o u)+(f p v-f o u)*g o u by ring]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,abs_mul]
    have a := mul_le_mul_of_nonneg_right fBound (abs_nonneg (g p v-g o u))
    have b := mul_lt_mul_of_pos_left (bounds.2.trans_le (min_le_right (1:ℝ) (ε/C)))
      (by positivity : 0<1+|f o u|)
    have c := mul_le_mul_of_nonneg_right (bounds.1.trans_le (min_le_right (1:ℝ) (ε/C))).le
      (abs_nonneg (g o u))
    dsimp only [C]
    nlinarith only [a,b,c]
  simpa only [div_mul_cancel₀ _ cPos.ne'] using strict

private theorem Tends.lt {o : Point} {u : ℝ} {f g : Point → ℝ → ℝ}
    (hf : Tends o u f) (hg : Tends o u g) (order : f o u<g o u) :
    Near o u (fun p v => f p v<g p v) := by
  let ε := (g o u-f o u)/2
  have pos : 0<ε := half_pos (sub_pos.mpr order)
  apply ((hf ε pos).and (hg ε pos)).imp
  intro p v bounds
  have hi := (abs_lt.mp bounds.1).2
  have lo := (abs_lt.mp bounds.2).1
  dsimp only [ε] at hi lo
  linarith only [hi,lo]

private theorem Tends.div {o : Point} {u : ℝ} {f g : Point → ℝ → ℝ}
    (hf : Tends o u f) (hg : Tends o u g) (nz : g o u≠0) :
    Tends o u (fun p v => f p v/g p v) := by
  intro ε pos
  let lo := f o u/g o u-ε
  let hi := f o u/g o u+ε
  have less : lo<f o u/g o u := sub_lt_self _ pos
  have more : f o u/g o u<hi := lt_add_of_pos_right _ pos
  have cL := (Tends.const o u lo).mul hg
  have cH := (Tends.const o u hi).mul hg
  rcases lt_or_gt_of_ne nz with negative | positive
  · have guard := (hg.lt (Tends.const o u 0) negative).and
      ((hf.lt cL ((lt_div_iff_of_neg negative).mp less)).and
        (cH.lt hf ((div_lt_iff_of_neg negative).mp more)))
    apply guard.imp
    intro p v ⟨sign,before,after⟩
    have a := (lt_div_iff_of_neg sign).mpr before
    have b := (div_lt_iff_of_neg sign).mpr after
    exact abs_lt.mpr ⟨by dsimp [lo] at a; linarith only [a],by dsimp [hi] at b; linarith only [b]⟩
  · have guard := ((Tends.const o u 0).lt hg positive).and
      ((cL.lt hf ((lt_div_iff₀ positive).mp less)).and
        (hf.lt cH ((div_lt_iff₀ positive).mp more)))
    apply guard.imp
    intro p v ⟨sign,before,after⟩
    have a := (lt_div_iff₀ sign).mpr before
    have b := (div_lt_iff₀ sign).mpr after
    exact abs_lt.mpr ⟨by dsimp [lo] at a; linarith only [a],by dsimp [hi] at b; linarith only [b]⟩

private noncomputable def arrival (m : Mirror) (h : ℝ) (p : Point) (v : ℝ) : ℝ :=
  MirrorSlopeSigns.numerator p m/lineRate m h v

private noncomputable def along (m : Mirror) (h : ℝ) (p : Point) (v : ℝ) : ℝ :=
  -endpointValue p m.startPoint h v/lineRate m h v

private theorem chart_intersection {m : Mirror} {p : Point} {h v t s : ℝ}
    (nz : lineRate m h v≠0) :
    advance p (h,v) t=advance m.startPoint m.tangent s ↔
      t=arrival m h p v ∧ s=along m h p v := by
  have aim : toward p (advance p (h,v) 1)=(h,v) := by
    apply Prod.ext <;> dsimp [toward,advance] <;> ring
  have endpoint (e : Point) : orient p (advance p (h,v) 1) e=endpointValue p e h v := by
    dsimp [orient,endpointValue,advance]
    ring
  have rate : endpointValue p m.endPoint h v-endpointValue p m.startPoint h v=lineRate m h v := by
    dsimp [endpointValue,lineRate,Mirror.tangent]
    ring
  have crossing := intersection_iff p (advance p (h,v) 1) m t s
  dsimp only at crossing
  rw [aim,endpoint,endpoint,rate] at crossing
  exact (crossing nz).trans (and_congr (eq_div_iff nz).symm (eq_div_iff nz).symm)

private theorem chart_contact {m : Mirror} {p : Point} {h v t : ℝ}
    (nz : lineRate m h v≠0) :
    advance p (h,v) t∈m.closedSegment ↔ t=arrival m h p v ∧
      0≤along m h p v ∧ along m h p v≤1 := by
  constructor
  · rintro ⟨s,lo,hi,location⟩
    obtain ⟨rfl,rfl⟩ := (chart_intersection nz).mp location
    exact ⟨rfl,lo,hi⟩
  · rintro ⟨eq,lo,hi⟩
    exact ⟨along m h p v,lo,hi,(chart_intersection nz).mpr ⟨eq,rfl⟩⟩

private theorem rate_tends (m : Mirror) (h : ℝ) (o : Point) (u : ℝ) :
    Tends o u (fun _ v => lineRate m h v) :=
  (Tends.const o u (h*m.tangent.2)).sub ((Tends.slope o u).mul (Tends.const o u m.tangent.1))

private theorem arrival_tends {m : Mirror} {h u : ℝ} {o : Point}
    (nz : lineRate m h u≠0) : Tends o u (arrival m h) := by
  apply Tends.div _ (rate_tends m h o u) nz
  exact (((Tends.const o u m.startPoint.1).sub (Tends.x o u)).mul
    ((Tends.const o u m.endPoint.2).sub (Tends.y o u))).sub
    (((Tends.const o u m.startPoint.2).sub (Tends.y o u)).mul
      ((Tends.const o u m.endPoint.1).sub (Tends.x o u)))

private theorem along_tends {m : Mirror} {h u : ℝ} {o : Point}
    (nz : lineRate m h u≠0) : Tends o u (along m h) := by
  apply Tends.div _ (rate_tends m h o u) nz
  have a := (Tends.const o u h).mul ((Tends.const o u m.startPoint.2).sub (Tends.y o u))
  have b := (Tends.slope o u).mul ((Tends.const o u m.startPoint.1).sub (Tends.x o u))
  have limit := (Tends.const o u 0).sub (a.sub b)
  simpa only [zero_sub,endpointValue] using limit

private theorem rate_stays_nonzero {m : Mirror} {o : Point} {h u : ℝ}
    (nz : lineRate m h u≠0) : Near o u (fun _ v => lineRate m h v≠0) := by
  rcases lt_or_gt_of_ne nz with neg | pos
  · exact ((rate_tends m h o u).lt (Tends.const o u 0) neg).imp (fun _ _ vNeg => vNeg.ne)
  · exact ((Tends.const o u 0).lt (rate_tends m h o u) pos).imp (fun _ _ vPos => vPos.ne')

/-- A mirror that misses an unfolded flight between two continuous times
still misses the flight after a joint source and direction perturbation. -/
private theorem misses_near {m : Mirror} {o : Point} {h u : ℝ}
    {start stop : Point → ℝ → ℝ}
    (nz : lineRate m h u≠0) (lo : Tends o u start) (hi : Tends o u stop)
    (clear : ∀ t, start o u≤t → t≤stop o u → advance o (h,u) t∉m.closedSegment) :
    Near o u (fun p v => ∀ t, start p v≤t → t≤stop p v → ¬ClosedContact ⟨p,(h,v)⟩ m t) := by
  have empty : ¬ (start o u≤arrival m h o u ∧ arrival m h o u≤stop o u ∧
      0≤along m h o u ∧ along m h o u≤1) := by
    rintro ⟨lower,upper,after,before⟩
    exact clear _ lower upper ((chart_contact nz).mpr ⟨rfl,after,before⟩)
  have time := arrival_tends (o := o) nz
  have pos := along_tends (o := o) nz
  push Not at empty
  by_cases early : arrival m h o u<start o u
  · exact (time.lt lo early).imp (fun _ _ ht _ lower _ contact =>
      lower.not_gt (((chart_contact contact.2.2).mp contact.2.1).1.symm ▸ ht))
  by_cases late : stop o u<arrival m h o u
  · exact (hi.lt time late).imp (fun _ _ ht _ _ upper contact =>
      upper.not_gt (((chart_contact contact.2.2).mp contact.2.1).1.symm ▸ ht))
  by_cases low : along m h o u<0
  · exact (pos.lt (Tends.const o u 0) low).imp (fun _ _ hs _ _ _ contact =>
      hs.not_ge ((chart_contact contact.2.2).mp contact.2.1).2.1)
  have high := empty (le_of_not_gt early) (le_of_not_gt late) (le_of_not_gt low)
  exact ((Tends.const o u 1).lt pos high).imp (fun _ _ hs _ _ _ contact =>
    hs.not_ge ((chart_contact contact.2.2).mp contact.2.1).2.2)

private theorem interior_near {m : Mirror} {o : Point} {h u T : ℝ}
    {start : Point → ℝ → ℝ} (lo : Tends o u start) (later : start o u<T)
    (center : Hit ⟨o,(h,u)⟩ m T) :
    Near o u (fun p v => start p v<arrival m h p v ∧ Hit ⟨p,(h,v)⟩ m (arrival m h p v)) := by
  obtain ⟨nz,time,loAlong,hiAlong⟩ := contact_formula center
  change T=arrival m h o u at time
  have timeTends := arrival_tends (o := o) nz
  have alongTends := along_tends (o := o) nz
  have ordered := lo.lt timeTends (show start o u<arrival m h o u from time ▸ later)
  have positive := (Tends.const o u 0).lt timeTends (show 0<arrival m h o u from time ▸ center.1)
  have lower := (Tends.const o u 0).lt alongTends loAlong
  have upper := alongTends.lt (Tends.const o u 1) hiAlong
  apply ((ordered.and positive).and ((lower.and upper).and (rate_stays_nonzero (o := o) nz))).imp
  intro p v ⟨⟨before,pos⟩,⟨⟨after,below⟩,transverse⟩⟩
  exact ⟨before,pos,
    ⟨along m h p v,after,below,(chart_intersection transverse).mpr ⟨rfl,rfl⟩⟩,
    sub_ne_zero.mp transverse⟩

private theorem joint_prefix {n : ℕ} {ms : Fin n → Mirror} {o : Point} {h u : ℝ}
    {word : List (Fin n)} {a : Ray}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (regular : ∀ prior rest, word=prior++rest → ∀ j, lineRate (copy ms prior j) h u≠0)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word a) :
    ∃ clock : Point → ℝ → ℝ, Tends o u clock ∧ ClosedCheckpoint ms word o h u a (clock o u) ∧
      Near o u (fun p v => ∃ r, ClearPrefix ms ⟨p,(h,v)⟩ word r ∧
        ClosedCheckpoint ms word p h v r (clock p v)) := by
  induction path with
  | nil =>
    have zero (p : Point) (v : ℝ) : ClosedCheckpoint ms [] p h v ⟨p,(h,v)⟩ 0 := by
      obtain ⟨T,found⟩ := exists_closed_checkpoint (ClosedFollows.nil (ms := ms) ⟨p,(h,v)⟩)
      rwa [found.empty_time rfl] at found
    exact ⟨fun _ _ => 0,Tends.const o u 0,zero o u,1,zero_lt_one,
      fun p v _ => ⟨_,.nil,zero p v⟩⟩
  | @next prior a i t path first safe ih =>
    have previous (before after : List (Fin n)) (eq : prior=before++after) :
        ∀ j, lineRate (copy ms before j) h u≠0 :=
      regular before (after++[i]) (by rw [eq,List.append_assoc])
    obtain ⟨clock,clockTends,chart,reached⟩ := ih previous
    have transverse := regular prior [i] rfl
    let copied := copy ms prior i
    let nextClock := arrival copied h
    have closedFirst : ClosedFirst ms a i t := by
      refine ⟨closed_contact_of_hit first.1,?_⟩
      intro j s early contact
      exact safe j s contact.1 early (sub_ne_zero.mp contact.2.2) contact.2.1
    have center : Hit ⟨o,(h,u)⟩ copied (clock o u+t) := by
      have mapped := (MirrorFrame.map_hit_iff (frame (prior.map ms)) a (ms i) t).mpr first.1
      change Hit ((frame (prior.map ms)).ray a) copied t at mapped
      rw [chart.ray_eq] at mapped
      exact ((shifted_hit chart.time_nonnegative).mp mapped).2
    have exactTime : clock o u+t=nextClock o u := (contact_formula center).2.1
    have nextTends : Tends o u nextClock := arrival_tends (transverse i)
    have other : Near o u (fun p v => ∀ j, j≠i → some j≠prior.getLast? →
      ∀ s, clock p v≤s → s≤nextClock p v → ¬ClosedContact ⟨p,(h,v)⟩ (copy ms prior j) s) := by
      classical
      apply Near.all
      intro j
      by_cases relevant : j≠i ∧ some j≠prior.getLast?
      · have room := closed_window_clear outside disjoint (clear_prefix_follows_with_tips path)
          chart closedFirst j (fun eq => relevant.1 (Option.some.inj eq)) relevant.2 (transverse j)
        have avoid := misses_near (transverse j) clockTends nextTends
          (fun s lower upper => room s lower (upper.trans_eq exactTime.symm))
        exact avoid.imp (fun _ _ rules _ _ => rules)
      · exact ⟨1,zero_lt_one,fun _ _ _ different prev => (relevant ⟨different,prev⟩).elim⟩
    have nearby := interior_near clockTends (lt_add_of_pos_right _ first.1.1) center
    refine ⟨nextClock,nextTends,exactTime ▸
      checkpoint_next_mirror axis (clear_prefix_follows_with_tips path) chart closedFirst,?_⟩
    apply ((reached.and nearby).and other).imp
    intro p v ⟨⟨⟨r,clear,atStart⟩,after,target⟩,exclude⟩
    let dt := nextClock p v-clock p v
    have positive : 0<dt := sub_pos.mpr after
    have additive : clock p v+dt=nextClock p v := by dsimp [dt]; ring
    have hit : Hit r (ms i) dt := by
      let F := frame (prior.map ms)
      apply (MirrorFrame.map_hit_iff F r (ms i) dt).mp
      change Hit ((frame (prior.map ms)).ray r) copied dt
      rw [atStart.ray_eq]
      exact (shifted_hit atStart.time_nonnegative).mpr ⟨positive,additive.symm ▸ target⟩
    have firstHit : ClosedFirst ms r i dt := by
      refine ⟨closed_contact_of_hit hit,?_⟩
      intro j s early contact
      have mapped := (closed_chart_contact atStart contact.1 j).mp contact
      by_cases same : j=i
      · subst j
        have eq := closed_contact_time_unique mapped (closed_contact_of_hit target)
        linarith only [eq,additive,early]
      by_cases prev : some j=prior.getLast?
      · have eq := closed_contact_time_unique mapped (atStart.previous_hit j prev)
        linarith only [eq,contact.1]
      exact exclude j same prev (clock p v+s) (by linarith only [contact.1])
        (by linarith only [early,additive]) mapped
    exact ⟨_,clear_extend clear firstHit hit,additive ▸
      checkpoint_next_mirror axis (clear_prefix_follows_with_tips clear) atStart firstHit⟩

/-- One finite escape word applies to a joint neighborhood of the source
and direction when the original path has strict first contacts and
the unfolded ray is transverse to the mirror supports of its prefixes. -/
theorem clear_escape_persists_jointly {n : ℕ} {ms : Fin n → Mirror} {o : Point} {h u : ℝ}
    {word : List (Fin n)} {a : Ray}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (regular : ∀ prior rest, word=prior++rest → ∀ j, lineRate (copy ms prior j) h u≠0)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word a)
    (finalClear : ∀ j t, ¬ClosedContact a (ms j) t) :
    ∃ δ>0, ∀ p v, distance p o+|v-u|<δ → ∃ r,
      ClearPrefix ms ⟨p,(h,v)⟩ word r ∧ (∀ j t, ¬ClosedContact r (ms j) t) ∧
      EscapesWithReflectingTips ms ⟨p,(h,v)⟩ ∧ Escapes ms ⟨p,(h,v)⟩ := by
  obtain ⟨clock,clockTends,chart,reached⟩ := joint_prefix axis outside disjoint regular path
  have competitors : Near o u (fun p v => ∀ j, some j≠word.getLast? →
      ∀ s, clock p v≤s → ¬ClosedContact ⟨p,(h,v)⟩ (copy ms word j) s) := by
    classical
    apply Near.all
    intro j
    by_cases other : some j≠word.getLast?
    · have cross := regular word [] (List.append_nil word).symm j
      have misses (s : ℝ) (lo : clock o u≤s) : advance o (h,u) s∉(copy ms word j).closedSegment := by
        intro member
        rcases lo.lt_or_eq with later | current
        · have contact : ClosedContact ⟨o,(h,u)⟩ (copy ms word j) (clock o u+(s-clock o u)) := by
            rw [show clock o u+(s-clock o u)=s by ring]
            exact ⟨chart.time_nonnegative.trans_lt later,member,cross⟩
          exact finalClear j (s-clock o u) ((closed_chart_contact chart (sub_pos.mpr later) j).mpr contact)
        · rw [←current] at member
          exact closed_chart_clearance_at_start outside disjoint (clear_prefix_follows_with_tips path)
            chart j other member
      have ownTime := arrival_tends (o := o) cross
      apply (misses_near cross clockTends ownTime (fun s lo _ => misses s lo)).imp
      intro p v avoid _ s lo contact
      exact avoid s lo ((chart_contact contact.2.2).mp contact.2.1).1.le contact
    · exact ⟨1,zero_lt_one,fun _ _ _ distinct => (other distinct).elim⟩
  apply (reached.and competitors).imp
  intro p v ⟨⟨r,clear,atStart⟩,avoid⟩
  have noHit (j : Fin n) (t : ℝ) : ¬ClosedContact r (ms j) t := by
    intro contact
    have mapped := (closed_chart_contact atStart contact.1 j).mp contact
    by_cases prev : some j=word.getLast?
    · have eq := closed_contact_time_unique mapped (atStart.previous_hit j prev)
      linarith only [eq,contact.1]
    exact avoid j prev (clock p v+t) (le_add_of_nonneg_right contact.1.le) mapped
  have moving : r.direction≠(0,0) := by
    intro stop
    have velocity := congrArg Ray.direction atStart.ray_eq
    change (frame (word.map ms)).vector r.direction=(h,v) at velocity
    rw [stop,MirrorFrame.vector_zero] at velocity
    exact axis (congrArg Prod.fst velocity).symm
  exact ⟨r,clear,noHit,both_escape_of_clear_prefix clear moving noHit⟩

private noncomputable def parallelSlopes {n : ℕ} (ms : Fin n → Mirror) (depth : ℕ) : List ℝ :=
  (words n depth).flatMap fun word => (List.finRange n).map fun j =>
    (copy ms word j).tangent.2/(copy ms word j).tangent.1

private theorem parallel_mem {n : ℕ} {ms : Fin n → Mirror} {h u : ℝ}
    (axis : h≠0) (prior : List (Fin n)) (j : Fin n) (parallel : lineRate (copy ms prior j) h (h*u)=0) :
    u∈parallelSlopes ms prior.length := by
  let m := copy ms prior j
  have eq : m.tangent.2=u*m.tangent.1 := by
    have product : h*(m.tangent.2-u*m.tangent.1)=0 := by
      simpa only [lineRate,mul_sub,mul_assoc] using parallel
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left axis)
  have side : m.tangent.1≠0 := by
    intro zero
    have flat : m.tangent.2=0 := by rw [eq,zero,mul_zero]
    exact m.nondegenerate (Prod.ext (sub_eq_zero.mp zero) (sub_eq_zero.mp flat)).symm
  have slope : u=m.tangent.2/m.tangent.1 := (eq_div_iff side).mpr eq.symm
  apply List.mem_flatMap.mpr
  exact ⟨prior,mem_words prior.length prior le_rfl,List.mem_map.mpr
    ⟨j,List.mem_finRange j,slope.symm⟩⟩

open MirrorWordAvoidance

/-- A common escape interval at one source contains an interval of
directions that all follow one escaping word throughout a neighborhood
of source positions. -/
theorem common_interval_stable_jointly {n : ℕ} {ms : Fin n → Mirror} {o : Point} {h s : ℝ}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (interval : HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨o,(h,h*v)⟩ ∧ Escapes ms ⟨o,(h,h*v)⟩)) :
    ∃ (u δ ε : ℝ) (word : List (Fin n)), 0<δ ∧ 0<ε ∧
      ∀ p v, distance p o<δ → |v-u|<ε → ∃ r,
        ClearPrefix ms ⟨p,(h,h*v)⟩ word r ∧ (∀ j t, ¬ClosedContact r (ms j) t) ∧
        EscapesWithReflectingTips ms ⟨p,(h,h*v)⟩ ∧ Escapes ms ⟨p,(h,h*v)⟩ := by
  obtain ⟨width,pos,near⟩ := interval
  obtain ⟨u,lo,hi,avoids⟩ := avoid_finite_lists (fun k => endpointSlopes ms o k++parallelSlopes ms k)
    (s-width) (s+width) (by linarith only [pos])
  have close : |u-s|<width := abs_lt.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  have tips (k : ℕ) : u∉endpointSlopes ms o k :=
    fun member => avoids k (List.mem_append_left _ member)
  have regular (prior : List (Fin n)) (j : Fin n) : lineRate (copy ms prior j) h (h*u)≠0 :=
    fun zero => avoids prior.length (List.mem_append_right _ (parallel_mem axis prior j zero))
  obtain ⟨word,a,route,_,clear⟩ := (near u close).1
  have openRoute := (follows_agrees_after_word axis tips (Follows.nil ⟨o,(h,h*u)⟩)).mp route
  obtain ⟨radius,positive,stable⟩ := clear_escape_persists_jointly axis outside disjoint
    (fun prior _ _ => regular prior) (regular_word_is_clear axis tips openRoute) clear
  have scale := abs_pos.mpr axis
  refine ⟨u,radius/2,(radius/2)/|h|,word,half_pos positive,
    div_pos (half_pos positive) scale,fun p v sourceNear angleNear => stable p (h*v) ?_⟩
  have slopeNear := (lt_div_iff₀ scale).mp angleNear
  rw [←mul_sub,abs_mul,mul_comm |h|]
  linarith only [sourceNear,slopeNear]

open MirrorInteriorLeg ObtuseDeepTraceExample
open ObtuseDeepShortLeft (common_interval_with_lower_coverage)
open ReflectingBranchCertificate (Face)

/-- The fixed-support family has a product of an open source region and
an open interval of directions following the same escaping word. -/
theorem joint_escape_with_lower_coverage {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (covers : ∀ z∈Set.Icc (-7:ℝ) (-27/10), (z,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ (h u δ ε : ℝ) (word : List (Fin 4)), h≠0 ∧ 0<δ ∧ 0<ε ∧
      ∀ p v, distance p source<δ → |v-u|<ε → ∃ r,
        ClearPrefix ms ⟨p,(h,h*v)⟩ word r ∧ (∀ j t, ¬ClosedContact r (ms j) t) ∧
        EscapesWithReflectingTips ms ⟨p,(h,h*v)⟩ ∧ Escapes ms ⟨p,(h,h*v)⟩ := by
  have faces (i : Fin 4) (active : i≠3) : (ranges i).face.fits (ms i) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Face.fits] using geo.left
    · simpa [ranges,Face.fits] using geo.right
    · simpa [ranges,Face.fits] using geo.near
    · exact (active rfl).elim
  obtain ⟨h,s,axis,interval⟩ := common_interval_with_lower_coverage geo covers disjoint
  obtain ⟨u,δ,ε,word,sourcePos,anglePos,stable⟩ := common_interval_stable_jointly axis
    (source_clear_of_faces geo.heights faces geo.far) disjoint interval
  exact ⟨h,u,δ,ε,word,axis,sourcePos,anglePos,stable⟩

/-- Small independent changes to the source and angle in the concrete
example preserve the particular twenty-five-reflection escape word. -/
theorem joint_twenty_five_reflection_escape :
    ∃ (u δ ε : ℝ), 0<δ ∧ 0<ε ∧ ∀ p v, distance p source<δ → |v-u|<ε →
      ∃ r, ClearPrefix mirrors ⟨p,(-69/10,v)⟩ word r ∧
        (∀ j t, ¬ClosedContact r (mirrors j) t) ∧
        EscapesWithReflectingTips mirrors ⟨p,(-69/10,v)⟩ ∧ Escapes mirrors ⟨p,(-69/10,v)⟩ := by
  let h : ℝ := -69/10
  have axis : h≠0 := by norm_num [h]
  have faces (i : Fin 4) (active : i≠3) : (ranges i).face.fits (mirrors i) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Face.fits] using layout.left
    · simpa [ranges,Face.fits] using layout.right
    · simpa [ranges,Face.fits] using layout.near
    · exact (active rfl).elim
  have outside := source_clear_of_faces layout.heights faces layout.far
  obtain ⟨width,pos,near⟩ := concrete_interval
  obtain ⟨u,lo,hi,avoids⟩ := avoid_finite_lists (fun k => (parallelSlopes mirrors k).map (fun s => h*s))
    (-1-width) (-1+width) (by linarith only [pos])
  have close : |u-(-1)|<width := abs_lt.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  obtain ⟨a,path,clear,_,_⟩ := near u close
  have rate (prior : List (Fin 4)) (j : Fin 4) : lineRate (copy mirrors prior j) h u≠0 := by
    intro zero
    have eq : h*(u/h)=u := by rw [mul_comm,div_mul_cancel₀ _ axis]
    have bad := parallel_mem axis prior j (u := u/h) (by rwa [eq])
    exact avoids prior.length (List.mem_map.mpr ⟨u/h,bad,eq⟩)
  obtain ⟨radius,positive,stable⟩ := clear_escape_persists_jointly axis outside disjoint
    (fun prior _ _ => rate prior) path clear
  exact ⟨u,radius/2,radius/2,half_pos positive,half_pos positive,
    fun p v a b => stable p v (by linarith only [a,b])⟩

#print axioms clear_escape_persists_jointly
#print axioms common_interval_stable_jointly
#print axioms joint_escape_with_lower_coverage
#print axioms joint_twenty_five_reflection_escape

end OMA.S_mo_286155.MirrorJointClearEscape
