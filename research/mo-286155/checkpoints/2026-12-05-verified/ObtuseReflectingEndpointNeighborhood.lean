import ObtuseReflectingSwitchDepth

namespace OMA.S_mo_286155.ObtuseReflectingEndpointNeighborhood

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold MirrorSlopePaths
open MirrorSlopeSigns MirrorEndpointPerturbation MirrorClearPath MirrorEscapeStability
open ObtuseWedgePhase

/-- Unfold a finite first-contact word, including its endpoint reflections. -/
theorem closed_unfolded {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r stop : Ray} (follows : ClosedFollows ms word r stop) :
    (wordLinear (word.map ms)).apply stop.direction=r.direction ∧
    ∃ time : ℝ, 0≤time ∧ (word≠[] → 0<time) ∧
      wordPoint (word.map ms) stop.origin=advance r.origin r.direction time := by
  induction follows with
  | nil r =>
    refine ⟨by simp [wordLinear,identity,Orthogonal.apply],0,le_refl _,by simp,?_⟩
    simp [wordPoint,advance]
  | @hit i t rest r stop step tail ih =>
    obtain ⟨vel,τ,τlo,_,pos⟩ := ih
    have newv : (afterHit r (ms i) t).direction=reflected (ms i) r.direction := rfl
    rw [newv] at vel
    refine ⟨?_,t+τ,(add_pos_of_pos_of_nonneg step.1.1 τlo).le,
      fun _ => add_pos_of_pos_of_nonneg step.1.1 τlo,?_⟩
    · simp only [List.map_cons,wordLinear,comp_apply,mirror_apply,vel,mirror_involution]
    · rw [List.map_cons,wordPoint,pos,ObtuseTwoGlue.image_advance]
      change advance (ObtuseTwoGlue.image (ms i) (advance r.origin r.direction t))
        (reflected (ms i) (reflected (ms i) r.direction)) τ = _
      have fixed := ObtuseTwoGlue.image_fixes_closed (ms i) _ step.1.2.1
      rw [fixed,mirror_involution]
      apply Prod.ext <;> dsimp [advance] <;> ring

/-- Immediately after the last listed reflection the ray is on that
mirror and is transverse to its supporting line. -/
private theorem closed_ends_at {n : ℕ} {ms : Fin n → Mirror} {initialWord : List (Fin n)}
    {i : Fin n} {r z : Ray} (path : ClosedFollows ms (initialWord++[i]) r z) :
    z.origin ∈ (ms i).closedSegment ∧ (ms i).sideRate z.direction≠0 := by
  induction initialWord generalizing r with
  | nil =>
    simp only [List.nil_append] at path
    cases path with
    | hit first tail =>
      cases tail
      refine ⟨first.1.2.1,?_⟩
      have flip : (ms i).sideRate (reflected (ms i) r.direction) =
          -(ms i).sideRate r.direction := by
        dsimp [Mirror.sideRate,reflected]
        ring
      change (ms i).sideRate (reflected (ms i) r.direction)≠0
      rw [flip]
      exact neg_ne_zero.mpr first.1.2.2
  | cons j initialWord ih =>
    simp only [List.cons_append] at path
    cases path with
    | hit _ tail => exact ih tail

/-- The state reached by a word, written in its unfolded chart at an
absolute time. The final mirror, when present, is hit at that time. -/
structure ClosedCheckpoint {n : ℕ} (ms : Fin n → Mirror) (word : List (Fin n))
    (o : Point) (h u : ℝ) (a : Ray) (T : ℝ) : Prop where
  time_nonnegative : 0≤T
  ray_eq : (frame (word.map ms)).ray a=⟨advance o (h,u) T,(h,u)⟩
  empty_time : word=[] → T=0
  previous_hit : ∀ j, some j=word.getLast? → ClosedContact ⟨o,(h,u)⟩ (copy ms word j) T

/-- A finite reflecting-tip word determines its unfolded chart state. -/
theorem exists_closed_checkpoint {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u : ℝ} {a : Ray} (path : ClosedFollows ms word ⟨o,(h,u)⟩ a) :
    ∃ T, ClosedCheckpoint ms word o h u a T := by
  rcases word.eq_nil_or_concat with rfl | ⟨prior,i,eq⟩
  · cases path
    refine ⟨0,le_rfl,?_,fun _ => rfl,?_⟩
    · change (⟨(frame []).point o,(frame []).vector (h,u)⟩ : Ray)=_
      simp [frame_point,frame_vector,wordPoint,wordLinear,identity,Orthogonal.apply,advance]
    · intro j empty
      simp at empty
  · rw [List.concat_eq_append] at eq
    subst word
    let w := prior++[i]
    let F := frame (w.map ms)
    obtain ⟨v,T,T0,positive,location⟩ := closed_unfolded path
    have move : F.vector a.direction=(h,u) := (frame_vector _ _).trans v
    have point : F.point a.origin=advance o (h,u) T := (frame_point _ _).trans location
    have notEmpty : w≠[] := by simp [w]
    refine ⟨T,T0,?_,fun empty => (notEmpty empty).elim,?_⟩
    · change (⟨F.point a.origin,F.vector a.direction⟩ : Ray)=_
      rw [point,move]
    · intro j last
      have same : j=i := by simpa using last
      subst j
      obtain ⟨contact,rate⟩ := closed_ends_at path
      refine ⟨positive notEmpty,?_,?_⟩
      · change advance o (h,u) T ∈ (F.mirror (ms i)).closedSegment
        rw [←point]
        exact (MirrorFrame.map_closedSegment F _ _).mpr contact
      · change h*(F.mirror (ms i)).tangent.2-u*(F.mirror (ms i)).tangent.1≠0
        rw [MirrorFrame.map_tangent,←show (F.vector a.direction).1=h from congrArg Prod.fst move,
          ←show (F.vector a.direction).2=u from congrArg Prod.snd move]
        exact sub_ne_zero.mpr ((MirrorFrame.map_transverse F _ _).mpr (sub_ne_zero.mp rate))


/-- Express a point on a folded flight in its unfolded chart. -/
theorem closed_chart_point {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u : ℝ} {a : Ray} {T : ℝ}
    (state : ClosedCheckpoint ms word o h u a T) (t : ℝ) :
    (frame (word.map ms)).point (advance a.origin a.direction t)=advance o (h,u) (T+t) := by
  have origin : (frame (word.map ms)).point a.origin=advance o (h,u) T :=
    congrArg Ray.origin state.ray_eq
  have velocity : (frame (word.map ms)).vector a.direction=(h,u) :=
    congrArg Ray.direction state.ray_eq
  rw [MirrorFrame.map_advance,origin,velocity]
  apply Prod.ext <;> dsimp only [advance] <;> ring

/-- Shift a transverse contact into the unfolded chart. -/
theorem closed_chart_contact {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u : ℝ} {a : Ray} {T t : ℝ}
    (state : ClosedCheckpoint ms word o h u a T) (positive : 0<t) (i : Fin n) :
    ClosedContact a (ms i) t ↔ ClosedContact ⟨o,(h,u)⟩ (copy ms word i) (T+t) := by
  let F := frame (word.map ms)
  have velocity : F.vector a.direction=(h,u) := congrArg Ray.direction state.ray_eq
  have contact : advance o (h,u) (T+t)∈(copy ms word i).closedSegment ↔
      advance a.origin a.direction t∈(ms i).closedSegment := by
    rw [←closed_chart_point state t]
    exact MirrorFrame.map_closedSegment F _ _
  have crossing : (copy ms word i).sideRate (h,u)≠0 ↔ (ms i).sideRate a.direction≠0 := by
    have rate := MirrorFrame.map_transverse F a.direction (ms i).tangent
    rw [←MirrorFrame.map_tangent,velocity] at rate
    change (F.mirror (ms i)).sideRate (h,u)≠0 ↔ (ms i).sideRate a.direction≠0
    simpa only [Mirror.sideRate,sub_ne_zero] using rate
  constructor
  · intro hit
    exact ⟨add_pos_of_nonneg_of_pos state.time_nonnegative positive,contact.mpr hit.2.1,crossing.mpr hit.2.2⟩
  · intro hit
    exact ⟨positive,contact.mp hit.2.1,crossing.mp hit.2.2⟩

/-- Disjointness clears every unfolded mirror except the one just reflected from. -/
theorem closed_chart_clearance_at_start {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u : ℝ} {a : Ray} {T : ℝ}
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClosedFollows ms word ⟨o,(h,u)⟩ a) (state : ClosedCheckpoint ms word o h u a T)
    (j : Fin n) (different : some j≠word.getLast?) :
    advance o (h,u) T∉(copy ms word j).closedSegment := by
  intro meets
  rcases word.eq_nil_or_concat with empty | ⟨before,i,shape⟩
  · have source : a=⟨o,(h,u)⟩ := by rw [empty] at path; cases path; rfl
    have original : a.origin∈(ms j).closedSegment := by
      apply (MirrorFrame.map_closedSegment (frame (word.map ms)) _ _).mp
      have origin : (frame (word.map ms)).point a.origin=advance o (h,u) T :=
        congrArg Ray.origin state.ray_eq
      rw [origin]
      exact meets
    rw [source] at original
    exact outside j original
  · have last : some i=word.getLast? := by rw [shape,List.concat_eq_append]; simp
    have separate : j≠i := fun same => different (by rw [same]; exact last)
    have atPrevious := (state.previous_hit i last).2.1
    have apart := (MirrorFrame.map_disjoint (frame (word.map ms)) _ _).mpr (disjoint j i separate)
    exact Set.disjoint_left.mp apart meets atPrevious

/-- Competing supports miss the full unfolded first-contact interval. -/
theorem closed_window_clear {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u : ℝ} {a : Ray} {T t : ℝ} {i : Fin n}
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClosedFollows ms word ⟨o,(h,u)⟩ a)
    (state : ClosedCheckpoint ms word o h u a T) (first : ClosedFirst ms a i t) :
    ∀ j, some j≠some i → some j≠word.getLast? →
      lineRate (copy ms word j) h u≠0 → ∀ s, T≤s → s≤T+t →
      advance o (h,u) s ∉ (copy ms word j).closedSegment := by
  intro j different notPrev transverse s lo hi meets
  rcases lo.lt_or_eq with positive | atStart
  · rcases hi.lt_or_eq with earlier | endTime
    · have absolute : T+(s-T)=s := by ring
      have contact : ClosedContact ⟨o,(h,u)⟩ (copy ms word j) (T+(s-T)) := by
        rw [absolute]
        exact ⟨state.time_nonnegative.trans_lt positive,meets,transverse⟩
      exact first.2 j (s-T) (by linarith only [earlier])
        ((closed_chart_contact state (sub_pos.mpr positive) j).mpr contact)
    · have target := (closed_chart_contact state first.1.1 i).mp first.1
      have apart := (MirrorFrame.map_disjoint (frame (word.map ms)) _ _).mpr
        (disjoint j i (fun same => different (congrArg some same)))
      rw [endTime] at meets
      exact Set.disjoint_left.mp apart meets target.2.1
  · rw [←atStart] at meets
    exact closed_chart_clearance_at_start outside disjoint path state j notPrev meets

private theorem signed_position (m : Mirror) (o : Point) (h v t : ℝ)
    (member : advance o (h,v) t∈m.closedSegment) :
    t*lineRate m h v= -m.signedSide o := by
  have onLine := MirrorSeparation.on_support member
  rw [Mirror.signedSide_advance] at onLine
  change m.signedSide o+t*lineRate m h v=0 at onLine
  linarith only [onLine]

private theorem interior_time_near_closed {o : Point} {m : Mirror} {h u T ε : ℝ}
    (atT : ClosedContact ⟨o,(h,u)⟩ m T) (pos : 0<ε) :
    HoldsNear u (fun v => ∀ S, Hit ⟨o,(h,v)⟩ m S → |S-T|<ε) := by
  have form (v : ℝ) : lineRate m h v=h*m.tangent.2+(-m.tangent.1)*v := by
    dsimp [lineRate]
    ring
  have law : T * lineRate m h u= -m.signedSide o := signed_position m o h u T atT.2.1
  have transverse : lineRate m h u≠0 := atT.2.2
  have nz : h*m.tangent.2+(-m.tangent.1)*u≠0 := (form u) ▸ transverse
  have near := affine_ratio_near (a := -m.signedSide o) (b := 0) nz pos
  apply near.imp
  intro v time S hit
  have equation := signed_position m o h v S (MirrorSeparation.reflecting_closed hit.2.1)
  have fromTime : S = -m.signedSide o / lineRate m h v := (eq_div_iff (sub_ne_zero.mpr hit.2.2 : lineRate m h v≠0)).mpr equation
  have atTime := (eq_div_iff transverse).mpr law
  rw [fromTime,atTime,form v,form u]
  simpa only [zero_mul,add_zero] using time.2

/-- The unfolded time of a nearby interior prefix approaches the exact time. -/
theorem nearby_checkpoint {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u : ℝ} {a : Ray} {T ε : ℝ} {allowed : ℝ → Prop}
    (state : ClosedCheckpoint ms word o h u a T) (pos : 0<ε)
    (near : HoldsNear u (fun v => allowed v → ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b)) :
    HoldsNear u (fun v => allowed v → ∃ (b : Ray) (S : ℝ),
      ClearPrefix ms ⟨o,(h,v)⟩ word b ∧ Checkpoint ms word o h v b S ∧ |S-T|<ε) := by
  rcases word.eq_nil_or_concat with empty | ⟨prior,i,eq⟩
  · subst word
    apply near.imp
    intro v follows accept
    obtain ⟨b,path⟩ := follows accept
    obtain ⟨S,atS⟩ := exists_checkpoint path.follows
    refine ⟨b,S,path,atS,?_⟩
    rw [atS.empty_time rfl,state.empty_time rfl,sub_self,abs_zero]
    exact pos
  · have named : some i=word.getLast? := by rw [eq,List.concat_eq_append]; simp
    have window := interior_time_near_closed (state.previous_hit i named) pos
    apply (near.and window).imp
    intro v paths accept
    obtain ⟨b,path⟩ := paths.1 accept
    obtain ⟨S,atS⟩ := exists_checkpoint path.follows
    exact ⟨b,S,path,atS,paths.2 S (atS.previous_hit i named)⟩

private theorem extend_clear_prefix_near {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u : ℝ} {a : Ray} {T t : ℝ} {i : Fin n} {allowed : ℝ → Prop}
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClosedFollows ms word ⟨o,(h,u)⟩ a) (state : ClosedCheckpoint ms word o h u a T)
    (first : ClosedFirst ms a i t)
    (available : HoldsNear u (fun v => allowed v → ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b))
    (target : ∀ ε>0, HoldsNear u (fun v => allowed v → ∃ τ,
      |τ-(T+t)|<ε ∧ Hit ⟨o,(h,v)⟩ (copy ms word i) τ)) :
    HoldsNear u (fun v => allowed v → ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ (word++[i]) b) := by
  obtain ⟨d,dPos,clearance⟩ := transverse_closed_scene_around (copy ms word)
    (some i) word.getLast? none (o := o) (h := h) (u := u) (lower := T) (upper := T+t)
    (fun j target prev _ => closed_window_clear outside disjoint path state first j target prev)
  let δ := min d (t/3)
  have δpos : 0<δ := lt_min dPos (by linarith only [first.1.1])
  have small : δ≤d := min_le_left _ _
  have gap : δ≤t/3 := min_le_right _ _
  apply (((nearby_checkpoint state δpos available).and (target δ δpos)).and clearance).imp
  intro v nearby accept
  obtain ⟨b,S,past,atS,close⟩ := nearby.1.1 accept
  obtain ⟨τ,window,interior⟩ := nearby.1.2 accept
  obtain ⟨sLow,sHigh⟩ := abs_lt.mp close
  obtain ⟨early,late⟩ := abs_lt.mp window
  have Sbefore : S<τ := by linarith only [sHigh,early,gap,first.1.1]
  have position : S+(τ-S)=τ := by ring
  have targetHit : Hit b (ms i) (τ-S) := by
    let F := frame (word.map ms)
    apply (MirrorFrame.map_hit_iff F b (ms i) _).mp
    rw [atS.ray_eq]
    exact (shifted_hit atS.time_nonnegative).mpr ⟨sub_pos.mpr Sbefore,position.symm ▸ interior⟩
  have noContact (j : Fin n) (s : ℝ) (earlier : s<τ-S) :
      ¬ClosedContact b (ms j) s := by
    intro contact
    have mapped := (chart_closed_contact atS contact.1 j).mp contact
    by_cases isTarget : j=i
    · subst j
      have eq := closed_contact_time_unique mapped (closed_contact_of_hit interior)
      linarith only [eq,earlier]
    by_cases isPrevious : some j=word.getLast?
    · have eq := closed_contact_time_unique mapped (closed_contact_of_hit (atS.previous_hit j isPrevious))
      linarith only [eq,contact.1]
    exact nearby.2 j (fun eq => isTarget (Option.some.inj eq)) isPrevious (Option.some_ne_none j)
      (S+s) mapped.1 (by linarith only [sLow,small,contact.1])
      (by linarith only [late,earlier,small]) mapped.2.2 mapped.2.1
  have next : First ms b i (τ-S) :=
    ⟨targetHit,fun j s sooner hit => noContact j s sooner (closed_contact_of_hit hit)⟩
  refine ⟨_,.next past next ?_⟩
  intro j s positive sooner crossing meets
  exact noContact j s sooner ⟨positive,meets,sub_ne_zero.mpr crossing⟩

/-- A reflecting-tip prefix with its number of exact endpoint hits. -/
inductive CountedTipPrefix {n : ℕ} (ms : Fin n → Mirror) (start : Ray) :
    List (Fin n) → Ray → ℕ → Prop where
  | nil : CountedTipPrefix ms start [] start 0
  | interior {word : List (Fin n)} {a : Ray} {i : Fin n} {t : ℝ} {count : ℕ}
      (past : CountedTipPrefix ms start word a count) (first : ClosedFirst ms a i t)
      (hit : Hit a (ms i) t) :
      CountedTipPrefix ms start (word++[i]) (afterHit a (ms i) t) count
  | tip {word : List (Fin n)} {a : Ray} {i : Fin n} {t : ℝ} {count : ℕ}
      (past : CountedTipPrefix ms start word a count) (first : ClosedFirst ms a i t)
      (tipContact : ¬Hit a (ms i) t) :
      CountedTipPrefix ms start (word++[i]) (afterHit a (ms i) t) (count+1)

/-- Append one actual reflecting-tip contact to a finite path. -/
theorem append_first {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} {i : Fin n} {t : ℝ}
    (path : ClosedFollows ms word r a) (first : ClosedFirst ms a i t) :
    ClosedFollows ms (word++[i]) r (afterHit a (ms i) t) := by
  induction path with
  | nil => exact .hit first (.nil _)
  | hit atHead tail ih => exact .hit atHead (ih first)

theorem CountedTipPrefix.follows {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} {count : ℕ}
    (path : CountedTipPrefix ms r word a count) : ClosedFollows ms word r a := by
  induction path with
  | nil => exact .nil _
  | interior _ first _ ih => exact append_first ih first
  | tip _ first _ ih => exact append_first ih first

private theorem split_last_closed {n : ℕ} {ms : Fin n → Mirror} {r z : Ray}
    {w : List (Fin n)} {i : Fin n} (h : ClosedFollows ms (w++[i]) r z) :
    ∃ (base : Ray) (t : ℝ), ClosedFollows ms w r base ∧ ClosedFirst ms base i t ∧
      z=afterHit base (ms i) t := by
  induction w generalizing r with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | hit first tail =>
      cases tail
      exact ⟨r,_,.nil _,first,rfl⟩
  | cons j w ih =>
    simp only [List.cons_append] at h
    cases h with
    | hit first tail =>
      obtain ⟨q,t,path,last,eq⟩ := ih tail
      exact ⟨q,t,.hit first path,last,eq⟩

/-- Every finite reflecting-tip trajectory has an exact tip count. -/
theorem closed_prefix_has_tip_count {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} (path : ClosedFollows ms word r a) :
    ∃ count, CountedTipPrefix ms r word a count := by
  rcases word.eq_nil_or_concat with empty | ⟨prior,i,shape⟩
  · subst word
    cases path
    exact ⟨0,.nil⟩
  · rw [List.concat_eq_append] at shape
    have same : ClosedFollows ms (prior++[i]) r a := shape ▸ path
    obtain ⟨b,t,past,first,eq⟩ := split_last_closed same
    obtain ⟨count,counted⟩ := closed_prefix_has_tip_count past
    rw [shape,eq]
    by_cases interior : Hit b (ms i) t
    · exact ⟨count,.interior counted first interior⟩
    · exact ⟨count+1,.tip counted first interior⟩
termination_by word.length
decreasing_by rw [shape]; simp

/-- Each exact tip contributes one sign constraint on the launch
slope. Near the original launch, these constraints are necessary
for the same interior-hit word and sufficient for a clear prefix. -/
theorem endpoint_constraints_for_prefix {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {a : Ray} {count : ℕ} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (route : CountedTipPrefix ms ⟨o,(h,u)⟩ word a count) :
    ∃ signs : List ℝ, signs.length=count ∧ (∀ s∈signs, s≠0) ∧
      HoldsNear u (fun v =>
        ((∀ s∈signs, 0<s*(v-u)) → ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b) ∧
        ((∃ b, Follows ms word ⟨o,(h,v)⟩ b) → ∀ s∈signs, 0<s*(v-u))) := by
  induction route with
  | nil =>
    refine ⟨[],rfl,by simp,1,zero_lt_one,fun _ _ => ⟨fun _ => ⟨_,.nil⟩,?_⟩⟩
    simp
  | @interior word a i t count past first hit ih =>
    obtain ⟨signs,length,nonzero,near⟩ := ih
    obtain ⟨T,state⟩ := exists_closed_checkpoint past.follows
    have inChart : Hit ⟨o,(h,u)⟩ (copy ms word i) (T+t) := by
      let F := frame (word.map ms)
      have mapped := (MirrorFrame.map_hit_iff F a (ms i) t).mpr hit
      rw [state.ray_eq] at mapped
      exact ((shifted_hit state.time_nonnegative).mp mapped).2
    have fits := extend_clear_prefix_near outside disjoint past.follows state first
      (near.imp (fun _ rules => rules.1)) (by
        intro ε pos
        apply (interior_hit_near inChart ⟨sub_lt_self _ pos,lt_add_of_pos_right _ pos⟩).imp
        rintro v ⟨τ,lo,hi,hitAt⟩ _
        refine ⟨τ,abs_lt.mpr ⟨?_,?_⟩,hitAt⟩ <;> linarith only [lo,hi])
    refine ⟨signs,length,nonzero,(fits.and near).imp ?_⟩
    rintro v ⟨extended,previous⟩
    refine ⟨extended,?_⟩
    rintro ⟨b,followed⟩
    obtain ⟨c,t,before,_,_⟩ := MirrorSlopePaths.split_last followed
    exact previous.2 ⟨c,before⟩
  | @tip word a i t count past first notInterior ih =>
    obtain ⟨signs,length,nonzero,near⟩ := ih
    obtain ⟨T,state⟩ := exists_closed_checkpoint past.follows
    let F := frame (word.map ms)
    let e := F.point (advance a.origin a.direction t)
    have reaches : advance o (h,u) (T+t)=e := (closed_chart_point state t).symm
    have endpoint : e=(copy ms word i).startPoint ∨ e=(copy ms word i).endPoint :=
      (reaches_endpoint_if_skipped first.1 notInterior).elim
        (fun atStart => .inl (congrArg F.point atStart))
        (fun atEnd => .inr (congrArg F.point atEnd))
    have inChart := (closed_chart_contact state first.1.1 i).mp first.1
    let σ := endpointCoefficient o e (copy ms word i) h u
    have atSide (ε : ℝ) (pos : 0<ε) :=
      endpoint_boundary_exact axis inChart.1
        ⟨sub_lt_self (T+t) pos,lt_add_of_pos_right (T+t) pos⟩ reaches endpoint inChart.2.2
    have headNonzero : σ≠0 := (atSide 1 zero_lt_one).1
    have prefixNear : HoldsNear u (fun v => (∀ s∈σ::signs, 0<s*(v-u)) →
        ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b) :=
      near.imp (fun _ rules permit => rules.1 (fun s mem => permit s (List.mem_cons_of_mem _ mem)))
    have fits := extend_clear_prefix_near outside disjoint past.follows state first prefixNear (by
      intro ε pos
      apply (atSide ε pos).2.imp
      intro v rules permit
      obtain ⟨τ,hit⟩ := rules.1.mpr (permit σ List.mem_cons_self)
      obtain ⟨lo,hi⟩ := rules.2 τ hit
      refine ⟨τ,abs_lt.mpr ⟨?_,?_⟩,hit⟩ <;> linarith only [lo,hi])
    refine ⟨σ::signs,by simp [length],?_,((fits.and near).and (atSide 1 zero_lt_one).2).imp ?_⟩
    · intro s member
      rcases List.mem_cons.mp member with equal | inside
      · exact equal.symm ▸ headNonzero
      · exact nonzero s inside
    · rintro v ⟨⟨extended,previous⟩,tipRule⟩
      refine ⟨extended,?_⟩
      rintro ⟨b,followed⟩ s member
      obtain ⟨c,t,before,atTarget,_⟩ := MirrorSlopePaths.split_last followed
      rcases List.mem_cons.mp member with rfl | inside
      · obtain ⟨U,atU⟩ := exists_checkpoint before
        exact tipRule.1.mp ⟨U+t,next_in_chart atU atTarget⟩
      · exact previous.2 ⟨c,before⟩ s inside

/-- A route with at most one exact tip has a nearby one-sided interval
of clear interior routes with the same sequence of mirrors. -/
theorem one_tip_prefix_persists {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {a : Ray} {count : ℕ} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (route : CountedTipPrefix ms ⟨o,(h,u)⟩ word a count) (atMostOne : count≤1) :
    ∃ σ≠0, HoldsNear u (fun v => 0<σ*(v-u) →
      ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b) := by
  obtain ⟨signs,length,nonzero,near⟩ := endpoint_constraints_for_prefix axis outside disjoint route
  cases signs with
  | nil => exact ⟨1,one_ne_zero,near.imp (fun _ rule _ => rule.1 (by simp))⟩
  | cons σ tail =>
    have empty : tail=[] := List.length_eq_zero_iff.mp (by simp at length; omega)
    subst tail
    exact ⟨σ,nonzero σ List.mem_cons_self,near.imp (fun _ rule side => rule.1 (by simpa using side))⟩

private theorem final_escape_near_when {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u : ℝ} {a : Ray} {allowed : ℝ → Prop} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClosedFollows ms word ⟨o,(h,u)⟩ a)
    (finalClear : ∀ j t, ¬ClosedContact a (ms j) t)
    (available : HoldsNear u (fun v => allowed v → ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b)) :
    HoldsNear u (fun v => allowed v → ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b ∧
      (∀ j t, ¬ClosedContact b (ms j) t) ∧
      EscapesWithReflectingTips ms ⟨o,(h,v)⟩ ∧ Escapes ms ⟨o,(h,v)⟩) := by
  obtain ⟨T,atT⟩ := exists_closed_checkpoint path
  obtain ⟨R,_,box⟩ := UnboundedCell.closed_mirror_box (copy ms word) o
  let upper := R/|h|
  have absPos := abs_pos.mpr axis
  have timeBound (v s : ℝ) (i : Fin n) (nonnegative : 0≤s)
      (contact : advance o (h,v) s∈(copy ms word i).closedSegment) : s≤upper := by
    have x := (box i _ contact).1
    change |o.1+s*h-o.1|≤R at x
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg nonnegative] at x
    exact (le_div_iff₀ absPos).mpr x
  have clearInChart (j : Fin n) (notPrev : some j≠word.getLast?)
      (transverse : lineRate (copy ms word j) h u≠0) (s : ℝ) (lower : T≤s)
      (meets : advance o (h,u) s∈(copy ms word j).closedSegment) : False := by
    rcases lower.lt_or_eq with past | eq
    · have time := sub_pos.mpr past
      have contact : ClosedContact ⟨o,(h,u)⟩ (copy ms word j) (T+(s-T)) := by
        rw [show T+(s-T)=s by ring]
        exact ⟨atT.time_nonnegative.trans_lt past,meets,transverse⟩
      exact finalClear j (s-T) ((closed_chart_contact atT time j).mpr contact)
    · rw [←eq] at meets
      exact closed_chart_clearance_at_start outside disjoint path atT j notPrev meets
  obtain ⟨δ,δpos,safe⟩ := transverse_closed_scene_around (copy ms word) none word.getLast? none
    (lower := T) (upper := upper) (fun j _ notPrev _ across s lower _ contact =>
      clearInChart j notPrev across s lower contact)
  apply ((nearby_checkpoint atT δpos available).and safe).imp
  intro v nearby accept
  obtain ⟨b,S,clearPath,atS,close⟩ := nearby.1 accept
  have noContact (j : Fin n) (t : ℝ) : ¬ClosedContact b (ms j) t := by
    intro contact
    have mapped := (chart_closed_contact atS contact.1 j).mp contact
    by_cases previous : some j=word.getLast?
    · have sameTime := closed_contact_time_unique mapped (closed_contact_of_hit (atS.previous_hit j previous))
      linarith only [sameTime,contact.1]
    have bound := timeBound v (S+t) j mapped.1.le mapped.2.1
    have early := (abs_lt.mp close).1
    exact nearby.2 j (Option.some_ne_none _) previous (Option.some_ne_none _) (S+t)
      mapped.1 (by linarith only [early,contact.1]) (by linarith only [bound,δpos]) mapped.2.2 mapped.2.1
  have moving : b.direction≠(0,0) := by
    intro zero
    have vel := congrArg Ray.direction atS.ray_eq
    change (frame (word.map ms)).vector b.direction=(h,v) at vel
    rw [zero,MirrorFrame.vector_zero] at vel
    exact axis (congrArg Prod.fst vel).symm
  exact ⟨b,clearPath,noContact,both_escape_of_clear_prefix clearPath moving noContact⟩

/-- An escape with at most one tip reflection gives a one-sided open
interval of escapes under both conventions, using the same mirror word. -/
theorem escape_with_one_tip_has_open_interval {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {a : Ray} {count : ℕ} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (route : CountedTipPrefix ms ⟨o,(h,u)⟩ word a count) (atMostOne : count≤1)
    (finalClear : ∀ j t, ¬ClosedContact a (ms j) t) :
    ∃ σ≠0, ∃ δ>0, ∀ v, |v-u|<δ → 0<σ*(v-u) →
      ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b ∧ (∀ j t, ¬ClosedContact b (ms j) t) ∧
        EscapesWithReflectingTips ms ⟨o,(h,v)⟩ ∧ Escapes ms ⟨o,(h,v)⟩ := by
  obtain ⟨σ,nz,prefixNear⟩ := one_tip_prefix_persists axis outside disjoint route atMostOne
  have after := final_escape_near_when axis outside disjoint route.follows finalClear prefixNear
  obtain ⟨δ,pos,near⟩ := after
  exact ⟨σ,nz,δ,pos,fun v close side => near v close side⟩

/-- A finite escape route has an exact local test for nearby escapes
with that same interior-hit word. Each exact tip supplies one linear
one-sided condition on the angle parameter. -/
theorem endpoint_constraints_for_escape {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {a : Ray} {count : ℕ} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms ⟨o,(h,u)⟩ word a count)
    (finalClear : ∀ j t, ¬ClosedContact a (ms j) t) :
    ∃ signs : List ℝ, signs.length=count ∧ (∀ s∈signs, s≠0) ∧
      HoldsNear u (fun v => ((∃ b, Follows ms word ⟨o,(h,v)⟩ b) → ∀ s∈signs, 0<s*(v-u)) ∧
        ((∀ s∈signs, 0<s*(v-u)) ↔
        ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b ∧ (∀ j t, ¬ClosedContact b (ms j) t) ∧
          EscapesWithReflectingTips ms ⟨o,(h,v)⟩ ∧ Escapes ms ⟨o,(h,v)⟩)) := by
  obtain ⟨signs,length,nonzero,near⟩ := endpoint_constraints_for_prefix axis outside disjoint path
  have available := near.imp (fun _ rule => rule.1)
  have after := final_escape_near_when axis outside disjoint path.follows finalClear available
  refine ⟨signs,length,nonzero,(after.and near).imp ?_⟩
  rintro v ⟨escape,rule⟩
  exact ⟨rule.2,escape,fun ⟨b,clear,_,_,_⟩ => rule.2 ⟨b,clear.follows⟩⟩

/-- If an escaping slope is isolated, every finite certificate for
that escape contains at least two exact endpoint reflections. -/
theorem isolated_escape_requires_two_tip_hits {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u ε : ℝ} {word : List (Fin n)} {a : Ray} {count : ℕ} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms ⟨o,(h,u)⟩ word a count)
    (finalClear : ∀ j t, ¬ClosedContact a (ms j) t)
    (pos : 0<ε)
    (isolated : ∀ v, |v-u|<ε → v≠u → ¬EscapesWithReflectingTips ms ⟨o,(h,v)⟩) :
    2≤count := by
  by_contra! few
  obtain ⟨σ,nz,δ,dPos,near⟩ := escape_with_one_tip_has_open_interval axis outside disjoint
    path (by omega) finalClear
  obtain ⟨v,close,side⟩ := choose_on_side (u := u) (lt_min pos dPos) nz
  have different : v≠u := by
    intro same
    rw [same,sub_self,mul_zero] at side
    exact (lt_irrefl _) side
  obtain ⟨_,_,_,escape,_⟩ := near v (close.trans_le (min_le_right _ _)) side
  exact isolated v (close.trans_le (min_le_left _ _)) different escape

/-- An isolated escape must have two tips that require opposite
changes of the launch slope to turn those hits into interior hits. -/
theorem isolated_escape_has_opposing_tip_conditions {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u ε : ℝ} {word : List (Fin n)} {a : Ray} {count : ℕ} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms ⟨o,(h,u)⟩ word a count)
    (finalClear : ∀ j t, ¬ClosedContact a (ms j) t)
    (pos : 0<ε)
    (isolated : ∀ v, |v-u|<ε → v≠u → ¬EscapesWithReflectingTips ms ⟨o,(h,v)⟩) :
    ∃ signs : List ℝ, signs.length=count ∧
      (∃ s∈signs, s<0) ∧ (∃ s∈signs, 0<s) ∧
      HoldsNear u (fun v => ¬∃ b, Follows ms word ⟨o,(h,v)⟩ b) := by
  obtain ⟨signs,length,nonzero,usable⟩ := endpoint_constraints_for_escape axis outside disjoint path finalClear
  obtain ⟨δ,dPos,near⟩ := usable
  have impossible (direction : ℝ) (nz : direction≠0)
      (compatible : ∀ s∈signs, 0<s*direction) : False := by
    obtain ⟨v,close,into⟩ := choose_on_side (u := u) (lt_min pos dPos) nz
    have different : v≠u := by
      intro same
      rw [same,sub_self,mul_zero] at into
      exact (lt_irrefl _) into
    have meets (s : ℝ) (mem : s∈signs) : 0<s*(v-u) := by
      have product := mul_pos (compatible s mem) into
      have eq : (s*direction)*(direction*(v-u))=(direction*direction)*(s*(v-u)) := by ring
      rw [eq] at product
      exact pos_of_mul_pos_right product (mul_self_nonneg _)
    obtain ⟨_,_,_,escape,_⟩ := (near v (close.trans_le (min_le_right _ _))).2.mp meets
    exact isolated v (close.trans_le (min_le_left _ _)) different escape
  have negative : ∃ s∈signs, s<0 := by
    by_contra! none
    apply impossible 1 one_ne_zero
    intro s mem
    rw [mul_one]
    exact lt_of_le_of_ne (none s mem) (nonzero s mem).symm
  have positive : ∃ s∈signs, 0<s := by
    by_contra! none
    apply impossible (-1) (by norm_num)
    intro s mem
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (none s mem) (nonzero s mem)) (by norm_num)
  obtain ⟨neg,negMem,negSign⟩ := negative
  obtain ⟨pos, posMem, posSign⟩ := positive
  have blocked : HoldsNear u (fun v => ¬∃ b, Follows ms word ⟨o,(h,v)⟩ b) := by
    refine ⟨δ,dPos,?_⟩
    intro v close wordPath
    have both := (near v close).1 wordPath
    have toward : 0<v-u := pos_of_mul_pos_right (both pos posMem) posSign.le
    exact (mul_neg_of_neg_of_pos negSign toward).not_gt (both neg negMem)
  exact ⟨signs,length,⟨neg,negMem,negSign⟩,⟨pos,posMem,posSign⟩,blocked⟩

#print axioms isolated_escape_has_opposing_tip_conditions
#print axioms closed_prefix_has_tip_count
#print axioms endpoint_constraints_for_escape
#print axioms isolated_escape_requires_two_tip_hits
#print axioms endpoint_constraints_for_prefix
#print axioms one_tip_prefix_persists
#print axioms escape_with_one_tip_has_open_interval

end OMA.S_mo_286155.ObtuseReflectingEndpointNeighborhood
