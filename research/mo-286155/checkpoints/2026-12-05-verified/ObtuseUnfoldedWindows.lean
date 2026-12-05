import ObtuseSpecularTrimming

namespace OMA.S_mo_286155.ObtuseUnfoldedWindows

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open ObtuseSpecularTrimming ObtuseReflectingTiltRuns
open ObtuseTwoGlue (image)

private theorem advance_twice (p v : Point) (t u : ℝ) :
    advance (advance p v t) v u=advance p v (t+u) := by
  apply Prod.ext <;> dsimp [advance] <;> ring

/-- Three consecutive flights, with the last two unfolded across the
line of each intervening mirror, lie in order on a single ray. -/
def UnfoldedWindow (b c : Mirror) (p q s z : Point) : Prop :=
  ∃ v : Point, ∃ t u w : ℝ, 0<t ∧ 0<u ∧ 0<w ∧
    q=advance p v t ∧ image b s=advance p v (t+u) ∧
      image b (image c z)=advance p v (t+u+w)

theorem trace_gives_unfolded_window {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, ClosedFirst ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) :
    UnfoldedWindow (ms (i (k+1))) (ms (i (k+2)))
      (r (k+1)).origin (r (k+2)).origin (r (k+3)).origin (r (k+4)).origin := by
  let a := r (k+1)
  let b := r (k+2)
  let c := r (k+3)
  let d := r (k+4)
  let m := ms (i (k+1))
  let n' := ms (i (k+2))
  have bPos : b.origin=advance a.origin a.direction (t (k+1)) :=
    congrArg Ray.origin (steps (k+1)).2
  have cPos : c.origin=advance b.origin b.direction (t (k+2)) :=
    congrArg Ray.origin (steps (k+2)).2
  have dPos : d.origin=advance c.origin c.direction (t (k+3)) :=
    congrArg Ray.origin (steps (k+3)).2
  have bVel : b.direction=reflected m a.direction := congrArg Ray.direction (steps (k+1)).2
  have cVel : c.direction=reflected n' b.direction := congrArg Ray.direction (steps (k+2)).2
  have fixB : image m b.origin=b.origin := ObtuseTwoGlue.image_fixes_closed m _ (bPos ▸ (steps (k+1)).1.1.2.1)
  have fixC : image n' c.origin=c.origin := ObtuseTwoGlue.image_fixes_closed n' _ (cPos ▸ (steps (k+2)).1.1.2.1)
  have unfoldC : image m c.origin=advance a.origin a.direction (t (k+1)+t (k+2)) := by
    rw [cPos,ObtuseTwoGlue.image_advance,fixB,bVel,mirror_involution,bPos,advance_twice]
  refine ⟨a.direction,t (k+1),t (k+2),t (k+3),(steps (k+1)).1.1.1,
    (steps (k+2)).1.1.1,(steps (k+3)).1.1.1,bPos,unfoldC,?_⟩
  change image m (image n' d.origin)=_
  rw [dPos,ObtuseTwoGlue.image_advance,fixC,cVel,mirror_involution,
    ObtuseTwoGlue.image_advance,unfoldC,bVel,mirror_involution,advance_twice]

/-- A window is impossible if the projection strictly increases on
the first flight and is weakly decreasing on the third unfolded flight. -/
theorem window_excluded_by_projection {b c : Mirror} {p q s z d : Point}
    (forward : dot p d<dot q d)
    (backward : dot (image b (image c z)) d≤dot (image b s) d) :
    ¬UnfoldedWindow b c p q s z := by
  rintro ⟨v,t,u,w,tPos,_,wPos,rfl,second,third⟩
  have affine (x : ℝ) : dot (advance p v x) d=dot p d+x*dot v d := by
    dsimp [dot,advance]
    ring
  rw [affine] at forward
  have direction : 0<dot v d := pos_of_mul_pos_right (by linarith only [forward]) tPos.le
  rw [second,third,affine,affine] at backward
  linarith only [backward,mul_pos wPos direction]

/-- A block is admitted only if its four hits can lie in the surviving
mirror sets on one ordered unfolded line. -/
def WindowAllowed {n : ℕ} (ms : Fin n → Mirror) (o : Point) (a b c d : Fin n) : Prop :=
  a≠b ∧ b≠c ∧ c≠d ∧
  ∃ p∈specularSurvivors ms o a, ∃ q∈specularSurvivors ms o b,
    ∃ s∈specularSurvivors ms o c, ∃ z∈specularSurvivors ms o d,
      UnfoldedWindow (ms b) (ms c) p q s z

theorem infinite_trace_window_allowed {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ) (source : (r 0).origin=o)
    (steps : ∀ k, ClosedFirst ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) : WindowAllowed ms o (i k) (i (k+1)) (i (k+2)) (i (k+3)) := by
  have survives := infinite_trace_survives_specular_clipping r i t source steps
  have distinct := ObtuseRepeatedTrimming.trace_consecutive_distinct r i t steps
  exact ⟨distinct k,distinct (k+1),distinct (k+2),(r (k+1)).origin,survives k,(r (k+2)).origin,survives (k+1),
    (r (k+3)).origin,survives (k+2),(r (k+4)).origin,survives (k+3),
    trace_gives_unfolded_window r i t steps k⟩

/-- On a finite graph, ranks that can only increase, with a unique
successor at equal rank, force every infinite walk to repeat its tail. -/
theorem ranked_walk_eventually_periodic {State : Type*}
    (states : List State) (covers : ∀ s, s∈states)
    (next : State → State → Prop) (rank : State → ℕ) {bound : ℕ}
    (bounded : ∀ a, rank a≤bound)
    (increasing : ∀ {a b}, next a b → rank a≤rank b)
    (unique : ∀ {a b c}, next a b → next a c → rank b=rank a → rank c=rank a → b=c)
    (walk : ℕ → State) (steps : ∀ k, next (walk k) (walk (k+1))) :
    ∃ start period : ℕ, 0<period ∧ ∀ k, walk (start+period+k)=walk (start+k) := by
  have monotone : Monotone (rank ∘ walk) := monotone_nat_of_le_succ fun k => increasing (steps k)
  obtain ⟨level,threshold,constant⟩ :=
    converges_of_monotone_of_bounded monotone (fun k => bounded (walk k))
  have sameRank (k : ℕ) (past : threshold≤k) : rank (walk (k+1))=rank (walk k) :=
    (constant (k+1) (by omega)).trans (constant k past).symm
  have propagate {a b : ℕ} (ha : threshold≤a) (hb : threshold≤b) (same : walk a=walk b)
      (k : ℕ) : walk (a+k)=walk (b+k) := by
    induction k with
    | zero => simpa only [add_zero] using same
    | succ k ih =>
      have first := steps (a+k)
      have second := steps (b+k)
      have firstRank := sameRank (a+k) (by omega)
      have secondRank := sameRank (b+k) (by omega)
      rw [←ih] at second secondRank
      exact unique first second firstRank secondRank
  let tail (k : ℕ) := walk (threshold+k)
  have repeated : ¬Function.Injective tail := by
    intro injective
    let visited := (List.range (states.length+1)).map tail
    have distinct : visited.Nodup := List.pairwise_map.mpr
      (List.nodup_range.imp (fun different same => different (injective same)))
    have length := distinct.length_le_of_subset (fun _ _ => covers _)
    simp [visited] at length
  simp only [Function.Injective,not_forall] at repeated
  obtain ⟨a,b,same,different⟩ := repeated
  have build {a b : ℕ} (ordered : a<b) (matchState : walk (threshold+a)=walk (threshold+b)) :
      ∃ start period : ℕ, 0<period ∧ ∀ k, walk (start+period+k)=walk (start+k) := by
    refine ⟨threshold+a,b-a,by omega,fun k => ?_⟩
    rw [show threshold+a+(b-a)=threshold+b by omega]
    exact (propagate (by omega) (by omega) matchState k).symm
  rcases lt_or_gt_of_ne different with increasingOrder | decreasingOrder
  · exact build increasingOrder same
  · exact build decreasingOrder same.symm

private theorem trace_of_periodic_indices_repeats {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, ClosedFirst ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    {start period : ℕ} (nonzero : 0<period)
    (periodic : ∀ k, i (start+period+k)=i (start+k)) :
    RepeatsWithReflectingTips ms (r 0) := by
  let word := (List.range' start period).map i
  let orbit (k : ℕ) := r (start+k*period)
  have indexShift (k j : ℕ) : i (start+k*period+j)=i (start+j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show start+(k+1)*period+j=start+period+(k*period+j) by rw [Nat.succ_mul]; omega]
      exact (periodic (k*period+j)).trans (by simpa only [Nat.add_assoc] using ih)
  refine ⟨(List.range' 0 start).map i,word,orbit,?_,?_,?_⟩
  · intro empty
    have length := congrArg List.length empty
    simp [word] at length
    omega
  · simpa [orbit] using indexed_closed_block r i t steps 0 start
  · intro k
    have block := indexed_closed_block r i t steps (start+k*period) period
    rw [show start+k*period+period=start+(k+1)*period by rw [Nat.succ_mul]; omega] at block
    have same : ((List.range' (start+k*period) period).map i)=word := by
      apply List.ext_getElem
      · simp [word]
      · intro j left right
        simpa only [word,List.getElem_map,List.getElem_range',one_mul] using indexShift k j
    rw [same] at block
    exact block

/-- Use the last three mirrors as a finite state. If ranked allowed
windows leave at most one continuation at the same rank, every open
launch interval has an escape for both tip conventions. -/
theorem escape_of_ranked_trace_windows {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    {h lo hi : ℝ} (axis : h≠0) (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (allowed : Fin n → Fin n → Fin n → Fin n → Prop)
    (admission : ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), (r 0).origin=o →
      (∀ k, ClosedFirst ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k)) →
      ∀ k, allowed (i k) (i (k+1)) (i (k+2)) (i (k+3)))
    (rank : (Fin n × Fin n × Fin n) → ℕ) {bound : ℕ} (bounded : ∀ s, rank s≤bound)
    (increasing : ∀ a b c d, allowed a b c d → rank (a,b,c)≤rank (b,c,d))
    (unique : ∀ a b c d e, allowed a b c d → allowed a b c e →
      rank (b,c,d)=rank (a,b,c) → rank (b,c,e)=rank (a,b,c) → d=e) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(h,h*u)⟩ ∧ Escapes ms ⟨o,(h,h*u)⟩ := by
  obtain ⟨u,lower,upper,avoids⟩ := MirrorWordAvoidance.avoid_finite_lists
    (fun k => endpointSlopes ms o k ++ MirrorWordAvoidance.slopes ms k) lo hi width
  have clear (k : ℕ) : u∉endpointSlopes ms o k :=
    fun member => avoids k (List.mem_append_left _ member)
  let launch : Ray := ⟨o,(h,h*u)⟩
  by_cases escape : EscapesWithReflectingTips ms launch
  · exact ⟨u,lower,upper,escape,(escapes_agree axis clear).mp escape⟩
  exfalso
  have separate (k : ℕ) : h*u∉(MirrorWordAvoidance.slopes ms k).map (fun s => h*s) := by
    intro member
    obtain ⟨s,inList,same⟩ := List.mem_map.mp member
    have sameSlope : s=u := mul_left_cancel₀ axis same
    exact avoids k (List.mem_append_right _ (sameSlope ▸ inList))
  have nonperiodic : ¬RepeatsWithReflectingTips ms launch := fun loops =>
    MirrorWordAvoidance.nonrepeating_of_avoids_chart ms o h (h*u) axis different disjoint separate
      ((repetition_agrees axis clear).mp loops)
  have moving : launch.direction≠(0,0) := fun zero => axis (congrArg Prod.fst zero)
  obtain ⟨r,i,t,start,steps⟩ := ObtuseReflectingSwitchDepth.closed_infinite_path moving escape
  let State := Fin n × Fin n × Fin n
  let next (a b : State) := b.1=a.2.1 ∧ b.2.1=a.2.2 ∧ allowed a.1 a.2.1 a.2.2 b.2.2
  let walk (k : ℕ) : State := (i k,i (k+1),i (k+2))
  have ranked {old new : State} (step : next old new) : rank old≤rank new := by
    rcases old with ⟨a,b,c⟩
    rcases new with ⟨x,y,d⟩
    change x=b ∧ y=c ∧ allowed a b c d at step
    obtain ⟨hx,hy,admitted⟩ := step
    subst x
    subst y
    exact increasing a b c d admitted
  have single {a b c : State} (one : next a b) (two : next a c)
      (rankOne : rank b=rank a) (rankTwo : rank c=rank a) : b=c := by
    rcases a with ⟨a,b₀,c₀⟩
    rcases b with ⟨x,y,d⟩
    rcases c with ⟨v,w,e⟩
    change x=b₀ ∧ y=c₀ ∧ allowed a b₀ c₀ d at one
    change v=b₀ ∧ w=c₀ ∧ allowed a b₀ c₀ e at two
    obtain ⟨hx,hy,first⟩ := one
    obtain ⟨hv,hw,second⟩ := two
    subst x
    subst y
    subst v
    subst w
    rw [unique a b₀ c₀ d e first second rankOne rankTwo]
  have walks (k : ℕ) : next (walk k) (walk (k+1)) :=
    ⟨rfl,rfl,admission r i t (congrArg Ray.origin start) steps k⟩
  let states : List State := (List.finRange n).flatMap fun a =>
    (List.finRange n).flatMap fun b => (List.finRange n).map fun c => (a,b,c)
  have covers (s : State) : s∈states := by
    rcases s with ⟨a,b,c⟩
    exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_flatMap.mpr
      ⟨b,List.mem_finRange b,List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩⟩⟩
  obtain ⟨begin,period,positive,loops⟩ :=
    ranked_walk_eventually_periodic states covers next rank bounded ranked single walk walks
  have repeats := trace_of_periodic_indices_repeats r i t steps positive (fun k => congrArg Prod.fst (loops k))
  rw [start] at repeats
  exact nonperiodic repeats

/-- Ordered unfolded windows give a geometric overestimate of
the possible transitions for the ranked escape criterion. -/
theorem escape_of_ranked_windows {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    {h lo hi : ℝ} (axis : h≠0) (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (rank : (Fin n × Fin n × Fin n) → ℕ) {bound : ℕ} (bounded : ∀ s, rank s≤bound)
    (increasing : ∀ a b c d, WindowAllowed ms o a b c d → rank (a,b,c)≤rank (b,c,d))
    (unique : ∀ a b c d e, WindowAllowed ms o a b c d → WindowAllowed ms o a b c e →
      rank (b,c,d)=rank (a,b,c) → rank (b,c,e)=rank (a,b,c) → d=e) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(h,h*u)⟩ ∧ Escapes ms ⟨o,(h,h*u)⟩ :=
  escape_of_ranked_trace_windows ms o axis width different disjoint (WindowAllowed ms o)
    infinite_trace_window_allowed rank bounded increasing unique

private theorem dot_interpolate (a b d : Point) (u : ℝ) :
    dot (interpolate a b u) d=(1-u)*dot a d+u*dot b d := by
  dsimp [interpolate,dot]
  ring

private theorem image_interpolate (m : Mirror) (a b : Point) (u : ℝ) :
    image m (interpolate a b u)=interpolate (image m a) (image m b) u := by
  apply Prod.ext <;> dsimp [image,interpolate,advance,reflected,dot,RaySegmentTest.toward] <;> ring

private theorem dot_between {a b d : Point} {lo hi u : ℝ} (uLo : 0≤u) (uHi : u≤1)
    (lowA : lo≤dot a d) (lowB : lo≤dot b d)
    (highA : dot a d≤hi) (highB : dot b d≤hi) :
    lo≤dot (interpolate a b u) d ∧ dot (interpolate a b u) d≤hi := by
  rw [dot_interpolate]
  have left := sub_nonneg.mpr uHi
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lowA left,mul_le_mul_of_nonneg_left lowB uLo]
  · linarith only [mul_le_mul_of_nonneg_left highA left,mul_le_mul_of_nonneg_left highB uLo]

/-- Rule out a four-hit window by bounding the projections at the
two endpoints of each candidate interval. Only the last two
intervals are unfolded before applying the endpoint tests. -/
theorem window_excluded_by_endpoints {b c : Mirror} {p₀ p₁ q₀ q₁ s₀ s₁ z₀ z₁ d : Point}
    {pMax qMin cut x y u v : ℝ} (gap : pMax<qMin)
    (xLo : 0≤x) (xHi : x≤1) (yLo : 0≤y) (yHi : y≤1)
    (uLo : 0≤u) (uHi : u≤1) (vLo : 0≤v) (vHi : v≤1)
    (first : dot p₀ d≤pMax ∧ dot p₁ d≤pMax)
    (second : qMin≤dot q₀ d ∧ qMin≤dot q₁ d)
    (third : cut≤dot (image b s₀) d ∧ cut≤dot (image b s₁) d)
    (fourth : dot (image b (image c z₀)) d≤cut ∧ dot (image b (image c z₁)) d≤cut) :
    ¬UnfoldedWindow b c (interpolate p₀ p₁ x) (interpolate q₀ q₁ y)
      (interpolate s₀ s₁ u) (interpolate z₀ z₁ v) := by
  have firstBound := (dot_between xLo xHi (min_le_left _ _) (min_le_right _ _) first.1 first.2).2
  have secondBound := (dot_between yLo yHi second.1 second.2 (le_max_left _ _) (le_max_right _ _)).1
  apply window_excluded_by_projection (firstBound.trans_lt (gap.trans_le secondBound))
  rw [image_interpolate c,image_interpolate b,image_interpolate b]
  have thirdBound := (dot_between uLo uHi third.1 third.2 (le_max_left _ _) (le_max_right _ _)).1
  have fourthBound := (dot_between vLo vHi (min_le_left _ _) (min_le_right _ _) fourth.1 fourth.2).2
  exact fourthBound.trans thirdBound

#print axioms window_excluded_by_endpoints
#print axioms ranked_walk_eventually_periodic
#print axioms escape_of_ranked_trace_windows
#print axioms escape_of_ranked_windows
#print axioms trace_gives_unfolded_window
#print axioms window_excluded_by_projection
#print axioms infinite_trace_window_allowed

end OMA.S_mo_286155.ObtuseUnfoldedWindows
