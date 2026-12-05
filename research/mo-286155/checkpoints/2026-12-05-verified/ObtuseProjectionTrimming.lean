import ObtuseTrappedTipDensity
import MirrorCommonEscape

namespace OMA.S_mo_286155.ObtuseProjectionTrimming

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open ObtuseReflectingSwitchDepth ObtuseReflectingEndpointNeighborhood

private theorem tangent_nonzero (m : Mirror) : m.tangent≠(0,0) := by
  intro zero
  exact m.nondegenerate (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst zero)).symm
    (sub_eq_zero.mp (congrArg Prod.snd zero)).symm)

private theorem tangent_energy_positive (m : Mirror) : 0<dot m.tangent m.tangent :=
  ObtusePhaseTermination.energy_positive (tangent_nonzero m)

theorem tangent_projection_reflected (m : Mirror) (v : Point) :
    dot (reflected m v) m.tangent=dot v m.tangent := by
  let q := dot m.tangent m.tangent
  have qPos : 0<q := tangent_energy_positive m
  have relation : (2*dot v m.tangent/q)*q=2*dot v m.tangent := div_mul_cancel₀ _ qPos.ne'
  change dot ((2*dot v m.tangent/q)*m.tangent.1-v.1,
    (2*dot v m.tangent/q)*m.tangent.2-v.2) m.tangent=dot v m.tangent
  unfold q at relation ⊢
  dsimp only [dot] at relation ⊢
  linarith only [relation]

theorem no_contact_from_own_segment {m : Mirror} {r : Ray} {t : ℝ}
    (current : r.origin∈m.closedSegment) : ¬ClosedContact r m t := by
  intro other
  have initial := MirrorSeparation.on_support current
  have reached := MirrorSeparation.on_support other.2.1
  rw [Mirror.signedSide_advance,initial,zero_add] at reached
  exact (mul_ne_zero other.1.ne' other.2.2) reached

private theorem prefix_escape {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)} {r a : Ray}
    (path : ClosedFollows ms word r a) (escape : EscapesWithReflectingTips ms a) :
    EscapesWithReflectingTips ms r := by
  induction path with
  | nil => exact escape
  | hit first _ ih => exact ObtuseDirectTipEscape.reflect_and_escape first (ih escape)

/-- The projection of a point onto the direction of the mirror,
with either orientation given by the multiplier. -/
noncomputable def tangentProjection (m : Mirror) (orientation : ℝ) (p : Point) : ℝ :=
  orientation*dot p m.tangent

theorem tangent_projection_advance (m : Mirror) (orientation : ℝ) (p v : Point) (t : ℝ) :
    tangentProjection m orientation (advance p v t)=
      tangentProjection m orientation p+t*tangentProjection m orientation v := by
  dsimp [advance,tangentProjection,dot]
  ring

/-- If a ray reaches an exposed overhang from within the projected
span of the other mirrors, it escapes immediately after this hit. -/
theorem escape_from_tangent_overhang {n : ℕ} {ms : Fin n → Mirror} {i : Fin n} {r : Ray}
    {t orientation upper : ℝ} (first : ClosedFirst ms r i t)
    (incoming : tangentProjection (ms i) orientation r.origin≤upper)
    (others : ∀ j, j≠i → ∀ p∈(ms j).closedSegment, tangentProjection (ms i) orientation p≤upper)
    (exposed : upper<tangentProjection (ms i) orientation (advance r.origin r.direction t)) :
    EscapesWithReflectingTips ms r := by
  let m := ms i
  let a := afterHit r m t
  have transfer : tangentProjection m orientation a.direction=tangentProjection m orientation r.direction := by
    dsimp only [a,afterHit,tangentProjection]
    rw [tangent_projection_reflected]
  have incrementPositive : 0<t*tangentProjection m orientation r.direction := by
    rw [tangent_projection_advance] at exposed
    change tangentProjection m orientation r.origin≤upper at incoming
    linarith only [exposed,incoming]
  have outward : 0<tangentProjection m orientation a.direction :=
    transfer.symm ▸ pos_of_mul_pos_right incrementPositive first.1.1.le
  have moving : a.direction≠(0,0) := by
    intro still
    rw [still] at outward
    simp [tangentProjection,dot] at outward
  refine ⟨[i],a,.hit first (.nil _),moving,?_⟩
  intro j s hit
  by_cases same : j=i
  · subst j
    exact no_contact_from_own_segment first.1.2.1 hit
  · have goes : upper<tangentProjection m orientation (advance a.origin a.direction s) := by
      rw [tangent_projection_advance]
      have atHit : upper<tangentProjection m orientation a.origin := exposed
      exact atHit.trans (lt_add_of_pos_right _ (mul_pos hit.1 outward))
    exact goes.not_ge (others j same _ hit.2.1)

private theorem prior_origin {n : ℕ} {ms : Fin n → Mirror} {r a : Ray} {word : List (Fin n)}
    (path : ClosedFollows ms word r a) :
    (word=[] ∧ a=r) ∨ ∃ j, a.origin∈(ms j).closedSegment := by
  induction path with
  | nil => exact .inl ⟨rfl,rfl⟩
  | hit first _ ih =>
    rcases ih with ⟨_,rfl⟩ | member
    · exact .inr ⟨_,first.1.2.1⟩
    · exact .inr member

/-- A trapped ray only hits the part of a mirror inside the
projected span of the source and all other mirrors. -/
theorem trapped_reflection_within_tangent_span {n : ℕ} {ms : Fin n → Mirror} {i : Fin n}
    {start r : Ray} {word : List (Fin n)} {t orientation upper : ℝ}
    (trapped : ¬EscapesWithReflectingTips ms start) (prior : ClosedFollows ms word start r)
    (first : ClosedFirst ms r i t)
    (sourceBound : tangentProjection (ms i) orientation start.origin≤upper)
    (others : ∀ j, j≠i → ∀ p∈(ms j).closedSegment, tangentProjection (ms i) orientation p≤upper) :
    tangentProjection (ms i) orientation (advance r.origin r.direction t)≤upper := by
  have incoming : tangentProjection (ms i) orientation r.origin≤upper := by
    rcases prior_origin prior with ⟨_,rfl⟩ | ⟨j,member⟩
    · exact sourceBound
    · have distinct : j≠i := by
        rintro rfl
        exact no_contact_from_own_segment member first.1
      exact others j distinct _ member
  by_contra! exposed
  exact trapped (prefix_escape prior (escape_from_tangent_overhang first incoming others exposed))

/-- Once a trapped ray has already reflected, the same bound
comes from the other mirrors alone. -/
theorem late_trapped_reflection_within_tangent_span {n : ℕ} {ms : Fin n → Mirror} {i : Fin n}
    {start r : Ray} {word : List (Fin n)} {t orientation upper : ℝ}
    (trapped : ¬EscapesWithReflectingTips ms start) (prior : ClosedFollows ms word start r)
    (later : word≠[]) (first : ClosedFirst ms r i t)
    (others : ∀ j, j≠i → ∀ p∈(ms j).closedSegment, tangentProjection (ms i) orientation p≤upper) :
    tangentProjection (ms i) orientation (advance r.origin r.direction t)≤upper := by
  have incoming : tangentProjection (ms i) orientation r.origin≤upper := by
    rcases prior_origin prior with ⟨empty,_⟩ | ⟨j,member⟩
    · exact (later empty).elim
    · have distinct : j≠i := by
        rintro rfl
        exact no_contact_from_own_segment member first.1
      exact others j distinct _ member
  by_contra! exposed
  exact trapped (prefix_escape prior (escape_from_tangent_overhang first incoming others exposed))

private theorem clipped_tangent_scaled {old trimmed : Mirror}
    (smaller : trimmed.closedSegment⊆old.closedSegment) :
    ∃ c : ℝ, c≠0 ∧ trimmed.tangent=(c*old.tangent.1,c*old.tangent.2) := by
  have start : trimmed.startPoint∈trimmed.closedSegment :=
    ⟨0,le_rfl,zero_le_one,by simp [advance]⟩
  have finish : trimmed.endPoint∈trimmed.closedSegment := by
    refine ⟨1,zero_le_one,le_rfl,?_⟩
    apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring
  obtain ⟨s,_,_,atS⟩ := smaller start
  obtain ⟨t,_,_,atT⟩ := smaller finish
  refine ⟨t-s,?_ ,?_⟩
  · intro zero
    exact trimmed.nondegenerate (atS.trans ((sub_eq_zero.mp zero).symm ▸ atT.symm))
  · dsimp only [Mirror.tangent] at ⊢
    rw [atS,atT]
    apply Prod.ext <;> dsimp only [advance,Mirror.tangent] <;> ring

private theorem clipped_support_preserved {old trimmed : Mirror}
    (smaller : trimmed.closedSegment⊆old.closedSegment) :
    (∀ v, reflected trimmed v=reflected old v) ∧
      (∀ v, trimmed.sideRate v≠0 ↔ old.sideRate v≠0) := by
  obtain ⟨c,cNe,scale⟩ := clipped_tangent_scaled smaller
  constructor
  · intro v
    have norm : dot old.tangent old.tangent≠0 := (tangent_energy_positive old).ne'
    have scaledDot : dot v trimmed.tangent=c*dot v old.tangent := by
      rw [scale]
      dsimp [dot]
      ring
    have scaledNorm : dot trimmed.tangent trimmed.tangent=c*c*dot old.tangent old.tangent := by
      rw [scale]
      dsimp [dot]
      ring
    dsimp only [reflected]
    rw [scaledDot,scaledNorm,scale]
    apply Prod.ext <;> dsimp only <;> field_simp [cNe,norm]
  · intro v
    have scaledRate : trimmed.sideRate v=c*old.sideRate v := by
      dsimp only [Mirror.sideRate]
      rw [scale]
      dsimp only
      ring
    rw [scaledRate]
    exact ⟨fun nonzero zero => nonzero (by rw [zero,mul_zero]),mul_ne_zero cNe⟩

/-- A clipped layout retains an infinite trajectory if it retains
every contact of that trajectory. Clipping preserves the reflection
and cannot introduce an earlier contact. -/
theorem retained_infinite_trace_preserves_trapping {n : ℕ} {ms trimmed : Fin n → Mirror}
    {start : Ray}
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (smaller : ∀ i, (trimmed i).closedSegment⊆(ms i).closedSegment)
    (r : ℕ → Ray) (idx : ℕ → Fin n) (time : ℕ → ℝ) (initial : r 0=start)
    (steps : ∀ k, ClosedFirst ms (r k) (idx k) (time k) ∧
      r (k+1)=afterHit (r k) (ms (idx k)) (time k))
    (retained : ∀ k, (r (k+1)).origin∈(trimmed (idx k)).closedSegment) :
    ¬EscapesWithReflectingTips trimmed start := by
  have geometry (i : Fin n) := clipped_support_preserved (smaller i)
  have smallerDisjoint (i j : Fin n) (distinct : i≠j) :
      Disjoint (trimmed i).closedSegment (trimmed j).closedSegment :=
    Set.disjoint_left.mpr (fun _ left right =>
      Set.disjoint_left.mp (disjoint i j distinct) (smaller i left) (smaller j right))
  have trimmedSteps (k : ℕ) :
      ClosedFirst trimmed (r k) (idx k) (time k) ∧
        r (k+1)=afterHit (r k) (trimmed (idx k)) (time k) := by
    let i := idx k
    let p := advance (r k).origin (r k).direction (time k)
    have first := (steps k).1
    have included : p∈(trimmed i).closedSegment := by
      have member := retained k
      rw [(steps k).2] at member
      exact member
    refine ⟨⟨⟨first.1.1,included,((geometry i).2 _).mpr first.1.2.2⟩,?_⟩,?_⟩
    · intro j s earlier contact
      exact first.2 j s earlier ⟨contact.1,smaller j contact.2.1,((geometry j).2 _).mp contact.2.2⟩
    · rw [(steps k).2]
      change Ray.mk p (reflected (ms i) (r k).direction)=Ray.mk p (reflected (trimmed i) (r k).direction)
      rw [(geometry i).1]
  rintro ⟨word,z,route,_,clear⟩
  have tooLong := ObtuseReflectingTiltRuns.indexed_closed_block r idx time trimmedSteps 0 (word.length+1)
  rw [initial] at tooLong
  have bound := MirrorCommonEscape.prefix_length_le_escape_length smallerDisjoint tooLong route clear
  simp only [List.length_map,List.length_range'] at bound
  omega

/-- Clipping each mirror to retain the projected span of the source
and the other mirrors preserves any trapped launch. The replacement
segments may end exactly at either clipping boundary. -/
theorem tangent_clipping_preserves_trapping {n : ℕ} {ms trimmed : Fin n → Mirror}
    {start : Ray} (moving : start.direction≠(0,0))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (limits : Fin n → ℝ × ℝ)
    (sourceBound : ∀ i, (limits i).1≤dot start.origin (ms i).tangent ∧
      dot start.origin (ms i).tangent≤(limits i).2)
    (otherBounds : ∀ i j, i≠j → ∀ p∈(ms j).closedSegment,
      (limits i).1≤dot p (ms i).tangent ∧ dot p (ms i).tangent≤(limits i).2)
    (smaller : ∀ i, (trimmed i).closedSegment⊆(ms i).closedSegment)
    (retained : ∀ i p, p∈(ms i).closedSegment →
      (limits i).1≤dot p (ms i).tangent → dot p (ms i).tangent≤(limits i).2 →
      p∈(trimmed i).closedSegment)
    (trapped : ¬EscapesWithReflectingTips ms start) : ¬EscapesWithReflectingTips trimmed start := by
  obtain ⟨r,idx,time,initial,steps⟩ := closed_infinite_path moving trapped
  apply retained_infinite_trace_preserves_trapping disjoint smaller r idx time initial steps
  intro k
  let i := idx k
  let p := advance (r k).origin (r k).direction (time k)
  have first := (steps k).1
  have prior := ObtuseReflectingTiltRuns.indexed_closed_block r idx time steps 0 k
  rw [initial,Nat.zero_add] at prior
  have high := trapped_reflection_within_tangent_span (orientation := 1) (upper := (limits i).2) trapped prior first
    (by simpa only [tangentProjection,one_mul] using (sourceBound i).2)
    (fun j distinct z inside => by
      simpa only [tangentProjection,one_mul] using (otherBounds i j distinct.symm z inside).2)
  have low := trapped_reflection_within_tangent_span (orientation := -1) (upper := -(limits i).1) trapped prior first
    (by simpa only [tangentProjection,neg_one_mul,neg_le_neg_iff] using (sourceBound i).1)
    (fun j distinct z inside => by
      simpa only [tangentProjection,neg_one_mul,neg_le_neg_iff] using
        (otherBounds i j distinct.symm z inside).1)
  have included := retained i p first.1.2.1
    (by simpa only [tangentProjection,neg_one_mul,neg_le_neg_iff] using low)
    (by simpa only [tangentProjection,one_mul] using high)
  rw [(steps k).2]
  exact included

/-- Intersecting a mirror with two tangential projection bounds
gives another mirror as soon as the retained interval has positive
length. The intersection is with the closed reflecting segment. -/
theorem tangent_clipping_exists (m : Mirror) (lower upper : ℝ)
    (positive : max 0 ((lower-dot m.startPoint m.tangent)/dot m.tangent m.tangent) <
      min 1 ((upper-dot m.startPoint m.tangent)/dot m.tangent m.tangent)) :
    ∃ clipped : Mirror, clipped.closedSegment =
      {p | p∈m.closedSegment ∧ lower≤dot p m.tangent ∧ dot p m.tangent≤upper} := by
  let E := dot m.tangent m.tangent
  let p := dot m.startPoint m.tangent
  let a := max 0 ((lower-p)/E)
  let b := min 1 ((upper-p)/E)
  let along (t : ℝ) := advance m.startPoint m.tangent t
  have EPos : 0<E := tangent_energy_positive m
  have order : a<b := positive
  have a0 : 0≤a := le_max_left _ _
  have b1 : b≤1 := min_le_left _ _
  have projection (t : ℝ) : dot (along t) m.tangent=p+t*E := by
    simpa only [tangentProjection,one_mul] using tangent_projection_advance m 1 m.startPoint m.tangent t
  have separates : along a≠along b := by
    intro equal
    have same := congrArg (fun z : Point => dot z m.tangent) equal
    rw [projection,projection] at same
    exact (mul_lt_mul_of_pos_right order EPos).ne (by linarith only [same])
  let clipped : Mirror := ⟨along a,along b,separates⟩
  have parameter (s : ℝ) :
      advance clipped.startPoint clipped.tangent s=along (a+s*(b-a)) := by
    apply Prod.ext <;> dsimp only [clipped,along,advance,Mirror.tangent] <;> ring
  refine ⟨clipped,Set.ext fun z => ?_⟩
  change z∈clipped.closedSegment ↔
    z∈m.closedSegment ∧ lower≤dot z m.tangent ∧ dot z m.tangent≤upper
  constructor
  · rintro ⟨s,s0,s1,hit⟩
    let t := a+s*(b-a)
    have before : a≤t := le_add_of_nonneg_right (mul_nonneg s0 (sub_nonneg.mpr order.le))
    have after : t≤b := by
      have step := mul_le_of_le_one_left (sub_nonneg.mpr order.le) s1
      dsimp only [t]
      linarith only [step]
    have location : z=along t := hit.trans (parameter s)
    have baseLo : lower-p≤t*E :=
      (div_le_iff₀ EPos).mp ((le_max_right _ _).trans before)
    have baseHi : t*E≤upper-p :=
      (le_div_iff₀ EPos).mp (after.trans (min_le_right _ _))
    exact ⟨⟨t,a0.trans before,after.trans b1,location⟩,
      by rw [location,projection]; linarith only [baseLo],
      by rw [location,projection]; linarith only [baseHi]⟩
  · rintro ⟨⟨t,t0,t1,atT⟩,above,below⟩
    change z=along t at atT
    rw [atT,projection] at above below
    have start : a≤t := max_le t0 ((div_le_iff₀ EPos).mpr (by linarith only [above]))
    have finish : t≤b := le_min t1 ((le_div_iff₀ EPos).mpr (by linarith only [below]))
    let s := (t-a)/(b-a)
    have gap : 0<b-a := sub_pos.mpr order
    have exactParam : a+s*(b-a)=t := by
      dsimp only [s]
      rw [div_mul_cancel₀ _ gap.ne']
      ring
    refine ⟨s,div_nonneg (sub_nonneg.mpr start) gap.le,
      (div_le_iff₀ gap).mpr (by linarith only [finish]),?_⟩
    rw [parameter,exactParam]
    exact atT

/-- Exact, nondegenerate tangent clipping can be used to prove an
escape for the original scene. An escaping direction in the clipped
scene also escapes in the original scene. -/
theorem exact_tangent_clipping_transfers_escape {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (limits : Fin n → ℝ × ℝ)
    (sourceBound : ∀ i, (limits i).1≤dot o (ms i).tangent ∧ dot o (ms i).tangent≤(limits i).2)
    (otherBounds : ∀ i j, i≠j → ∀ p∈(ms j).closedSegment,
      (limits i).1≤dot p (ms i).tangent ∧ dot p (ms i).tangent≤(limits i).2)
    (nondegenerate : ∀ i,
      let m := ms i
      max 0 (((limits i).1-dot m.startPoint m.tangent)/dot m.tangent m.tangent) <
        min 1 (((limits i).2-dot m.startPoint m.tangent)/dot m.tangent m.tangent)) :
    ∃ trimmed : Fin n → Mirror, (∀ i, (trimmed i).closedSegment=
      {p | p∈(ms i).closedSegment ∧ (limits i).1≤dot p (ms i).tangent ∧ dot p (ms i).tangent≤(limits i).2}) ∧
      ∀ v : Point, v≠(0,0) → EscapesWithReflectingTips trimmed ⟨o,v⟩ →
        EscapesWithReflectingTips ms ⟨o,v⟩ := by
  have each (i : Fin n) := tangent_clipping_exists (ms i) (limits i).1 (limits i).2 (nondegenerate i)
  choose trimmed exactSegment using each
  refine ⟨trimmed,exactSegment,fun v moving escape => ?_⟩
  by_contra trapped
  have smaller (i : Fin n) : (trimmed i).closedSegment⊆(ms i).closedSegment := by
    intro z member
    rw [exactSegment i] at member
    exact member.1
  have retained (i : Fin n) (z : Point) (member : z∈(ms i).closedSegment)
      (low : (limits i).1≤dot z (ms i).tangent) (high : dot z (ms i).tangent≤(limits i).2) :
      z∈(trimmed i).closedSegment := by
    rw [exactSegment i]
    exact ⟨member,low,high⟩
  exact tangent_clipping_preserves_trapping moving disjoint limits sourceBound otherBounds smaller
    retained trapped escape

#print axioms exact_tangent_clipping_transfers_escape

open ObtuseTrappedTipDensity MirrorDoubleTip ObtuseFarTargetSource MirrorSeparation

private theorem projection_difference_bound (m : Mirror) (orientation : ℝ) (p q : Point) :
    tangentProjection m orientation p-tangentProjection m orientation q≤
      (1+|orientation| *(|m.tangent.1|+|m.tangent.2|))*distance p q := by
  have eq : tangentProjection m orientation p-tangentProjection m orientation q=
      orientation*((p.1-q.1)*m.tangent.1+(p.2-q.2)*m.tangent.2) := by
    dsimp [tangentProjection,dot]
    ring
  rw [eq]
  apply (le_abs_self _).trans
  rw [abs_mul]
  have horizontal : |p.1-q.1|≤distance p q := le_add_of_nonneg_right (abs_nonneg _)
  have vertical : |p.2-q.2|≤distance p q := le_add_of_nonneg_left (abs_nonneg _)
  have nonnegative : 0≤distance p q := by dsimp [distance]; positivity
  have bound :
      |(p.1-q.1)*m.tangent.1+(p.2-q.2)*m.tangent.2|≤(|m.tangent.1|+|m.tangent.2|)*distance p q := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_right horizontal (abs_nonneg m.tangent.1),
      mul_le_mul_of_nonneg_right vertical (abs_nonneg m.tangent.2)]
  have result := mul_le_mul_of_nonneg_left bound (abs_nonneg orientation)
  nlinarith only [result,nonnegative]

/-- At a generic source, a fully trapped angular interval forces
a tip lying within the tangential projection bounds of the other
mirrors. The source's projection does not enter this condition. -/
theorem trapped_interval_requires_tip_within_other_mirror_span {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) :
    ∃ (i : Fin n) (tip : Bool), ∀ orientation upper,
      (∀ j, j≠i → ∀ p∈(ms j).closedSegment, tangentProjection (ms i) orientation p≤upper) →
      tangentProjection (ms i) orientation (if tip then (ms i).endPoint else (ms i).startPoint)≤upper := by
  obtain ⟨i,tip,lower,upper,loLower,interval,upperHi,existsRay⟩ :=
    nonrepeating_trapped_ray_approaches_one_tip ms o width outside different disjoint generic trapped
  obtain ⟨u,left,right,regular,_,visits⟩ := existsRay lower upper le_rfl interval le_rfl
  let target := if tip then (ms i).endPoint else (ms i).startPoint
  refine ⟨i,tip,fun orientation limit other => ?_⟩
  change tangentProjection (ms i) orientation target≤limit
  by_contra! exposed
  let gap := tangentProjection (ms i) orientation target-limit
  let C := 1+|orientation| *(|(ms i).tangent.1|+|(ms i).tangent.2|)
  have gapPos : 0<gap := sub_pos.mpr exposed
  obtain ⟨N,large⟩ := exists_nat_gt (C/gap)
  let depth := N+1
  have enough : C/gap<(depth:ℝ)+1 := by
    have grow : (N:ℝ)≤(depth:ℝ) := by exact_mod_cast Nat.le_succ N
    linarith only [large,grow]
  have scaled : C* (1/((depth:ℝ)+1))<gap := by
    have denom : 0<(depth:ℝ)+1 := by positivity
    rw [mul_one_div]
    exact (div_lt_iff₀ denom).mpr (by
      have mulBound := (div_lt_iff₀ gapPos).mp enough
      simpa only [mul_comm] using mulBound)
  obtain ⟨word,z,late,last,ordinary,_,close⟩ := visits depth
  rcases word.eq_nil_or_concat with empty | ⟨prior,j,eq⟩
  · rw [empty,List.length_nil] at late
    omega
  rw [List.concat_eq_append] at eq
  subst word
  have same : j=i := by simpa using last
  subst j
  obtain ⟨a,t,before,first,location⟩ := MirrorSlopePaths.split_last ordinary
  have beforeNormalized : Follows ms prior ⟨o,((1:ℝ),1*u)⟩ a := by simpa using before
  have closedBefore := (follows_agrees_after_word (h := (1:ℝ)) one_ne_zero regular
    (Follows.nil ⟨o,((1:ℝ),1*u)⟩)).mpr beforeNormalized
  rw [one_mul] at closedBefore
  have closedFirst := (first_agrees_after_word one_ne_zero regular beforeNormalized i t).mpr first
  have nonempty : prior≠[] := by
    intro empty
    simp only [empty,List.nil_append,List.length_singleton] at late
    dsimp only [depth] at late
    omega
  have bound := late_trapped_reflection_within_tangent_span
    (trapped u (loLower.trans_lt left) (right.trans_le upperHi)) closedBefore nonempty closedFirst other
  have atZ : tangentProjection (ms i) orientation z.origin≤limit := by
    rw [location]
    exact bound
  have distanceBound := projection_difference_bound (ms i) orientation target z.origin
  rw [distance_symm] at distanceBound
  have cPos : 0<C := by dsimp [C]; positivity
  have step : C*distance z.origin target<gap :=
    (mul_lt_mul_of_pos_left close cPos).trans scaled
  change tangentProjection (ms i) orientation target-tangentProjection (ms i) orientation z.origin≤
    C*distance z.origin target at distanceBound
  dsimp only [gap] at step
  linarith only [atZ,distanceBound,step]

/-- If every tip projects strictly beyond the other mirrors in
some tangential orientation, a generic source has an escape in
every nonempty launch-slope interval. -/
theorem escape_in_interval_of_all_tips_exposed {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (exposed : ∀ (i : Fin n) (tip : Bool), ∃ orientation upper,
      upper<tangentProjection (ms i) orientation (if tip then (ms i).endPoint else (ms i).startPoint) ∧
      ∀ j, j≠i → ∀ p∈(ms j).closedSegment, tangentProjection (ms i) orientation p≤upper) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  by_contra! trapped
  obtain ⟨i,tip,bound⟩ := trapped_interval_requires_tip_within_other_mirror_span
    ms o width outside different disjoint generic trapped
  obtain ⟨orientation,upper,beyond,others⟩ := exposed i tip
  exact beyond.not_ge (bound orientation upper others)

private theorem tip_transition_projection_bound {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {before i : Fin n} {tip : Bool} {j : Fin n} {depth : ℕ} {u : ℝ}
    (visit : ApproachesTipThenHits ms o before i tip j depth u) :
    before≠i ∧ j≠i ∧ ∃ z : Point,
      distance z (if tip then (ms i).endPoint else (ms i).startPoint)<1/((depth:ℝ)+1) ∧
      ∀ orientation upper,
        (∀ p∈(ms before).closedSegment, tangentProjection (ms i) orientation p≤upper) →
        (∀ p∈(ms j).closedSegment, tangentProjection (ms i) orientation p≤upper) →
        tangentProjection (ms i) orientation z≤upper := by
  obtain ⟨word,m,τ,_,last,path,next,close⟩ := visit
  obtain ⟨a,t,early,first,middle⟩ := MirrorSlopePaths.split_last path
  obtain ⟨past,shape⟩ := List.getLast?_eq_some_iff.mp last
  rw [shape] at early
  obtain ⟨b,s,_,incoming,previous⟩ := MirrorSlopePaths.split_last early
  have beforeOn : a.origin∈(ms before).closedSegment := by
    rw [previous]
    exact MirrorSeparation.reflecting_closed incoming.1.2.1
  have atMiddle : m.origin∈(ms i).closedSegment := by
    rw [middle]
    exact MirrorSeparation.reflecting_closed first.1.2.1
  have nextOn : advance m.origin m.direction τ∈(ms j).closedSegment :=
    MirrorSeparation.reflecting_closed next.1.2.1
  have incomingDifferent : before≠i := by
    intro same
    rw [same] at beforeOn
    exact no_contact_from_own_segment beforeOn (closed_contact_of_hit first.1)
  have outgoingDifferent : j≠i := by
    intro same
    rw [same] at next
    exact no_contact_from_own_segment atMiddle (closed_contact_of_hit next.1)
  refine ⟨incomingDifferent,outgoingDifferent,m.origin,close,fun orientation upper previousBound nextBound => ?_⟩
  let project := tangentProjection (ms i) orientation
  have reflectedProjection : project m.direction=project a.direction := by
    rw [middle]
    dsimp only [afterHit,project,tangentProjection]
    rw [tangent_projection_reflected]
  have inFlight : project m.origin=project a.origin+t*project a.direction := by
    rw [middle]
    exact tangent_projection_advance _ _ _ _ _
  have outFlight : project (advance m.origin m.direction τ)=project m.origin+τ*project a.direction := by
    dsimp only [project] at reflectedProjection ⊢
    rw [tangent_projection_advance,reflectedProjection]
  have previousCap := previousBound _ beforeOn
  have nextCap := nextBound _ nextOn
  rcases le_or_gt 0 (project a.direction) with forward | back
  · have gain := mul_nonneg next.1.1.le forward
    change project m.origin≤upper
    change project (advance m.origin m.direction τ)≤upper at nextCap
    linarith only [outFlight,nextCap,gain]
  · have loss := mul_nonpos_of_nonneg_of_nonpos first.1.1.le back.le
    change project m.origin≤upper
    change project a.origin≤upper at previousCap
    linarith only [inFlight,previousCap,loss]

/-- In any fully trapped interval at a generic source, the repeated
transition has a tip inside the tangential span of its two specific
neighboring mirrors. The two neighboring mirrors may coincide. -/
theorem trapped_interval_requires_bracketed_tip_transition {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) :
    ∃ (before i : Fin n) (tip : Bool) (j : Fin n), before≠i ∧ j≠i ∧
      (∃ u, lo<u ∧ u<hi ∧ ∀ depth, ApproachesTipThenHits ms o before i tip j depth u) ∧
      ∀ orientation upper,
        (∀ p∈(ms before).closedSegment, tangentProjection (ms i) orientation p≤upper) →
        (∀ p∈(ms j).closedSegment, tangentProjection (ms i) orientation p≤upper) →
        tangentProjection (ms i) orientation (if tip then (ms i).endPoint else (ms i).startPoint)≤upper := by
  obtain ⟨before,i,tip,j,lower,upper,stage,loLower,wide,upperHi,_,_,joint,properties⟩ :=
    trapped_interval_has_residual_tip_transition ms o width outside different disjoint generic trapped
  obtain ⟨u,lowerU,uUpper,all⟩ := joint lower upper le_rfl wide le_rfl
  have visits := (properties u all).2.2
  obtain ⟨beforeDifferent,nextDifferent,_⟩ := tip_transition_projection_bound (visits 0)
  let target := if tip then (ms i).endPoint else (ms i).startPoint
  refine ⟨before,i,tip,j,beforeDifferent,nextDifferent,
    ⟨u,loLower.trans_lt lowerU,uUpper.trans_le upperHi,visits⟩,
    fun orientation limit previousCap nextCap => ?_⟩
  change tangentProjection (ms i) orientation target≤limit
  by_contra! exposed
  let gap := tangentProjection (ms i) orientation target-limit
  let C := 1+|orientation| *(|(ms i).tangent.1|+|(ms i).tangent.2|)
  have gapPos : 0<gap := sub_pos.mpr exposed
  obtain ⟨depth,large⟩ := exists_nat_gt (C/gap)
  have scaled : C*(1/((depth:ℝ)+1))<gap := by
    have denom : 0<(depth:ℝ)+1 := by positivity
    have big := (div_lt_iff₀ gapPos).mp large
    rw [mul_one_div]
    exact (div_lt_iff₀ denom).mpr (by nlinarith only [big,gapPos])
  obtain ⟨_,_,z,close,bounds⟩ := tip_transition_projection_bound (visits depth)
  have hitCap := bounds orientation limit previousCap nextCap
  have differenceBound := projection_difference_bound (ms i) orientation target z
  rw [distance_symm] at differenceBound
  have cPos : 0<C := by dsimp [C]; positivity
  have step : C*distance z target<gap :=
    (mul_lt_mul_of_pos_left close cPos).trans scaled
  change tangentProjection (ms i) orientation target-tangentProjection (ms i) orientation z≤
    C*distance z target at differenceBound
  dsimp only [gap] at step
  linarith only [hitCap,differenceBound,step]

/-- It suffices to exclude each candidate transition at a fixed
depth or place its tip outside the tangential span of the two
neighboring mirrors. -/
theorem escape_in_interval_of_excluded_tip_transitions {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (excluded : ∀ (before i : Fin n) (tip : Bool) (j : Fin n), before≠i → j≠i →
      (∃ depth, ∀ u, lo<u → u<hi → ¬ApproachesTipThenHits ms o before i tip j depth u) ∨
      (∃ orientation upper,
        upper<tangentProjection (ms i) orientation (if tip then (ms i).endPoint else (ms i).startPoint) ∧
        (∀ p∈(ms before).closedSegment, tangentProjection (ms i) orientation p≤upper) ∧
        (∀ p∈(ms j).closedSegment, tangentProjection (ms i) orientation p≤upper))) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  by_contra! trapped
  obtain ⟨before,i,tip,j,beforeDifferent,nextDifferent,⟨u,lu,uh,visits⟩,bracket⟩ :=
    trapped_interval_requires_bracketed_tip_transition ms o width outside different disjoint generic trapped
  rcases excluded before i tip j beforeDifferent nextDifferent with
    ⟨depth,absent⟩ | ⟨orientation,limit,gap,previousCap,nextCap⟩
  · exact absent u lu uh (visits depth)
  · exact gap.not_ge (bracket orientation limit previousCap nextCap)

#print axioms trapped_interval_requires_bracketed_tip_transition
#print axioms escape_in_interval_of_excluded_tip_transitions

#print axioms escape_in_interval_of_all_tips_exposed
#print axioms trapped_interval_requires_tip_within_other_mirror_span
#print axioms tangent_clipping_exists
#print axioms retained_infinite_trace_preserves_trapping
#print axioms tangent_clipping_preserves_trapping
#print axioms tangent_projection_reflected
#print axioms tangent_projection_advance
#print axioms no_contact_from_own_segment
#print axioms escape_from_tangent_overhang
#print axioms trapped_reflection_within_tangent_span
#print axioms late_trapped_reflection_within_tangent_span

end OMA.S_mo_286155.ObtuseProjectionTrimming
