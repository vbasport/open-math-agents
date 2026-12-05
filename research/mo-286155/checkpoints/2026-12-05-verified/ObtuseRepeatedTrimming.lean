import ObtuseProjectionTrimming

namespace OMA.S_mo_286155.ObtuseRepeatedTrimming

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold ObtuseWedgePhase
open ObtuseProjectionTrimming ObtuseReflectingSwitchDepth ObtuseReflectingEndpointNeighborhood

/-- Retain the points satisfying all tangential projection bounds
implied by the source and the other candidate hit sets. Empty
or singleton candidate sets are allowed. -/
def trimCandidateHits {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (prior : Fin n → Set Point) (i : Fin n) : Set Point :=
  {z | z∈prior i ∧ ∀ direction upper,
    tangentProjection (ms i) direction o≤upper →
    (∀ j, j≠i → ∀ p∈prior j, tangentProjection (ms i) direction p≤upper) →
    tangentProjection (ms i) direction z≤upper}

/-- Starting with the original segments, apply tangential clipping
simultaneously to all candidate hit sets at each round. -/
def candidateHits {n : ℕ} (ms : Fin n → Mirror) (o : Point) : ℕ → Fin n → Set Point
  | 0 => fun i => (ms i).closedSegment
  | depth+1 => trimCandidateHits ms o (candidateHits ms o depth)

/-- The points which have survived all finite rounds of clipping. -/
def survivingHits {n : ℕ} (ms : Fin n → Mirror) (o : Point) (i : Fin n) : Set Point :=
  {p | ∀ depth, p∈candidateHits ms o depth i}

private theorem trace_previous_contact {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, ClosedFirst ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) : (r (k+1)).origin∈(ms (i k)).closedSegment := by
  rw [(steps k).2]
  exact (steps k).1.1.2.1

theorem trace_consecutive_distinct {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, ClosedFirst ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) : i k≠i (k+1) := by
  have before := trace_previous_contact r i t steps k
  intro same
  rw [same] at before
  exact no_contact_from_own_segment before (steps (k+1)).1.1

private theorem projection_bound_from_adjacent {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, ClosedFirst ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) (orientation upper : ℝ)
    (before : tangentProjection (ms (i k)) orientation (r k).origin≤upper)
    (after : tangentProjection (ms (i k)) orientation (r (k+2)).origin≤upper) :
    tangentProjection (ms (i k)) orientation (r (k+1)).origin≤upper := by
  let projection := tangentProjection (ms (i k)) orientation
  have incoming : projection (r (k+1)).origin=projection (r k).origin+t k*projection (r k).direction := by
    rw [(steps k).2]
    exact tangent_projection_advance _ _ _ _ _
  have preserve : projection (r (k+1)).direction=projection (r k).direction := by
    rw [(steps k).2]
    dsimp only [projection,tangentProjection,afterHit]
    rw [tangent_projection_reflected]
  have outgoing : projection (r (k+2)).origin=
      projection (r (k+1)).origin+t (k+1)*projection (r (k+1)).direction := by
    rw [(steps (k+1)).2]
    exact tangent_projection_advance _ _ _ _ _
  change projection (r (k+1)).origin≤upper
  by_contra! beyond
  have outward : 0<t k*projection (r k).direction := by
    change projection (r k).origin≤upper at before
    linarith only [before,beyond,incoming]
  have speed : 0<projection (r (k+1)).direction := by
    rw [preserve]
    exact pos_of_mul_pos_right outward (steps k).1.1.1.le
  change projection (r (k+2)).origin≤upper at after
  linarith only [after,beyond,outgoing,mul_pos speed (steps (k+1)).1.1.1]

/-- Every reflection of any infinite physical trajectory survives
every round, including reflections at endpoints. -/
theorem infinite_trace_survives_trimming {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ) (source : (r 0).origin=o)
    (steps : ∀ k, ClosedFirst ms (r k) (i k) (t k) ∧ r (k+1)=afterHit (r k) (ms (i k)) (t k))
    (k : ℕ) : (r (k+1)).origin∈survivingHits ms o (i k) := by
  have survives (depth : ℕ) (j : ℕ) : (r (j+1)).origin∈candidateHits ms o depth (i j) := by
    induction depth generalizing j with
    | zero => exact trace_previous_contact r i t steps j
    | succ depth ih =>
      refine ⟨ih j,fun orientation upper sourceBelow others => ?_⟩
      apply projection_bound_from_adjacent r i t steps j orientation upper
      · cases j with
        | zero => simpa only [source] using sourceBelow
        | succ j =>
          exact others _ (trace_consecutive_distinct r i t steps j) _ (ih j)
      · exact others _ (trace_consecutive_distinct r i t steps j).symm _ (ih (j+1))
  exact fun depth => survives depth k

private noncomputable def pointCuts {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (points : Fin n → Point) (depth : ℕ) : List ℝ :=
  (words n depth).flatMap (fun word => (List.finRange n).map (fun i =>
    let p := wordPoint (word.map ms) (points i)
    (p.2-o.2)/(p.1-o.1)))

private theorem closed_reaches_point_mem_cut {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {points : Fin n → Point} {u : ℝ} {word : List (Fin n)} {z : Ray} {j : Fin n}
    (path : ClosedFollows ms word ⟨o,(1,u)⟩ z) (nonempty : word≠[])
    (target : z.origin=points j) : u∈pointCuts ms o points word.length := by
  obtain ⟨_,s,_,positive,position⟩ := closed_unfolded path
  let p := wordPoint (word.map ms) (points j)
  have location : p=advance o (1,u) s := by rw [target] at position; exact position
  have dx : p.1=o.1+s := by simpa [advance] using congrArg Prod.fst location
  have dy : p.2=o.2+s*u := congrArg Prod.snd location
  have nonzero : p.1-o.1≠0 := by rw [dx,add_sub_cancel_left]; exact (positive nonempty).ne'
  have identifies : (p.2-o.2)/(p.1-o.1)=u := by
    apply (div_eq_iff nonzero).mpr
    rw [dx,dy]
    ring
  exact List.mem_flatMap.mpr ⟨word,mem_words _ word le_rfl,
    List.mem_map.mpr ⟨j,by simp,identifies⟩⟩

private theorem two_index_words_agree {α : Type*} {P Q : α} (f g : ℕ → α)
    (fAll : ∀ k, f k=P ∨ f k=Q) (gAll : ∀ k, g k=P ∨ g k=Q)
    (fMoves : ∀ k, f k≠f (k+1)) (gMoves : ∀ k, g k≠g (k+1))
    (sameFirst : f 0=g 0) : f=g := by
  funext k
  induction k with
  | zero => exact sameFirst
  | succ k ih =>
    have fStart := fAll k
    have fEnd := fAll (k+1)
    have gEnd := gAll (k+1)
    have fMove := fMoves k
    have gMove := gMoves k
    grind only

/-- If repeated clipping leaves at most a single possible hit point
on every mirror outside two chosen supports, then every open launch
interval contains an escaping direction. A regular launch avoids the
singletons, and arbitrarily long words on two mirrors must alternate. -/
theorem escape_if_trace_leaves_two_mirrors {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (possible : Fin n → Set Point)
    (allHits : ∀ (r : ℕ → Ray) (idx : ℕ → Fin n) (times : ℕ → ℝ), (r 0).origin=o →
      (∀ k, ClosedFirst ms (r k) (idx k) (times k) ∧ r (k+1)=afterHit (r k) (ms (idx k)) (times k)) →
      ∀ k, (r (k+1)).origin∈possible (idx k))
    (P Q : Fin n)
    (small : ∀ j, j≠P → j≠Q → (possible j).Subsingleton) :
    ∃ u, lo<u ∧ u<hi ∧ (∀ k, u∉endpointSlopes ms o k) ∧
      EscapesWithReflectingTips ms ⟨o,(1,u)⟩ ∧ Escapes ms ⟨o,(1,u)⟩ := by
  classical
  by_contra missing
  have representative (j : Fin n) :
      ∃ p, ∀ q∈possible j, (possible j).Subsingleton → q=p := by
    by_cases existsPoint : (possible j).Nonempty
    · obtain ⟨p,member⟩ := existsPoint
      exact ⟨p,fun _ hit unique => unique hit member⟩
    · exact ⟨(0,0),fun q member _ => (existsPoint ⟨q,member⟩).elim⟩
  choose points represents using representative
  let cuts (depth : ℕ) := endpointSlopes ms o depth ++ pointCuts ms o points depth
  let Launch := {u : ℝ // lo<u ∧ u<hi ∧ ∀ depth, u∉cuts depth}
  have regular (u : Launch) (k : ℕ) : u.val∉endpointSlopes ms o k :=
    fun member => u.property.2.2 k (List.mem_append_left _ member)
  have trajectory (u : Launch) : ∃ (r : ℕ → Ray) (idx : ℕ → Fin n) (times : ℕ → ℝ),
      r 0=⟨o,(1,u.val)⟩ ∧
      (∀ k, ClosedFirst ms (r k) (idx k) (times k) ∧ r (k+1)=afterHit (r k) (ms (idx k)) (times k)) ∧
      ∀ k, idx k=P ∨ idx k=Q := by
    have trapped : ¬EscapesWithReflectingTips ms ⟨o,(1,u.val)⟩ := by
      intro closed
      have agree := escapes_agree (h := (1:ℝ)) one_ne_zero (regular u)
      rw [one_mul] at agree
      exact missing ⟨u.val,u.property.1,u.property.2.1,regular u,closed,agree.mp closed⟩
    obtain ⟨r,idx,times,start,steps⟩ := closed_infinite_path
      (fun zero => one_ne_zero (congrArg Prod.fst zero)) trapped
    refine ⟨r,idx,times,start,steps,fun k => ?_⟩
    by_contra! excluded
    have candidate := allHits r idx times (congrArg Ray.origin start) steps k
    have target := represents (idx k) _ candidate (small _ excluded.1 excluded.2)
    let word := (List.range' 0 (k+1)).map idx
    have path := ObtuseReflectingTiltRuns.indexed_closed_block r idx times steps 0 (k+1)
    rw [start,Nat.zero_add] at path
    have nonempty : word≠[] := by
      intro empty
      have size := congrArg List.length empty
      simp only [word,List.length_map,List.length_range',List.length_nil] at size
      omega
    have cut := closed_reaches_point_mem_cut (word := word) path nonempty target
    exact u.property.2.2 word.length (List.mem_append_right _ cut)
  choose ray idx times start steps among using trajectory
  have ordinaryPrefix (u : Launch) (depth : ℕ) :
      Follows ms ((List.range' 0 depth).map (idx u)) ⟨o,(1,u.val)⟩ (ray u depth) := by
    have closed := ObtuseReflectingTiltRuns.indexed_closed_block (ray u) (idx u) (times u) (steps u) 0 depth
    rw [start u,Nat.zero_add] at closed
    have size : ((List.range' 0 depth).map (idx u)).length≤depth := by simp
    have agree := (follows_agree_to_depth one_ne_zero (regular u depth) (a := ray u depth) size).mp
    rw [one_mul] at agree
    exact agree closed
  have firstIndices (x y : Launch) (unequal : x.val≠y.val) : idx x 0≠idx y 0 := by
    intro sameFirst
    have sameIndices := two_index_words_agree (idx x) (idx y) (among x) (among y)
      (trace_consecutive_distinct (ray x) (idx x) (times x) (steps x))
      (trace_consecutive_distinct (ray y) (idx y) (times y) (steps y)) sameFirst
    obtain ⟨depth,separate⟩ := MirrorWordSpread.separates_slopes ms different disjoint o x.val y.val unequal
    let word := (List.range' 0 depth).map (idx x)
    have right := ordinaryPrefix y depth
    rw [←sameIndices] at right
    exact separate word (by simp [word]) ⟨ray x depth,ray y depth,ordinaryPrefix x depth,right⟩
  have available (a b : ℝ) (la : lo≤a) (ab : a<b) (bh : b≤hi) :
      ∃ u : Launch, a<u.val ∧ u.val<b := by
    obtain ⟨u,au,ub,avoids⟩ := MirrorWordAvoidance.avoid_finite_lists cuts a b ab
    exact ⟨⟨u,la.trans_lt au,ub.trans_le bh,avoids⟩,au,ub⟩
  let left := (2*lo+hi)/3
  let right := (lo+2*hi)/3
  have loLeft : lo<left := by dsimp [left]; linarith only [width]
  have leftRight : left<right := by dsimp [left,right]; linarith only [width]
  have rightHi : right<hi := by dsimp [right]; linarith only [width]
  obtain ⟨x,_,xLeft⟩ := available lo left le_rfl loLeft (leftRight.trans rightHi).le
  obtain ⟨y,leftY,yRight⟩ := available left right loLeft.le leftRight rightHi.le
  obtain ⟨z,rightZ,_⟩ := available right hi ((loLeft.trans leftRight).le) rightHi le_rfl
  have xy := firstIndices x y (xLeft.trans leftY).ne
  have yz := firstIndices y z (yRight.trans rightZ).ne
  have xz := firstIndices x z ((xLeft.trans leftRight).trans rightZ).ne
  have a := among x 0
  have b := among y 0
  have c := among z 0
  grind only

/-- Tangential clipping supplies the possible hit sets for the
two-mirror escape criterion. -/
theorem escape_if_trimming_leaves_two_mirrors {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (P Q : Fin n)
    (small : ∀ j, j≠P → j≠Q → (survivingHits ms o j).Subsingleton) :
    ∃ u, lo<u ∧ u<hi ∧ (∀ k, u∉endpointSlopes ms o k) ∧
      EscapesWithReflectingTips ms ⟨o,(1,u)⟩ ∧ Escapes ms ⟨o,(1,u)⟩ :=
  escape_if_trace_leaves_two_mirrors ms o width different disjoint
    (survivingHits ms o) infinite_trace_survives_trimming P Q small

/-- A mirror parameter interval with endpoints oriented as in
the original mirror. A reversed interval denotes the empty set. -/
def ParameterBand (m : Mirror) (band : ℝ × ℝ) : Set Point :=
  {p | ∃ t : ℝ, band.1≤t ∧ t≤band.2 ∧ p=advance m.startPoint m.tangent t}

/-- Tighten the two parameter bounds using two bounds on the
tangential projection of possible hits. -/
noncomputable def tightenParameterBand (m : Mirror) (band limits : ℝ × ℝ) : ℝ × ℝ :=
  let head := dot m.startPoint m.tangent
  let square := dot m.tangent m.tangent
  (max band.1 ((limits.1-head)/square),min band.2 ((limits.2-head)/square))

private theorem projection_of_parameter_between {m axis : Mirror} {l h t orientation upper : ℝ}
    (low : l≤t) (high : t≤h)
    (left : tangentProjection axis orientation (advance m.startPoint m.tangent l)≤upper)
    (right : tangentProjection axis orientation (advance m.startPoint m.tangent h)≤upper) :
    tangentProjection axis orientation (advance m.startPoint m.tangent t)≤upper := by
  rw [tangent_projection_advance] at left right ⊢
  by_cases nonnegative : 0≤tangentProjection axis orientation m.tangent
  · linarith only [right,mul_le_mul_of_nonneg_right high nonnegative]
  · linarith only [left,mul_le_mul_of_nonpos_right low (le_of_not_ge nonnegative)]

/-- A clipping round has a finite certificate. For each other
nonempty band, it suffices to bound the projections of its two
endpoints and the projection of the source. -/
theorem candidate_round_parameter_certificate {n : ℕ} {ms : Fin n → Mirror} {o : Point} {depth : ℕ}
    (band limits : Fin n → ℝ × ℝ)
    (prior : ∀ i, candidateHits ms o depth i⊆ParameterBand (ms i) (band i))
    (source : ∀ i, (limits i).1≤dot o (ms i).tangent ∧ dot o (ms i).tangent≤(limits i).2)
    (others : ∀ i j, i≠j → (band j).1≤(band j).2 →
      ∀ t, t=(band j).1 ∨ t=(band j).2 →
        (limits i).1≤dot (advance (ms j).startPoint (ms j).tangent t) (ms i).tangent ∧
        dot (advance (ms j).startPoint (ms j).tangent t) (ms i).tangent≤(limits i).2) :
    ∀ i, candidateHits ms o (depth+1) i⊆
      ParameterBand (ms i) (tightenParameterBand (ms i) (band i) (limits i)) := by
  intro i p member
  obtain ⟨old,retained⟩ := member
  obtain ⟨t,low,high,location⟩ := prior i old
  have upper : dot p (ms i).tangent≤(limits i).2 := by
    have bound := retained 1 (limits i).2
      (by simpa only [tangentProjection,one_mul] using (source i).2)
      (fun j distinct q inside => by
        obtain ⟨s,a,b,point⟩ := prior j inside
        rw [point]
        have left := (others i j distinct.symm (a.trans b) _ (.inl rfl)).2
        have right := (others i j distinct.symm (a.trans b) _ (.inr rfl)).2
        exact projection_of_parameter_between a b
          (by simpa only [tangentProjection,one_mul] using left)
          (by simpa only [tangentProjection,one_mul] using right))
    simpa only [tangentProjection,one_mul] using bound
  have lower : (limits i).1≤dot p (ms i).tangent := by
    have bound := retained (-1) (-(limits i).1)
      (by simpa only [tangentProjection,neg_one_mul,neg_le_neg_iff] using (source i).1)
      (fun j distinct q inside => by
        obtain ⟨s,a,b,point⟩ := prior j inside
        rw [point]
        have left := (others i j distinct.symm (a.trans b) _ (.inl rfl)).1
        have right := (others i j distinct.symm (a.trans b) _ (.inr rfl)).1
        exact projection_of_parameter_between a b
          (by simpa only [tangentProjection,neg_one_mul,neg_le_neg_iff] using left)
          (by simpa only [tangentProjection,neg_one_mul,neg_le_neg_iff] using right))
    simpa only [tangentProjection,neg_one_mul,neg_le_neg_iff] using bound
  have formula : dot p (ms i).tangent=dot (ms i).startPoint (ms i).tangent+t*dot (ms i).tangent (ms i).tangent := by
    rw [location]
    simpa only [tangentProjection,one_mul] using
      tangent_projection_advance (ms i) 1 (ms i).startPoint (ms i).tangent t
  rw [formula] at lower upper
  have positive : 0<dot (ms i).tangent (ms i).tangent := by
    apply ObtusePhaseTermination.energy_positive
    intro zero
    exact (ms i).nondegenerate (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst zero)).symm
      (sub_eq_zero.mp (congrArg Prod.snd zero)).symm)
  refine ⟨t,max_le low ((div_le_iff₀ positive).mpr (by linarith only [lower])),
    le_min high ((le_div_iff₀ positive).mpr (by linarith only [upper])),location⟩

/-- An escape certificate can use one finite clipping round. The
bands on all mirrors outside P and Q may be empty or singletons. -/
theorem escape_of_collapsed_parameter_bands {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (P Q : Fin n) (round : ℕ) (band : Fin n → ℝ × ℝ)
    (bounded : ∀ i, candidateHits ms o round i⊆ParameterBand (ms i) (band i))
    (collapsed : ∀ j, j≠P → j≠Q → (band j).2≤(band j).1) :
    ∃ u, lo<u ∧ u<hi ∧ (∀ k, u∉endpointSlopes ms o k) ∧
      EscapesWithReflectingTips ms ⟨o,(1,u)⟩ ∧ Escapes ms ⟨o,(1,u)⟩ := by
  apply escape_if_trimming_leaves_two_mirrors ms o width different disjoint P Q
  intro j notP notQ x memberX y memberY
  obtain ⟨s,sl,sh,atX⟩ := bounded j (memberX round)
  obtain ⟨t,tl,th,atY⟩ := bounded j (memberY round)
  have same : s=t := by linarith only [sl,sh,tl,th,collapsed j notP notQ]
  rw [atX,atY,same]

/-- Finite arithmetic certificate for escape in every nonempty
launch interval when successive tangential clips collapse all but
two parameter bands. At each step only the source and the endpoints
of the other current bands need projection checks. -/
theorem escape_of_finite_tangent_certificate {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (P Q : Fin n) (round : ℕ) (band limits : ℕ → Fin n → ℝ × ℝ)
    (initial : ∀ i, band 0 i=(0,1))
    (update : ∀ k<round, ∀ i,
      band (k+1) i=tightenParameterBand (ms i) (band k i) (limits k i))
    (source : ∀ k<round, ∀ i,
      (limits k i).1≤dot o (ms i).tangent ∧ dot o (ms i).tangent≤(limits k i).2)
    (others : ∀ k<round, ∀ i j, i≠j → (band k j).1≤(band k j).2 →
      ∀ t, t=(band k j).1 ∨ t=(band k j).2 →
      (limits k i).1≤dot (advance (ms j).startPoint (ms j).tangent t) (ms i).tangent ∧
        dot (advance (ms j).startPoint (ms j).tangent t) (ms i).tangent≤(limits k i).2)
    (collapsed : ∀ j, j≠P → j≠Q → (band round j).2≤(band round j).1) :
    ∃ u, lo<u ∧ u<hi ∧ (∀ k, u∉endpointSlopes ms o k) ∧
      EscapesWithReflectingTips ms ⟨o,(1,u)⟩ ∧ Escapes ms ⟨o,(1,u)⟩ := by
  have bounds (k : ℕ) (before : k≤round) (i : Fin n) :
      candidateHits ms o k i⊆ParameterBand (ms i) (band k i) := by
    induction k generalizing i with
    | zero =>
      rw [initial]
      exact fun _ hit => hit
    | succ k ih =>
      have previous : k<round := by omega
      rw [update k previous]
      exact candidate_round_parameter_certificate (band k) (limits k)
        (fun j => ih previous.le j) (source k previous) (others k previous) i
  exact escape_of_collapsed_parameter_bands ms o width different disjoint P Q round
    (band round) (bounds round le_rfl) collapsed

#print axioms escape_of_finite_tangent_certificate
#print axioms candidate_round_parameter_certificate
#print axioms escape_of_collapsed_parameter_bands
#print axioms escape_if_trimming_leaves_two_mirrors
#print axioms trace_consecutive_distinct
#print axioms escape_if_trace_leaves_two_mirrors
#print axioms infinite_trace_survives_trimming

end OMA.S_mo_286155.ObtuseRepeatedTrimming
