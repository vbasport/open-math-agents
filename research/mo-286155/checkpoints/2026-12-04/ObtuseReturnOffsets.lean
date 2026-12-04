import ObtuseDirectionCount

namespace OMA.S_mo_286155.ObtuseReturnOffsets

open MirrorTipConventions MirrorWordUnfold ObtuseReflectingEndpointNeighborhood ObtuseDirectionCount

private noncomputable def determinant (u v : Point) : ℝ := u.1*v.2-u.2*v.1

private theorem determinant_orthogonal (A : Orthogonal) (u v : Point) :
    determinant (A.apply u) (A.apply v)=A.sign*determinant u v := by
  calc
    _ = A.sign*(A.a*A.a+A.b*A.b)*determinant u v := by
      dsimp [determinant,Orthogonal.apply]
      ring
    _ = _ := by rw [A.unit,mul_one]

private theorem determinant_advance (v p w : Point) (t : ℝ) :
    determinant v (advance p w t)=determinant v p+t*determinant v w := by
  dsimp [determinant,advance]
  ring

private theorem ray_eq {a b : Ray} (origins : a.origin=b.origin) (directions : a.direction=b.direction) :
    a=b := by
  cases a
  cases b
  simp_all

/-- The normalized position of a hit along a mirror, measured
from its first endpoint to its second endpoint. -/
def AtOffset (m : Mirror) (r : Ray) (x : ℝ) : Prop :=
  r.origin=advance m.startPoint m.tangent x

private theorem offset_bounds {m : Mirror} {r : Ray} {x : ℝ}
    (offset : AtOffset m r x) (member : r.origin∈m.closedSegment) : 0≤x ∧ x≤1 := by
  obtain ⟨s,lo,hi,point⟩ := member
  have along := offset.symm.trans point
  have moving : m.tangent≠(0,0) := by
    intro still
    exact m.nondegenerate (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst still)).symm
      (sub_eq_zero.mp (congrArg Prod.snd still)).symm)
  have same : x=s := by
    by_cases horizontal : m.tangent.1=0
    · have vertical : m.tangent.2≠0 := fun zero => moving (Prod.ext horizontal zero)
      have height := congrArg Prod.snd along
      change m.startPoint.2+x*m.tangent.2=m.startPoint.2+s*m.tangent.2 at height
      exact mul_right_cancel₀ vertical (by linarith only [height])
    · have width := congrArg Prod.fst along
      change m.startPoint.1+x*m.tangent.1=m.startPoint.1+s*m.tangent.1 at width
      exact mul_right_cancel₀ horizontal (by linarith only [width])
  exact ⟨same ▸ lo,same ▸ hi⟩

/-- The affine offset term of a return with a fixed outgoing direction. -/
noncomputable def returnOffset (m : Mirror) (word : List Mirror) (v : Point) : ℝ :=
  let sign := (wordLinear word).sign
  ((sign-1)*determinant v m.startPoint-sign*determinant v (wordPoint word (0,0)))/m.sideRate v

/-- A return along a fixed reflection word maps the first offset to
a translated copy of itself for even parity, and to a translated
negative copy for odd parity. Both hits may be at endpoints. -/
theorem returned_offset_affine {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)} {a b : Ray}
    {m : Mirror} {x y : ℝ} (path : ClosedFollows ms word a b) (direction : b.direction=a.direction)
    (transverse : m.sideRate a.direction≠0)
    (start : AtOffset m a x) (finish : AtOffset m b y) :
    y=(wordLinear (word.map ms)).sign*x+returnOffset m (word.map ms) a.direction := by
  let A := wordLinear (word.map ms)
  let c := wordPoint (word.map ms) (0,0)
  let v := a.direction
  let rate := m.sideRate v
  have nonzero : rate≠0 := transverse
  have detRate : determinant v m.tangent=rate := rfl
  obtain ⟨velocity,T,_,_,position⟩ := closed_unfolded path
  rw [direction] at velocity
  change A.apply v=v at velocity
  have cross : determinant v (A.apply b.origin)=A.sign*determinant v b.origin := by
    have transformed := determinant_orthogonal A v b.origin
    rwa [velocity] at transformed
  have unfolded : advance c (A.apply b.origin) 1=advance a.origin v T := by
    rw [←word_affine]
    exact position
  have projected := congrArg (determinant v) unfolded
  rw [determinant_advance,determinant_advance,cross] at projected
  have self : determinant v v=0 := by dsimp [determinant]; ring
  change a.origin=advance m.startPoint m.tangent x at start
  change b.origin=advance m.startPoint m.tangent y at finish
  rw [self,mul_zero,add_zero,one_mul,start,finish,
    determinant_advance,determinant_advance,detRate] at projected
  have equation : y*rate=A.sign*x*rate+(A.sign-1)*determinant v m.startPoint-
      A.sign*determinant v c := by
    have scaled := congrArg (fun s : ℝ => A.sign*s) projected
    change A.sign*(determinant v c+A.sign*(determinant v m.startPoint+y*rate))=
      A.sign*(determinant v m.startPoint+x*rate) at scaled
    nlinarith only [scaled,congrArg (fun s : ℝ => s*(determinant v m.startPoint+y*rate)) A.handed]
  change y=A.sign*x+((A.sign-1)*determinant v m.startPoint-A.sign*determinant v c)/rate
  apply mul_right_cancel₀ nonzero
  rw [add_mul,div_mul_cancel₀ _ nonzero]
  linarith only [equation]

/-- The exact offset after finitely many legal copies of a same-velocity
return word with even reflection parity. -/
theorem even_return_offset_after_blocks {n : ℕ} {ms : Fin n → Mirror}
    (m : Mirror) (word : List (Fin n)) (v : Point) (r : ℕ → Ray) (offset : ℕ → ℝ) (N : ℕ)
    (even : (wordLinear (word.map ms)).sign=1)
    (transverse : m.sideRate v≠0)
    (velocity : ∀ j≤N, (r j).direction=v)
    (atMirror : ∀ j≤N, AtOffset m (r j) (offset j))
    (blocks : ∀ j<N, ClosedFollows ms word (r j) (r (j+1))) :
    offset N=offset 0+N*returnOffset m (word.map ms) v := by
  have elapsed (j : ℕ) (before : j≤N) :
      offset j=offset 0+j*returnOffset m (word.map ms) v := by
    induction j with
    | zero => simp
    | succ j ih =>
      have within : j<N := by omega
      have changeOffset := returned_offset_affine (blocks j within)
        ((velocity _ before).trans (velocity _ within.le).symm)
        (by simpa only [velocity _ within.le] using transverse)
        (atMirror _ within.le) (atMirror _ before)
      rw [even,one_mul,velocity _ within.le,ih within.le] at changeOffset
      rw [changeOffset,Nat.cast_succ]
      ring
  exact elapsed N le_rfl

/-- A nonzero offset drift bounds the number of consecutive
copies of an even return word that can stay on one finite mirror. -/
theorem even_return_drift_bound {n : ℕ} {ms : Fin n → Mirror}
    (m : Mirror) (word : List (Fin n)) (v : Point) (r : ℕ → Ray) (offset : ℕ → ℝ) (N : ℕ)
    (even : (wordLinear (word.map ms)).sign=1)
    (transverse : m.sideRate v≠0)
    (velocity : ∀ j≤N, (r j).direction=v)
    (atMirror : ∀ j≤N, AtOffset m (r j) (offset j) ∧ (r j).origin∈m.closedSegment)
    (blocks : ∀ j<N, ClosedFollows ms word (r j) (r (j+1))) :
    (N:ℝ)*|returnOffset m (word.map ms) v|≤1 := by
  have elapsed := even_return_offset_after_blocks m word v r offset N even transverse velocity
    (fun j within => (atMirror j within).1) blocks
  have a := atMirror 0 (Nat.zero_le N)
  have z := atMirror N le_rfl
  have ⟨aMin,aMax⟩ := offset_bounds a.1 a.2
  have ⟨zMin,zMax⟩ := offset_bounds z.1 z.2
  have distance : |offset N-offset 0|≤1 := abs_le.mpr
    ⟨by linarith only [aMax,zMin],by linarith only [aMin,zMax]⟩
  have delta : offset N-offset 0=(N:ℝ)*returnOffset m (word.map ms) v := by
    linarith only [elapsed]
  rwa [delta,abs_mul,abs_of_nonneg (Nat.cast_nonneg N)] at distance

/-- A legal even return with zero drift is already a closed
cycle in both position and velocity. -/
theorem even_zero_return_closes {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {m : Mirror} {a b : Ray} {x y : ℝ} (even : (wordLinear (word.map ms)).sign=1)
    (zero : returnOffset m (word.map ms) a.direction=0)
    (transverse : m.sideRate a.direction≠0) (path : ClosedFollows ms word a b)
    (direction : b.direction=a.direction) (start : AtOffset m a x) (finish : AtOffset m b y) :
    b=a := by
  have same := returned_offset_affine path direction transverse start finish
  rw [even,one_mul,zero,add_zero] at same
  exact ray_eq (finish.trans (same.symm ▸ start.symm)) direction

#print axioms even_zero_return_closes

/-- Two legal copies of an odd return word with the same outgoing
velocity bring the ray back to exactly the original state. -/
theorem odd_double_return_closes {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {m : Mirror} {a b c : Ray} {x y z : ℝ}
    (odd : (wordLinear (word.map ms)).sign= -1)
    (transverse : m.sideRate a.direction≠0)
    (first : ClosedFollows ms word a b) (second : ClosedFollows ms word b c)
    (firstDir : b.direction=a.direction) (secondDir : c.direction=b.direction)
    (start : AtOffset m a x) (middle : AtOffset m b y) (finish : AtOffset m c z) :
    c=a := by
  have firstStep := returned_offset_affine first firstDir transverse start middle
  have secondStep := returned_offset_affine second secondDir
    (by rwa [firstDir]) middle finish
  rw [odd,neg_one_mul] at firstStep
  rw [odd,neg_one_mul,firstDir] at secondStep
  have same : z=x := by linarith only [firstStep,secondStep]
  have origins : c.origin=a.origin := finish.trans (same.symm ▸ start.symm)
  exact ray_eq origins (secondDir.trans firstDir)

/-- Reaching the same position and direction twice along a closed
first-contact path gives a repeating reflecting-tip itinerary. -/
theorem repeated_state_gives_repeating_word {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    {k l : ℕ} (order : k<l) (same : r k=r l) :
    RepeatsWithReflectingTips ms (r 0) := by
  let front := (List.range' 0 k).map i
  let cycle := (List.range' k (l-k)).map i
  have prior : ClosedFollows ms front (r 0) (r k) := by
    simpa only [Nat.zero_add] using ObtuseReflectingTiltRuns.indexed_closed_block r i t steps 0 k
  have returns : ClosedFollows ms cycle (r k) (r k) := by
    have block := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps k (l-k)
    rw [show k+(l-k)=l by omega,←same] at block
    exact block
  refine ⟨front,cycle,fun _ => r k,?_ ,prior,fun _ => returns⟩
  intro empty
  have length := congrArg List.length empty
  simp only [cycle,List.length_map,List.length_range',List.length_nil] at length
  omega

private theorem close_unit_offsets (x : ℕ → ℝ) (bounded : ∀ j, 0≤x j ∧ x j≤1)
    {ε : ℝ} (pos : 0<ε) : ∃ k l, k<l ∧ |x l-x k|<ε := by
  obtain ⟨N,large⟩ := exists_nat_gt (1/ε)
  have casts : (0:ℝ)<N := (div_pos one_pos pos).trans large
  have scaled : 1<(N:ℝ)*ε := (div_lt_iff₀ pos).mp large
  let bucket j := ⌊(N:ℝ)*x j⌋
  have included (j : ℕ) : bucket j∈(List.range (N+1)).map (fun k : ℕ => (k:ℤ)) := by
    have lo : 0≤bucket j := Int.floor_nonneg.mpr (mul_nonneg casts.le (bounded j).1)
    have hi : bucket j≤(N:ℤ) := by
      have scaled := mul_le_of_le_one_right casts.le (bounded j).2
      have cmp := Int.floor_mono scaled
      have top : ⌊(N:ℝ)⌋=(N:ℤ) := by exact_mod_cast Int.floor_intCast (N:ℤ)
      rwa [top] at cmp
    refine List.mem_map.mpr ⟨(bucket j).toNat,List.mem_range.mpr ?_,Int.toNat_of_nonneg lo⟩
    exact Nat.lt_succ_of_le (Int.toNat_le.mpr hi)
  obtain ⟨cell,returns⟩ := some_list_value_recurs _ bucket included
  obtain ⟨k,_,first⟩ := returns 0
  obtain ⟨l,later,second⟩ := returns (k+1)
  have loK := Int.floor_le ((N:ℝ)*x k)
  have hiK := Int.lt_floor_add_one ((N:ℝ)*x k)
  have loL := Int.floor_le ((N:ℝ)*x l)
  have hiL := Int.lt_floor_add_one ((N:ℝ)*x l)
  change (bucket k:ℝ)≤(N:ℝ)*x k at loK
  change (N:ℝ)*x k<(bucket k:ℝ)+1 at hiK
  change (bucket l:ℝ)≤(N:ℝ)*x l at loL
  change (N:ℝ)*x l<(bucket l:ℝ)+1 at hiL
  rw [first] at loK hiK
  rw [second] at loL hiL
  refine ⟨k,l,later,abs_lt.mpr ⟨?_,?_⟩⟩
  · by_contra! reversed
    have scaledReverse := mul_le_mul_of_nonneg_left reversed casts.le
    linarith only [loL,hiK,scaled,scaledReverse]
  · by_contra! reversed
    have scaledReverse := mul_le_mul_of_nonneg_left reversed casts.le
    linarith only [loK,hiL,scaled,scaledReverse]

private theorem reflected_transverse {m : Mirror} {v : Point} (cross : m.sideRate v≠0) :
    m.sideRate (reflected m v)≠0 := by
  have flip : m.sideRate (reflected m v)= -m.sideRate v := by
    dsimp [Mirror.sideRate,reflected]
    ring
  exact flip.trans_ne (neg_ne_zero.mpr cross)

private theorem finite_drift_gap {α : Type*} (items : List α) (shift : α → ℝ) :
    ∃ δ>0, ∀ a∈items, shift a≠0 → δ≤|shift a| := by
  induction items with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons a rest ih =>
    obtain ⟨δ,pos,gap⟩ := ih
    by_cases zero : shift a=0
    · refine ⟨δ,pos,fun b member nonzero => ?_⟩
      rcases List.mem_cons.mp member with rfl | earlier
      · exact (nonzero zero).elim
      · exact gap b earlier nonzero
    · refine ⟨min δ |shift a|,lt_min pos (abs_pos.mpr zero),fun b member nonzero => ?_⟩
      rcases List.mem_cons.mp member with rfl | earlier
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (gap b earlier nonzero)

/-- An aperiodic infinite ray with finite-order tilt rotations has
same-velocity, same-mirror even return words of arbitrarily large
depth with arbitrarily small nonzero displacement along that mirror. -/
theorem aperiodic_finite_order_returns_have_small_drift {n : ℕ} {ms : Fin n → Mirror}
    {C D P Q : Fin n} {H K : ℝ}
    (nearLine : TrapezoidBase.base (ms C) H) (farLine : TrapezoidBase.base (ms D) K)
    (all : ∀ i, i=C ∨ i=D ∨ i=P ∨ i=Q)
    {M N : ℕ} (mPos : 0<M) (nPos : 0<N)
    (pPeriod : (Rotation.ofOrthogonal (mirrorLinear (ms P)))^(M:ℤ)=1)
    (qPeriod : (Rotation.ofOrthogonal (mirrorLinear (ms Q)))^(N:ℤ)=1)
    {o v : Point} (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (initial : r 0=⟨o,v⟩)
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    (aperiodic : ¬RepeatsWithReflectingTips ms (r 0)) :
    ∃ (target : Fin n) (outgoing : Point), ∀ depth : ℕ, ∀ ε>0, ∃ k l : ℕ, k<l ∧
      i k=target ∧ i l=target ∧ (r (k+1)).direction=outgoing ∧ (r (l+1)).direction=outgoing ∧
      ∃ word : List (Fin n), depth<word.length ∧ ClosedFollows ms word (r (k+1)) (r (l+1)) ∧
        (wordLinear (word.map ms)).sign=1 ∧ 0 < |returnOffset (ms target) (word.map ms) outgoing| ∧
        |returnOffset (ms target) (word.map ms) outgoing|<ε := by
  obtain ⟨target,outgoing,parity,returns⟩ := finite_order_trajectory_has_recurrent_direction
    nearLine farLine all mPos nPos pPeriod qPeriod r i t initial steps
  choose next later targetAt dirAt parityAt using returns
  let visit : ℕ → ℕ := Nat.rec (next 0) (fun _ previous => next (previous+1))
  have increasing : StrictMono visit := strictMono_nat_of_lt_succ (fun j => by
    change visit j<next (visit j+1)
    exact later (visit j+1))
  have repeated (j : ℕ) : i (visit j)=target ∧ (r (visit j+1)).direction=outgoing ∧ visit j%2=parity := by
    cases j with
    | zero => exact ⟨targetAt 0,dirAt 0,parityAt 0⟩
    | succ j => exact ⟨targetAt _,dirAt _,parityAt _⟩
  have member (j : ℕ) : (r (visit j+1)).origin∈(ms target).closedSegment := by
    rw [(steps (visit j)).2,←(repeated j).1]
    exact (steps (visit j)).1.1.2.1
  have toOffset (j : ℕ) : ∃ x : ℝ, 0≤x ∧ x≤1 ∧ AtOffset (ms target) (r (visit j+1)) x :=
    member j
  choose x low high offsets using toOffset
  refine ⟨target,outgoing,fun depth ε positive => ?_⟩
  let shift (word : List (Fin n)) := returnOffset (ms target) (word.map ms) outgoing
  obtain ⟨δ,δPos,gap⟩ := finite_drift_gap (MirrorWordUnfold.words n depth) shift
  obtain ⟨k,l,ordered,small⟩ := close_unit_offsets x (fun j => ⟨low j,high j⟩) (lt_min positive δPos)
  have chronological := increasing ordered
  have reverseEq : x l≠x k := by
    intro equal
    have origins : (r (visit k+1)).origin=(r (visit l+1)).origin :=
      (offsets k).trans (equal ▸ (offsets l).symm)
    have directions := (repeated k).2.1.trans (repeated l).2.1.symm
    have same : r (visit k+1)=r (visit l+1) := ray_eq origins directions
    exact aperiodic (repeated_state_gives_repeating_word r i t steps (by omega) same)
  let word := (List.range' (visit k+1) (visit l-visit k)).map i
  have path : ClosedFollows ms word (r (visit k+1)) (r (visit l+1)) := by
    have segment := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps (visit k+1) (visit l-visit k)
    rw [show visit k+1+(visit l-visit k)=visit l+1 by omega] at segment
    exact segment
  have even : (wordLinear (word.map ms)).sign=1 := by
    have residue₁ := (repeated k).2.2
    have residue₂ := (repeated l).2.2
    have form : ∃ j, visit l-visit k=2*j := ⟨(visit l-visit k)/2,by omega⟩
    obtain ⟨j,length⟩ := form
    rw [word_sign_parity]
    simp only [word,List.length_map,List.length_range',length,pow_mul]
    norm_num
  have crossing : (ms target).sideRate (r (visit k+1)).direction≠0 := by
    rw [(steps (visit k)).2,←(repeated k).1]
    exact reflected_transverse (steps (visit k)).1.1.2.2
  have difference := returned_offset_affine path ((repeated l).2.1.trans (repeated k).2.1.symm)
    crossing (offsets k) (offsets l)
  rw [even,one_mul,(repeated k).2.1] at difference
  have eq : returnOffset (ms target) (word.map ms) outgoing=x l-x k := by linarith only [difference]
  have drift : shift word=x l-x k := eq
  have nonzero : shift word≠0 := by rw [drift]; exact sub_ne_zero.mpr reverseEq
  have long : depth<word.length := by
    by_contra! short
    have large := gap word (MirrorWordUnfold.mem_words depth word short) nonzero
    rw [drift] at large
    exact (small.trans_le (min_le_right _ _)).not_ge large
  exact ⟨visit k,visit l,chronological,(repeated k).1,(repeated l).1,(repeated k).2.1,(repeated l).2.1,
    word,long,path,even,abs_pos.mpr nonzero,by
      rw [eq]
      exact small.trans_le (min_le_left _ _)⟩

#print axioms repeated_state_gives_repeating_word
#print axioms aperiodic_finite_order_returns_have_small_drift
#print axioms returned_offset_affine
#print axioms even_return_offset_after_blocks
#print axioms even_return_drift_bound
#print axioms odd_double_return_closes

end OMA.S_mo_286155.ObtuseReturnOffsets
