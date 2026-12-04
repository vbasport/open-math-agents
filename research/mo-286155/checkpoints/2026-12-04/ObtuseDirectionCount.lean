import ObtuseReflectingEndpointNeighborhood

namespace OMA.S_mo_286155.ObtuseDirectionCount

open TrapezoidBase MirrorSlopeSigns MirrorWordUnfold MirrorTipConventions ObtuseReflectingEndpointNeighborhood

private theorem orthogonal_eq {A B : Orthogonal} (x : A.a=B.a) (y : A.b=B.b)
    (sign : A.sign=B.sign) : A=B := by
  cases A
  cases B
  simp_all

/-- The orientation-preserving planar transformations used in the
velocity unfolding. -/
abbrev Rotation := {A : Orthogonal // A.sign=1}

namespace Rotation

noncomputable def ofOrthogonal (A : Orthogonal) : Rotation :=
  ⟨⟨A.a,A.b,1,A.unit,by norm_num⟩,rfl⟩

private def one : Rotation := ⟨identity,rfl⟩

private noncomputable def product (A B : Rotation) : Rotation :=
  ⟨A.1.comp B.1,by change A.1.sign*B.1.sign=1; rw [A.2,B.2,one_mul]⟩

private noncomputable def inverse (A : Rotation) : Rotation :=
  ⟨⟨A.1.a,-A.1.b,1,by rw [neg_mul_neg]; exact A.1.unit,by norm_num⟩,rfl⟩

private theorem coordinate_ext {A B : Rotation} (x : A.1.a=B.1.a) (y : A.1.b=B.1.b) : A=B :=
  Subtype.ext (orthogonal_eq x y (A.2.trans B.2.symm))

noncomputable instance : CommGroup Rotation where
  one := one
  mul := product
  inv := inverse
  mul_assoc A B C := by
    change product (product A B) C=product A (product B C)
    apply coordinate_ext <;> simp only [product,Orthogonal.comp,A.2,B.2] <;> ring
  one_mul A := by
    change product one A=A
    apply coordinate_ext <;> simp only [product,one,identity,Orthogonal.comp] <;> ring
  mul_one A := by
    change product A one=A
    apply coordinate_ext <;> simp only [product,one,identity,Orthogonal.comp] <;> ring
  inv_mul_cancel A := by
    change product (inverse A) A=one
    apply coordinate_ext
    · dsimp [inverse,product,one,identity,Orthogonal.comp]
      nlinarith only [A.1.unit]
    · dsimp [inverse,product,one,identity,Orthogonal.comp]
      ring
  mul_comm A B := by
    change product A B=product B A
    apply coordinate_ext <;> simp only [product,Orthogonal.comp,A.2,B.2] <;> ring

noncomputable def apply (A : Rotation) (v : Point) : Point := A.1.apply v

private theorem apply_product (A B : Rotation) (v : Point) :
    (A*B).apply v=A.apply (B.apply v) := comp_apply _ _ _

private theorem apply_one (v : Point) : (1 : Rotation).apply v=v := by
  change identity.apply v=v
  simp [identity,Orthogonal.apply]

private theorem recover (A : Rotation) (v : Point) : A⁻¹.apply (A.apply v)=v := by
  rw [←apply_product,inv_mul_cancel,apply_one]

end Rotation

private theorem cons_rotation (m : Mirror) (A : Orthogonal) :
    Rotation.ofOrthogonal ((mirrorLinear m).comp A)=
      Rotation.ofOrthogonal (mirrorLinear m)*(Rotation.ofOrthogonal A)⁻¹ := by
  change Rotation.ofOrthogonal ((mirrorLinear m).comp A)=
    Rotation.product (Rotation.ofOrthogonal (mirrorLinear m)) (Rotation.inverse (Rotation.ofOrthogonal A))
  apply Rotation.coordinate_ext <;>
    dsimp [Rotation.ofOrthogonal,Rotation.product,Rotation.inverse,Orthogonal.comp,mirrorLinear] <;> ring

private theorem horizontal_rotation {m : Mirror} {y : ℝ} (line : base m y) :
    Rotation.ofOrthogonal (mirrorLinear m)=1 := by
  have direction := reflected_base line 1 0
  change Rotation.ofOrthogonal (mirrorLinear m)=Rotation.one
  apply Rotation.coordinate_ext
  · exact congrArg (fun v : Point => v.1) direction
  · change (reflected m (1,0)).2=0
    simpa only [Prod.snd,neg_zero] using congrArg (fun v : Point => v.2) direction

private theorem word_rotation_exponents {n : ℕ} {ms : Fin n → Mirror} {C D P Q : Fin n}
    {H K : ℝ} (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (all : ∀ i, i=C ∨ i=D ∨ i=P ∨ i=Q) (word : List (Fin n)) :
    ∃ p q : ℤ, -(word.length:ℤ)≤p ∧ p≤word.length ∧
      -(word.length:ℤ)≤q ∧ q≤word.length ∧
      Rotation.ofOrthogonal (wordLinear (word.map ms))=
        (Rotation.ofOrthogonal (mirrorLinear (ms P)))^p *
        (Rotation.ofOrthogonal (mirrorLinear (ms Q)))^q := by
  let U := Rotation.ofOrthogonal (mirrorLinear (ms P))
  let V := Rotation.ofOrthogonal (mirrorLinear (ms Q))
  change ∃ p q : ℤ, -(word.length:ℤ)≤p ∧ p≤word.length ∧
    -(word.length:ℤ)≤q ∧ q≤word.length ∧
    Rotation.ofOrthogonal (wordLinear (word.map ms))=U^p*V^q
  induction word with
  | nil =>
    refine ⟨0,0,by simp,by simp,by simp,by simp,?_⟩
    rw [zpow_zero,zpow_zero,one_mul]
    rfl
  | cons i word ih =>
    obtain ⟨p,q,pLower,pUpper,qLower,qUpper,representation⟩ := ih
    have next : Rotation.ofOrthogonal (wordLinear ((i::word).map ms))=
        Rotation.ofOrthogonal (mirrorLinear (ms i))*(U^(-p)*V^(-q)) := by
      rw [List.map_cons,wordLinear,cons_rotation,representation,mul_inv_rev,zpow_neg,zpow_neg]
      rw [mul_comm (V^q)⁻¹ (U^p)⁻¹]
    rcases all i with rfl | rfl | rfl | rfl
    · rw [horizontal_rotation nearLine,one_mul] at next
      exact ⟨-p,-q,by simp; omega,by simp; omega,by simp; omega,by simp; omega,next⟩
    · rw [horizontal_rotation farLine,one_mul] at next
      exact ⟨-p,-q,by simp; omega,by simp; omega,by simp; omega,by simp; omega,next⟩
    · refine ⟨1-p,-q,by simp; omega,by simp; omega,by simp; omega,by simp; omega,?_⟩
      rw [next,show 1-p=1+(-p) by omega,zpow_add,zpow_one,mul_assoc]
    · refine ⟨-p,1-q,by simp; omega,by simp; omega,by simp; omega,by simp; omega,?_⟩
      rw [next,show 1-q=1+(-q) by omega,zpow_add,zpow_one,←mul_assoc,←mul_assoc,
        mul_comm (V : Rotation) (U^(-p))]

private theorem factor_orthogonal (A : Orthogonal) (w : Point) :
    (Rotation.ofOrthogonal A).apply (w.1,A.sign*w.2)=A.apply w := by
  apply Prod.ext <;> dsimp [Rotation.apply,Rotation.ofOrthogonal,Orthogonal.apply] <;> ring

private theorem recover_unfolded_direction {A : Orthogonal} {v w : Point}
    (unfolded : A.apply w=v) : w=
      (((Rotation.ofOrthogonal A)⁻¹.apply v).1,A.sign*((Rotation.ofOrthogonal A)⁻¹.apply v).2) := by
  have factored := (factor_orthogonal A w).trans unfolded
  have eq := Rotation.recover (Rotation.ofOrthogonal A) (w.1,A.sign*w.2)
  rw [factored] at eq
  apply Prod.ext
  · exact (congrArg (fun a : Point => a.1) eq).symm
  · have second := congrArg (fun a : Point => a.2) eq
    dsimp only at second
    rw [second,←mul_assoc,A.handed,one_mul]

private def exponentRange (B : ℕ) : List ℤ :=
  (List.range (2*B+1)).map (fun k : ℕ => (k:ℤ)-(B:ℤ))

private theorem mem_exponentRange {B : ℕ} {p : ℤ} (lo : -(B:ℤ)≤p) (hi : p≤B) :
    p∈exponentRange B := by
  let k := (p+B).toNat
  have shifted : (k:ℤ)=p+B := Int.toNat_of_nonneg (by omega)
  have small : k<2*B+1 := by omega
  unfold exponentRange
  refine (List.mem_map (f := fun k : ℕ => (k:ℤ)-(B:ℤ))).mpr ⟨k,List.mem_range.mpr small,?_⟩
  rw [shifted,add_sub_cancel_right]

private theorem length_const_flatMap {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (constant : ∀ x, (f x).length=k) : (l.flatMap f).length=l.length*k := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,constant,ih,Nat.add_mul,Nat.add_comm]

private noncomputable def directionFrames (U V : Rotation) (B : ℕ) : List (Rotation × ℝ) :=
  (exponentRange B).flatMap (fun p =>
    (exponentRange B).flatMap (fun q => [(U^p*V^q,1),(U^p*V^q,-1)]))

private theorem length_directionFrames (U V : Rotation) (B : ℕ) :
    (directionFrames U V B).length=2*(2*B+1)^2 := by
  have exponents : (exponentRange B).length=2*B+1 := by simp [exponentRange]
  unfold directionFrames
  rw [length_const_flatMap _ _ ((2*B+1)*2),exponents]
  · ring
  · intro p
    rw [length_const_flatMap _ _ 2,exponents]
    intro q
    rfl

private theorem unfolding_frame_mem {n : ℕ} {ms : Fin n → Mirror} {C D P Q : Fin n} {H K : ℝ}
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (all : ∀ i, i=C ∨ i=D ∨ i=P ∨ i=Q) {B : ℕ} {word : List (Fin n)} (depth : word.length≤B) :
    (Rotation.ofOrthogonal (wordLinear (word.map ms)),(wordLinear (word.map ms)).sign)∈
      directionFrames (Rotation.ofOrthogonal (mirrorLinear (ms P)))
        (Rotation.ofOrthogonal (mirrorLinear (ms Q))) B := by
  obtain ⟨p,q,pLower,pUpper,qLower,qUpper,representation⟩ :=
    word_rotation_exponents nearLine farLine all word
  have first := mem_exponentRange (B := B) (by omega : -(B:ℤ)≤p) (by omega)
  have second := mem_exponentRange (B := B) (by omega : -(B:ℤ)≤q) (by omega)
  have handed := (wordLinear (word.map ms)).handed
  refine List.mem_flatMap.mpr ⟨p,first,List.mem_flatMap.mpr ⟨q,second,?_⟩⟩
  rcases mul_self_eq_one_iff.mp handed with pos | neg
  · rw [pos,representation]
    exact List.mem_cons_self
  · rw [neg,representation]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- For two horizontal and two tilted supports, all velocities
attainable in at most B reflections from a fixed launch velocity
lie in a list with at most 2(2B+1)^2 entries. -/
theorem quadratic_direction_list {n : ℕ} {ms : Fin n → Mirror} {C D P Q : Fin n} {H K : ℝ}
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (all : ∀ i, i=C ∨ i=D ∨ i=P ∨ i=Q) (v : Point) (B : ℕ) :
    ∃ directions : List Point, directions.length=2*(2*B+1)^2 ∧
      ∀ {o : Point} {w : Ray} {word : List (Fin n)}, word.length≤B →
      ClosedFollows ms word ⟨o,v⟩ w → w.direction∈directions := by
  let U := Rotation.ofOrthogonal (mirrorLinear (ms P))
  let V := Rotation.ofOrthogonal (mirrorLinear (ms Q))
  let restore (frame : Rotation × ℝ) : Point :=
    let w := frame.1⁻¹.apply v
    (w.1,frame.2*w.2)
  refine ⟨(directionFrames U V B).map restore,by simp [length_directionFrames],?_⟩
  intro o w word depth path
  exact List.mem_map.mpr ⟨_,unfolding_frame_mem nearLine farLine all depth,
    (recover_unfolded_direction (closed_unfolded path).1).symm⟩

/-- All launch slopes that can become parallel to any mirror
within the first B reflections are covered by a list of quadratic
length. The list is independent of the source position. -/
theorem quadratic_parallel_slope_list {n : ℕ} {ms : Fin n → Mirror} {C D P Q : Fin n} {H K : ℝ}
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (all : ∀ i, i=C ∨ i=D ∨ i=P ∨ i=Q) (B : ℕ) :
    ∃ cuts : List ℝ, cuts.length=2*n*(2*B+1)^2 ∧
      ∀ {o : Point} {u : ℝ} {w : Ray} {word : List (Fin n)}, word.length≤B →
      ClosedFollows ms word ⟨o,(1,u)⟩ w → ∀ i, (ms i).sideRate w.direction=0 → u∈cuts := by
  let U := Rotation.ofOrthogonal (mirrorLinear (ms P))
  let V := Rotation.ofOrthogonal (mirrorLinear (ms Q))
  let slope (m : Mirror) (chart : Rotation × ℝ) : ℝ :=
    let v := chart.1.apply (m.tangent.1,chart.2*m.tangent.2)
    v.2/v.1
  let cuts := (List.finRange n).flatMap (fun i => (directionFrames U V B).map (slope (ms i)))
  refine ⟨cuts,?_,?_⟩
  · dsimp only [cuts]
    rw [length_const_flatMap _ _ (2*(2*B+1)^2),List.length_finRange]
    · ring
    · intro i
      rw [List.length_map,length_directionFrames]
  intro o u w word depth path i parallel
  let A := wordLinear (word.map ms)
  let F := frame (word.map ms)
  let a := F.vector (ms i).tangent
  have launch : F.vector w.direction=(1,u) := (frame_vector _ _).trans (closed_unfolded path).1
  have zero : w.direction.1*(ms i).tangent.2-w.direction.2*(ms i).tangent.1=0 := parallel
  have equation : a.2-u*a.1=0 := by
    have det := MirrorFrame.vector_det F w.direction (ms i).tangent
    rw [launch,zero,mul_zero] at det
    simpa only [one_mul,Prod.fst,Prod.snd] using det
  have tangent : (ms i).tangent≠(0,0) := by
    intro still
    exact (ms i).nondegenerate (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst still)).symm
      (sub_eq_zero.mp (congrArg Prod.snd still)).symm)
  have horizontal : a.1≠0 := by
    intro xZero
    have yZero : a.2=0 := by rw [xZero,mul_zero,sub_zero] at equation; exact equation
    exact ((MirrorFrame.vector_ne_zero_iff F _).mpr tangent) (Prod.ext xZero yZero)
  have slopeOf : u=a.2/a.1 := (eq_div_iff horizontal).mpr (by linarith only [equation])
  refine List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr
    ⟨(Rotation.ofOrthogonal A,A.sign),unfolding_frame_mem nearLine farLine all depth,?_⟩⟩
  have vector : (Rotation.ofOrthogonal A).apply ((ms i).tangent.1,A.sign*(ms i).tangent.2)=a :=
    (factor_orthogonal A _).trans (frame_vector _ _).symm
  change ((Rotation.ofOrthogonal A).apply ((ms i).tangent.1,A.sign*(ms i).tangent.2)).2 /
    ((Rotation.ofOrthogonal A).apply ((ms i).tangent.1,A.sign*(ms i).tangent.2)).1=u
  rw [vector,←slopeOf]

private theorem rotation_reduce_modulo (R : Rotation) {N : ℕ} (period : R^(N:ℤ)=1) (p : ℤ) :
    R^p=R^(p%(N:ℤ)) := by
  calc
    R^p = R^(p%(N:ℤ)+(N:ℤ)*(p/(N:ℤ))) := congrArg (fun k : ℤ => R^k) (Int.emod_add_mul_ediv p (N:ℤ)).symm
    _ = R^(p%(N:ℤ)) := by rw [zpow_add,zpow_mul,period,one_zpow,mul_one]

private theorem modulo_has_index {N : ℕ} (positive : 0<N) (p : ℤ) :
    ∃ k∈List.range N, (k:ℤ)=p%(N:ℤ) := by
  have nPos : (0:ℤ)<N := by exact_mod_cast positive
  have nonneg := Int.emod_nonneg p nPos.ne'
  have upper := Int.emod_lt_of_pos p nPos
  let k := (p%(N:ℤ)).toNat
  have eq : (k:ℤ)=p%(N:ℤ) := Int.toNat_of_nonneg nonneg
  exact ⟨k,List.mem_range.mpr (by omega),eq⟩

/-- Finite orders of the two tilt rotations give one velocity
list of length 2MN, independent of reflection depth. -/
theorem finite_order_direction_list {n : ℕ} {ms : Fin n → Mirror} {C D P Q : Fin n} {H K : ℝ}
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (all : ∀ i, i=C ∨ i=D ∨ i=P ∨ i=Q) (v : Point)
    {M N : ℕ} (mPos : 0<M) (nPos : 0<N)
    (pPeriod : (Rotation.ofOrthogonal (mirrorLinear (ms P)))^(M:ℤ)=1)
    (qPeriod : (Rotation.ofOrthogonal (mirrorLinear (ms Q)))^(N:ℤ)=1) :
    ∃ directions : List Point, directions.length=2*M*N ∧
      ∀ {o : Point} {w : Ray} {word : List (Fin n)}, ClosedFollows ms word ⟨o,v⟩ w →
      w.direction∈directions := by
  let U := Rotation.ofOrthogonal (mirrorLinear (ms P))
  let V := Rotation.ofOrthogonal (mirrorLinear (ms Q))
  let finiteDirections := (List.range M).flatMap (fun p : ℕ =>
    (List.range N).flatMap (fun q : ℕ =>
      let w := ((U^(p:ℤ)*V^(q:ℤ))⁻¹ : Rotation).apply v
      [w,(w.1,-w.2)]))
  refine ⟨finiteDirections,?_,?_⟩
  · dsimp only [finiteDirections]
    rw [length_const_flatMap _ _ (N*2),List.length_range]
    · ring
    · intro p
      rw [length_const_flatMap _ _ 2,List.length_range]
      intro q
      rfl
  intro o w word path
  obtain ⟨p,q,_,_,_,_,representation⟩ := word_rotation_exponents nearLine farLine all word
  obtain ⟨i,iMem,iEq⟩ := modulo_has_index mPos p
  obtain ⟨j,jMem,jEq⟩ := modulo_has_index nPos q
  have pEq : U^p=U^(i:ℤ) := (rotation_reduce_modulo U pPeriod p).trans (congrArg (fun k : ℤ => U^k) iEq.symm)
  have qEq : V^q=V^(j:ℤ) := (rotation_reduce_modulo V qPeriod q).trans (congrArg (fun k : ℤ => V^k) jEq.symm)
  change Rotation.ofOrthogonal (wordLinear (word.map ms))=U^p*V^q at representation
  have unfolded := recover_unfolded_direction (closed_unfolded path).1
  rw [representation,pEq,qEq] at unfolded
  refine List.mem_flatMap.mpr ⟨i,iMem,List.mem_flatMap.mpr ⟨j,jMem,?_⟩⟩
  rcases mul_self_eq_one_iff.mp (wordLinear (word.map ms)).handed with positive | negative
  · rw [positive,one_mul,Prod.eta] at unfolded
    exact List.mem_cons.mpr (.inl unfolded)
  · rw [negative,neg_one_mul] at unfolded
    exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr unfolded))

theorem some_list_value_recurs {α : Type*} (values : List α) (state : ℕ → α)
    (included : ∀ k, state k∈values) : ∃ a, ∀ N, ∃ k≥N, state k=a := by
  induction values generalizing state with
  | nil => exact (List.not_mem_nil (included 0)).elim
  | cons first rest ih =>
    by_cases recurs : ∀ N, ∃ k≥N, state k=first
    · exact ⟨first,recurs⟩
    push Not at recurs
    obtain ⟨threshold,never⟩ := recurs
    let shifted k := state (threshold+k)
    have inRest (k : ℕ) : shifted k∈rest :=
      (List.mem_cons.mp (included (threshold+k))).resolve_left (never _ (by omega))
    obtain ⟨a,existsLate⟩ := ih shifted inRest
    refine ⟨a,fun N => ?_⟩
    obtain ⟨k,late,eq⟩ := existsLate N
    exact ⟨threshold+k,by omega,eq⟩

/-- A finite-order angular orbit forces arbitrarily late visits
to a common mirror, outgoing velocity and reflection parity. -/
theorem finite_order_trajectory_has_recurrent_direction {n : ℕ} {ms : Fin n → Mirror}
    {C D P Q : Fin n} {H K : ℝ} (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (all : ∀ i, i=C ∨ i=D ∨ i=P ∨ i=Q)
    {M N : ℕ} (mPos : 0<M) (nPos : 0<N)
    (pPeriod : (Rotation.ofOrthogonal (mirrorLinear (ms P)))^(M:ℤ)=1)
    (qPeriod : (Rotation.ofOrthogonal (mirrorLinear (ms Q)))^(N:ℤ)=1)
    {o v : Point} (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (initial : r 0=⟨o,v⟩)
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) :
    ∃ (target : Fin n) (outgoing : Point) (parity : ℕ), ∀ depth, ∃ k≥depth,
      i k=target ∧ (r (k+1)).direction=outgoing ∧ k%2=parity := by
  obtain ⟨dirs,_,covered⟩ := finite_order_direction_list nearLine farLine all v mPos nPos pPeriod qPeriod
  let state (k : ℕ) := (i k,(r (k+1)).direction,k%2)
  let allStates := (List.finRange n).flatMap (fun j => dirs.flatMap (fun d => [(j,d,0),(j,d,1)]))
  have appears (k : ℕ) : state k∈allStates := by
    have path := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps 0 (k+1)
    rw [initial,Nat.zero_add] at path
    have velocity := covered path
    refine List.mem_flatMap.mpr ⟨i k,by simp,List.mem_flatMap.mpr ⟨_,velocity,?_⟩⟩
    have bounded : k%2<2 := Nat.mod_lt _ (by decide)
    have evenOrOdd : k%2=0 ∨ k%2=1 := by omega
    dsimp only [state]
    rcases evenOrOdd with even | odd
    · rw [even]
      exact List.mem_cons_self
    · rw [odd]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨⟨target,outgoing,parity⟩,recurs⟩ := some_list_value_recurs allStates state appears
  refine ⟨target,outgoing,parity,fun depth => ?_⟩
  obtain ⟨k,late,eq⟩ := recurs depth
  exact ⟨k,late,congrArg Prod.fst eq,congrArg (fun s => s.2.1) eq,congrArg (fun s => s.2.2) eq⟩

#print axioms some_list_value_recurs
#print axioms finite_order_trajectory_has_recurrent_direction
#print axioms finite_order_direction_list
#print axioms quadratic_parallel_slope_list
#print axioms quadratic_direction_list

end OMA.S_mo_286155.ObtuseDirectionCount
