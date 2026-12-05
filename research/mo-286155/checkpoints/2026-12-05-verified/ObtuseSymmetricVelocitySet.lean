import ObtuseAlternatingCapDrift

namespace OMA.S_mo_286155.ObtuseSymmetricVelocitySet

open Function TrapezoidBase ObtuseWedgePhase MirrorTipConventions
open ObtuseSignedCapRecurrence ObtuseCapRotationBound ObtuseAlternatingCapDrift
open ObtusePhysicalCapSwitch ObtuseClosedCapTransport

/-- Two inverse steps have a finite set of reachable states when
both one-way runs leave the allowed region. Only steps whose result
stays in the region are considered. -/
theorem finite_inverse_walk_envelope {X : Type*} (f g : X → X)
    (gf : LeftInverse g f) (fg : LeftInverse f g)
    (allowed : X → Prop) (start : X) (valid : allowed start)
    (forwardStops : ∃ k, ¬allowed (f^[k] start))
    (backwardStops : ∃ k, ¬allowed (g^[k] start)) :
    ∃ states : List X, start∈states ∧
      ∀ x∈states, (allowed (f x) → f x∈states) ∧ (allowed (g x) → g x∈states) := by
  classical
  let F := Nat.find forwardStops
  let G := Nat.find backwardStops
  let row := fun h : X → X => fun N : ℕ => (List.range N).map (fun k => h^[k] start)
  have stopsF : ¬allowed (f^[F] start) := Nat.find_spec forwardStops
  have stopsG : ¬allowed (g^[G] start) := Nat.find_spec backwardStops
  have indexZero (h : X → X) (N : ℕ) (stop : ¬allowed (h^[N] start)) : 0<N := by
    by_contra! zero
    have eq : N=0 := Nat.eq_zero_of_le_zero zero
    subst N
    exact stop valid
  have firstF := indexZero f F stopsF
  have firstG := indexZero g G stopsG
  have startIn (h : X → X) (N : ℕ) (positive : 0<N) : start∈row h N :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr positive,rfl⟩
  have stepWithin (h : X → X) (N : ℕ) (stop : ¬allowed (h^[N] start))
      {x : X} (member : x∈row h N) (next : allowed (h x)) : h x∈row h N := by
    obtain ⟨k,within,rfl⟩ := List.mem_map.mp member
    have before := List.mem_range.mp within
    have advance : k+1<N := by
      by_contra! after
      have eq : k.succ=N := by omega
      rw [←iterate_succ_apply' h k start,eq] at next
      exact stop next
    exact List.mem_map.mpr ⟨k+1,List.mem_range.mpr advance,iterate_succ_apply' h k start⟩
  have stepAcross (h j : X → X) (inv : LeftInverse h j)
      (N M : ℕ) (stop : ¬allowed (h^[N] start)) (positive : 0<N)
      {x : X} (member : x∈row j M) (next : allowed (h x)) : h x∈row h N ++ row j M := by
    obtain ⟨k,within,rfl⟩ := List.mem_map.mp member
    rcases k with _ | k
    · exact List.mem_append.mpr (Or.inl (stepWithin h N stop (startIn h N positive) next))
    · apply List.mem_append.mpr
      right
      have earlier := (Nat.lt_succ_self k).trans (List.mem_range.mp within)
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr earlier,
        by rw [iterate_succ_apply',inv]⟩
  refine ⟨row f F ++ row g G,List.mem_append.mpr (.inl (startIn f F firstF)),?_⟩
  intro x member
  rcases List.mem_append.mp member with forwards | backwards
  · refine ⟨fun next => List.mem_append.mpr (.inl (stepWithin f F stopsF forwards next)),?_⟩
    intro next
    rcases List.mem_append.mp (stepAcross g f gf G F stopsG firstG forwards next) with fromG | fromF
    · exact List.mem_append.mpr (.inr fromG)
    · exact List.mem_append.mpr (.inl fromF)
  · exact ⟨stepAcross f g fg F G stopsF firstF backwards,
      fun next => List.mem_append.mpr (.inr (stepWithin g G stopsG backwards next))⟩

/-- Velocity update for one tilted reflection followed by one
horizontal reflection. -/
noncomputable def tiltReturnVelocity (p : ℝ) (v : Point) : Point :=
  AcuteCapRates.turn p v.1 (-v.2)

private theorem symmetric_velocity_inverse (p : ℝ) :
    LeftInverse (tiltReturnVelocity (-p)) (tiltReturnVelocity p) := by
  intro v
  exact opposite_tilts_restore_velocity p 0 0 ⟨0,v⟩

private theorem symmetric_velocity_inverse' (p : ℝ) :
    LeftInverse (tiltReturnVelocity p) (tiltReturnVelocity (-p)) := by
  have inv := symmetric_velocity_inverse (-p)
  simpa only [neg_neg] using inv

private theorem pure_return_velocity (p H : ℝ) (k : ℕ) (s : CapState) :
    (leftReturns p H k s).velocity=(tiltReturnVelocity p)^[k] s.velocity := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [left_returns_succ,iterate_succ_apply',←ih]
    rfl

private theorem pure_return_speed_fails (p : ℝ) (v : Point) :
    ∃ k, ¬0<((tiltReturnVelocity p)^[k] v).2 := by
  have finite := no_infinite_single_tilt_returns p 0 ⟨0,v⟩
  by_contra! always
  apply finite
  intro k
  rw [pure_return_velocity]
  exact always k

/-- Even an arbitrary choice of the two symmetric tilts stays in a
finite set of directions while every return departs downward. -/
theorem finite_symmetric_return_velocities (p : ℝ) (v : Point) (down : 0<v.2) :
    ∃ states : List Point, v∈states ∧ ∀ x∈states,
      (0<(tiltReturnVelocity p x).2 → tiltReturnVelocity p x∈states) ∧
      (0<(tiltReturnVelocity (-p) x).2 → tiltReturnVelocity (-p) x∈states) :=
  finite_inverse_walk_envelope _ _ (symmetric_velocity_inverse p) (symmetric_velocity_inverse' p)
    (fun x => 0<x.2) v down (pure_return_speed_fails p v) (pure_return_speed_fails (-p) v)

theorem velocity_of_physical_return {n : ℕ} {ms : Fin n → Mirror} {P C : Fin n}
    {p H : ℝ} {a b : CapState}
    (sideLine : side (ms P) p 0) (cap : base (ms C) H) (down : 0<a.velocity.2)
    (word : ClosedFollows ms [P,C] (a.ray H) (b.ray H)) :
    b.velocity=tiltReturnVelocity p a.velocity ∧ 0<b.velocity.2 := by
  obtain ⟨same,up⟩ := follows_left_far_pair_state sideLine cap down word
  have horiz := congrArg (fun r : Ray => r.direction.1) same
  have vert := congrArg (fun r : Ray => -r.direction.2) same
  change -(-b.velocity.2)= -(-(a.reflect p H).velocity.2) at vert
  simp only [neg_neg] at vert
  exact ⟨Prod.ext horiz vert,vert.symm ▸ up⟩

/-- For a physical ray repeatedly returning to the same horizontal
mirror through either symmetric tilt, all departures belong to one
finite set of directions. -/
theorem symmetric_physical_return_velocities_finite {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {p H : ℝ}
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (start : 0<(s 0).velocity.2)
    (words : ∀ k, ClosedFollows ms [P,C] ((s k).ray H) ((s (k+1)).ray H) ∨
      ClosedFollows ms [Q,C] ((s k).ray H) ((s (k+1)).ray H)) :
    ∃ states : List Point, ∀ k, (s k).velocity∈states := by
  obtain ⟨states,member,closed⟩ := finite_symmetric_return_velocities p (s 0).velocity start
  refine ⟨states,fun k => ?_⟩
  have reach (k : ℕ) : (s k).velocity∈states ∧ 0<(s k).velocity.2 := by
    induction k with
    | zero => exact ⟨member,start⟩
    | succ k ih =>
      rcases words k with path | path
      · obtain ⟨update,down⟩ := velocity_of_physical_return left cap ih.2 path
        exact ⟨update.symm ▸ (closed _ ih.1).1 (update ▸ down),down⟩
      · obtain ⟨update,down⟩ := velocity_of_physical_return right cap ih.2 path
        exact ⟨update.symm ▸ (closed _ ih.1).2 (update ▸ down),down⟩
  exact (reach k).1

/-- If the first right turn and the second consecutive left turn
both leave the allowed downward directions, every surviving path on
this cap must alternate. The end states of each pair are the same. -/
theorem symmetric_two_velocity_return_is_normal {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {p H : ℝ} (tilted : p≠0) (height : 0<H)
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (start : 0<(s 0).velocity.2)
    (rightBlocked : (tiltReturnVelocity (-p) (s 0).velocity).2≤0)
    (secondLeftBlocked : (tiltReturnVelocity p (tiltReturnVelocity p (s 0).velocity)).2≤0)
    (words : ∀ k, ClosedFollows ms [P,C] ((s k).ray H) ((s (k+1)).ray H) ∨
      ClosedFollows ms [Q,C] ((s k).ray H) ((s (k+1)).ray H))
    (contacts : ∀ k, ((s k).ray H).origin∈(ms C).closedSegment) :
    (s 0).velocity.2=p*(s 0).velocity.1 ∧ ∀ k, s (2*k)=s 0 := by
  have pair (k : ℕ) (even : (s (2*k)).velocity=(s 0).velocity) :
      ClosedFollows ms [P,C,Q,C] ((s (2*k)).ray H) ((s (2*(k+1))).ray H) ∧
      (s (2*(k+1))).velocity=(s 0).velocity := by
    have evenDown : 0<(s (2*k)).velocity.2 := even.symm ▸ start
    have first : ClosedFollows ms [P,C] ((s (2*k)).ray H) ((s (2*k+1)).ray H) := by
      rcases words (2*k) with onLeft | onRight
      · exact onLeft
      · obtain ⟨update,down⟩ := velocity_of_physical_return right cap evenDown onRight
        rw [update,even] at down
        exact (not_lt_of_ge rightBlocked down).elim
    obtain ⟨odd,oddDown⟩ := velocity_of_physical_return left cap evenDown first
    have second : ClosedFollows ms [Q,C] ((s (2*k+1)).ray H) ((s (2*k+1+1)).ray H) := by
      rcases words (2*k+1) with onLeft | onRight
      · obtain ⟨update,down⟩ := velocity_of_physical_return left cap oddDown onLeft
        rw [update,odd,even] at down
        exact (not_lt_of_ge secondLeftBlocked down).elim
      · exact onRight
    obtain ⟨update,_⟩ := velocity_of_physical_return right cap oddDown second
    have index : 2*(k+1)=2*k+1+1 := by omega
    rw [index]
    refine ⟨append_itinerary first second,?_⟩
    rw [update,odd,symmetric_velocity_inverse,even]
  have even (k : ℕ) : (s (2*k)).velocity=(s 0).velocity := by
    induction k with
    | zero => rfl
    | succ k ih => exact (pair k ih).2
  have allPairs (k : ℕ) :
      ClosedFollows ms [P,C,Q,C] ((s (2*k)).ray H) ((s (2*(k+1))).ray H) :=
    (pair k (even k)).1
  exact infinite_symmetric_cap_words_are_normal tilted height left right cap
    (fun k => s (2*k)) start allPairs (fun k => contacts (2*k))

/-- For symmetric slopes of magnitude 3/2, this interval of launches
after the five-reflection prefix cannot keep returning through either
tilt to the same lower mirror unless the launch is the normal one. -/
theorem symmetric_sample_tilts_leave_lower_cap_pattern {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {source : Point} {H α : ℝ}
    (height : 0<H) (angleLo : (1/2:ℝ)≤α) (angleHi : α≤9/10) (offNormal : α≠2/3)
    (left : side (ms P) (-3/2) 0) (right : side (ms Q) (3/2) 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (initial : s 0=secondTripState source (-3/2) (-(-3/2)) H α)
    (contacts : ∀ k, ((s k).ray H).origin∈(ms C).closedSegment) :
    ¬ ∀ k, ClosedFollows ms [P,C] ((s k).ray H) ((s (k+1)).ray H) ∨
      ClosedFollows ms [Q,C] ((s k).ray H) ((s (k+1)).ray H) := by
  intro words
  have velocity : (s 0).velocity=(-α,1) := by
    rw [initial]
    exact symmetric_second_trip_velocity source (-3/2) H α
  have down : 0<(s 0).velocity.2 := by rw [velocity]; norm_num
  have rightBlocked : (tiltReturnVelocity (-(-3/2)) (s 0).velocity).2≤0 := by
    rw [velocity]
    norm_num [tiltReturnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
    linarith only [angleLo]
  have secondLeftBlocked :
      (tiltReturnVelocity (-3/2) (tiltReturnVelocity (-3/2) (s 0).velocity)).2≤0 := by
    rw [velocity]
    norm_num [tiltReturnVelocity,AcuteCapRates.turn,AcuteCapRates.kick]
    linarith only [angleHi]
  have opposite : side (ms Q) (-(-3/2)) 0 := by rw [show (-(-3/2):ℝ)=3/2 by norm_num]; exact right
  have normal := (symmetric_two_velocity_return_is_normal (by norm_num) height
    left opposite cap s down rightBlocked secondLeftBlocked words contacts).1
  rw [velocity] at normal
  exact offNormal (by linarith only [normal])

theorem physical_return_gap_update {n : ℕ} {ms : Fin n → Mirror} {P C : Fin n}
    {p H : ℝ} {a b : CapState}
    (sideLine : side (ms P) p 0) (cap : base (ms C) H) (down : 0<a.velocity.2)
    (word : ClosedFollows ms [P,C] (a.ray H) (b.ray H)) :
    b.gap=a.gap+2*H*b.velocity.1 ∧ 0<b.velocity.2 := by
  obtain ⟨same,up⟩ := follows_left_far_pair_state sideLine cap down word
  have horiz := congrArg (fun r : Ray => r.direction.1) same
  have vert := congrArg (fun r : Ray => -r.direction.2) same
  change -(-b.velocity.2)= -(-(a.reflect p H).velocity.2) at vert
  simp only [neg_neg] at vert
  have moving : 0<b.velocity.2 := vert.symm ▸ up
  have gap : b.gap=(a.reflect p H).gap := by
    rw [←cap_state_moment b H moving.ne',←cap_state_moment (a.reflect p H) H up.ne',same]
  rw [gap]
  change a.gap+2*H*(a.reflect p H).velocity.1=a.gap+2*H*b.velocity.1 ∧ _
  exact ⟨congrArg (fun x : ℝ => a.gap+2*H*x) horiz.symm,moving⟩

/-- In the signed gap coordinate the symmetric return sequence uses
a finite list of translation lengths. -/
theorem symmetric_physical_return_translations_finite {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {p H : ℝ}
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (start : 0<(s 0).velocity.2)
    (words : ∀ k, ClosedFollows ms [P,C] ((s k).ray H) ((s (k+1)).ray H) ∨
      ClosedFollows ms [Q,C] ((s k).ray H) ((s (k+1)).ray H)) :
    ∃ velocities : List Point, (∀ k, (s k).velocity∈velocities) ∧
      ∀ k, (s (k+1)).gap-(s k).gap∈velocities.map (fun v => 2*H*v.1) := by
  obtain ⟨velocities,includes⟩ := symmetric_physical_return_velocities_finite left right cap s start words
  have update (k : ℕ) (down : 0<(s k).velocity.2) :
      (s (k+1)).gap=(s k).gap+2*H*(s (k+1)).velocity.1 ∧ 0<(s (k+1)).velocity.2 := by
    rcases words k with path | path
    · exact physical_return_gap_update left cap down path
    · exact physical_return_gap_update right cap down path
  have moving (k : ℕ) : 0<(s k).velocity.2 := by
    induction k with
    | zero => exact start
    | succ k ih => exact (update k ih).2
  refine ⟨velocities,includes,fun k => ?_⟩
  have gap := (update k (moving k)).1
  exact List.mem_map.mpr ⟨(s (k+1)).velocity,includes (k+1),by linarith only [gap]⟩

/-- A bounded sequence whose displacements lie in a common real
lattice takes only finitely many distinct values. -/
theorem bounded_lattice_values_finite (x : ℕ → ℝ) {unit width : ℝ}
    (positive : 0<unit) (bounded : ∀ k, |x k-x 0|≤width)
    (lattice : ∀ k, ∃ z : ℤ, x k-x 0=(z:ℝ)*unit) :
    ∃ values : List ℝ, ∀ k, x k∈values := by
  obtain ⟨N,large⟩ := exists_nat_gt (width/unit)
  let values := (List.range (2*N+1)).map (fun i : ℕ => x 0+((i:ℝ)-(N:ℝ))*unit)
  refine ⟨values,fun k => ?_⟩
  obtain ⟨z,gap⟩ := lattice k
  have size := bounded k
  rw [gap,abs_mul,abs_of_pos positive] at size
  have compare : |(z:ℝ)|<(N:ℝ) :=
    ((le_div_iff₀ positive).mpr size).trans_lt large
  have ⟨lo,hi⟩ := abs_lt.mp compare
  have loInt : -(N:ℤ)≤z := by exact_mod_cast lo.le
  have hiInt : z≤(N:ℤ) := by exact_mod_cast hi.le
  let i := (z+(N:ℤ)).toNat
  have indexEq : (i:ℤ)=z+(N:ℤ) := Int.toNat_of_nonneg (by omega)
  have indexBound : i<2*N+1 := by omega
  have realEq : (i:ℝ)=(z:ℝ)+(N:ℝ) := by exact_mod_cast indexEq
  refine List.mem_map.mpr ⟨i,List.mem_range.mpr indexBound,?_⟩
  rw [realEq,add_sub_cancel_right]
  linarith only [gap]

theorem sequence_in_list_repeats {X : Type*} (s : ℕ → X)
    (states : List X) (member : ∀ k, s k∈states) : ∃ i j : ℕ, i<j ∧ s i=s j := by
  by_contra repeats
  have injective : Injective s := by
    intro i j equal
    by_contra! different
    rcases lt_or_gt_of_ne different with less | more
    · exact repeats ⟨i,j,less,equal⟩
    · exact repeats ⟨j,i,more,equal.symm⟩
  let all := (List.range (states.length+1)).map s
  have nodup : all.Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp (fun different same => different (injective same)))
  have subset : all⊆states := by
    intro x inside
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp inside
    exact member k
  have length := nodup.length_le_of_subset subset
  simp [all] at length

/-- Bounded symmetric-cap returns with commensurate translation
lengths must revisit an entire ray state, including its position. -/
theorem symmetric_lattice_return_revisits_state {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {p H unit width : ℝ}
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (start : 0<(s 0).velocity.2) (positive : 0<unit)
    (bounded : ∀ k, |(s k).gap-(s 0).gap|≤width)
    (increments : ∀ k, ∃ z : ℤ, (s (k+1)).gap-(s k).gap=(z:ℝ)*unit)
    (words : ∀ k, ClosedFollows ms [P,C] ((s k).ray H) ((s (k+1)).ray H) ∨
      ClosedFollows ms [Q,C] ((s k).ray H) ((s (k+1)).ray H)) :
    ∃ i j : ℕ, i<j ∧ s i=s j := by
  have cumulative (k : ℕ) : ∃ z : ℤ, (s k).gap-(s 0).gap=(z:ℝ)*unit := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨z,earlier⟩ := ih
      obtain ⟨w,step⟩ := increments k
      refine ⟨z+w,?_⟩
      rw [Int.cast_add,add_mul]
      linarith only [earlier,step]
  obtain ⟨gaps,gapIn⟩ := bounded_lattice_values_finite (fun k => (s k).gap) positive bounded cumulative
  obtain ⟨vels,velIn⟩ := symmetric_physical_return_velocities_finite left right cap s start words
  let all := gaps.flatMap (fun gap => vels.map (fun v => (⟨gap,v⟩ : CapState)))
  apply sequence_in_list_repeats s all
  intro k
  exact List.mem_flatMap.mpr ⟨(s k).gap,gapIn k,
    List.mem_map.mpr ⟨(s k).velocity,velIn k,by cases s k; rfl⟩⟩

/-- A revisited state supplies a reflecting-tip periodic block. -/
theorem symmetric_lattice_returns_repeat {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {p H unit width : ℝ}
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (start : 0<(s 0).velocity.2) (positive : 0<unit)
    (bounded : ∀ k, |(s k).gap-(s 0).gap|≤width)
    (increments : ∀ k, ∃ z : ℤ, (s (k+1)).gap-(s k).gap=(z:ℝ)*unit)
    (words : ∀ k, ClosedFollows ms [P,C] ((s k).ray H) ((s (k+1)).ray H) ∨
      ClosedFollows ms [Q,C] ((s k).ray H) ((s (k+1)).ray H)) :
    RepeatsWithReflectingTips ms ((s 0).ray H) := by
  obtain ⟨i,j,ordered,same⟩ :=
    symmetric_lattice_return_revisits_state left right cap s start positive bounded increments words
  have chain (a k : ℕ) :
      ∃ word : List (Fin n), word.length=2*k ∧ ClosedFollows ms word ((s a).ray H) ((s (a+k)).ray H) := by
    induction k with
    | zero => exact ⟨[],rfl,.nil _⟩
    | succ k ih =>
      obtain ⟨w,count,path⟩ := ih
      have next : ∃ pair : List (Fin n), pair.length=2 ∧
          ClosedFollows ms pair ((s (a+k)).ray H) ((s (a+k+1)).ray H) := by
        rcases words (a+k) with hit | hit
        · exact ⟨[P,C],rfl,hit⟩
        · exact ⟨[Q,C],rfl,hit⟩
      obtain ⟨pair,two,tail⟩ := next
      exact ⟨w++pair,by simp [List.length_append,count,two,Nat.mul_succ],
        append_itinerary path tail⟩
  obtain ⟨head,_,prefixPath⟩ := chain 0 i
  obtain ⟨cycle,count,loop⟩ := chain i (j-i)
  rw [show i+(j-i)=j by omega,←same] at loop
  rw [Nat.zero_add] at prefixPath
  refine ⟨head,cycle,(fun _ => (s i).ray H),?_,prefixPath,fun _ => loop⟩
  rintro rfl
  simp only [List.length_nil] at count
  omega

#print axioms finite_inverse_walk_envelope
#print axioms finite_symmetric_return_velocities
#print axioms symmetric_physical_return_velocities_finite
#print axioms velocity_of_physical_return
#print axioms symmetric_two_velocity_return_is_normal
#print axioms symmetric_sample_tilts_leave_lower_cap_pattern
#print axioms symmetric_physical_return_translations_finite
#print axioms physical_return_gap_update
#print axioms bounded_lattice_values_finite
#print axioms sequence_in_list_repeats
#print axioms symmetric_lattice_return_revisits_state
#print axioms symmetric_lattice_returns_repeat

end OMA.S_mo_286155.ObtuseSymmetricVelocitySet
