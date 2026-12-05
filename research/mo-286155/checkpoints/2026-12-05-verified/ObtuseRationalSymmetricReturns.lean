import ObtuseSymmetricVelocitySet
import Mathlib.Data.Rat.Cast.CharZero

namespace OMA.S_mo_286155.ObtuseRationalSymmetricReturns

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions
open ObtuseSignedCapRecurrence ObtuseSymmetricVelocitySet ObtuseClosedCapTransport
open ObtusePhysicalCapSwitch ObtuseDirectTipAim

/-- A common positive denominator for a finite list of rational
numbers, expressed as a list of real coordinates. -/
theorem rational_list_common_denominator (values : List ℝ)
    (rational : ∀ v∈values, ∃ r : ℚ, v=(r:ℝ)) :
    ∃ D : ℕ, 0<D ∧ ∀ v∈values, ∃ j : ℤ, v=(j:ℝ)/(D:ℝ) := by
  induction values with
  | nil => exact ⟨1,by norm_num,by simp⟩
  | cons head tail ih =>
    obtain ⟨q,rfl⟩ := rational head (by simp)
    obtain ⟨d,positive,denominator⟩ := ih
      (fun v member => rational v (List.mem_cons_of_mem _ member))
    have qDen : (q.den:ℝ)≠0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have tailDen : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr positive.ne'
    refine ⟨q.den*d,Nat.mul_pos q.den_pos positive,fun v mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · refine ⟨q.num*(d:ℤ),?_⟩
      rw [Rat.cast_def,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
      field_simp [qDen,tailDen]
    · obtain ⟨j,rfl⟩ := denominator v rest
      refine ⟨j*(q.den:ℤ),?_⟩
      rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
      field_simp [qDen,tailDen]

theorem scaled_rational_velocity_step (p u d : ℚ) (scale : ℝ) :
    ∃ x y : ℚ, tiltReturnVelocity (p:ℝ) (scale*(u:ℝ),scale*(d:ℝ))=
      (scale*(x:ℝ),scale*(y:ℝ)) := by
  let kick : ℚ := 2*(p*(-d)-u)/(1+p*p)
  refine ⟨u+kick,-d-p*kick,?_⟩
  have denom := AcuteCapRates.denom_pos (p:ℝ)
  apply Prod.ext <;>
    (dsimp [tiltReturnVelocity,AcuteCapRates.turn,AcuteCapRates.kick,kick]
     push_cast [Rat.cast_div]
     field_simp [denom.ne'])

private theorem scaled_rational_velocities {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p : ℚ} {H scale : ℝ} (left : side (ms P) (p:ℝ) 0)
    (right : side (ms Q) (-(p:ℝ)) 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (down : 0<(s 0).velocity.2)
    (start : ∃ x y : ℚ, (s 0).velocity=(scale*(x:ℝ),scale*(y:ℝ)))
    (words : ∀ k, ClosedFollows ms [P,C] ((s k).ray H) ((s (k+1)).ray H) ∨
      ClosedFollows ms [Q,C] ((s k).ray H) ((s (k+1)).ray H)) :
    ∀ k, (∃ x y : ℚ, (s k).velocity=(scale*(x:ℝ),scale*(y:ℝ))) ∧ 0<(s k).velocity.2 := by
  intro k
  induction k with
  | zero => exact ⟨start,down⟩
  | succ k ih =>
    obtain ⟨⟨u,d,entry⟩,moving⟩ := ih
    rcases words k with path | path
    · obtain ⟨state,rises⟩ := velocity_of_physical_return left cap moving path
      refine ⟨?_,rises⟩
      rw [state,entry]
      exact scaled_rational_velocity_step p u d scale
    · obtain ⟨state,rises⟩ := velocity_of_physical_return right cap moving path
      refine ⟨?_,rises⟩
      rw [state,entry,←Rat.cast_neg]
      exact scaled_rational_velocity_step (-p) u d scale

private theorem list_absolute_bound (xs : List ℝ) :
    ∃ B≥0, ∀ v∈xs, |v|≤B := by
  induction xs with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons v tail ih =>
    obtain ⟨B,pos,bound⟩ := ih
    refine ⟨max |v| B,pos.trans (le_max_right _ _),fun x member => ?_⟩
    rcases List.mem_cons.mp member with rfl | inside
    · exact le_max_left _ _
    · exact (bound x inside).trans (le_max_right _ _)

/-- At a horizontal contact the signed gap is bounded by the
mirror span and the finite set of possible velocities. -/
theorem finite_cap_velocities_bound_absolute_gap {m : Mirror} {H : ℝ}
    (cap : base m H) (velocities : List Point) :
    ∃ B : ℝ, ∀ s : CapState, s.velocity∈velocities → s.velocity.2≠0 →
      (s.ray H).origin∈m.closedSegment → |s.gap|≤B := by
  obtain ⟨U,_uPos,uBound⟩ := list_absolute_bound (velocities.map Prod.fst)
  obtain ⟨D,_dPos,dBound⟩ := list_absolute_bound (velocities.map Prod.snd)
  let lo := min m.startPoint.1 m.endPoint.1
  let hi := max m.startPoint.1 m.endPoint.1
  let X := |lo|+|hi|
  let bound := X*D+|H| * U
  refine ⟨bound,fun s member moving contact => ?_⟩
  have gapBound : |s.gap|≤bound := by
    let r := s.ray H
    have ⟨lower,upper⟩ := (ObtuseCornerReduction.horizontal_closed cap r.origin.1).mp contact
    have xBound : |r.origin.1|≤X := by
      apply abs_le.mpr
      exact ⟨by dsimp [X]; linarith only [lower,neg_abs_le lo,abs_nonneg hi],
        by dsimp [X]; linarith only [upper,le_abs_self hi,abs_nonneg lo]⟩
    have u := uBound _ (List.mem_map.mpr ⟨_,member,rfl⟩)
    have d := dBound _ (List.mem_map.mpr ⟨_,member,rfl⟩)
    have balance := cap_state_moment s H moving
    change H*s.velocity.1-r.origin.1*(-s.velocity.2)=s.gap at balance
    rw [←balance,mul_neg,sub_neg_eq_add]
    calc
      _ ≤ |H*s.velocity.1|+|r.origin.1*s.velocity.2| := abs_add_le _ _
      _ ≤ bound := by
        rw [abs_mul,abs_mul,add_comm]
        exact add_le_add (mul_le_mul xBound d (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left u (abs_nonneg _))
  exact gapBound

/-- Bound on all gap displacements along a fixed cap. -/
theorem finite_cap_velocities_bound_gap {m : Mirror} {H : ℝ} (cap : base m H)
    (s : ℕ → CapState) (velocities : List Point)
    (includes : ∀ k, (s k).velocity∈velocities)
    (moving : ∀ k, (s k).velocity.2≠0)
    (contacts : ∀ k, ((s k).ray H).origin∈m.closedSegment) :
    ∃ B : ℝ, ∀ k, |(s k).gap-(s 0).gap|≤B := by
  obtain ⟨B,bound⟩ := finite_cap_velocities_bound_absolute_gap cap velocities
  exact ⟨B+B,fun k => (abs_sub _ _).trans (add_le_add
    (bound (s k) (includes k) (moving k) (contacts k))
    (bound (s 0) (includes 0) (moving 0) (contacts 0)))⟩

/-- With rational symmetric slopes and a launch velocity proportional
to a rational vector, every infinite sequence of returns to one
horizontal mirror must repeat a physical reflecting-tip word. -/
theorem rational_symmetric_cap_returns_repeat {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {p : ℚ} {H scale : ℝ} (positive : 0<scale) (height : 0<H)
    (left : side (ms P) (p:ℝ) 0) (right : side (ms Q) (-(p:ℝ)) 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (down : 0<(s 0).velocity.2)
    (start : ∃ x y : ℚ, (s 0).velocity=(scale*(x:ℝ),scale*(y:ℝ)))
    (words : ∀ k, ClosedFollows ms [P,C] ((s k).ray H) ((s (k+1)).ray H) ∨
      ClosedFollows ms [Q,C] ((s k).ray H) ((s (k+1)).ray H))
    (contacts : ∀ k, ((s k).ray H).origin∈(ms C).closedSegment) :
    RepeatsWithReflectingTips ms ((s 0).ray H) := by
  classical
  have rational := scaled_rational_velocities left right cap s down start words
  obtain ⟨velocities,includes⟩ :=
    symmetric_physical_return_velocities_finite left right cap s down words
  obtain ⟨B,bounded⟩ := finite_cap_velocities_bound_gap cap s velocities includes
    (fun k => (rational k).2.ne') contacts
  let factor := 2*H*scale
  have factorPos : 0<factor := mul_pos (mul_pos (by norm_num) height) positive
  let scaled := fun v : Point => v.1/scale
  let entries := (velocities.map scaled).filter (fun x => decide (∃ q : ℚ, x=(q:ℝ)))
  have rationalEntries (x : ℝ) (member : x∈entries) : ∃ q : ℚ, x=(q:ℝ) :=
    of_decide_eq_true (List.mem_filter.mp member).2
  obtain ⟨D,Dpos,denom⟩ := rational_list_common_denominator entries rationalEntries
  have unitPos : 0<factor/(D:ℝ) := div_pos factorPos (Nat.cast_pos.mpr Dpos)
  apply symmetric_lattice_returns_repeat left right cap s down unitPos bounded ?_ words
  intro k
  have vNext : 2*H*(s (k+1)).velocity.1=(s (k+1)).gap-(s k).gap := by
    have moving := (rational k).2
    rcases words k with path | path
    · linarith only [(physical_return_gap_update left cap moving path).1]
    · linarith only [(physical_return_gap_update right cap moving path).1]
  obtain ⟨u,d,value⟩ := (rational (k+1)).1
  have quotient : scaled (s (k+1)).velocity=(u:ℝ) := by
    dsimp [scaled]
    rw [value]
    exact mul_div_cancel_left₀ _ positive.ne'
  have entry : scaled (s (k+1)).velocity∈entries :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,includes (k+1),rfl⟩,
      decide_eq_true ⟨u,quotient⟩⟩
  obtain ⟨j,lattice⟩ := denom _ entry
  refine ⟨j,?_⟩
  dsimp [scaled] at lattice
  have valueEq := (div_eq_iff positive.ne').mp lattice
  rw [←vNext,valueEq]
  dsimp [factor]
  ring

/-- A one-tilt flight ending on either horizontal level has the
same velocity update. Only the destination height enters the gap
translation. -/
theorem one_tilt_transfer_between_caps {n : ℕ} {ms : Fin n → Mirror}
    {P C : Fin n} {p H K : ℝ} {a b : CapState}
    (sideLine : side (ms P) p 0) (cap : base (ms C) K)
    (moving : a.velocity.2≠0)
    (path : ClosedFollows ms [P,C] (a.ray H) (b.ray K)) :
    b.velocity=tiltReturnVelocity p a.velocity ∧ b.gap=a.gap+2*K*b.velocity.1 := by
  generalize landed : b.ray K=destination at path
  cases path with
  | @hit _ t _ _ _ first rest =>
    cases rest with
    | @hit _ u _ _ _ second endPath =>
      cases endPath
      have tilted : ∀ j∈[P], ∃ k, side (ms j) k 0 := by
        intro j member
        have eq : j=P := by simpa using member
        exact ⟨p,eq.symm ▸ sideLine⟩
      obtain ⟨transverse,same⟩ := tilted_cap_transfer_exact moving
        (.hit first (.nil _)) tilted second.1 cap
      let next := tiltedCapTransfer ms [P] K a
      have shape : next=a.reflect p K := by
        dsimp [next,tiltedCapTransfer,CapState.reflect]
        rw [AcuteCapRates.reflection sideLine]
        congr 1
        ring
      change (afterHit (afterHit (a.ray H) (ms P) t) (ms C) u)=next.ray K at same
      rw [shape] at same
      have views := landed.trans same
      change (tiltedCapTransfer ms [P] K a).velocity.2≠0 at transverse
      rw [show tiltedCapTransfer ms [P] K a=a.reflect p K from shape] at transverse
      have horizontal := congrArg (fun r : Ray => r.direction.1) views
      have vertical := congrArg (fun r : Ray => -r.direction.2) views
      change -(-b.velocity.2)= -(-(a.reflect p K).velocity.2) at vertical
      simp only [neg_neg] at vertical
      have sameVelocity : b.velocity=(a.reflect p K).velocity := Prod.ext horizontal vertical
      have bMoves : b.velocity.2≠0 := by rwa [vertical]
      have sameGap : b.gap=(a.reflect p K).gap := by
        rw [←cap_state_moment b K bMoves,←cap_state_moment _ K transverse,views]
      refine ⟨sameVelocity,?_⟩
      change b.gap=a.gap+2*K*(a.reflect p K).velocity.1 at sameGap
      rwa [sameVelocity]

/-- Allowing the horizontal level to change still leaves finitely
many velocities and finitely many possible translations, provided
each block has one tilt and both horizontal departures are downward. -/
theorem symmetric_switching_cap_translations_finite {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p : ℝ}
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0)
    (cap : Bool → Fin n) (height : Bool → ℝ)
    (horizontal : ∀ b, base (ms (cap b)) (height b))
    (chooseCap : ℕ → Bool) (s : ℕ → CapState) (down : ∀ k, 0<(s k).velocity.2)
    (words : ∀ k,
      ClosedFollows ms [P,cap (chooseCap (k+1))] ((s k).ray (height (chooseCap k)))
        ((s (k+1)).ray (height (chooseCap (k+1)))) ∨
      ClosedFollows ms [Q,cap (chooseCap (k+1))] ((s k).ray (height (chooseCap k)))
        ((s (k+1)).ray (height (chooseCap (k+1))))) :
    ∃ velocities : List Point, (∀ k, (s k).velocity∈velocities) ∧
      ∀ k, (s (k+1)).gap-(s k).gap∈
        velocities.flatMap (fun v => [2*height false*v.1,2*height true*v.1]) := by
  obtain ⟨velocities,entry,closed⟩ := finite_symmetric_return_velocities p (s 0).velocity (down 0)
  have update (k : ℕ) :
      ((s (k+1)).velocity=tiltReturnVelocity p (s k).velocity ∨
       (s (k+1)).velocity=tiltReturnVelocity (-p) (s k).velocity) ∧
      (s (k+1)).gap=(s k).gap+2*height (chooseCap (k+1))*(s (k+1)).velocity.1 := by
    rcases words k with path | path
    · obtain ⟨v,gap⟩ := one_tilt_transfer_between_caps left (horizontal _) (down k).ne' path
      exact ⟨.inl v,gap⟩
    · obtain ⟨v,gap⟩ := one_tilt_transfer_between_caps right (horizontal _) (down k).ne' path
      exact ⟨.inr v,gap⟩
  have velocityIn (k : ℕ) : (s k).velocity∈velocities := by
    induction k with
    | zero => exact entry
    | succ k ih =>
      rcases (update k).1 with leftward | rightward
      · exact leftward.symm ▸ (closed _ ih).1 (leftward ▸ down (k+1))
      · exact rightward.symm ▸ (closed _ ih).2 (rightward ▸ down (k+1))
  refine ⟨velocities,velocityIn,fun k => List.mem_flatMap.mpr ⟨_,velocityIn (k+1),?_⟩⟩
  have step : (s (k+1)).gap-(s k).gap=2*height (chooseCap (k+1))*(s (k+1)).velocity.1 :=
    by linarith only [(update k).2]
  rw [step]
  cases chooseCap (k+1) <;> simp

theorem finite_cap_lattice_state_revisits
    {unit width : ℝ} (positive : 0<unit) (chooseCap : ℕ → Bool) (s : ℕ → CapState)
    (bounded : ∀ k, |(s k).gap-(s 0).gap|≤width)
    (increments : ∀ k, ∃ z : ℤ, (s (k+1)).gap-(s k).gap=(z:ℝ)*unit)
    (velocities : List Point) (velIn : ∀ k, (s k).velocity∈velocities) :
    ∃ i j : ℕ, i<j ∧ (chooseCap i,s i)=(chooseCap j,s j) := by
  have cumulative (k : ℕ) : ∃ z : ℤ, (s k).gap-(s 0).gap=(z:ℝ)*unit := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨z,earlier⟩ := ih
      obtain ⟨w,step⟩ := increments k
      exact ⟨z+w,by rw [Int.cast_add,add_mul]; linarith only [earlier,step]⟩
  obtain ⟨gaps,gapIn⟩ := bounded_lattice_values_finite (fun k => (s k).gap) positive bounded cumulative
  let states := ([false,true] : List Bool).flatMap (fun b =>
    gaps.flatMap (fun g => velocities.map (fun v => (b,(⟨g,v⟩ : CapState)))))
  apply sequence_in_list_repeats (fun k => (chooseCap k,s k)) states
  intro k
  refine List.mem_flatMap.mpr ⟨chooseCap k,?_,List.mem_flatMap.mpr ⟨_,gapIn k,?_⟩⟩
  · cases chooseCap k <;> simp
  · exact List.mem_map.mpr ⟨_,velIn k,by cases s k; rfl⟩

/-- For switching returns with a common translation unit, a repeated
state includes the cap label as well as the gap and velocity. -/
theorem symmetric_switching_caps_lattice_revisits_state {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p unit width : ℝ} (positive : 0<unit)
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0)
    (cap : Bool → Fin n) (height : Bool → ℝ)
    (horizontal : ∀ b, base (ms (cap b)) (height b))
    (chooseCap : ℕ → Bool) (s : ℕ → CapState) (down : ∀ k, 0<(s k).velocity.2)
    (bounded : ∀ k, |(s k).gap-(s 0).gap|≤width)
    (increments : ∀ k, ∃ z : ℤ, (s (k+1)).gap-(s k).gap=(z:ℝ)*unit)
    (words : ∀ k,
      ClosedFollows ms [P,cap (chooseCap (k+1))] ((s k).ray (height (chooseCap k)))
        ((s (k+1)).ray (height (chooseCap (k+1)))) ∨
      ClosedFollows ms [Q,cap (chooseCap (k+1))] ((s k).ray (height (chooseCap k)))
        ((s (k+1)).ray (height (chooseCap (k+1))))) :
    ∃ i j : ℕ, i<j ∧ (chooseCap i,s i)=(chooseCap j,s j) := by
  obtain ⟨velocities,velIn,_⟩ :=
    symmetric_switching_cap_translations_finite left right cap height horizontal chooseCap s down words
  exact finite_cap_lattice_state_revisits positive chooseCap s bounded increments velocities velIn

theorem repeat_of_revisited_cap_ray {n length : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) {i j : ℕ} (ordered : i<j) (sameRay : r i=r j)
    (nonempty : 0<length)
    (words : ∀ k, ∃ pair : List (Fin n), pair.length=length ∧ ClosedFollows ms pair (r k) (r (k+1))) :
    RepeatsWithReflectingTips ms (r 0) := by
  have chain (a k : ℕ) : ∃ w : List (Fin n), w.length=length*k ∧ ClosedFollows ms w (r a) (r (a+k)) := by
    induction k with
    | zero => exact ⟨[],rfl,.nil _⟩
    | succ k ih =>
      obtain ⟨w,count,path⟩ := ih
      obtain ⟨pair,two,tail⟩ := words (a+k)
      exact ⟨w++pair,by simp [List.length_append,count,two,Nat.mul_succ],append_itinerary path tail⟩
  obtain ⟨prior,_,path⟩ := chain 0 i
  obtain ⟨cycle,count,loop⟩ := chain i (j-i)
  rw [show i+(j-i)=j by omega,←sameRay] at loop
  rw [Nat.zero_add] at path
  refine ⟨prior,cycle,(fun _ => r i),?_,path,fun _ => loop⟩
  rintro rfl
  have positive := Nat.mul_pos nonempty (Nat.sub_pos_of_lt ordered)
  simp only [List.length_nil] at count
  exact (Nat.ne_of_gt positive) count.symm

/-- The repeated cap label and signed state give a periodic block
of actual reflecting-tip contacts. -/
theorem symmetric_switching_caps_lattice_repeats {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p unit width : ℝ} (positive : 0<unit)
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0)
    (cap : Bool → Fin n) (height : Bool → ℝ)
    (horizontal : ∀ b, base (ms (cap b)) (height b))
    (chooseCap : ℕ → Bool) (s : ℕ → CapState) (down : ∀ k, 0<(s k).velocity.2)
    (bounded : ∀ k, |(s k).gap-(s 0).gap|≤width)
    (increments : ∀ k, ∃ z : ℤ, (s (k+1)).gap-(s k).gap=(z:ℝ)*unit)
    (words : ∀ k,
      ClosedFollows ms [P,cap (chooseCap (k+1))] ((s k).ray (height (chooseCap k)))
        ((s (k+1)).ray (height (chooseCap (k+1)))) ∨
      ClosedFollows ms [Q,cap (chooseCap (k+1))] ((s k).ray (height (chooseCap k)))
        ((s (k+1)).ray (height (chooseCap (k+1))))) :
    RepeatsWithReflectingTips ms ((s 0).ray (height (chooseCap 0))) := by
  let r := fun k => (s k).ray (height (chooseCap k))
  obtain ⟨i,j,ordered,same⟩ := symmetric_switching_caps_lattice_revisits_state positive left right
    cap height horizontal chooseCap s down bounded increments words
  have sameRay : r i=r j := congrArg (fun (a : Bool × CapState) => a.2.ray (height a.1)) same
  apply repeat_of_revisited_cap_ray (length:=2) r ordered sameRay (by decide)
  intro k
  rcases words k with hit | hit
  · exact ⟨[P,cap (chooseCap (k+1))],rfl,hit⟩
  · exact ⟨[Q,cap (chooseCap (k+1))],rfl,hit⟩

/-- Two actual horizontal reflections from a downward departure first
hit the lower of the two levels, then return to the original level. -/
theorem parallel_pair_returns_to_initial_cap {n : ℕ} {ms : Fin n → Mirror}
    (cap : Bool → Fin n) (height : Bool → ℝ)
    (horizontal : ∀ b, base (ms (cap b)) (height b))
    {a b c : Bool} {s : CapState} {r : Ray} (down : 0<s.velocity.2)
    (path : ClosedFollows ms [cap b,cap c] (s.ray (height a)) r) :
    a=c ∧ height b<height a := by
  cases path with
  | @hit _ t _ _ _ first rest =>
    cases rest with
    | @hit _ u _ _ _ last tail =>
      have atFirst := level_at_closed_point (horizontal b) first.1.2.1
      change height a+t*(-s.velocity.2)=height b at atFirst
      have lower : height b<height a := by linarith only [atFirst,mul_pos first.1.1 down]
      have turn := reflected_base (horizontal b) s.velocity.1 (-s.velocity.2)
      have velocity : (afterHit (s.ray (height a)) (ms (cap b)) t).direction.2=s.velocity.2 := by
        change (reflected (ms (cap b)) (s.velocity.1,-s.velocity.2)).2=s.velocity.2
        rw [turn,Prod.snd,neg_neg]
      have origin : (afterHit (s.ray (height a)) (ms (cap b)) t).origin.2=height b := atFirst
      have atLast := level_at_closed_point (horizontal c) last.1.2.1
      change (afterHit (s.ray (height a)) (ms (cap b)) t).origin.2+
        u*(afterHit (s.ray (height a)) (ms (cap b)) t).direction.2=height c at atLast
      rw [origin,velocity] at atLast
      have higher : height b<height c := by linarith only [atLast,mul_pos last.1.1 down]
      have aNe : a≠b := fun eq => lower.ne (congrArg height eq.symm)
      have cNe : c≠b := fun eq => higher.ne (congrArg height eq.symm)
      refine ⟨?_,lower⟩
      cases a <;> cases b <;> cases c <;> simp_all

/-- Rational symmetric tilts and two commensurate horizontal levels
force periodicity for any infinite sequence of one-tilt returns and parallel round trips with
downward departures. Both the velocity scale and the common height
scale may be arbitrary positive real numbers. -/
theorem rational_symmetric_cap_blocks_repeat {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p : ℚ} {speedScale heightScale : ℝ}
    (speedPositive : 0<speedScale) (heightPositive : 0<heightScale)
    (left : side (ms P) (p:ℝ) 0) (right : side (ms Q) (-(p:ℝ)) 0)
    (cap : Bool → Fin n) (levels : Bool → ℚ)
    (horizontal : ∀ b, base (ms (cap b)) (heightScale*(levels b:ℝ)))
    (chooseCap : ℕ → Bool) (s : ℕ → CapState) (down : ∀ k, 0<(s k).velocity.2)
    (start : ∃ x y : ℚ, (s 0).velocity=(speedScale*(x:ℝ),speedScale*(y:ℝ)))
    (contacts : ∀ k, ((s k).ray (heightScale*(levels (chooseCap k):ℝ))).origin∈
      (ms (cap (chooseCap k))).closedSegment)
    (words : ∀ k,
      let r := fun j => (s j).ray (heightScale*(levels (chooseCap j):ℝ))
      ClosedFollows ms [P,cap (chooseCap (k+1))] (r k) (r (k+1)) ∨
      ClosedFollows ms [Q,cap (chooseCap (k+1))] (r k) (r (k+1)) ∨
      ∃ b, ClosedFollows ms [cap b,cap (chooseCap (k+1))] (r k) (r (k+1))) :
    RepeatsWithReflectingTips ms ((s 0).ray (heightScale*(levels (chooseCap 0):ℝ))) := by
  classical
  let height := fun b => heightScale*(levels b:ℝ)
  let coefficients := [levels false,levels true,levels false-levels true,levels true-levels false,0]
  have update (k : ℕ) :
      ((s (k+1)).velocity=tiltReturnVelocity (p:ℝ) (s k).velocity ∨
       (s (k+1)).velocity=tiltReturnVelocity (-(p:ℝ)) (s k).velocity ∨
       (s (k+1)).velocity=(s k).velocity) ∧
      ∃ q∈coefficients, (s (k+1)).gap=(s k).gap+2*(heightScale*(q:ℝ))*(s (k+1)).velocity.1 := by
    rcases words k with path | path | ⟨b,pair⟩
    · obtain ⟨v,gap⟩ := one_tilt_transfer_between_caps left (horizontal _) (down k).ne' path
      exact ⟨.inl v,levels (chooseCap (k+1)),by cases chooseCap (k+1) <;> simp [coefficients],gap⟩
    · obtain ⟨v,gap⟩ := one_tilt_transfer_between_caps right (horizontal _) (down k).ne' path
      exact ⟨.inr (.inl v),levels (chooseCap (k+1)),by cases chooseCap (k+1) <;> simp [coefficients],gap⟩
    · obtain ⟨sameCap,levelsOrdered⟩ := parallel_pair_returns_to_initial_cap cap height horizontal (down k) pair
      have normalized := pair
      change ClosedFollows ms [cap b,cap (chooseCap (k+1))]
        ((s k).ray (height (chooseCap k))) ((s (k+1)).ray (height (chooseCap (k+1)))) at normalized
      rw [←sameCap] at normalized
      have empty : ∀ j∈([] : List (Fin n)), ∃ a, side (ms j) a 0 := by simp
      obtain ⟨positive,landed,_⟩ := lower_far_transfer_after_tilts levelsOrdered
        (horizontal b) (horizontal (chooseCap k)) (down k).ne'
        (.nil ((s k).ray (height (chooseCap k)))) empty normalized
      let B := 2*(height (chooseCap k)-height b)*(s k).velocity.1+(s k).gap
      let next : CapState := ⟨B,(s k).velocity⟩
      have sameRay : (s (k+1)).ray (height (chooseCap k))=next.ray (height (chooseCap k)) := by
        simpa only [next,B,List.foldl_nil,List.length_nil,pow_zero,one_mul,neg_neg] using landed
      have horiz := congrArg (fun r : Ray => r.direction.1) sameRay
      have vert := congrArg (fun r : Ray => -r.direction.2) sameRay
      change -(-(s (k+1)).velocity.2)= -(-(s k).velocity.2) at vert
      simp only [neg_neg] at vert
      have v : (s (k+1)).velocity=(s k).velocity := Prod.ext horiz vert
      have gap : (s (k+1)).gap=B := by
        change (s (k+1)).gap=next.gap
        rw [←cap_state_moment _ (height (chooseCap k)) (down (k+1)).ne',
          ←cap_state_moment next (height (chooseCap k)) (down k).ne',sameRay]
      refine ⟨.inr (.inr v),levels (chooseCap k)-levels b,?_,?_⟩
      · cases chooseCap k <;> cases b <;> simp [coefficients]
      · rw [v,gap]
        dsimp [B,height]
        push_cast
        ring
  have rational (k : ℕ) : ∃ x y : ℚ, (s k).velocity=(speedScale*(x:ℝ),speedScale*(y:ℝ)) := by
    induction k with
    | zero => exact start
    | succ k ih =>
      obtain ⟨u,d,previous⟩ := ih
      rcases (update k).1 with leftward | rightward | unchanged
      · rw [leftward,previous]
        exact scaled_rational_velocity_step p u d speedScale
      · rw [rightward,previous,←Rat.cast_neg]
        exact scaled_rational_velocity_step (-p) u d speedScale
      · exact ⟨u,d,unchanged.trans previous⟩
  obtain ⟨velocities,entryVelocity,closed⟩ :=
    finite_symmetric_return_velocities (p:ℝ) (s 0).velocity (down 0)
  have includes (k : ℕ) : (s k).velocity∈velocities := by
    induction k with
    | zero => exact entryVelocity
    | succ k ih =>
      rcases (update k).1 with leftward | rightward | unchanged
      · exact leftward.symm ▸ (closed _ ih).1 (leftward ▸ down (k+1))
      · exact rightward.symm ▸ (closed _ ih).2 (rightward ▸ down (k+1))
      · exact unchanged.symm ▸ ih
  obtain ⟨B₀,cover₀⟩ := finite_cap_velocities_bound_absolute_gap (horizontal false) velocities
  obtain ⟨B₁,cover₁⟩ := finite_cap_velocities_bound_absolute_gap (horizontal true) velocities
  have gapBound (k : ℕ) : |(s k).gap|≤max B₀ B₁ := by
    have belongs := contacts k
    cases label : chooseCap k
    · exact (cover₀ (s k) (includes k) (down k).ne' (label ▸ belongs)).trans (le_max_left _ _)
    · exact (cover₁ (s k) (includes k) (down k).ne' (label ▸ belongs)).trans (le_max_right _ _)
  have bounded (k : ℕ) : |(s k).gap-(s 0).gap|≤max B₀ B₁+max B₀ B₁ :=
    (abs_sub _ _).trans (add_le_add (gapBound k) (gapBound 0))
  let normalized := fun q : ℚ => fun v : Point => 2*(q:ℝ)*(v.1/speedScale)
  let shifts := (velocities.flatMap (fun v => coefficients.map (fun q => normalized q v))).filter
    (fun x => decide (∃ r : ℚ, x=(r:ℝ)))
  obtain ⟨D,Dpos,denom⟩ := rational_list_common_denominator shifts
    (fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2)
  let factor := heightScale*speedScale
  have unitPos : 0<factor/(D:ℝ) := div_pos (mul_pos heightPositive speedPositive) (Nat.cast_pos.mpr Dpos)
  have increments (k : ℕ) : ∃ j : ℤ, (s (k+1)).gap-(s k).gap=(j:ℝ)*(factor/(D:ℝ)) := by
    obtain ⟨q,qIn,gap⟩ := (update k).2
    let v := (s (k+1)).velocity
    obtain ⟨u,d,val⟩ := rational (k+1)
    have quot : v.1/speedScale=(u:ℝ) := by
      change (s (k+1)).velocity.1/speedScale=_
      rw [val]
      exact mul_div_cancel_left₀ _ speedPositive.ne'
    have inShifts : normalized q v∈shifts := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨v,includes (k+1),List.mem_map.mpr ⟨q,qIn,rfl⟩⟩,decide_eq_true ?_⟩
      refine ⟨2*q*u,?_⟩
      dsimp [normalized]
      rw [quot]
      push_cast
      rfl
    obtain ⟨j,entry⟩ := denom _ inShifts
    have shift : (s (k+1)).gap-(s k).gap=factor*normalized q v := by
      rw [gap,add_sub_cancel_left]
      dsimp [factor,normalized]
      field_simp [speedPositive.ne']
      rfl
    exact ⟨j,by rw [shift,entry]; ring⟩
  obtain ⟨i,j,before,same⟩ := finite_cap_lattice_state_revisits unitPos chooseCap s bounded increments
    velocities includes
  let r := fun k => (s k).ray (height (chooseCap k))
  have sameRay : r i=r j := congrArg (fun (a : Bool × CapState) => a.2.ray (height a.1)) same
  apply repeat_of_revisited_cap_ray (length:=2) r before sameRay (by decide)
  intro k
  rcases words k with onLeft | onRight | ⟨b,pair⟩
  · exact ⟨[P,cap (chooseCap (k+1))],rfl,onLeft⟩
  · exact ⟨[Q,cap (chooseCap (k+1))],rfl,onRight⟩
  · exact ⟨[cap b,cap (chooseCap (k+1))],rfl,pair⟩

/-- Rational symmetric tilts and two commensurate horizontal levels
force periodicity for any infinite sequence of one-tilt returns with
downward departures. Both the velocity scale and the common height
scale may be arbitrary positive real numbers. -/
theorem rational_symmetric_switching_caps_repeat {n : ℕ} {ms : Fin n → Mirror}
    {P Q : Fin n} {p : ℚ} {speedScale heightScale : ℝ}
    (speedPositive : 0<speedScale) (heightPositive : 0<heightScale)
    (left : side (ms P) (p:ℝ) 0) (right : side (ms Q) (-(p:ℝ)) 0)
    (cap : Bool → Fin n) (levels : Bool → ℚ)
    (horizontal : ∀ b, base (ms (cap b)) (heightScale*(levels b:ℝ)))
    (chooseCap : ℕ → Bool) (s : ℕ → CapState) (down : ∀ k, 0<(s k).velocity.2)
    (start : ∃ x y : ℚ, (s 0).velocity=(speedScale*(x:ℝ),speedScale*(y:ℝ)))
    (contacts : ∀ k, ((s k).ray (heightScale*(levels (chooseCap k):ℝ))).origin∈
      (ms (cap (chooseCap k))).closedSegment)
    (words : ∀ k,
      let r := fun j => (s j).ray (heightScale*(levels (chooseCap j):ℝ))
      ClosedFollows ms [P,cap (chooseCap (k+1))] (r k) (r (k+1)) ∨
      ClosedFollows ms [Q,cap (chooseCap (k+1))] (r k) (r (k+1))) :
    RepeatsWithReflectingTips ms ((s 0).ray (heightScale*(levels (chooseCap 0):ℝ))) := by
  exact rational_symmetric_cap_blocks_repeat speedPositive heightPositive left right cap levels horizontal
    chooseCap s down start contacts (fun k => (words k).imp id Or.inl)

#print axioms rational_list_common_denominator
#print axioms finite_cap_velocities_bound_absolute_gap
#print axioms finite_cap_velocities_bound_gap
#print axioms rational_symmetric_cap_returns_repeat
#print axioms one_tilt_transfer_between_caps
#print axioms symmetric_switching_cap_translations_finite
#print axioms symmetric_switching_caps_lattice_revisits_state
#print axioms symmetric_switching_caps_lattice_repeats
#print axioms parallel_pair_returns_to_initial_cap
#print axioms rational_symmetric_cap_blocks_repeat
#print axioms rational_symmetric_switching_caps_repeat

end OMA.S_mo_286155.ObtuseRationalSymmetricReturns
