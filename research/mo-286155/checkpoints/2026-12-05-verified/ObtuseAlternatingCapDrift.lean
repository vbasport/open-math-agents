import ObtuseRoundTripBranches
import ObtusePhysicalCapSwitch

namespace OMA.S_mo_286155.ObtuseAlternatingCapDrift

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseSignedCapRecurrence ObtusePhysicalCapSwitch ObtuseClosedCapTransport
open ObtuseLeftFarEscapeWindow ObtuseUnderTipRightReturn ObtuseCapRotationBound

/-- The normal-incidence offset controls the horizontal drift of
a complete alternating return in the symmetric wedge. -/
noncomputable def symmetricCapDrift (p H : ℝ) (v : Point) : ℝ :=
  4*H*p*(p*v.1-v.2)/(1+p*p)

theorem opposite_tilts_restore_velocity (p H K : ℝ) (s : CapState) :
    ((s.reflect p H).reflect (-p) K).velocity=s.velocity := by
  apply Prod.ext <;>
    (dsimp [CapState.reflect,AcuteCapRates.turn,AcuteCapRates.kick]
     rw [show 1+(-p)*(-p)=1+p*p by ring]
     field_simp [(AcuteCapRates.denom_pos p).ne']
     ring)

theorem symmetric_cap_pair_state (p H : ℝ) (s : CapState) :
    (s.reflect p H).reflect (-p) H=
      ⟨s.gap+symmetricCapDrift p H s.velocity,s.velocity⟩ := by
  let next := (s.reflect p H).reflect (-p) H
  have velocity : next.velocity=s.velocity := opposite_tilts_restore_velocity p H H s
  have horizontal := congrArg Prod.fst velocity
  have gap : next.gap=s.gap+symmetricCapDrift p H s.velocity := by
    change s.gap+2*H*(AcuteCapRates.turn p s.velocity.1 (-s.velocity.2)).1+
      2*H*next.velocity.1=s.gap+symmetricCapDrift p H s.velocity
    rw [horizontal]
    dsimp [symmetricCapDrift,AcuteCapRates.turn,AcuteCapRates.kick]
    field_simp [(AcuteCapRates.denom_pos p).ne']
    ring
  calc
    next = ⟨next.gap,next.velocity⟩ := by cases next; rfl
    _ = _ := by rw [gap,velocity]

private theorem split_closed_word {n : ℕ} {ms : Fin n → Mirror}
    {a b : Ray} {w u : List (Fin n)} (path : ClosedFollows ms (w++u) a b) :
    ∃ c, ClosedFollows ms w a c ∧ ClosedFollows ms u c b := by
  induction w generalizing a with
  | nil => exact ⟨a,.nil _,path⟩
  | cons i w ih =>
    cases path with
    | hit first tail =>
      obtain ⟨c,head,rest⟩ := ih tail
      exact ⟨c,.hit first head,rest⟩

private theorem cap_state_eq_of_ray_eq {H : ℝ} {a b : CapState}
    (speed : b.velocity.2≠0) (same : a.ray H=b.ray H) : a=b := by
  have horizontal := congrArg (fun r : Ray => r.direction.1) same
  have vertical := congrArg (fun r : Ray => -r.direction.2) same
  change -(-a.velocity.2)= -(-b.velocity.2) at vertical
  simp only [neg_neg] at vertical
  have v : a.velocity=b.velocity := Prod.ext horizontal vertical
  have moving : a.velocity.2≠0 := vertical.symm ▸ speed
  have gap : a.gap=b.gap := by
    rw [←cap_state_moment a H moving,←cap_state_moment b H speed,same]
  cases a
  cases b
  cases gap
  cases v
  rfl

/-- The state after the physical word is the composition of the two
tilt returns, with downward departures at both horizontal reflections. -/
theorem alternating_cap_word_state {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H : ℝ} {a b : CapState}
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) H)
    (down : 0<a.velocity.2)
    (word : ClosedFollows ms [P,C,Q,C] (a.ray H) (b.ray H)) :
    b=(a.reflect p H).reflect q H ∧ 0<b.velocity.2 := by
  obtain ⟨r,first,second⟩ := split_closed_word (w:=[P,C]) (u:=[Q,C]) word
  obtain ⟨rfl,up⟩ := follows_left_far_pair_state left cap down first
  obtain ⟨same,positive⟩ := follows_left_far_pair_state right cap up second
  have state := cap_state_eq_of_ray_eq positive.ne' same
  exact ⟨state,state.symm ▸ positive⟩

/-- Opposite tilted supports give the symmetric translation update
after the four physical reflections. -/
theorem symmetric_cap_word_state {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p H : ℝ} {a b : CapState}
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0) (cap : base (ms C) H)
    (down : 0<a.velocity.2)
    (word : ClosedFollows ms [P,C,Q,C] (a.ray H) (b.ray H)) :
    b=⟨a.gap+symmetricCapDrift p H a.velocity,a.velocity⟩ :=
  (alternating_cap_word_state left right cap down word).1.trans (symmetric_cap_pair_state p H a)

/-- Repeated physical blocks keep the velocity fixed and add the
same amount to the signed gap on each return. -/
theorem symmetric_cap_word_iterates {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p H : ℝ} (left : side (ms P) p 0) (right : side (ms Q) (-p) 0)
    (cap : base (ms C) H) (s : ℕ → CapState) (N : ℕ) (start : 0<(s 0).velocity.2)
    (words : ∀ k<N, ClosedFollows ms [P,C,Q,C] ((s k).ray H) ((s (k+1)).ray H)) :
    s N=⟨(s 0).gap+(N:ℝ)*symmetricCapDrift p H (s 0).velocity,(s 0).velocity⟩ := by
  induction N with
  | zero =>
    cases s 0
    simp
  | succ N ih =>
    have earlier := ih (fun k within => words k (within.trans (Nat.lt_succ_self N)))
    have down : 0<(s N).velocity.2 := earlier.symm ▸ start
    have step := symmetric_cap_word_state left right cap down (words N (Nat.lt_succ_self N))
    rw [step,earlier]
    simp only [Nat.cast_succ]
    congr 1
    ring

/-- The horizontal span of the cap bounds the count of symmetric
alternating blocks whenever the drift is nonzero. -/
theorem symmetric_cap_word_count_bound {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p H : ℝ} (left : side (ms P) p 0) (right : side (ms Q) (-p) 0)
    (cap : base (ms C) H) (s : ℕ → CapState) (N : ℕ) (start : 0<(s 0).velocity.2)
    (words : ∀ k<N, ClosedFollows ms [P,C,Q,C] ((s k).ray H) ((s (k+1)).ray H))
    (began : ((s 0).ray H).origin∈(ms C).closedSegment)
    (ended : ((s N).ray H).origin∈(ms C).closedSegment) :
    (N:ℝ)*|symmetricCapDrift p H (s 0).velocity|≤
      (max (ms C).startPoint.1 (ms C).endPoint.1-min (ms C).startPoint.1 (ms C).endPoint.1)*
        (s 0).velocity.2 := by
  let x := fun k => ((s k).ray H).origin.1
  let d := (s 0).velocity.2
  let drift := symmetricCapDrift p H (s 0).velocity
  let lo := min (ms C).startPoint.1 (ms C).endPoint.1
  let hi := max (ms C).startPoint.1 (ms C).endPoint.1
  have iter := symmetric_cap_word_iterates left right cap s N start words
  have firstBounds : lo≤x 0 ∧ x 0≤hi :=
    (ObtuseCornerReduction.horizontal_closed cap (x 0)).mp began
  have lastBounds : lo≤x N ∧ x N≤hi :=
    (ObtuseCornerReduction.horizontal_closed cap (x N)).mp ended
  have travel : (x N-x 0)*d=(N:ℝ)*drift := by
    dsimp [x]
    rw [iter]
    change (((s 0).gap+(N:ℝ)*drift-H*(s 0).velocity.1)/d-
        ((s 0).gap-H*(s 0).velocity.1)/d)*d=(N:ℝ)*drift
    rw [sub_mul,div_mul_cancel₀ _ start.ne',div_mul_cancel₀ _ start.ne']
    ring
  have span : |x N-x 0|≤hi-lo := by
    apply abs_le.mpr
    exact ⟨by linarith only [firstBounds.2,lastBounds.1],
      by linarith only [lastBounds.2,firstBounds.1]⟩
  have bound := mul_le_mul_of_nonneg_right span start.le
  rw [←abs_of_pos start,←abs_mul,travel,abs_mul,abs_of_nonneg (Nat.cast_nonneg N)] at bound
  rw [abs_of_pos start] at bound
  exact bound

/-- A nondegenerate symmetric block has zero drift only at normal
incidence on the first tilt. -/
theorem symmetric_cap_drift_zero_iff {p H : ℝ} (tilted : p≠0) (height : 0<H) (v : Point) :
    symmetricCapDrift p H v=0 ↔ v.2=p*v.1 := by
  have factor : 4*H*p≠0 := mul_ne_zero (mul_ne_zero (by norm_num) height.ne') tilted
  rw [symmetricCapDrift, div_eq_zero_iff, or_iff_left (AcuteCapRates.denom_pos p).ne',
    mul_eq_zero, or_iff_right factor, sub_eq_zero]
  exact eq_comm

/-- Infinite symmetric lower-cap alternation forces normal
incidence. Its physical blocks all return to the original state. -/
theorem infinite_symmetric_cap_words_are_normal {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p H : ℝ} (tilted : p≠0) (height : 0<H)
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0)
    (cap : base (ms C) H) (s : ℕ → CapState) (start : 0<(s 0).velocity.2)
    (words : ∀ k, ClosedFollows ms [P,C,Q,C] ((s k).ray H) ((s (k+1)).ray H))
    (contacts : ∀ k, ((s k).ray H).origin∈(ms C).closedSegment) :
    (s 0).velocity.2=p*(s 0).velocity.1 ∧ ∀ k, s k=s 0 := by
  let drift := symmetricCapDrift p H (s 0).velocity
  let extent := (max (ms C).startPoint.1 (ms C).endPoint.1-
    min (ms C).startPoint.1 (ms C).endPoint.1)*(s 0).velocity.2
  have zero : drift=0 := by
    by_contra nonzero
    obtain ⟨N,large⟩ := exists_nat_gt (extent/|drift|)
    have bound := symmetric_cap_word_count_bound left right cap s N start
      (fun k _ => words k) (contacts 0) (contacts N)
    exact (not_lt_of_ge bound) ((div_lt_iff₀ (abs_pos.mpr nonzero)).mp large)
  refine ⟨(symmetric_cap_drift_zero_iff tilted height _).mp zero,fun k => ?_⟩
  have actual := symmetric_cap_word_iterates left right cap s k start (fun j _ => words j)
  change symmetricCapDrift p H (s 0).velocity=0 at zero
  rw [actual,zero,mul_zero,add_zero]

/-- After the five-hit itinerary, the symmetric layout restores
the original normalized launch velocity. -/
theorem symmetric_second_trip_velocity (source : Point) (p H α : ℝ) :
    (secondTripState source p (-p) H α).velocity=(-α,1) := by
  have direction := opposite_tilts_restore_velocity p H H (initialCapState source H α)
  exact direction

/-- Starting from the five-hit state, every symmetric launch slope
other than the single normal slope eventually leaves this pattern
of alternating lower returns. -/
theorem symmetric_second_trip_no_infinite_alternation {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {p H α : ℝ} {source : Point}
    (tilted : p≠0) (height : 0<H)
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0) (cap : base (ms C) H)
    (offNormal : α≠ -1/p) (s : ℕ → CapState) (initial : s 0=secondTripState source p (-p) H α)
    (contacts : ∀ k, ((s k).ray H).origin∈(ms C).closedSegment) :
    ¬ ∀ k, ClosedFollows ms [P,C,Q,C] ((s k).ray H) ((s (k+1)).ray H) := by
  intro words
  have velocity : (s 0).velocity=(-α,1) := initial ▸ symmetric_second_trip_velocity source p H α
  have down : 0<(s 0).velocity.2 := by rw [velocity]; norm_num
  have normal := (infinite_symmetric_cap_words_are_normal tilted height left right cap s down words contacts).1
  rw [velocity] at normal
  exact offNormal ((eq_div_iff tilted).mpr (by linarith only [normal]))

/-- A whole one-sided interval away from normal incidence has a
common count bound after the initial five reflections. -/
theorem symmetric_second_trip_count_from_steep_interval {n : ℕ} {ms : Fin n → Mirror}
    {P Q C : Fin n} {p H a α : ℝ} {source : Point}
    (leftNegative : p<0) (height : 0<H) (steep : 1+p*a<0) (inInterval : a≤α)
    (left : side (ms P) p 0) (right : side (ms Q) (-p) 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (N : ℕ) (initial : s 0=secondTripState source p (-p) H α)
    (words : ∀ k<N, ClosedFollows ms [P,C,Q,C] ((s k).ray H) ((s (k+1)).ray H))
    (began : ((s 0).ray H).origin∈(ms C).closedSegment)
    (ended : ((s N).ray H).origin∈(ms C).closedSegment) :
    (N:ℝ)*(4*H*p*(1+p*a)/(1+p*p))≤
      max (ms C).startPoint.1 (ms C).endPoint.1-min (ms C).startPoint.1 (ms C).endPoint.1 := by
  have velocity : (s 0).velocity=(-α,1) := by
    rw [initial]
    exact symmetric_second_trip_velocity source p H α
  have down : 0<(s 0).velocity.2 := by rw [velocity]; norm_num
  have bound := symmetric_cap_word_count_bound left right cap s N down words began ended
  rw [velocity] at bound
  simp only [mul_one] at bound
  have denominator := AcuteCapRates.denom_pos p
  have compare : p*α≤p*a := mul_le_mul_of_nonpos_left inInterval leftNegative.le
  have scale : 4*H*p≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) height.le) leftNegative.le
  have span : 4*H*p*(1+p*a)≤4*H*p*(1+p*α) :=
    mul_le_mul_of_nonpos_left (add_le_add_right compare 1) scale
  have entry : 0<4*H*p*(1+p*a) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (by norm_num) height) leftNegative) steep
  have numerator : 0<4*H*p*(1+p*α) := entry.trans_le span
  have absolute : |symmetricCapDrift p H (-α,1)|=4*H*p*(1+p*α)/(1+p*p) := by
    have drift : symmetricCapDrift p H (-α,1)= -(4*H*p*(1+p*α)/(1+p*p)) := by
      dsimp [symmetricCapDrift]
      rw [←neg_div]
      congr 1
      ring
    rw [drift,abs_neg,abs_of_pos (div_pos numerator denominator)]
  rw [absolute] at bound
  exact (mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right denominator).mpr span)
    (Nat.cast_nonneg N)).trans bound

/-- Two successive tilted returns turn the velocity by the same
amount as a single return with this effective slope. The translation
components can differ. -/
theorem two_tilt_effective_velocity {p q : ℝ} (asymmetric : p+q≠0) (H K : ℝ) (s : CapState) :
    ((s.reflect p H).reflect q K).velocity=
      (s.reflect ((p*q-1)/(p+q)) K).velocity := by
  have den := (AcuteCapRates.denom_pos ((p*q-1)/(p+q))).ne'
  apply Prod.ext <;>
    (dsimp [CapState.reflect,AcuteCapRates.turn,AcuteCapRates.kick]
     field_simp [asymmetric,(AcuteCapRates.denom_pos p).ne',(AcuteCapRates.denom_pos q).ne',den]
     ring)

/-- Asymmetric tilts cannot sustain indefinite repetition of the
same alternating lower-cap word. -/
theorem no_infinite_asymmetric_alternation {n : ℕ} {ms : Fin n → Mirror} {P Q C : Fin n}
    {p q H : ℝ} (asymmetric : p+q≠0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) H)
    (s : ℕ → CapState) (start : 0<(s 0).velocity.2) :
    ¬ ∀ k, ClosedFollows ms [P,C,Q,C] ((s k).ray H) ((s (k+1)).ray H) := by
  intro words
  let r := (p*q-1)/(p+q)
  have compares (k : ℕ) :
      (leftReturns r H k (s 0)).velocity=(s k).velocity ∧ 0<(s k).velocity.2 := by
    induction k with
    | zero => exact ⟨rfl,start⟩
    | succ k ih =>
      obtain ⟨state,moving⟩ := alternating_cap_word_state left right cap ih.2 (words k)
      refine ⟨?_,moving⟩
      rw [left_returns_succ,state,two_tilt_effective_velocity asymmetric]
      change (AcuteCapRates.turn r (leftReturns r H k (s 0)).velocity.1
          (-(leftReturns r H k (s 0)).velocity.2))=
        AcuteCapRates.turn r (s k).velocity.1 (-(s k).velocity.2)
      rw [ih.1]
  exact no_infinite_single_tilt_returns r H (s 0) (fun k => (compares k).1.symm ▸ (compares k).2)

#print axioms opposite_tilts_restore_velocity
#print axioms symmetric_cap_pair_state
#print axioms alternating_cap_word_state
#print axioms symmetric_cap_word_state
#print axioms symmetric_cap_word_iterates
#print axioms symmetric_cap_word_count_bound
#print axioms symmetric_cap_drift_zero_iff
#print axioms infinite_symmetric_cap_words_are_normal
#print axioms symmetric_second_trip_velocity
#print axioms symmetric_second_trip_no_infinite_alternation
#print axioms symmetric_second_trip_count_from_steep_interval
#print axioms two_tilt_effective_velocity
#print axioms no_infinite_asymmetric_alternation

end OMA.S_mo_286155.ObtuseAlternatingCapDrift
