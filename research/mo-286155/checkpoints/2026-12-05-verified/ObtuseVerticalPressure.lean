import ObtuseUpwardCapFrequency
import ObtuseReflectingStateClosure

namespace OMA.S_mo_286155.ObtuseVerticalPressure

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseReflectingSwitchDepth ObtuseReflectingStateClosure
open MirrorDoubleTip ObtuseFarTargetSource

noncomputable def verticalWork (h : ℝ) (r : Ray) : ℝ :=
  (r.origin.2-h)*r.direction.2

noncomputable def verticalLoss (h : ℝ) (m : Mirror) (r : Ray) (t : ℝ) : ℝ :=
  ((advance r.origin r.direction t).2-h) * (r.direction.2-(reflected m r.direction).2)

theorem vertical_work_step (h : ℝ) (m : Mirror) (r : Ray) (t : ℝ) :
    verticalWork h (afterHit r m t) =
      verticalWork h r + t*(r.direction.2)^2 - verticalLoss h m r t := by
  dsimp [verticalWork,verticalLoss,afterHit,advance]
  ring

/-- The range of squared speeds after scaling the sum of absolute
coordinate speeds to one. -/
def NormalizedEnergy (v : Point) : Prop := (1/2:ℝ)≤dot v v ∧ dot v v≤1

private theorem coordinate_speed_bounds {v : Point} (bound : dot v v≤1) :
    |v.1|≤2 ∧ |v.2|≤2 := by
  obtain ⟨x,y⟩ := ObtusePhaseTermination.speed_bound (rfl : dot v v=dot v v)
  exact ⟨by linarith only [x,bound],by linarith only [y,bound]⟩

private theorem unit_in_energy_range {v : Point} (unit : dot v v=1) : NormalizedEnergy v := by
  unfold NormalizedEnergy
  norm_num [unit]

private theorem tilted_speed_gap {m : Mirror} {k : ℝ} (line : side m k 0) (nonzero : k≠0) :
    ∃ β>0, ∀ v : Point, (1/2:ℝ)≤dot v v → β≤v.2^2+(reflected m v).2^2 := by
  let A := 1+k*k
  let B := k*k-1
  let M := 2*(A^2+B^2)+4*k^2
  have positive : 0<M := by
    have sq := mul_self_pos.mpr nonzero
    dsimp [M]
    nlinarith only [sq,sq_nonneg A,sq_nonneg B]
  refine ⟨2*k^2/M,div_pos (by nlinarith only [mul_self_pos.mpr nonzero]) positive,?_⟩
  intro v unit
  let z := (reflected m v).2
  have turn := congrArg Prod.snd (AcuteCapRates.reflection line v.1 v.2)
  rw [Prod.eta] at turn
  have formula : A*z+B*v.2=2*k*v.1 := by
    dsimp [z,A,B]
    rw [turn]
    dsimp [AcuteCapRates.turn,AcuteCapRates.kick]
    field_simp [(AcuteCapRates.denom_pos k).ne']
    ring
  have lhs : (A*z+B*v.2)^2=4*k^2*v.1^2 := by rw [formula]; ring
  have bound : 4*k^2*v.1^2≤2*(A^2+B^2)*(v.2^2+z^2) := by
    rw [←lhs]
    nlinarith only [sq_nonneg (A*z-B*v.2),
      mul_nonneg (sq_nonneg A) (sq_nonneg v.2),mul_nonneg (sq_nonneg B) (sq_nonneg z)]
  have other : 0≤4*k^2*z^2 := by positivity
  rw [div_le_iff₀ positive]
  change (1/2:ℝ)≤v.1*v.1+v.2*v.2 at unit
  have times := mul_le_mul_of_nonneg_left unit (by positivity : 0≤4*k^2)
  dsimp [M]
  nlinarith only [bound,other,times]

/-- Every three-flight window uses a fixed amount of vertical
kinetic energy integrated over flight time. A tilted reflection
changes a nearly horizontal direction. Two consecutive horizontal
hits instead have to cross the gap between the two levels. -/
theorem uniform_vertical_flight_work_in_energy_range {n : ℕ} (ms : Fin n → Mirror)
    {P Q C D : Fin n} {p q H K : ℝ} (leftNonzero : p≠0) (rightNonzero : q≠0)
    (levels : H<K) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ γ>0, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      NormalizedEnergy (r 0).direction →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ j, 0<j →
      t j*(r j).direction.2^2 +
        t (j+1)*(r (j+1)).direction.2^2 + t (j+2)*(r (j+2)).direction.2^2 ≥ γ := by
  obtain ⟨δ,δpos,gap⟩ := MirrorSeparation.finite ms different disjoint
  obtain ⟨R,Rnonneg,box⟩ := UnboundedCell.closed_mirror_box ms (0,0)
  obtain ⟨βP,βPpos,tiltP⟩ := tilted_speed_gap left leftNonzero
  obtain ⟨βQ,βQpos,tiltQ⟩ := tilted_speed_gap right rightNonzero
  let L := δ/4
  let U := 16*(R+1)
  let γ := min (L*βP) (min (L*βQ) ((K-H)^2/U))
  have positiveL : 0<L := div_pos δpos (by norm_num)
  have positiveU : 0<U := by dsimp [U]; linarith
  refine ⟨γ,lt_min (mul_pos positiveL βPpos) (lt_min (mul_pos positiveL βQpos)
    (div_pos (sq_pos_of_pos (sub_pos.mpr levels)) positiveU)),?_⟩
  intro r i t unit steps
  have sameEnergy (j : ℕ) : dot (r j).direction (r j).direction=
      dot (r 0).direction (r 0).direction := by
    induction j with
    | zero => rfl
    | succ j ih => rw [(steps j).2]; exact (ObtuseReturnPressure.conserve_motion _ _).trans ih
  have energy (j : ℕ) : NormalizedEnergy (r j).direction := by
    unfold NormalizedEnergy
    rwa [sameEnergy j]
  have origin_hit (j : ℕ) : (r (j+1)).origin∈(ms (i j)).closedSegment := by
    rw [(steps j).2]
    exact (steps j).1.1.2.1
  have distance (j : ℕ) : MirrorSeparation.distance (r j).origin (r (j+1)).origin =
      t j*(|(r j).direction.1|+|(r j).direction.2|) := by
    rw [(steps j).2]
    exact ObtuseReturnPressure.flight_distance _ _ _ (steps j).1.1.1.le
  have distinct_next (j : ℕ) : i j≠i (j+1) := by
    intro same
    exact ObtuseProjectionTrimming.no_contact_from_own_segment
      (same ▸ origin_hit j) (steps (j+1)).1.1
  have speeds (j : ℕ) : |(r j).direction.1|≤2 ∧ |(r j).direction.2|≤2 := by
    exact coordinate_speed_bounds (energy j).2
  have lower_time (j : ℕ) (positive : 0<j) : L≤t j := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    have apart := gap (i a) (i (a+1)) (distinct_next a) _ (origin_hit a) _ (origin_hit (a+1))
    rw [distance] at apart
    obtain ⟨x,y⟩ := speeds (a+1)
    have time := (steps (a+1)).1.1.1.le
    have upper := mul_le_mul_of_nonneg_left (add_le_add x y) time
    change δ/4≤t (a+1)
    linarith only [apart,upper]
  have upper_time (j : ℕ) : t (j+1)≤U := by
    obtain ⟨a,b⟩ := box _ _ (origin_hit j)
    obtain ⟨c,d⟩ := box _ _ (origin_hit (j+1))
    simp at a b c d
    have upper : MirrorSeparation.distance (r (j+1)).origin (r (j+2)).origin ≤ 4*R := by
      unfold MirrorSeparation.distance
      linarith only [(abs_sub _ _).trans (add_le_add a c),(abs_sub _ _).trans (add_le_add b d)]
    rw [distance] at upper
    let v := (r (j+1)).direction
    obtain ⟨vX,vY⟩ := speeds (j+1)
    have x2 : v.1*v.1≤2*|v.1| := by
      have bound := mul_le_mul_of_nonneg_right vX (abs_nonneg v.1)
      change |v.1| * |v.1|≤2*|v.1| at bound
      rw [←pow_two,sq_abs,pow_two] at bound
      exact bound
    have y2 : v.2*v.2≤2*|v.2| := by
      have bound := mul_le_mul_of_nonneg_right vY (abs_nonneg v.2)
      change |v.2| * |v.2|≤2*|v.2| at bound
      rw [←pow_two,sq_abs,pow_two] at bound
      exact bound
    have unitV := (energy (j+1)).1
    change (1/2:ℝ)≤v.1*v.1+v.2*v.2 at unitV
    have minSpeed : 1≤4*(|v.1|+|v.2|) := by linarith only [unitV,x2,y2]
    have motion := mul_le_mul_of_nonneg_left minSpeed (steps (j+1)).1.1.1.le
    dsimp [v] at motion
    dsimp [U]
    linarith only [upper,motion,Rnonneg]
  have tilt_gain (j : ℕ) (afterFirst : 0<j) {b : ℝ}
      (rotation : ∀ v : Point, (1/2:ℝ)≤dot v v → b≤v.2^2+(reflected (ms (i j)) v).2^2) :
      L*b≤t j*(r j).direction.2^2+t (j+1)*(r (j+1)).direction.2^2 := by
    have gain := rotation (r j).direction (energy j).1
    have vnext : (r (j+1)).direction=reflected (ms (i j)) (r j).direction := by rw [(steps j).2]; rfl
    rw [←vnext] at gain
    have f := mul_le_mul_of_nonneg_right (lower_time j afterFirst) (sq_nonneg (r j).direction.2)
    have s := mul_le_mul_of_nonneg_right (lower_time (j+1) (by omega)) (sq_nonneg (r (j+1)).direction.2)
    have total := mul_le_mul_of_nonneg_left gain positiveL.le
    nlinarith only [f,s,total]
  have flat_gain (j : ℕ) {a b : ℝ} (m : base (ms (i j)) a) (k : base (ms (i (j+1))) b)
      (span : (b-a)^2=(K-H)^2) : (K-H)^2/U≤t (j+1)*(r (j+1)).direction.2^2 := by
    have y := level_at_closed_point m (origin_hit j)
    have z := level_at_closed_point k (origin_hit (j+1))
    rw [(steps (j+1)).2] at z
    change (r (j+1)).origin.2 + t (j+1)*(r (j+1)).direction.2=b at z
    rw [y] at z
    have same : t (j+1)*(r (j+1)).direction.2=b-a := by linarith only [z]
    have equation := congrArg (fun x : ℝ => x^2) same
    rw [span] at equation
    apply (div_le_iff₀ positiveU).mpr
    have bound := mul_le_mul_of_nonneg_right (upper_time j)
      (mul_nonneg (steps (j+1)).1.1.1.le (sq_nonneg (r (j+1)).direction.2))
    nlinarith only [equation,bound]
  intro j afterFirst
  have gain_nonneg (k : ℕ) : 0≤t k*(r k).direction.2^2 :=
    mul_nonneg (steps k).1.1.1.le (sq_nonneg _)
  have gP : γ≤L*βP := min_le_left _ _
  have gQ : γ≤L*βQ := (min_le_right _ _).trans (min_le_left _ _)
  have gFlat : γ≤(K-H)^2/U := (min_le_right _ _).trans (min_le_right _ _)
  have byTilt {b : ℝ} (gamma : γ≤L*b) {l : Fin n}
      (rotation : ∀ v : Point, (1/2:ℝ)≤dot v v → b≤v.2^2+(reflected (ms l) v).2^2) :
      (i j=l ∨ i (j+1)=l) →
      γ≤t j*(r j).direction.2^2+t (j+1)*(r (j+1)).direction.2^2+t (j+2)*(r (j+2)).direction.2^2 := by
    rintro (first | second)
    · have good := tilt_gain j afterFirst (first.symm ▸ rotation)
      linarith only [good,gain_nonneg (j+2),gamma]
    · have good := tilt_gain (j+1) (by omega) (second.symm ▸ rotation)
      change L*b≤t (j+1)*(r (j+1)).direction.2^2+t (j+2)*(r (j+2)).direction.2^2 at good
      linarith only [good,gain_nonneg j,gamma]
  by_cases findP : i j=P ∨ i (j+1)=P
  · exact byTilt gP tiltP findP
  by_cases findQ : i j=Q ∨ i (j+1)=Q
  · exact byTilt gQ tiltQ findQ
  have horizontal (k : ℕ) (whereAt : k=j ∨ k=j+1) : i k=C ∨ i k=D := by
    rcases complete (i k) with onP | onQ | onHorizontal
    · rcases whereAt with rfl | rfl
      · exact (findP (.inl onP)).elim
      · exact (findP (.inr onP)).elim
    · rcases whereAt with rfl | rfl
      · exact (findQ (.inl onQ)).elim
      · exact (findQ (.inr onQ)).elim
    · exact onHorizontal
  have middle : (K-H)^2/U≤t (j+1)*(r (j+1)).direction.2^2 := by
    rcases horizontal j (.inl rfl) with c | d <;>
      rcases horizontal (j+1) (.inr rfl) with c' | d'
    · exact (distinct_next j (c.trans c'.symm)).elim
    · exact flat_gain j (c.symm ▸ near) (d'.symm ▸ far) rfl
    · exact flat_gain j (d.symm ▸ far) (c'.symm ▸ near) (by ring)
    · exact (distinct_next j (d.trans d'.symm)).elim
  linarith only [middle,gFlat,gain_nonneg j,gain_nonneg (j+2)]

theorem uniform_vertical_flight_work {n : ℕ} (ms : Fin n → Mirror)
    {P Q C D : Fin n} {p q H K : ℝ} (leftNonzero : p≠0) (rightNonzero : q≠0)
    (levels : H<K) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ γ>0, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      dot (r 0).direction (r 0).direction=1 →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ j, 0<j →
      t j*(r j).direction.2^2 +
        t (j+1)*(r (j+1)).direction.2^2 + t (j+2)*(r (j+2)).direction.2^2 ≥ γ := by
  obtain ⟨γ,positive,bound⟩ := uniform_vertical_flight_work_in_energy_range ms leftNonzero rightNonzero
    levels left right near far complete different disjoint
  exact ⟨γ,positive,fun r i t unit => bound r i t (unit_in_energy_range unit)⟩

/-- Bounded vertical work requires a definite loss in each sufficiently
long block. The reference height is arbitrary. -/
theorem uniform_vertical_loss_in_energy_range {n : ℕ} (ms : Fin n → Mirror)
    {P Q C D : Fin n} {p q H K : ℝ} (leftNonzero : p≠0) (rightNonzero : q≠0)
    (levels : H<K) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (h : ℝ) :
    ∃ η>0, ∃ B : ℕ, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      NormalizedEnergy (r 0).direction →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ a : ℕ, ∃ j, a<j ∧ j≤a+B ∧ η<verticalLoss h (ms (i j)) (r j) (t j) := by
  obtain ⟨γ,γpos,work⟩ := uniform_vertical_flight_work_in_energy_range ms leftNonzero rightNonzero levels
    left right near far complete different disjoint
  obtain ⟨R,_,box⟩ := UnboundedCell.closed_mirror_box ms (0,h)
  obtain ⟨N,size⟩ := exists_nat_gt (8*R/γ)
  refine ⟨γ/6,div_pos γpos (by norm_num),3*N,?_⟩
  intro r i t unit steps a
  let W (j : ℕ) := verticalWork h (r j)
  have energy (j : ℕ) : dot (r j).direction (r j).direction≤1 := by
    induction j with
    | zero => exact unit.2
    | succ j ih => rw [(steps j).2]; exact (ObtuseReturnPressure.conserve_motion _ _).le.trans ih
  have bounded (j : ℕ) : |W (j+1)|≤2*R := by
    have hit : (r (j+1)).origin ∈ (ms (i j)).closedSegment := by
      rw [(steps j).2]
      exact (steps j).1.1.2.1
    have height := (box _ _ hit).2
    have speed : |(r (j+1)).direction.2|≤2 := by
      exact (coordinate_speed_bounds (energy (j+1))).2
    change |((r (j+1)).origin.2-h)*(r (j+1)).direction.2|≤2*R
    rw [abs_mul,mul_comm 2 R]
    exact mul_le_mul height speed (abs_nonneg _) (by positivity)
  have step (j : ℕ) : W (j+1)=W j + t j*(r j).direction.2^2 -
      verticalLoss h (ms (i j)) (r j) (t j) := by
    dsimp [W]
    rw [(steps j).2,vertical_work_step]
  by_contra! absent
  have jump (j : ℕ) (past : a<j) (within : j+2≤a+3*N) : γ/2≤W (j+3)-W j := by
    have lower := work r i t unit steps j (by omega)
    have first := absent j past (by omega)
    have second := absent (j+1) (by omega) (by omega)
    have third := absent (j+2) (by omega) within
    have newest := step (j+2)
    rw [show j+2+1=j+3 by omega] at newest
    have middle := step (j+1)
    rw [show j+1+1=j+2 by omega] at middle
    linarith only [lower,first,second,third,step j,middle,newest]
  have total (count : ℕ) (small : count≤N) :
      (count:ℝ)*(γ/2)≤W (a+1+3*count)-W (a+1) := by
    induction count with
    | zero => simp
    | succ count ih =>
      have old := ih (by omega)
      have next := jump (a+1+3*count) (by omega) (by omega)
      rw [show a+1+3*(count+1)=(a+1+3*count)+3 by omega, Nat.cast_succ]
      linarith only [old,next]
  have enough := (div_lt_iff₀ γpos).mp size
  have start := (abs_le.mp (bounded a)).1
  have finish := (abs_le.mp (bounded (a+3*N))).2
  rw [show a+3*N+1=a+1+3*N by omega] at finish
  linarith only [total N le_rfl,enough,start,finish]

theorem uniform_vertical_loss {n : ℕ} (ms : Fin n → Mirror)
    {P Q C D : Fin n} {p q H K : ℝ} (leftNonzero : p≠0) (rightNonzero : q≠0)
    (levels : H<K) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (h : ℝ) :
    ∃ η>0, ∃ B : ℕ, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      dot (r 0).direction (r 0).direction=1 →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ a : ℕ, ∃ j, a<j ∧ j≤a+B ∧ η<verticalLoss h (ms (i j)) (r j) (t j) := by
  obtain ⟨η,positive,B,bound⟩ := uniform_vertical_loss_in_energy_range ms leftNonzero rightNonzero
    levels left right near far complete different disjoint h
  exact ⟨η,positive,B,fun r i t unit => bound r i t (unit_in_energy_range unit)⟩

private theorem horizontal_vertical_loss {m : Mirror} {level h : ℝ} {r : Ray} {t : ℝ}
    (flat : base m level) (hit : ClosedContact r m t) :
    verticalLoss h m r t=2*(level-h)*r.direction.2 := by
  have height := level_at_closed_point flat hit.2.1
  have turn := reflected_base flat r.direction.1 r.direction.2
  rw [Prod.eta] at turn
  simp only [verticalLoss,height,turn]
  ring

private theorem inward_raises_vertical {m : Mirror} {k : ℝ} {v : Point}
    (line : side m k 0) (inward : 0<k*sideValue k v) :
    v.2<(reflected m v).2 := by
  have turn := AcuteCapRates.reflection line v.1 v.2
  rw [Prod.eta] at turn
  rw [turn]
  change v.2<v.2-k*AcuteCapRates.kick k v.1 v.2
  have step := AcuteCapRates.kick_eq k v.1 v.2
  have rate := congrArg (fun x : ℝ => -k*x) step
  change 0<k*(v.1-k*v.2) at inward
  have den : 0<1+k*k := AcuteCapRates.denom_pos k
  have positive : 0<(-k*AcuteCapRates.kick k v.1 v.2)*(1+k*k) := by
    nlinarith only [rate,inward]
  linarith only [pos_of_mul_pos_left positive den.le]

/-- If both tilted mirrors are hit inward, every long block either
arrives upward at the upper mirror or reaches a tilt strictly below
the lower horizontal support. Both alternatives have a positive
margin depending only on the layout at unit speed. -/
theorem uniform_upper_approach_or_low_tilt {n : ℕ} (ms : Fin n → Mirror)
    {P Q C D : Fin n} {p q H K : ℝ} (ordered : p<q) (leftNonzero : p≠0) (rightNonzero : q≠0)
    (levels : H<K) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ ε>0, ∃ B : ℕ, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      dot (r 0).direction (r 0).direction=1 →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      (∀ j, (i j=P → 0<p*sideValue p (r j).direction) ∧
        (i j=Q → 0<q*sideValue q (r j).direction)) →
      ∀ a : ℕ, ∃ j, a<j ∧ j≤a+B ∧
        ((i j=D ∧ ε<(r j).direction.2) ∨
          ((i j=P ∨ i j=Q) ∧ (r (j+1)).origin.2 < H-ε)) := by
  have different := ObtuseFourReturns.distinct_layout ms P Q C D p q H K levels ordered
    complete left right near far
  obtain ⟨η,ηpos,B,pressure⟩ := uniform_vertical_loss ms leftNonzero rightNonzero levels
    left right near far complete different disjoint H
  let ε := min (η/4) (η/(2*(K-H)))
  have denominator : 0<2*(K-H) := by linarith only [levels]
  refine ⟨ε,lt_min (div_pos ηpos (by norm_num)) (div_pos ηpos denominator),B,?_⟩
  intro r i t unit steps inward a
  have energy (j : ℕ) : dot (r j).direction (r j).direction=1 := by
    induction j with
    | zero => exact unit
    | succ j ih => rw [(steps j).2]; exact (ObtuseReturnPressure.conserve_motion _ _).trans ih
  obtain ⟨j,afterA,inBlock,loss⟩ := pressure r i t unit steps a
  refine ⟨j,afterA,inBlock,?_⟩
  have low {k : ℝ} (line : side (ms (i j)) k 0) (inward : 0<k*sideValue k (r j).direction) :
      (r (j+1)).origin.2<H-ε := by
    let y := (r (j+1)).origin.2
    let Δ := (r (j+1)).direction.2-(r j).direction.2
    have Δpos : 0<Δ := by
      dsimp [Δ]
      rw [(steps j).2]
      exact sub_pos.mpr (inward_raises_vertical line inward)
    have atY : verticalLoss H (ms (i j)) (r j) (t j)=(H-y)*Δ := by
      dsimp [y,Δ,verticalLoss]
      rw [(steps j).2]
      dsimp [afterHit]
      ring
    have product : η<(H-y)*Δ := atY ▸ loss
    have height : 0<H-y := pos_of_mul_pos_left (ηpos.trans product) Δpos.le
    have before : |(r j).direction.2|≤2 := by
      simpa only [show (1:ℝ)+1=2 by norm_num] using (ObtusePhaseTermination.speed_bound (energy j)).2
    have after : |(r (j+1)).direction.2|≤2 := by
      simpa only [show (1:ℝ)+1=2 by norm_num] using (ObtusePhaseTermination.speed_bound (energy (j+1))).2
    have bound : Δ≤4 := by
      dsimp [Δ]
      linarith only [(abs_le.mp before).1,(abs_le.mp after).2]
    have stronger := mul_le_mul_of_nonneg_left bound height.le
    have epsBound : ε≤η/4 := min_le_left _ _
    linarith only [product,stronger,epsBound]
  rcases complete (i j) with atP | atQ | atC | atD
  · exact .inr ⟨.inl atP,low (atP.symm ▸ left) ((inward j).1 atP)⟩
  · exact .inr ⟨.inr atQ,low (atQ.symm ▸ right) ((inward j).2 atQ)⟩
  · have zero := horizontal_vertical_loss (h := H) (atC.symm ▸ near) (steps j).1.1
    rw [zero,sub_self,mul_zero,zero_mul] at loss
    exact (ηpos.not_gt loss).elim
  · have farLoss := horizontal_vertical_loss (h := H) (atD.symm ▸ far) (steps j).1.1
    rw [farLoss] at loss
    have speed : η/(2*(K-H))<(r j).direction.2 := (div_lt_iff₀ denominator).mpr (by rwa [mul_comm])
    exact .inl ⟨atD,(min_le_right _ _).trans_lt speed⟩

/-- A generic source in a hypothetical four-mirror trap forces
these two alternatives throughout every unit-speed launch. -/
theorem trapped_source_needs_upper_approach_or_low_tilt {n : ℕ} (ms : Fin n → Mirror)
    {P Q C D : Fin n} {p q H K x y : ℝ} (pneg : p<0) (qpos : 0<q)
    (obtuse : 1+p*q≤0) (height : 0<y) (below : y<H) (levels : H<K)
    (west : p*y<x) (east : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (apex : (0,0)∈(ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ∃ ε>0, ∃ B : ℕ, ∀ v : Point, dot v v=1 →
      ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
        r 0=⟨(x,y),v⟩ ∧
        (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) ∧
        ∀ a : ℕ, ∃ j, a<j ∧ j≤a+B ∧
          ((i j=D ∧ ε<(r j).direction.2) ∨
            ((i j=P ∨ i j=Q) ∧ (r (j+1)).origin.2 < H-ε)) := by
  obtain ⟨ε,positive,B,recurrent⟩ := uniform_upper_approach_or_low_tilt ms (pneg.trans qpos)
    pneg.ne qpos.ne' levels left right near far complete disjoint
  refine ⟨ε,positive,B,?_⟩
  intro v unit
  have moving : v≠(0,0) := by
    intro stationary
    norm_num [stationary,dot] at unit
  obtain ⟨r,i,t,start,steps⟩ := closed_infinite_path (ms := ms) (start := ⟨(x,y),v⟩)
    moving (fun escape => trapped ⟨v,moving,escape⟩)
  refine ⟨r,i,t,start,steps,recurrent r i t (by simpa only [start] using unit) steps ?_⟩
  intro j
  have path := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps 0 j
  rw [Nat.zero_add,start] at path
  obtain ⟨_,incidence⟩ := generic_reflecting_trap_region_and_incidence ms P Q C D p q H K x y
    pneg qpos obtuse height below levels west east complete left right near far apex disjoint
    generic trapped moving path
  exact ⟨fun atP => incidence (steps j).1 (.inl rfl) (atP.symm ▸ left),
    fun atQ => incidence (steps j).1 (.inr rfl) (atQ.symm ▸ right)⟩

/-- A tilt dissipates vertical work about the level H only when
the vertical kick points away from the contact's side of that level. -/
def TiltPressureContact (k H margin y : ℝ) (v : Point) : Prop :=
  (y<H-margin ∧ 0<k*sideValue k v) ∨
  (H+margin<y ∧ k*sideValue k v<0)

private theorem tilted_vertical_change {m : Mirror} {k : ℝ}
    (line : side m k 0) (v : Point) :
    (reflected m v).2-v.2 = 2*(k*sideValue k v)/(1+k*k) := by
  have turn := AcuteCapRates.reflection line v.1 v.2
  rw [Prod.eta] at turn
  rw [turn]
  dsimp [AcuteCapRates.turn,AcuteCapRates.kick,sideValue]
  field_simp [(AcuteCapRates.denom_pos k).ne']
  ring

private theorem tilted_pressure_of_loss {m : Mirror} {k H η t : ℝ} {r : Ray}
    (line : side m k 0) (positive : 0<η) (substantial : η<verticalLoss H m r t)
    (unit : dot r.direction r.direction≤1) :
    TiltPressureContact k H (η/4) (advance r.origin r.direction t).2 r.direction := by
  let y := (advance r.origin r.direction t).2
  let δ := (reflected m r.direction).2-r.direction.2
  have equation : verticalLoss H m r t=(H-y)*δ := by
    dsimp [verticalLoss,y,δ]
    ring
  rw [equation] at substantial
  have product : 0<(H-y)*δ := positive.trans substantial
  have reflectedUnit := (ObtuseReturnPressure.conserve_motion m r.direction).le.trans unit
  have before : |r.direction.2|≤2 := by
    exact (coordinate_speed_bounds unit).2
  have after : |(reflected m r.direction).2|≤2 := by
    exact (coordinate_speed_bounds reflectedUnit).2
  have absolute : |δ|≤4 := by
    dsimp [δ]
    linarith only [(abs_sub _ _).trans (add_le_add after before)]
  have lossBound : η < |H-y| * 4 := by
    have magnitude := mul_le_mul_of_nonneg_left absolute (abs_nonneg (H-y))
    rw [←abs_mul,abs_of_pos product] at magnitude
    exact substantial.trans_le magnitude
  have signs : 0<δ ↔ 0<k*sideValue k r.direction := by
    change 0<(reflected m r.direction).2-r.direction.2 ↔ _
    rw [tilted_vertical_change line,lt_div_iff₀ (AcuteCapRates.denom_pos k),zero_mul,
      mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2)]
  rcases mul_pos_iff.mp product with ⟨low,up⟩ | ⟨high,down⟩
  · rw [abs_of_pos low] at lossBound
    exact .inl ⟨by linarith only [lossBound],signs.mp up⟩
  · rw [abs_of_neg high] at lossBound
    have opposite : k*sideValue k r.direction<0 := by
      have δform : δ=2*(k*sideValue k r.direction)/(1+k*k) :=
        tilted_vertical_change line r.direction
      rw [δform,div_lt_iff₀ (AcuteCapRates.denom_pos k),zero_mul] at down
      linarith only [down]
    exact .inr ⟨by linarith only [lossBound],opposite⟩

/-- Includes exterior tilted hits, so a lower or upper tilt event
is required for an individual trapped ray without an incidence assumption. -/
theorem uniform_pressure_contacts {n : ℕ} (ms : Fin n → Mirror)
    {P Q C D : Fin n} {p q H K : ℝ} (ordered : p<q) (leftNonzero : p≠0) (rightNonzero : q≠0)
    (levels : H<K) (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ margin>0, ∃ B : ℕ, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      NormalizedEnergy (r 0).direction →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ a : ℕ, ∃ j, a<j ∧ j≤a+B ∧
        ((i j=D ∧ 0<(r j).direction.2) ∨
         (i j=P ∧ TiltPressureContact p H margin (r (j+1)).origin.2 (r j).direction) ∨
         (i j=Q ∧ TiltPressureContact q H margin (r (j+1)).origin.2 (r j).direction)) := by
  have different := ObtuseFourReturns.distinct_layout ms P Q C D p q H K levels ordered
    complete left right near far
  obtain ⟨η,ηpos,B,pressure⟩ := uniform_vertical_loss_in_energy_range ms leftNonzero rightNonzero levels
    left right near far complete different disjoint H
  refine ⟨η/4,div_pos ηpos (by norm_num),B,?_⟩
  intro r i t unit steps a
  have energy (j : ℕ) : dot (r j).direction (r j).direction≤1 := by
    induction j with
    | zero => exact unit.2
    | succ j ih => rw [(steps j).2]; exact (ObtuseReturnPressure.conserve_motion _ _).le.trans ih
  obtain ⟨j,afterA,inBlock,loss⟩ := pressure r i t unit steps a
  refine ⟨j,afterA,inBlock,?_⟩
  have tilt {k : ℝ} (form : side (ms (i j)) k 0) :
      TiltPressureContact k H (η/4) (r (j+1)).origin.2 (r j).direction := by
    rw [(steps j).2]
    exact tilted_pressure_of_loss form ηpos loss (energy j)
  rcases complete (i j) with atP | atQ | atC | atD
  · exact .inr (.inl ⟨atP,tilt (atP.symm ▸ left)⟩)
  · exact .inr (.inr ⟨atQ,tilt (atQ.symm ▸ right)⟩)
  · have zero := horizontal_vertical_loss (h := H) (atC.symm ▸ near) (steps j).1.1
    rw [zero,sub_self,mul_zero,zero_mul] at loss
    exact (ηpos.not_gt loss).elim
  · rw [horizontal_vertical_loss (h := H) (atD.symm ▸ far) (steps j).1.1] at loss
    exact .inl ⟨atD,pos_of_mul_pos_right (ηpos.trans loss) (by linarith only [levels])⟩

#print axioms uniform_pressure_contacts
#print axioms vertical_work_step
#print axioms uniform_vertical_flight_work
#print axioms uniform_vertical_loss
#print axioms uniform_upper_approach_or_low_tilt
#print axioms trapped_source_needs_upper_approach_or_low_tilt

end OMA.S_mo_286155.ObtuseVerticalPressure
