import ObtuseGeneralHorizontalProbe

namespace OMA.S_mo_286155.ObtuseReflectingTiltRuns

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorTipConventions

private theorem horizontal_transport {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)} {r a : Ray}
    (path : ClosedFollows ms w r a) (flat : ∀ i ∈ w, ∃ h, base (ms i) h) :
    a.direction.1=r.direction.1 ∧ (a.direction.2=r.direction.2 ∨ a.direction.2= -r.direction.2) := by
  induction path with
  | nil => exact ⟨rfl,.inl rfl⟩
  | @hit i t rest r a first tail ih =>
    obtain ⟨x,y⟩ := ih (fun j member => flat j (List.mem_cons_of_mem _ member))
    obtain ⟨h,line⟩ := flat i (by simp)
    have turn := reflected_base line r.direction.1 r.direction.2
    rw [Prod.eta] at turn
    have xEq := congrArg Prod.fst turn
    have yEq := congrArg Prod.snd turn
    change (afterHit r (ms i) t).direction.1=r.direction.1 at xEq
    change (afterHit r (ms i) t).direction.2= -r.direction.2 at yEq
    refine ⟨x.trans xEq,?_⟩
    rcases y with fixed | flipped
    · exact .inr (fixed.trans yEq)
    · exact .inl (by rw [flipped,yEq,neg_neg])

private theorem closed_path_energy {n : ℕ} {ms : Fin n → Mirror} {w : List (Fin n)} {r a : Ray}
    (path : ClosedFollows ms w r a) : dot a.direction a.direction=dot r.direction r.direction := by
  induction path with
  | nil => rfl
  | @hit i t rest r a first tail ih =>
    exact ih.trans (ObtuseReturnPressure.conserve_motion (ms i) r.direction)

/-- Between consecutive inward visits to the same tilted support,
horizontal reflections must reverse the vertical component. -/
theorem reflecting_same_support_return {n : ℕ} {ms : Fin n → Mirror} {i : Fin n} {k t : ℝ}
    {r b : Ray} {w : List (Fin n)} (line : side (ms i) k 0)
    (path : ClosedFollows ms w (afterHit r (ms i) t) b)
    (flat : ∀ l ∈ w, ∃ h, base (ms l) h)
    (before : 0<k*sideValue k r.direction) (again : 0<k*sideValue k b.direction) :
    b.direction.2<0 ∧ b.direction=
      ((AcuteCapRates.turn k r.direction.1 r.direction.2).1,
       -(AcuteCapRates.turn k r.direction.1 r.direction.2).2) := by
  let a := afterHit r (ms i) t
  have away : k*sideValue k a.direction<0 := by
    change k*sideValue k (reflected (ms i) r.direction)<0
    rw [own_turn line,mul_neg]
    exact neg_lt_zero.mpr before
  obtain ⟨flatX,flatY⟩ := horizontal_transport path flat
  have reversed := flatY.resolve_left (fun same => by
    have parts : b.direction=a.direction := Prod.ext flatX same
    rw [parts] at again
    exact lt_asymm again away)
  have upward : 0<a.direction.2 := by
    change 0<k*(b.direction.1-k*b.direction.2) at again
    rw [flatX,reversed] at again
    change k*(a.direction.1-k*a.direction.2)<0 at away
    have measured : 0<2*k*k*a.direction.2 := by nlinarith only [again,away]
    exact pos_of_mul_pos_right measured (by nlinarith only [mul_self_nonneg k])
  have actual : a.direction=AcuteCapRates.turn k r.direction.1 r.direction.2 := by
    change reflected (ms i) r.direction=_
    have turn := AcuteCapRates.reflection line r.direction.1 r.direction.2
    rwa [Prod.eta] at turn
  refine ⟨reversed ▸ neg_lt_zero.mpr upward,?_⟩
  rw [←actual]
  exact Prod.ext flatX reversed

private noncomputable def signedHorizontal (k : ℝ) (v : Point) : ℝ :=
  if 0<k then v.1 else -v.1

private theorem signed_unit {k : ℝ} {v : Point} (energy : dot v v=1) :
    signedHorizontal k v * signedHorizontal k v + (-v.2)*(-v.2)=1 := by
  change v.1*v.1+v.2*v.2=1 at energy
  unfold signedHorizontal
  split <;> nlinarith only [energy]

private theorem phase_rotation {k : ℝ} {v w : Point}
    (step : w=((AcuteCapRates.turn k v.1 v.2).1,-(AcuteCapRates.turn k v.1 v.2).2)) :
    let X := signedHorizontal k v
    let Y := -v.2
    let U := signedHorizontal k w
    let V := -w.2
    let D := 1+k*k
    D*U=(k*k-1)*X-2 * |k| * Y ∧
      D*V=2 * |k| * X+(k*k-1)*Y ∧
      Y+V= |k| * (X-U) := by
  let J := AcuteCapRates.kick k v.1 v.2
  have law : J*(1+k*k)=2*(k*v.2-v.1) := AcuteCapRates.kick_eq _ _ _
  have xNext : w.1=v.1+J := congrArg Prod.fst step
  have yNext : w.2= -(v.2-k*J) := congrArg Prod.snd step
  have scale := congrArg (fun a : ℝ => k*a) law
  by_cases positive : 0<k
  · simp only [signedHorizontal,if_pos positive,abs_of_pos positive,xNext,yNext]
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [law,scale]
  · simp only [signedHorizontal,if_neg positive,abs_of_nonpos (le_of_not_gt positive),xNext,yNext]
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [law,scale]

private noncomputable def arcPosition (x depth : ℝ) : ℝ :=
  x+(if 0≤x then 1-depth else depth-1)

private theorem square_le_one_bounds {x : ℝ} (unit : x*x≤1) : -1≤x ∧ x≤1 := by
  constructor
  · by_contra! small
    have product := mul_pos_of_neg_of_neg (show x+1<0 by linarith only [small])
      (show x-1<0 by linarith only [small])
    nlinarith only [unit,product]
  · by_contra! large
    have product := mul_pos (show 0<x+1 by linarith only [large]) (sub_pos.mpr large)
    nlinarith only [unit,product]

private theorem arc_bounds {x y : ℝ} (unit : x*x+y*y=1) (depth : 0≤y) :
    -2≤arcPosition x y ∧ arcPosition x y≤2 := by
  have xRange := square_le_one_bounds (by nlinarith only [unit,mul_self_nonneg y] : x*x≤1)
  have yRange := square_le_one_bounds (by nlinarith only [unit,mul_self_nonneg x] : y*y≤1)
  unfold arcPosition
  split <;> constructor <;> linarith only [xRange.1,xRange.2,yRange.2,depth]

private theorem arc_drop {x y u v : ℝ} (old : x*x+y*y=1) (new : u*u+v*v=1)
    (yPos : 0≤y) (vPos : 0≤v) (decrease : u≤x) :
    |x-u|+|y-v|≤arcPosition x y-arcPosition u v := by
  rw [abs_of_nonneg (sub_nonneg.mpr decrease)]
  unfold arcPosition
  by_cases xPos : 0≤x <;> by_cases uPos : 0≤u
  · have xSquares := mul_nonneg (sub_nonneg.mpr decrease) (add_nonneg xPos uPos)
    have depth : y≤v := by
      by_contra! reversed
      have d := mul_pos (sub_pos.mpr reversed) (add_pos_of_pos_of_nonneg (vPos.trans_lt reversed) vPos)
      nlinarith only [old,new,xSquares,d]
    rw [if_pos xPos,if_pos uPos,abs_of_nonpos (sub_nonpos.mpr depth)]
    linarith
  · have yRange := square_le_one_bounds (by nlinarith only [old,mul_self_nonneg x] : y*y≤1)
    have vRange := square_le_one_bounds (by nlinarith only [new,mul_self_nonneg u] : v*v≤1)
    rw [if_pos xPos,if_neg uPos]
    rcases le_total y v with increasing | decreasing
    · rw [abs_of_nonpos (sub_nonpos.mpr increasing)]
      linarith only [vRange.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr decreasing)]
      linarith only [yRange.2]
  · exact (not_le_of_gt (lt_of_not_ge xPos) (uPos.trans decrease)).elim
  · have xSquares := mul_nonneg (sub_nonneg.mpr decrease)
      (neg_nonneg.mpr (add_nonpos (le_of_not_ge uPos) (le_of_not_ge xPos)))
    have depth : v≤y := by
      by_contra! reversed
      have d := mul_pos (sub_pos.mpr reversed) (add_pos_of_pos_of_nonneg (yPos.trans_lt reversed) yPos)
      nlinarith only [old,new,xSquares,d]
    rw [if_neg xPos,if_neg uPos,abs_of_nonneg (sub_nonneg.mpr depth)]
    linarith

private theorem rotation_chord {k : ℝ} {v w : Point} (unit : dot v v=1)
    (step : w=((AcuteCapRates.turn k v.1 v.2).1,-(AcuteCapRates.turn k v.1 v.2).2)) :
    (1+k*k)*((signedHorizontal k v-signedHorizontal k w)^2+((-v.2)-(-w.2))^2)=4 := by
  let J := AcuteCapRates.kick k v.1 v.2
  have law : J*(1+k*k)=2*(k*v.2-v.1) := AcuteCapRates.kick_eq _ _ _
  have xNext : w.1=v.1+J := congrArg Prod.fst step
  have yNext : w.2= -(v.2-k*J) := congrArg Prod.snd step
  have horizontal : (signedHorizontal k v-signedHorizontal k w)^2=(v.1-w.1)^2 := by
    unfold signedHorizontal
    by_cases positive : 0<k
    · simp [if_pos positive]
    · simp only [if_neg positive]
      ring
  change v.1*v.1+v.2*v.2=1 at unit
  rw [horizontal,xNext,yNext]
  calc
    _ = (J*(1+k*k))*(J*(1+k*k)-4*k*v.2)+4*v.2*v.2*(1+k*k) := by ring
    _ = 4*(v.1*v.1+v.2*v.2) := by rw [law]; ring
    _ = 4 := by rw [unit]; norm_num

private theorem arc_step_cost {k C : ℝ} (Cnonneg : 0≤C) (scale : 1+k*k≤C*C)
    {v w : Point} (oldE : dot v v=1) (newE : dot w w=1)
    (vDown : v.2<0) (wDown : w.2<0)
    (step : w=((AcuteCapRates.turn k v.1 v.2).1,-(AcuteCapRates.turn k v.1 v.2).2)) :
    2≤C*(arcPosition (signedHorizontal k v) (-v.2)-arcPosition (signedHorizontal k w) (-w.2)) := by
  let X := signedHorizontal k v
  let U := signedHorizontal k w
  let Y := -v.2
  let V := -w.2
  have phase := (phase_rotation step).2.2
  change Y+V= |k| * (X-U) at phase
  have dx : U≤X := by
    have positive : 0< |k| * (X-U) := by rw [←phase]; linarith only [vDown,wDown]
    exact (sub_pos.mp (pos_of_mul_pos_right positive (abs_nonneg k))).le
  have vUnit : X*X+Y*Y=1 := signed_unit oldE
  have wUnit : U*U+V*V=1 := signed_unit newE
  have yPos : 0≤Y := neg_nonneg.mpr vDown.le
  have zPos : 0≤V := neg_nonneg.mpr wDown.le
  let L := |X-U| + |Y-V|
  have nonneg : 0≤L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have varies : L≤arcPosition X Y-arcPosition U V := arc_drop vUnit wUnit yPos zPos dx
  have distance : (X-U)^2+(Y-V)^2≤L*L := by
    dsimp only [L]
    nlinarith only [sq_abs (X-U),sq_abs (Y-V),mul_nonneg (abs_nonneg (X-U)) (abs_nonneg (Y-V))]
  have comparison : 4≤(C*L)*(C*L) := by
    calc
      4 = (1+k*k)*((X-U)^2+(Y-V)^2) := (rotation_chord oldE step).symm
      _ ≤ (C*C)*(L*L) := mul_le_mul scale distance
        (add_nonneg (sq_nonneg (X-U)) (sq_nonneg (Y-V))) (mul_self_nonneg C)
      _ = _ := by ring
  have necessary : 2≤C*L := by
    by_contra! short
    have factor := mul_pos (sub_pos.mpr short)
      (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ)<2) (mul_nonneg Cnonneg nonneg))
    nlinarith only [comparison,factor]
  exact necessary.trans (mul_le_mul_of_nonneg_left varies Cnonneg)

private theorem downward_velocity_run_bound {k C : ℝ} (Cnonneg : 0≤C) (scale : 1+k*k≤C*C)
    (v : ℕ → Point) (N : ℕ) (energy : ∀ j≤N, dot (v j) (v j)=1)
    (down : ∀ j≤N, (v j).2<0)
    (step : ∀ j<N, v (j+1)=((AcuteCapRates.turn k (v j).1 (v j).2).1,
      -(AcuteCapRates.turn k (v j).1 (v j).2).2)) :
    (N:ℝ)≤2*C := by
  let P (j : ℕ) := arcPosition (signedHorizontal k (v j)) (-(v j).2)
  have endBound (j : ℕ) (inside : j≤N) : -2≤P j ∧ P j≤2 :=
    arc_bounds (signed_unit (energy j inside)) (neg_nonneg.mpr (down j inside).le)
  have cost (j : ℕ) (before : j<N) : 2≤C*(P j-P (j+1)) :=
    arc_step_cost Cnonneg scale (energy j before.le) (energy (j+1) before)
      (down j before.le) (down (j+1) before) (step j before)
  have sum (j : ℕ) (before : j≤N) : 2*(j:ℝ)≤C*(P 0-P j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prior := Nat.lt_of_succ_le before
      rw [Nat.cast_succ]
      linarith only [ih prior.le,cost j prior]
  have hits := sum N le_rfl
  have range : P 0-P N≤4 := by linarith only [(endBound 0 (Nat.zero_le _)).2,(endBound N le_rfl).1]
  linarith only [hits,mul_le_mul_of_nonneg_left range Cnonneg]

private theorem shallow_step_changes_sign {k : ℝ} (shallow : |k|≤1)
    {v w : Point} (vDown : v.2<0) (wDown : w.2<0)
    (step : w=((AcuteCapRates.turn k v.1 v.2).1,-(AcuteCapRates.turn k v.1 v.2).2)) :
    0<signedHorizontal k v ∧ signedHorizontal k w<0 := by
  let X := signedHorizontal k v
  let U := signedHorizontal k w
  let Y := -v.2
  let V := -w.2
  let D := 1+k*k
  obtain ⟨xEq,yEq,_⟩ := phase_rotation step
  have Dpos : 0<D := AcuteCapRates.denom_pos k
  have yPos : 0<Y := neg_pos.mpr vDown
  have vPos : 0<V := neg_pos.mpr wDown
  have squared : k*k≤1 := by
    have prod := mul_nonneg (sub_nonneg.mpr shallow) (add_nonneg zero_le_one (abs_nonneg k))
    nlinarith only [prod,sq_abs k]
  have xPos : 0<X := by
    by_contra! nonpositive
    have nonpos := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*|k|) nonpositive)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr squared) yPos.le)
    exact (mul_pos Dpos vPos).not_ge (yEq.symm ▸ nonpos)
  have scalePos : 0<2*|k| := by
    by_contra! notPositive
    have zero : (2:ℝ)*|k|=0 := le_antisymm notPositive (by positivity)
    rw [zero,zero_mul,zero_add] at yEq
    exact (mul_pos Dpos vPos).not_ge (yEq.symm ▸
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr squared) yPos.le)
  have next : D*U<0 := by
    rw [xEq]
    exact sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr squared) xPos.le).trans_lt
      (mul_pos scalePos yPos))
  refine ⟨xPos,?_⟩
  by_contra! nonnegative
  exact next.not_ge (mul_nonneg Dpos.le nonnegative)

private theorem shallow_no_two_downward_returns {k : ℝ} (shallow : |k|≤1)
    {a b c : Point} (aDown : a.2<0) (bDown : b.2<0) (cDown : c.2<0)
    (ab : b=((AcuteCapRates.turn k a.1 a.2).1,-(AcuteCapRates.turn k a.1 a.2).2))
    (bc : c=((AcuteCapRates.turn k b.1 b.2).1,-(AcuteCapRates.turn k b.1 b.2).2)) : False := by
  have first := (shallow_step_changes_sign shallow aDown bDown ab).2
  have second := (shallow_step_changes_sign shallow bDown cDown bc).1
  exact lt_asymm first second

/-- For reflecting tips, bound a whole run of inward hits on one
tilted support with arbitrary blocks of horizontal reflections
between them. At unit speed, any nonnegative C with C² ≥ 1+k²
gives at most 1+2C transitions between consecutive tilted hits.
At a shallow tilt |k| ≤ 1 there are at most two transitions, or
one if the first arrival already points downward. -/
theorem reflecting_same_support_bounds {n : ℕ} {ms : Fin n → Mirror} {k : ℝ}
    (r : ℕ → Ray) (N : ℕ)
    (incidence : ∀ j≤N, 0<k*sideValue k (r j).direction)
    (legs : ∀ j<N, ∃ (i : Fin n) (t : ℝ) (w : List (Fin n)),
      ClosedFirst ms (r j) i t ∧ side (ms i) k 0 ∧
      ClosedFollows ms w (afterHit (r j) (ms i) t) (r (j+1)) ∧
      (∀ l ∈ w, ∃ h, base (ms l) h)) :
    (∀ C : ℝ, 0≤C → 1+k*k≤C*C → dot (r 0).direction (r 0).direction=1 → (N:ℝ)≤1+2*C) ∧
      (|k|≤1 → N≤2 ∧ ((r 0).direction.2<0 → N≤1)) := by
  have transform (j : ℕ) (before : j<N) :
      (r (j+1)).direction.2<0 ∧ (r (j+1)).direction=
        ((AcuteCapRates.turn k (r j).direction.1 (r j).direction.2).1,
          -(AcuteCapRates.turn k (r j).direction.1 (r j).direction.2).2) := by
    obtain ⟨_,_,_,_,line,path,flat⟩ := legs j before
    exact reflecting_same_support_return line path flat (incidence j before.le) (incidence (j+1) before)
  constructor
  · intro C nonnegative scale energy
    have unit (j : ℕ) (inside : j≤N) : dot (r j).direction (r j).direction=1 := by
      induction j with
      | zero => exact energy
      | succ j ih =>
        have before := Nat.lt_of_succ_le inside
        obtain ⟨_,_,_,first,_,path,_⟩ := legs j before
        exact (closed_path_energy (.hit first path)).trans (ih before.le)
    cases N with
    | zero => simp only [Nat.cast_zero]; linarith only [nonnegative]
    | succ M =>
      let v (j : ℕ) := (r (j+1)).direction
      have energyV (j : ℕ) (within : j≤M) : dot (v j) (v j)=1 :=
        unit (j+1) (Nat.succ_le_succ within)
      have downV (j : ℕ) (within : j≤M) : (v j).2<0 :=
        (transform j (Nat.lt_succ_of_le within)).1
      have stepV (j : ℕ) (before : j<M) : v (j+1)=
          ((AcuteCapRates.turn k (v j).1 (v j).2).1,-(AcuteCapRates.turn k (v j).1 (v j).2).2) :=
        (transform (j+1) (Nat.succ_lt_succ before)).2
      have bound := downward_velocity_run_bound nonnegative scale v M energyV downV stepV
      rw [Nat.cast_succ]
      linarith only [bound]
  · intro shallow
    constructor
    · by_contra! tooMany
      obtain ⟨down1,_⟩ := transform 0 (by omega)
      obtain ⟨down2,step12⟩ := transform 1 (by omega)
      obtain ⟨down3,step23⟩ := transform 2 (by omega)
      exact shallow_no_two_downward_returns shallow down1 down2 down3 step12 step23
    · intro down0
      by_contra! tooMany
      obtain ⟨down1,step01⟩ := transform 0 (by omega)
      obtain ⟨down2,step12⟩ := transform 1 (by omega)
      exact shallow_no_two_downward_returns shallow down0 down1 down2 step01 step12

#print axioms reflecting_same_support_return
#print axioms reflecting_same_support_bounds

private theorem reflection_count_square_bound {k : ℝ} {N : ℕ}
    (bound : ∀ C : ℝ, 0≤C → 1+k*k≤C*C → (N:ℝ)≤1+2*C) :
    ((N:ℝ)-1)^2≤4*(1+k*k) := by
  cases N with
  | zero =>
    norm_num
    nlinarith only [mul_self_nonneg k]
  | succ N =>
    by_contra! tooLong
    rw [Nat.cast_succ] at tooLong
    let A : ℝ := (N:ℝ)/2
    let D : ℝ := 1+k*k
    have dPos : 0<D := AcuteCapRates.denom_pos k
    have aNonneg : 0≤A := by dsimp [A]; positivity
    have big : D<A*A := by
      change 1+k*k<(N:ℝ)/2*((N:ℝ)/2)
      nlinarith only [tooLong]
    have aPos : 0<A := by
      by_contra! nonpositive
      have zero := le_antisymm nonpositive aNonneg
      rw [zero,mul_zero] at big
      exact (lt_asymm big dPos).elim
    let C := (A+D/A)/2
    have less : D/A<A := (div_lt_iff₀ aPos).mpr big
    have nonneg : 0≤C := (div_pos (add_pos aPos (div_pos dPos aPos)) (by norm_num)).le
    have square : D≤C*C := by
      have exactProduct : (D/A)*A=D := div_mul_cancel₀ _ aPos.ne'
      have identity : C*C-D=((A-D/A)/2)^2 := by
        dsimp [C]
        nlinarith only [exactProduct]
      linarith only [identity,sq_nonneg ((A-D/A)/2)]
    have count := bound C nonneg square
    rw [Nat.cast_succ] at count
    have twoA : 2*A=(N:ℝ) := by dsimp [A]; ring
    have twoC : 2*C=A+D/A := by dsimp [C]; ring
    linarith only [count,twoA,twoC,less]

/-- The subword of an indexed reflecting-tip trajectory starting at a given hit. -/
theorem indexed_closed_block {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    (start count : ℕ) :
    ClosedFollows ms ((List.range' start count).map i) (r start) (r (start+count)) := by
  induction count generalizing start with
  | zero => simpa using ClosedFollows.nil (ms := ms) (r start)
  | succ count ih =>
    rw [List.range'_succ,List.map_cons]
    have tail := ih (start+1)
    rw [show start+1+count=start+(count+1) by omega] at tail
    exact .hit (steps start).1 (by simpa only [(steps start).2] using tail)

/-- Apply the same-support bounds directly to a run indexed by its
tilted visits in a reflecting-tip trajectory. A shallow support
admits at most three such visits in one run, or two if the first
arrival is already downward. -/
theorem reflecting_indexed_same_support_bounds {n : ℕ} {ms : Fin n → Mirror} {k : ℝ}
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    (visits : ℕ → ℕ) (N : ℕ)
    (increasing : ∀ j<N, visits j<visits (j+1))
    (support : ∀ j≤N, side (ms (i (visits j))) k 0)
    (incidence : ∀ j≤N, 0<k*sideValue k (r (visits j)).direction)
    (flat : ∀ j<N, ∀ l, visits j<l → l<visits (j+1) → ∃ h, base (ms (i l)) h) :
    (dot (r (visits 0)).direction (r (visits 0)).direction=1 →
      ((N:ℝ)-1)^2≤4*(1+k*k)) ∧
      (|k|≤1 → N≤2 ∧ ((r (visits 0)).direction.2<0 → N≤1)) := by
  have bounds := reflecting_same_support_bounds (fun j => r (visits j)) N incidence (by
    intro j before
    let start := visits j+1
    let count := visits (j+1)-start
    have atLeast : start≤visits (j+1) := increasing j before
    have last : start+count=visits (j+1) := Nat.add_sub_of_le atLeast
    have path := indexed_closed_block r i t steps start count
    rw [last] at path
    refine ⟨i (visits j),t (visits j),(List.range' start count).map i,
      (steps (visits j)).1,support j before.le,?_,?_⟩
    · simpa only [start,(steps (visits j)).2] using path
    · intro l member
      obtain ⟨a,inside,rfl⟩ := List.mem_map.mp member
      have range := List.mem_range'.mp inside
      exact flat j before a (by omega) (by omega))
  refine ⟨?_,bounds.2⟩
  intro energy
  exact reflection_count_square_bound (fun C nonnegative scale => bounds.1 C nonnegative scale energy)

#print axioms reflecting_indexed_same_support_bounds

end OMA.S_mo_286155.ObtuseReflectingTiltRuns
