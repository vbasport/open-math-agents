import ObtuseReflectingStateClosure

namespace OMA.S_mo_286155.ObtuseJointTipPerturbation

open RaySegmentTest MirrorEndpointPerturbation MirrorEndpointEvents
open MirrorWordUnfold MirrorSlopePaths MirrorSlopeSigns
open MirrorClearPath MirrorTipConventions MirrorEscapeStability
open ObtuseReflectingEndpointNeighborhood

/-- Shift the source and the vertical direction of an unfolded ray. -/
def shiftedLaunch (o : Point) (h u a b e : ℝ) : Ray :=
  ⟨(o.1,o.2+e*a),(h,u+e*b)⟩

private theorem segment_equations {o : Point} {m : Mirror} {h u t s : ℝ}
    (nonzero : lineRate m h u≠0) :
    advance o (h,u) t=advance m.startPoint m.tangent s ↔
      t*lineRate m h u=numerator o m ∧
      s*lineRate m h u= -endpointValue o m.startPoint h u := by
  have aim : toward o (advance o (h,u) 1)=(h,u) := by
    apply Prod.ext <;> dsimp [toward,advance] <;> ring
  have orientation (e : Point) :
      orient o (advance o (h,u) 1) e=endpointValue o e h u := by
    dsimp [orient,endpointValue,advance]
    ring
  have denominator : endpointValue o m.endPoint h u-endpointValue o m.startPoint h u =
      lineRate m h u := by
    dsimp [endpointValue,lineRate,Mirror.tangent]
    ring
  have formula := intersection_iff o (advance o (h,u) 1) m t s
  simp only [aim,orientation,denominator] at formula
  exact formula nonzero

private noncomputable def rate (o : Point) (m : Mirror) (h u a b e : ℝ) : ℝ :=
  m.sideRate (shiftedLaunch o h u a b e).direction

private noncomputable def flightNum (o : Point) (m : Mirror) (h u a b e : ℝ) : ℝ :=
  numerator (shiftedLaunch o h u a b e).origin m

private noncomputable def alongNum (o : Point) (m : Mirror) (h u a b e : ℝ) : ℝ :=
  -endpointValue (shiftedLaunch o h u a b e).origin m.startPoint h (u+e*b)

private theorem rate_affine (o : Point) (m : Mirror) (h u a b e : ℝ) :
    rate o m h u a b e=rate o m h u a b 0+(-(b*m.tangent.1))*e := by
  dsimp [rate,shiftedLaunch,Mirror.sideRate]
  ring

private theorem flight_affine (o : Point) (m : Mirror) (h u a b e : ℝ) :
    flightNum o m h u a b e=flightNum o m h u a b 0+(a*m.tangent.1)*e := by
  dsimp [flightNum,shiftedLaunch,numerator,orient,Mirror.tangent]
  ring

private theorem along_affine (o : Point) (m : Mirror) (h u a b e : ℝ) :
    alongNum o m h u a b e=alongNum o m h u a b 0+(h*a+b*(m.startPoint.1-o.1))*e := by
  dsimp [alongNum,endpointValue,shiftedLaunch]
  ring

private theorem zero_launch (o : Point) (h u a b : ℝ) :
    shiftedLaunch o h u a b 0=⟨o,(h,u)⟩ := by
  cases o
  simp [shiftedLaunch]

private theorem parameter_equations {o : Point} {m : Mirror} {h u a b e t s : ℝ}
    (nonzero : rate o m h u a b e≠0) :
    advance (shiftedLaunch o h u a b e).origin (shiftedLaunch o h u a b e).direction t =
      advance m.startPoint m.tangent s ↔
        t*rate o m h u a b e=flightNum o m h u a b e ∧
        s*rate o m h u a b e=alongNum o m h u a b e := segment_equations nonzero

private theorem ratios_near {o : Point} {m : Mirror} {h u a b ε : ℝ}
    (nonzero : rate o m h u a b 0≠0) (pos : 0<ε) :
    HoldsNear 0 (fun e =>
      rate o m h u a b e≠0 ∧
      |flightNum o m h u a b e/rate o m h u a b e-
        flightNum o m h u a b 0/rate o m h u a b 0|<ε ∧
      |alongNum o m h u a b e/rate o m h u a b e-
        alongNum o m h u a b 0/rate o m h u a b 0|<ε) := by
  have D : rate o m h u a b 0+(-(b*m.tangent.1))*0≠0 := by simpa using nonzero
  have flight := affine_ratio_near (a := flightNum o m h u a b 0) (b := a*m.tangent.1) D pos
  have along := affine_ratio_near (a := alongNum o m h u a b 0) (b := h*a+b*(m.startPoint.1-o.1)) D pos
  apply (flight.and along).imp
  intro e facts
  rw [rate_affine o m h u a b e,flight_affine o m h u a b e,along_affine o m h u a b e]
  exact ⟨facts.1.1,by simpa using facts.1.2,by simpa using facts.2.2⟩

private theorem rate_sign_near {o : Point} {m : Mirror} {h u a b : ℝ}
    (nonzero : rate o m h u a b 0≠0) :
    HoldsNear 0 (fun e => 0<rate o m h u a b 0*rate o m h u a b e) := by
  have positive : 0<rate o m h u a b 0*rate o m h u a b 0+
      (rate o m h u a b 0*(-(b*m.tangent.1)))*0 := by
    simpa using mul_self_pos.mpr nonzero
  apply (affine_positive positive).imp
  intro e inequality
  rw [rate_affine o m h u a b e]
  linarith only [inequality]

private theorem interior_from_ratios {o : Point} {m : Mirror} {h u a b e : ℝ}
    (nonzero : rate o m h u a b e≠0) (time : 0<flightNum o m h u a b e/rate o m h u a b e)
    (low : 0<alongNum o m h u a b e/rate o m h u a b e)
    (high : alongNum o m h u a b e/rate o m h u a b e<1) :
    Hit (shiftedLaunch o h u a b e) m (flightNum o m h u a b e/rate o m h u a b e) := by
  refine ⟨time,⟨_,low,high,(parameter_equations nonzero).mpr
      ⟨div_mul_cancel₀ _ nonzero,div_mul_cancel₀ _ nonzero⟩⟩,?_⟩
  exact sub_ne_zero.mp nonzero

private theorem along_of_hit {o : Point} {m : Mirror} {h u a b e t : ℝ}
    (hit : Hit (shiftedLaunch o h u a b e) m t) :
    0<alongNum o m h u a b e/rate o m h u a b e ∧
      alongNum o m h u a b e/rate o m h u a b e<1 := by
  obtain ⟨s,lo,hi,position⟩ := hit.2.1
  have nz : rate o m h u a b e≠0 := sub_ne_zero.mpr hit.2.2
  have para := (eq_div_iff nz).mpr ((parameter_equations nz).mp position).2
  rw [←para]
  exact ⟨lo,hi⟩

private theorem ratio_pos_iff {D d n : ℝ} (same : 0<D*d) :
    (0<n/d ↔ 0<D*n) := by
  have nz : d≠0 := right_ne_zero_of_mul (ne_of_gt same)
  constructor
  · intro positive
    have prod := mul_pos same positive
    rw [show (D*d)*(n/d)=D*n by rw [mul_assoc,mul_comm d,div_mul_cancel₀ _ nz]] at prod
    exact prod
  · intro positive
    have prod : 0<(D*d)*(n/d) := by
      rw [mul_assoc,mul_comm d,div_mul_cancel₀ _ nz]
      exact positive
    exact pos_of_mul_pos_right prod same.le

/-- The oriented sign of the interior side of a tip hit in the
unfolded horizontal chart. -/
noncomputable def tipFactor (o : Point) (m : Mirror) (h u T : ℝ) : ℝ :=
  if advance o (h,u) T=m.startPoint then lineRate m h u*h else -(lineRate m h u*h)

/-- The sign that tells whether a nearby line enters the mirror at an
exact endpoint. The source shift and slope shift enter through a+bT. -/
theorem joint_tip_hit_criterion {o : Point} {m : Mirror} {h u T a b ε : ℝ}
    (contact : ClosedContact ⟨o,(h,u)⟩ m T)
    (endpoint : advance o (h,u) T=m.startPoint ∨ advance o (h,u) T=m.endPoint)
    (axis : h≠0) (pos : 0<ε) :
    let C := tipFactor o m h u T
    C≠0 ∧ HoldsNear 0 (fun e => 0<e →
      ((∃ t, Hit (shiftedLaunch o h u a b e) m t) ↔ 0<C*(a+b*T)) ∧
      (0<C*(a+b*T) → ∃ t, |t-T|<ε ∧ Hit (shiftedLaunch o h u a b e) m t)) := by
  let D := rate o m h u a b 0
  let C := D*h
  have nz : D≠0 := by
    dsimp only [D,rate]
    rw [zero_launch]
    exact contact.2.2
  have dEq : D=lineRate m h u := by dsimp only [D,rate]; rw [zero_launch]; rfl
  have cnz : C≠0 := mul_ne_zero nz axis
  have fromTime : flightNum o m h u a b 0/D=T := by
    obtain ⟨s,_,_,location⟩ := contact.2.1
    have actual : advance (shiftedLaunch o h u a b 0).origin
        (shiftedLaunch o h u a b 0).direction T=advance m.startPoint m.tangent s := by
      rw [zero_launch]
      exact location
    exact ((eq_div_iff nz).mpr ((parameter_equations nz).mp actual).1).symm
  let margin := min (min ε T) 1
  have mPos : 0<margin := lt_min (lt_min pos contact.1) zero_lt_one
  have small : margin≤ε := (min_le_left _ _).trans (min_le_left _ _)
  have positiveTime : margin≤T := (min_le_left _ _).trans (min_le_right _ _)
  have half : margin≤1 := min_le_right _ _
  have time (e : ℝ) (bound : |flightNum o m h u a b e/rate o m h u a b e-T|<margin) :
      0<flightNum o m h u a b e/rate o m h u a b e := by
    have low := (abs_lt.mp bound).1
    linarith only [low,positiveTime]
  have sign := rate_sign_near (a := a) (b := b) nz
  have near := ratios_near nz mPos
  have endpointValue_eq {p : Point} (hit : advance o (h,u) T=p) (e : ℝ) :
      endpointValue (shiftedLaunch o h u a b e).origin p h (u+e*b)= -(e*h*(a+b*T)) := by
    rw [←hit]
    dsimp [endpointValue,shiftedLaunch,advance]
    ring
  rcases endpoint with first | last
  · have parameter (e : ℝ) : alongNum o m h u a b e=e*h*(a+b*T) := by
      unfold alongNum
      rw [endpointValue_eq first]
      ring
    dsimp only
    rw [show tipFactor o m h u T=C by simp only [tipFactor,first,if_true,C,dEq]]
    refine ⟨cnz,(near.and sign).imp ?_⟩
    intro e ⟨⟨eNz,nearTime,nearParam⟩,same⟩ ePos
    change |flightNum o m h u a b e/rate o m h u a b e-flightNum o m h u a b 0/D|<margin at nearTime
    rw [fromTime] at nearTime
    have high : alongNum o m h u a b e/rate o m h u a b e<1 := by
      rw [parameter 0,zero_mul,zero_mul,zero_div,sub_zero] at nearParam
      exact (abs_lt.mp nearParam).2.trans_le half
    have rule : (0<alongNum o m h u a b e/rate o m h u a b e) ↔ 0<C*(a+b*T) := by
      rw [ratio_pos_iff same,parameter]
      have eq : D*(e*h*(a+b*T))=e*(C*(a+b*T)) := by dsimp only [C]; ring
      rw [eq,mul_pos_iff_of_pos_left ePos]
    have ready : 0<C*(a+b*T) → ∃ t, |t-T|<ε ∧ Hit (shiftedLaunch o h u a b e) m t :=
      fun enters => ⟨_,nearTime.trans_le small,
        interior_from_ratios eNz (time e nearTime) (rule.mpr enters) high⟩
    exact ⟨⟨fun ⟨_,hit⟩ => rule.mp (along_of_hit hit).1,
      fun enters => let ⟨t,_,hit⟩ := ready enters; ⟨t,hit⟩⟩,ready⟩
  · have parameter (e : ℝ) : rate o m h u a b e-alongNum o m h u a b e=
        -(e*h*(a+b*T)) := by
      rw [←endpointValue_eq last]
      dsimp [rate,alongNum,endpointValue,shiftedLaunch,Mirror.sideRate,Mirror.tangent]
      ring
    have alongZero : alongNum o m h u a b 0/D=1 := by
      have atZero := parameter 0
      simp only [zero_mul,neg_zero,sub_eq_zero] at atZero
      rw [←atZero]
      exact div_self nz
    have different : advance o (h,u) T≠m.startPoint :=
      fun eq => m.nondegenerate (eq.symm.trans last)
    dsimp only
    rw [show tipFactor o m h u T= -C by simp only [tipFactor,if_neg different,C,dEq]]
    refine ⟨neg_ne_zero.mpr cnz,(near.and sign).imp ?_⟩
    intro e ⟨⟨eNz,nearTime,nearParam⟩,same⟩ ePos
    change |flightNum o m h u a b e/rate o m h u a b e-flightNum o m h u a b 0/D|<margin at nearTime
    rw [fromTime] at nearTime
    have low : 0<alongNum o m h u a b e/rate o m h u a b e := by
      rw [alongZero] at nearParam
      linarith only [(abs_lt.mp nearParam).1,half]
    have rule : (alongNum o m h u a b e/rate o m h u a b e<1) ↔ 0<(-C)*(a+b*T) := by
      rw [←sub_pos]
      nth_rw 1 [←div_self eNz]
      rw [←sub_div,ratio_pos_iff same,parameter]
      have eq : D* (-(e*h*(a+b*T)))=e*((-C)*(a+b*T)) := by dsimp only [C]; ring
      rw [eq,mul_pos_iff_of_pos_left ePos]
    have ready : 0<(-C)*(a+b*T) → ∃ t, |t-T|<ε ∧ Hit (shiftedLaunch o h u a b e) m t :=
      fun enters => ⟨_,nearTime.trans_le small,
        interior_from_ratios eNz (time e nearTime) low (rule.mpr enters)⟩
    exact ⟨⟨fun ⟨_,hit⟩ => rule.mp (along_of_hit hit).2,
      fun enters => let ⟨t,_,hit⟩ := ready enters; ⟨t,hit⟩⟩,ready⟩

/-- Two unfolded tips at distinct flight times can both become
interior hits by varying the source height and launch slope. -/
theorem two_joint_tip_hits {o : Point} {m n : Mirror} {h u T U ε : ℝ}
    (axis : h≠0) (pos : 0<ε) (order : T<U)
    (first : ClosedContact ⟨o,(h,u)⟩ m T)
    (second : ClosedContact ⟨o,(h,u)⟩ n U)
    (firstTip : advance o (h,u) T=m.startPoint ∨ advance o (h,u) T=m.endPoint)
    (secondTip : advance o (h,u) U=n.startPoint ∨ advance o (h,u) U=n.endPoint) :
    ∃ a b, HoldsNear 0 (fun e => 0<e →
      ∃ t s, |t-T|<ε ∧ |s-U|<ε ∧
        Hit (shiftedLaunch o h u a b e) m t ∧ Hit (shiftedLaunch o h u a b e) n s) := by
  let C := tipFactor o m h u T
  let D := tipFactor o n h u U
  let b := (D-C)/(U-T)
  let a := C-b*T
  have bRate : b*(U-T)=D-C := div_mul_cancel₀ _ (sub_pos.mpr order).ne'
  have firstValue : a+b*T=C := by dsimp only [a]; ring
  have lastValue : a+b*U=D := by dsimp only [a]; linarith only [bRate]
  obtain ⟨cNz,nearFirst⟩ := joint_tip_hit_criterion (a := a) (b := b) first firstTip axis pos
  obtain ⟨dNz,nearSecond⟩ := joint_tip_hit_criterion (a := a) (b := b) second secondTip axis pos
  refine ⟨a,b,(nearFirst.and nearSecond).imp ?_⟩
  intro e rules small
  have fitsFirst : 0<C*(a+b*T) := by rw [firstValue]; exact mul_self_pos.mpr cNz
  have fitsSecond : 0<D*(a+b*U) := by rw [lastValue]; exact mul_self_pos.mpr dNz
  obtain ⟨t,tNear,hitFirst⟩ := (rules.1 small).2 fitsFirst
  obtain ⟨s,sNear,hitSecond⟩ := (rules.2 small).2 fitsSecond
  exact ⟨t,s,tNear,sNear,hitFirst,hitSecond⟩

/-- If the two tips require opposite shifts, the change can pivot
about any chosen point between their unfolded contact times. -/
theorem opposing_joint_tip_hits_with_pivot {o : Point} {m n : Mirror} {h u T U pivot ε : ℝ}
    (axis : h≠0) (pos : 0<ε) (before : T<pivot) (after : pivot<U)
    (first : ClosedContact ⟨o,(h,u)⟩ m T)
    (second : ClosedContact ⟨o,(h,u)⟩ n U)
    (firstTip : advance o (h,u) T=m.startPoint ∨ advance o (h,u) T=m.endPoint)
    (secondTip : advance o (h,u) U=n.startPoint ∨ advance o (h,u) U=n.endPoint)
    (opposed : tipFactor o m h u T*tipFactor o n h u U<0) :
    let b := tipFactor o n h u U
    let a := -b*pivot
    HoldsNear 0 (fun e => 0<e →
      ∃ t s, |t-T|<ε ∧ |s-U|<ε ∧
        Hit (shiftedLaunch o h u a b e) m t ∧ Hit (shiftedLaunch o h u a b e) n s) := by
  let C := tipFactor o m h u T
  let b := tipFactor o n h u U
  let a := -b*pivot
  obtain ⟨_,nearFirst⟩ := joint_tip_hit_criterion (a := a) (b := b) first firstTip axis pos
  obtain ⟨dNz,nearSecond⟩ := joint_tip_hit_criterion (a := a) (b := b) second secondTip axis pos
  have firstFits : 0<C*(a+b*T) := by
    have eq : C*(a+b*T)=(C*b)*(T-pivot) := by dsimp only [a]; ring
    exact eq.symm ▸ mul_pos_of_neg_of_neg opposed (sub_neg.mpr before)
  have lastFits : 0<b*(a+b*U) := by
    have eq : b*(a+b*U)=(b*b)*(U-pivot) := by dsimp only [a]; ring
    exact eq.symm ▸ mul_pos (mul_self_pos.mpr dNz) (sub_pos.mpr after)
  apply (nearFirst.and nearSecond).imp
  intro e rules small
  obtain ⟨t,tNear,hitFirst⟩ := (rules.1 small).2 firstFits
  obtain ⟨s,sNear,hitSecond⟩ := (rules.2 small).2 lastFits
  exact ⟨t,s,tNear,sNear,hitFirst,hitSecond⟩

/-- An affine perturbation cannot have the same strict sign at two
ordered times and the opposite strict sign at a time between them. -/
theorem three_alternating_tip_conditions_impossible {a b T U V C D E : ℝ}
    (firstOrder : T<U) (secondOrder : U<V) (outer : 0<C*E) (inner : C*D<0)
    (first : 0<C*(a+b*T)) (middle : 0<D*(a+b*U)) (last : 0<E*(a+b*V)) :
    False := by
  rcases lt_trichotomy C 0 with negative | zero | positive
  · have eneg := neg_of_mul_pos_right outer negative.le
    have dpos := pos_of_mul_neg_right inner negative.le
    have atFirst := neg_of_mul_pos_right first negative.le
    have atMiddle := pos_of_mul_pos_right middle dpos.le
    have atLast := neg_of_mul_pos_right last eneg.le
    by_cases increasing : 0≤b
    · linarith only [atMiddle,atLast,mul_le_mul_of_nonneg_left secondOrder.le increasing]
    · linarith only [atFirst,atMiddle,mul_le_mul_of_nonpos_left firstOrder.le (le_of_not_ge increasing)]
  · rw [zero,zero_mul] at first
    exact (lt_irrefl _) first
  · have epos := pos_of_mul_pos_right outer positive.le
    have dneg := neg_of_mul_neg_right inner positive.le
    have atFirst := pos_of_mul_pos_right first positive.le
    have atMiddle := neg_of_mul_pos_right middle dneg.le
    have atLast := pos_of_mul_pos_right last epos.le
    by_cases increasing : 0≤b
    · linarith only [atFirst,atMiddle,mul_le_mul_of_nonneg_left firstOrder.le increasing]
    · linarith only [atMiddle,atLast,mul_le_mul_of_nonpos_left secondOrder.le (le_of_not_ge increasing)]

/-- The original and perturbed lines pass through the same point at
the pivot time, where the two changes to vertical position cancel. -/
theorem joint_pivot_position (o : Point) (h u a b e t : ℝ) (pivot : a+t*b=0) :
    advance (shiftedLaunch o h u a b e).origin (shiftedLaunch o h u a b e).direction t=
      advance o (h,u) t := by
  apply Prod.ext
  · rfl
  · dsimp [advance,shiftedLaunch]
    nlinarith only [congrArg (fun x : ℝ => e*x) pivot]

/-- A previously collinear mirror can become a transverse obstacle
only at the pivot. The pivot point is unchanged by the perturbation. -/
theorem joint_collinear_contact_at_pivot {o : Point} {m : Mirror} {h u a b e t : ℝ}
    (parallel : lineRate m h u=0) (collinear : numerator o m=0)
    (contact : ClosedContact (shiftedLaunch o h u a b e) m t) :
    a+t*b=0 ∧ advance o (h,u) t∈m.closedSegment := by
  have d0 : rate o m h u a b 0=0 := by
    dsimp only [rate]
    rw [zero_launch]
    exact parallel
  have n0 : flightNum o m h u a b 0=0 := by
    dsimp only [flightNum]
    rw [zero_launch]
    exact collinear
  have nz : rate o m h u a b e≠0 := contact.2.2
  obtain ⟨s,_,_,location⟩ := contact.2.1
  have equation := ((parameter_equations nz).mp location).1
  rw [rate_affine o m h u a b e,d0,zero_add] at nz equation
  rw [flight_affine o m h u a b e,n0,zero_add] at equation
  have factor : m.tangent.1*e≠0 := by
    intro zero
    apply nz
    calc
      (-(b*m.tangent.1))*e = -b*(m.tangent.1*e) := by ring
      _ = 0 := by rw [zero,mul_zero]
  have pivot : a+t*b=0 := by
    apply (mul_eq_zero.mp (show (m.tangent.1*e)*(a+t*b)=0 by nlinarith only [equation])).resolve_left factor
  have point := joint_pivot_position o h u a b e t pivot
  exact ⟨pivot,point ▸ contact.2.1⟩

/-- A flight window remains clear under joint source-and-angle
perturbation if it has no transverse contacts and its pivot does
not lie on a collinear competing mirror. -/
theorem joint_clear_flight_window {o : Point} {m : Mirror} {h u a b lower upper : ℝ}
    (clear : lineRate m h u≠0 → ∀ t, lower≤t → t≤upper →
      advance o (h,u) t∉m.closedSegment)
    (pivotClear : lineRate m h u=0 → numerator o m=0 → ∀ t, 0<t → lower≤t → t≤upper →
      a+t*b=0 → advance o (h,u) t∉m.closedSegment) :
    HoldsNear 0 (fun e => ∀ t, lower≤t → t≤upper →
      ¬ClosedContact (shiftedLaunch o h u a b e) m t) := by
  let D := rate o m h u a b 0
  let N := flightNum o m h u a b 0
  let P := alongNum o m h u a b 0
  have dEq : D=lineRate m h u := by dsimp only [D,rate]; rw [zero_launch]; rfl
  have nEq : N=numerator o m := by dsimp only [N,flightNum]; rw [zero_launch]
  by_cases parallel : D=0
  · by_cases collinear : N=0
    · refine ⟨1,zero_lt_one,?_⟩
      intro e _ t lo hi contact
      obtain ⟨pivot,meets⟩ := joint_collinear_contact_at_pivot
        (dEq.symm.trans parallel) (nEq.symm.trans collinear) contact
      exact pivotClear (dEq.symm.trans parallel) (nEq.symm.trans collinear)
        t contact.1 lo hi pivot meets
    · let A := a*m.tangent.1
      let B := -(b*m.tangent.1)
      let radius := |N|/(1+|A|+ |B| *(1+|upper|))
      have denom : 0<1+|A|+ |B| *(1+|upper|) := by positivity
      refine ⟨radius,div_pos (abs_pos.mpr collinear) denom,?_⟩
      intro e close t _ hi contact
      obtain ⟨s,_,_,location⟩ := contact.2.1
      have nz : rate o m h u a b e≠0 := contact.2.2
      have equation := ((parameter_equations nz).mp location).1
      change t*rate o m h u a b e=flightNum o m h u a b e at equation
      rw [rate_affine o m h u a b e,flight_affine o m h u a b e] at equation
      change t*(D+B*e)=N+A*e at equation
      rw [parallel,zero_add] at equation
      have timeLaw : N=e*(t*B-A) := by linarith only [equation]
      have absLaw : |N|= |e| *|t*B-A| := by rw [timeLaw,abs_mul]
      have size : |t*B-A|≤1+|A|+ |B| *(1+|upper|) := by
        have tBound : |t|≤1+|upper| := by rw [abs_of_pos contact.1]; linarith only [hi,le_abs_self upper]
        have bound := abs_sub (t*B) A
        rw [abs_mul] at bound
        nlinarith only [bound,mul_le_mul_of_nonneg_right tBound (abs_nonneg B)]
      have room := (lt_div_iff₀ denom).mp (show |e|<radius by simpa using close)
      exact room.not_ge (absLaw.trans_le (mul_le_mul_of_nonneg_left size (abs_nonneg e)))
  · let T := N/D
    let S := P/D
    have outside : T<lower ∨ upper<T ∨ S<0 ∨ 1<S := by
      by_contra! within
      apply clear (dEq.symm ▸ parallel) T within.1 within.2.1
      have eq : advance (shiftedLaunch o h u a b 0).origin (shiftedLaunch o h u a b 0).direction T =
          advance m.startPoint m.tangent S := (parameter_equations parallel).mpr
        ⟨div_mul_cancel₀ _ parallel,div_mul_cancel₀ _ parallel⟩
      rw [zero_launch] at eq
      exact ⟨S,within.2.2.1,within.2.2.2,eq⟩
    have contactRatios {e t : ℝ} (hit : ClosedContact (shiftedLaunch o h u a b e) m t) :
        t=flightNum o m h u a b e/rate o m h u a b e ∧
        0≤alongNum o m h u a b e/rate o m h u a b e ∧
        alongNum o m h u a b e/rate o m h u a b e≤1 := by
      obtain ⟨s,lo,hi,location⟩ := hit.2.1
      have nz : rate o m h u a b e≠0 := hit.2.2
      obtain ⟨time,para⟩ := (parameter_equations nz).mp location
      rw [←(eq_div_iff nz).mpr para]
      exact ⟨(eq_div_iff nz).mpr time,lo,hi⟩
    rcases outside with early | late | low | high
    · apply (ratios_near parallel (sub_pos.mpr early)).imp
      intro e near t lo _ hit
      have room := (abs_lt.mp near.2.1).2
      rw [←(contactRatios hit).1] at room
      change t-T<lower-T at room
      linarith only [lo,room]
    · apply (ratios_near parallel (sub_pos.mpr late)).imp
      intro e near t _ hi hit
      have room := (abs_lt.mp near.2.1).1
      rw [←(contactRatios hit).1] at room
      change -(T-upper)<t-T at room
      linarith only [hi,room]
    · apply (ratios_near parallel (neg_pos.mpr low)).imp
      intro e near t _ _ hit
      have room := (abs_lt.mp near.2.2).2
      change alongNum o m h u a b e/rate o m h u a b e-S< -S at room
      linarith only [room,(contactRatios hit).2.1]
    · apply (ratios_near parallel (sub_pos.mpr high)).imp
      intro e near t _ _ hit
      have room := (abs_lt.mp near.2.2).1
      change -(S-1)<alongNum o m h u a b e/rate o m h u a b e-S at room
      linarith only [room,(contactRatios hit).2.2]

private theorem unfold_one_reflection {n : ℕ} (ms : Fin n → Mirror) (i : Fin n)
    {r : Ray} {t : ℝ} (contact : ClosedContact r (ms i) t) :
    (frame ([i].map ms)).ray (afterHit r (ms i) t)=
      ⟨advance r.origin r.direction t,r.direction⟩ := by
  have position : (frame [ms i]).point (advance r.origin r.direction t)=advance r.origin r.direction t := by
    rw [frame_point]
    exact ObtuseTwoGlue.image_fixes_closed _ _ contact.2.1
  have moving : (frame [ms i]).vector (reflected (ms i) r.direction)=r.direction := by
    rw [frame_vector]
    have identityApply (w : Point) : identity.apply w=w := by simp [identity,Orthogonal.apply]
    simp only [wordLinear,comp_apply,identityApply,mirror_apply,mirror_involution]
  change Ray.mk ((frame [ms i]).point (advance r.origin r.direction t))
    ((frame [ms i]).vector (reflected (ms i) r.direction))=_
  rw [position,moving]

/-- Two consecutive physical tip contacts can be shifted into the
interiors of the same two mirrors with positive flight times.
Firstness of a nearby hit is a separate clearance condition. -/
theorem two_physical_tip_contacts_enter_interiors {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T U ε : ℝ} {i j : Fin n} (axis : h≠0) (pos : 0<ε)
    (first : ClosedFirst ms ⟨o,(h,u)⟩ i T)
    (firstTip : advance o (h,u) T=(ms i).startPoint ∨ advance o (h,u) T=(ms i).endPoint)
    (second : ClosedContact (afterHit ⟨o,(h,u)⟩ (ms i) T) (ms j) U)
    (secondTip : let r := afterHit ⟨o,(h,u)⟩ (ms i) T
      advance r.origin r.direction U=(ms j).startPoint ∨
        advance r.origin r.direction U=(ms j).endPoint) :
    ∃ a b, HoldsNear 0 (fun e => 0<e → ∃ t s, |t-T|<ε ∧ |s-U|<ε ∧
      Hit (shiftedLaunch o h u a b e) (ms i) t ∧
        Hit (afterHit (shiftedLaunch o h u a b e) (ms i) t) (ms j) s) := by
  let r : Ray := afterHit ⟨o,(h,u)⟩ (ms i) T
  let F := frame ([i].map ms)
  have unfolding : F.ray r=⟨advance o (h,u) T,(h,u)⟩ := unfold_one_reflection ms i first.1
  have state : ClosedCheckpoint ms [i] o h u r T := by
    have path : ClosedFollows ms [i] ⟨o,(h,u)⟩ r := .hit first (.nil _)
    obtain ⟨V,found⟩ := exists_closed_checkpoint path
    have identity : F.ray r=⟨advance o (h,u) V,(h,u)⟩ := found.ray_eq
    have same := congrArg (fun k : Ray => k.origin.1) (identity.symm.trans unfolding)
    change o.1+V*h=o.1+T*h at same
    have elapsed : V=T := mul_right_cancel₀ axis (by linarith only [same])
    rw [elapsed] at found
    exact found
  have secondUnfolded : ClosedContact ⟨o,(h,u)⟩ (copy ms [i] j) (T+U) :=
    (closed_chart_contact state second.1 j).mp second
  have endpoint : advance o (h,u) (T+U)=(copy ms [i] j).startPoint ∨
      advance o (h,u) (T+U)=(copy ms [i] j).endPoint := by
    rw [←closed_chart_point state U]
    exact secondTip.elim (fun hit => .inl (congrArg F.point hit))
      (fun hit => .inr (congrArg F.point hit))
  let margin := min (ε/3) (U/3)
  have mPos : 0<margin := lt_min (by linarith only [pos]) (by linarith only [second.1])
  have small : margin≤ε/3 := min_le_left _ _
  have brief : margin≤U/3 := min_le_right _ _
  obtain ⟨a,b,near⟩ := two_joint_tip_hits axis mPos (lt_add_of_pos_right _ second.1)
    first.1 secondUnfolded firstTip endpoint
  refine ⟨a,b,near.imp ?_⟩
  intro e candidate positive
  obtain ⟨t,W,tNear,uNear,firstHit,secondHit⟩ := candidate positive
  have ordered : t<W := by
    linarith only [(abs_lt.mp tNear).2,(abs_lt.mp uNear).1,brief,second.1]
  have reflectedFrame := unfold_one_reflection ms i (closed_contact_of_hit firstHit)
  have secondActual : Hit (afterHit (shiftedLaunch o h u a b e) (ms i) t) (ms j) (W-t) := by
    apply (MirrorFrame.map_hit_iff F _ _ _).mp
    rw [reflectedFrame]
    have sum : t+(W-t)=W := by ring
    apply (shifted_hit firstHit.1.le).mpr
    exact ⟨sub_pos.mpr ordered,sum.symm ▸ secondHit⟩
  refine ⟨t,W-t,tNear.trans (small.trans_lt (by linarith only [pos])),?_,firstHit,secondActual⟩
  apply abs_lt.mpr
  constructor <;> linarith only [(abs_lt.mp tNear).1,(abs_lt.mp tNear).2,
    (abs_lt.mp uNear).1,(abs_lt.mp uNear).2,small,pos]

/-- A pivot can be chosen just after a specified contact and before
a later flight time, while missing all the competing segments in
that unfolded frame. -/
theorem joint_pivot_can_miss_competitors {n : ℕ} (ms : Fin n → Mirror)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {o : Point} {h u T U : ℝ} {i : Fin n}
    (first : advance o (h,u) T∈(ms i).closedSegment) (later : T<U) :
    ∃ s, T<s ∧ s<U ∧ ∀ j, j≠i → advance o (h,u) s∉(ms j).closedSegment := by
  obtain ⟨δ,δPos,gap⟩ := MirrorSeparation.finite ms different disjoint
  let speed := 1+|h|+|u|
  have speedPos : 0<speed := by dsimp only [speed]; positivity
  let dt := min ((U-T)/2) (δ/(2*speed))
  have dtPos : 0<dt := lt_min (half_pos (sub_pos.mpr later))
    (div_pos δPos (mul_pos (by norm_num) speedPos))
  have smallTime : dt≤(U-T)/2 := min_le_left _ _
  have smallDistance : dt≤δ/(2*speed) := min_le_right _ _
  let s := T+dt
  refine ⟨s,lt_add_of_pos_right _ dtPos,?_,?_⟩
  · dsimp only [s]; linarith only [smallTime,later]
  · intro j ne member
    have lower := gap j i ne _ member _ first
    have flight : MirrorSeparation.distance (advance o (h,u) s) (advance o (h,u) T)
        = dt*(|h|+|u|) := by
      dsimp [MirrorSeparation.distance,advance,s]
      rw [show o.1+(T+dt)*h-(o.1+T*h)=dt*h by ring,
        show o.2+(T+dt)*u-(o.2+T*u)=dt*u by ring,
        abs_mul,abs_mul,abs_of_pos dtPos]
      ring
    rw [flight] at lower
    have upper := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) speedPos)).mp smallDistance
    dsimp only [speed] at upper
    nlinarith only [lower,upper,dtPos,δPos]

/-- A clear unfolded flight interval can be enlarged before varying
the line, provided its pivot misses collinear competitors. -/
theorem joint_clear_window_with_margin {o : Point} {m : Mirror} {h u a b lower upper : ℝ}
    (clear : lineRate m h u≠0 → ∀ t, lower≤t → t≤upper →
      advance o (h,u) t∉m.closedSegment)
    (pivotClear : lineRate m h u=0 → numerator o m=0 → ∀ t, 0<t → lower≤t → t≤upper →
      a+t*b=0 → advance o (h,u) t∉m.closedSegment) :
    ∃ δ>0, HoldsNear 0 (fun e => ∀ t, lower-δ≤t → t≤upper+δ →
      ¬ClosedContact (shiftedLaunch o h u a b e) m t) := by
  have extend (δ : ℝ) (pos : 0<δ)
      (c : lineRate m h u≠0 → ∀ t, lower-δ≤t → t≤upper+δ →
        advance o (h,u) t∉m.closedSegment)
      (p : lineRate m h u=0 → numerator o m=0 → ∀ t, 0<t → lower-δ≤t → t≤upper+δ →
        a+t*b=0 → advance o (h,u) t∉m.closedSegment) :
      ∃ d>0, HoldsNear 0 (fun e => ∀ t, lower-d≤t → t≤upper+d →
        ¬ClosedContact (shiftedLaunch o h u a b e) m t) :=
    ⟨δ,pos,joint_clear_flight_window c p⟩
  by_cases parallel : lineRate m h u=0
  · by_cases collinear : numerator o m=0
    · by_cases flatShift : b=0
      · refine ⟨1,zero_lt_one,1,zero_lt_one,?_⟩
        intro e _ t _ _ contact
        apply contact.2.2
        change rate o m h u a b e=0
        have atCenter : rate o m h u a b 0=0 := by
          dsimp only [rate]
          rw [zero_launch]
          exact parallel
        rw [rate_affine o m h u a b e,atCenter,flatShift]
        ring
      · let S := -a/b
        have unique (t : ℝ) (pivot : a+t*b=0) : t=S := (eq_div_iff flatShift).mpr (by linarith only [pivot])
        have shape : a+S*b=0 := by
          have eq : S*b= -a := div_mul_cancel₀ _ flatShift
          linarith only [eq]
        rcases lt_or_ge S lower with early | lo
        · apply extend ((lower-S)/2) (half_pos (sub_pos.mpr early)) (fun nz => (nz parallel).elim)
          intro _ _ t _ arrival _ pivot
          have same := unique t pivot
          linarith only [same,arrival,early]
        · rcases lt_or_ge upper S with late | hi
          · apply extend ((S-upper)/2) (half_pos (sub_pos.mpr late)) (fun nz => (nz parallel).elim)
            intro _ _ t _ _ arrival pivot
            have same := unique t pivot
            linarith only [same,arrival,late]
          · apply extend 1 zero_lt_one (fun nz => (nz parallel).elim)
            intro _ _ t positive _ _ pivot
            have same := unique t pivot
            subst t
            exact pivotClear parallel collinear S positive lo hi shape
    · exact extend 1 zero_lt_one (fun nz => (nz parallel).elim) (fun _ equal => (collinear equal).elim)
  · let T := numerator o m/lineRate m h u
    have unique (t : ℝ) (member : advance o (h,u) t∈m.closedSegment) : t=T := by
      obtain ⟨s,_,_,position⟩ := member
      exact (eq_div_iff parallel).mpr ((segment_equations parallel).mp position).1
    rcases lt_or_ge T lower with early | lo
    · apply extend ((lower-T)/2) (half_pos (sub_pos.mpr early)) ?_ (fun eq => (parallel eq).elim)
      intro _ t arrival _ member
      have same := unique t member
      linarith only [same,arrival,early]
    · rcases lt_or_ge upper T with late | hi
      · apply extend ((T-upper)/2) (half_pos (sub_pos.mpr late)) ?_ (fun eq => (parallel eq).elim)
        intro _ t _ arrival member
        have same := unique t member
        linarith only [same,arrival,late]
      · apply extend 1 zero_lt_one ?_ (fun eq => (parallel eq).elim)
        intro _ t _ _ member
        have same := unique t member
        subst t
        exact clear parallel T lo hi member

/-- A common enlarged clearance window for a finite set of competing mirrors. -/
theorem joint_scene_clear {n : ℕ} (ms : Fin n → Mirror) (exclude : Fin n → Prop)
    {o : Point} {h u a b lower upper : ℝ}
    (clear : ∀ j, ¬exclude j → lineRate (ms j) h u≠0 →
      ∀ t, lower≤t → t≤upper → advance o (h,u) t∉(ms j).closedSegment)
    (pivotClear : ∀ j, ¬exclude j → lineRate (ms j) h u=0 → numerator o (ms j)=0 →
      ∀ t, 0<t → lower≤t → t≤upper → a+t*b=0 → advance o (h,u) t∉(ms j).closedSegment) :
    ∃ δ>0, HoldsNear 0 (fun e => ∀ j, ¬exclude j → ∀ t, lower-δ≤t → t≤upper+δ →
      ¬ClosedContact (shiftedLaunch o h u a b e) (ms j) t) := by
  classical
  have each (j : Fin n) : ∃ d>0, HoldsNear 0 (fun e => ¬exclude j →
      ∀ t, lower-d≤t → t≤upper+d → ¬ClosedContact (shiftedLaunch o h u a b e) (ms j) t) := by
    by_cases excluded : exclude j
    · exact ⟨1,zero_lt_one,1,zero_lt_one,fun _ _ select => (select excluded).elim⟩
    · obtain ⟨d,pos,near⟩ := joint_clear_window_with_margin (clear j excluded) (pivotClear j excluded)
      exact ⟨d,pos,near.imp (fun _ safe _ => safe)⟩
  choose radius pos safe using each
  obtain ⟨δ,δPos,small⟩ := MirrorSeparation.finite_min radius pos
  refine ⟨δ,δPos,(near_all safe).imp ?_⟩
  intro e bound j excluded t lo hi
  exact bound j excluded t ((sub_le_sub_left (small j) lower).trans lo)
    (hi.trans (by linarith only [small j]))

private theorem checkpoint_one_mirror {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {i : Fin n} (axis : h≠0) (first : ClosedFirst ms ⟨o,(h,u)⟩ i T) :
    ClosedCheckpoint ms [i] o h u (afterHit ⟨o,(h,u)⟩ (ms i) T) T := by
  let r := afterHit ⟨o,(h,u)⟩ (ms i) T
  have path : ClosedFollows ms [i] ⟨o,(h,u)⟩ r := .hit first (.nil _)
  obtain ⟨V,found⟩ := exists_closed_checkpoint path
  have equal := found.ray_eq.symm.trans (unfold_one_reflection ms i first.1)
  have x := congrArg (fun k : Ray => k.origin.1) equal
  change o.1+V*h=o.1+T*h at x
  have elapsed : V=T := mul_right_cancel₀ axis (by linarith only [x])
  rw [elapsed] at found
  exact found

/-- Append a clear interior first reflection to a clear finite prefix. -/
theorem clear_extend {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {r a : Ray} {i : Fin n} {t : ℝ} (path : ClearPrefix ms r word a)
    (first : ClosedFirst ms a i t) (interior : Hit a (ms i) t) :
    ClearPrefix ms r (word++[i]) (afterHit a (ms i) t) := by
  refine .next path ⟨interior,fun j s earlier hit => first.2 j s earlier (closed_contact_of_hit hit)⟩ ?_
  intro j s positive earlier across member
  exact first.2 j s earlier ⟨positive,member,sub_ne_zero.mpr across⟩

/-- Track the unfolded time across another reflecting-tip first contact. -/
theorem checkpoint_next_mirror {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u T t : ℝ} {a : Ray} {i : Fin n} (axis : h≠0)
    (path : ClosedFollows ms word ⟨o,(h,u)⟩ a) (state : ClosedCheckpoint ms word o h u a T)
    (first : ClosedFirst ms a i t) :
    ClosedCheckpoint ms (word++[i]) o h u (afterHit a (ms i) t) (T+t) := by
  let b := afterHit a (ms i) t
  let F := frame ((word++[i]).map ms)
  obtain ⟨V,found⟩ := exists_closed_checkpoint (append_first path first)
  have location : F.point b.origin=advance o (h,u) (T+t) := by
    dsimp only [F]
    rw [frame_point,List.map_append,ObtuseUnfoldedTarget.wordPoint_append]
    change wordPoint (word.map ms) (ObtuseTwoGlue.image (ms i) (advance a.origin a.direction t))=_
    rw [ObtuseTwoGlue.image_fixes_closed _ _ first.1.2.1,←frame_point]
    exact closed_chart_point state t
  have fromState := congrArg Ray.origin found.ray_eq
  have eq := congrArg Prod.fst (fromState.symm.trans location)
  change o.1+V*h=o.1+(T+t)*h at eq
  have elapsed : V=T+t := mul_right_cancel₀ axis (by linarith only [eq])
  rw [elapsed] at found
  exact found

/-- Two consecutive first-contact tip reflections at the beginning
of a ray admit a joint source-and-angle perturbation that preserves
their first-contact order and turns them into interior reflections. -/
theorem two_tip_first_contacts_persist_under_joint_shift {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T U : ℝ} {i j : Fin n} (axis : h≠0)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (first : ClosedFirst ms ⟨o,(h,u)⟩ i T)
    (firstTip : advance o (h,u) T=(ms i).startPoint ∨ advance o (h,u) T=(ms i).endPoint)
    (second : ClosedFirst ms (afterHit ⟨o,(h,u)⟩ (ms i) T) j U)
    (secondTip : let r := afterHit ⟨o,(h,u)⟩ (ms i) T
      advance r.origin r.direction U=(ms j).startPoint ∨
        advance r.origin r.direction U=(ms j).endPoint) :
    ∃ a b, a≠0 ∧ (∀ s, a+s*b=0 → s<T+U) ∧ ∀ γ>0, HoldsNear 0 (fun e => 0<e →
      ∃ (z : Ray) (s : ℝ), |s-(T+U)|<γ ∧ ClearPrefix ms (shiftedLaunch o h u a b e) [i,j] z ∧
        ClosedCheckpoint ms [i,j] (shiftedLaunch o h u a b e).origin h (u+e*b) z s) := by
  let F := frame [ms i]
  let scene := copy ms [i]
  have current := checkpoint_one_mirror axis first
  have targetAt : ClosedContact ⟨o,(h,u)⟩ (scene j) (T+U) :=
    (closed_chart_contact current second.1.1 j).mp second.1
  have tipAt : advance o (h,u) (T+U)=(scene j).startPoint ∨
      advance o (h,u) (T+U)=(scene j).endPoint := by
    rw [←closed_chart_point current U]
    exact secondTip.elim (fun eq => .inl (congrArg F.point eq)) (fun eq => .inr (congrArg F.point eq))
  have mappedDisjoint (k l : Fin n) (ne : k≠l) :
      Disjoint (scene k).closedSegment (scene l).closedSegment :=
    (MirrorFrame.map_disjoint F (ms k) (ms l)).mpr (disjoint k l ne)
  have mappedDifferent (k l : Fin n) (ne : k≠l) :
      MirrorSeparation.DistinctSupports (scene k) (scene l) :=
    (MirrorEndpointFrame.map_supports F (ms k) (ms l)).mpr (different k l ne)
  have previousTip : ClosedContact ⟨o,(h,u)⟩ (scene i) T :=
    current.previous_hit i rfl
  obtain ⟨pivot,pastFirst,beforeSecond,pivotMisses⟩ := joint_pivot_can_miss_competitors
    scene mappedDifferent mappedDisjoint previousTip.2.1 (lt_add_of_pos_right _ second.1.1)
  let C := tipFactor o (ms i) h u T
  let D := tipFactor o (scene j) h u (T+U)
  have cNz : C≠0 := (joint_tip_hit_criterion (a := 0) (b := 0) first.1 firstTip axis zero_lt_one).1
  have dNz : D≠0 := (joint_tip_hit_criterion (a := 0) (b := 0) targetAt tipAt axis zero_lt_one).1
  obtain ⟨a,b,aNz,fitsFirst,fitsSecond,pivotRule⟩ : ∃ a b,
      a≠0 ∧ 0<C*(a+b*T) ∧ 0<D*(a+b*(T+U)) ∧ ∀ s, a+s*b=0 → s=pivot := by
    by_cases compatible : 0<C*D
    · refine ⟨D,0,dNz,by simpa using compatible,by simpa using mul_self_pos.mpr dNz,?_⟩
      intro s impossible
      exact (dNz (by simpa using impossible)).elim
    · refine ⟨-D*pivot,D,mul_ne_zero (neg_ne_zero.mpr dNz) (first.1.1.trans pastFirst).ne',?_,?_,?_⟩
      · have opposite : C*D<0 := lt_of_le_of_ne (le_of_not_gt compatible) (mul_ne_zero cNz dNz)
        rw [show C*(-D*pivot+D*T)=(C*D)*(T-pivot) by ring]
        exact mul_pos_of_neg_of_neg opposite (sub_neg.mpr pastFirst)
      · rw [show D*(-D*pivot+D*(T+U))=(D*D)*((T+U)-pivot) by ring]
        exact mul_pos (mul_self_pos.mpr dNz) (sub_pos.mpr beforeSecond)
      · intro s zero
        apply mul_right_cancel₀ dNz
        linarith only [zero]
  obtain ⟨l,lPos,clearFirst⟩ := joint_scene_clear ms (fun k => k=i)
    (lower := 0) (upper := T) (a := a) (b := b) (u := u) (h := h) (o := o) (by
      intro k ne across s nonnegative before member
      rcases nonnegative.lt_or_eq with positive | initial
      · rcases before.lt_or_eq with earlier | rfl
        · exact first.2 k s earlier ⟨positive,member,across⟩
        · exact Set.disjoint_left.mp (disjoint k i ne) member first.1.2.1
      · rw [←initial] at member
        exact outside k (by simpa [advance] using member)) (by
      intro k _ _ _ s _ _ before onPivot
      exact (not_le_of_gt pastFirst ((pivotRule s onPivot).symm ▸ before)).elim)
  obtain ⟨d,dPos,clearSecond⟩ := joint_scene_clear scene (fun k => k=i ∨ k=j)
    (lower := T) (upper := T+U) (a := a) (b := b) (u := u) (h := h) (o := o) (by
      intro k excluded
      exact closed_window_clear outside disjoint (.hit first (.nil _)) current second k
        (fun same => excluded (.inr (Option.some.inj same)))
        (fun same => excluded (.inl (Option.some.inj same)))) (by
      intro k excluded _ _ s _ _ _ onPivot
      rw [pivotRule s onPivot]
      exact pivotMisses k (fun eq => excluded (.inl eq)))
  refine ⟨a,b,aNz,fun s exactPivot => (pivotRule s exactPivot).symm ▸ beforeSecond,?_⟩
  intro γ positive
  let ε := min γ (min (min l d) (U/3))
  have epsPos : 0<ε := lt_min positive (lt_min (lt_min lPos dPos) (by linarith only [second.1.1]))
  have epsLeft : ε≤l := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have epsRight : ε≤d := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have epsGap : ε≤U/3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨_,nearFirst⟩ := joint_tip_hit_criterion (a := a) (b := b) first.1 firstTip axis epsPos
  obtain ⟨_,nearSecond⟩ := joint_tip_hit_criterion (a := a) (b := b) targetAt tipAt axis epsPos
  apply (((nearFirst.and nearSecond).and clearFirst).and clearSecond).imp
  intro e ⟨⟨⟨ruleFirst,ruleSecond⟩,safeFirst⟩,safeSecond⟩ ePos
  obtain ⟨t,tNear,hitFirst⟩ := (ruleFirst ePos).2 fitsFirst
  obtain ⟨s,sNear,hitSecond⟩ := (ruleSecond ePos).2 fitsSecond
  have ordered : t<s := by
    linarith only [(abs_lt.mp tNear).2,(abs_lt.mp sNear).1,epsGap,second.1.1]
  let launch := shiftedLaunch o h u a b e
  have firstActual : ClosedFirst ms launch i t := by
    refine ⟨closed_contact_of_hit hitFirst,?_⟩
    intro k time earlier hit
    by_cases same : k=i
    · subst k
      exact earlier.ne (closed_contact_time_unique hit (closed_contact_of_hit hitFirst))
    · exact safeFirst k same time (by linarith only [hit.1,lPos])
        (by linarith only [earlier,(abs_lt.mp tNear).2,epsLeft]) hit
  have chart : ClosedCheckpoint ms [i] launch.origin h (u+e*b)
      (afterHit launch (ms i) t) t := checkpoint_one_mirror axis firstActual
  have lastInterior : Hit (afterHit launch (ms i) t) (ms j) (s-t) := by
    apply (MirrorFrame.map_hit_iff F _ _ _).mp
    change Hit ((frame ([i].map ms)).ray (afterHit launch (ms i) t)) (scene j) (s-t)
    rw [chart.ray_eq]
    exact (shifted_hit hitFirst.1.le).mpr ⟨sub_pos.mpr ordered,(show t+(s-t)=s by ring).symm ▸ hitSecond⟩
  have lastActual : ClosedFirst ms (afterHit launch (ms i) t) j (s-t) := by
    refine ⟨closed_contact_of_hit lastInterior,?_⟩
    intro k τ earlier hit
    have mapped := (closed_chart_contact chart hit.1 k).mp hit
    by_cases target : k=j
    · subst k
      have eq := closed_contact_time_unique mapped (closed_contact_of_hit hitSecond)
      linarith only [eq,earlier]
    by_cases departed : k=i
    · subst k
      have eq := closed_contact_time_unique mapped (chart.previous_hit i rfl)
      linarith only [eq,hit.1]
    exact safeSecond k (fun bad => bad.elim departed target) (t+τ)
      (by linarith only [(abs_lt.mp tNear).1,hit.1,epsRight])
      (by linarith only [earlier,(abs_lt.mp sNear).2,epsRight]) mapped
  have firstPrefix : ClearPrefix ms launch [i] (afterHit launch (ms i) t) :=
    clear_extend .nil firstActual hitFirst
  have last := checkpoint_next_mirror axis (clear_prefix_follows_with_tips firstPrefix) chart lastActual
  rw [show t+(s-t)=s by ring] at last
  exact ⟨_,s,sNear.trans_le (min_le_left _ _),clear_extend firstPrefix lastActual lastInterior,last⟩

/-- A two-reflection escape whose two exact contacts are tips
persists at nearby sources and directions under both tip rules. -/
theorem two_tip_escape_persists_under_joint_shift {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T U : ℝ} {i j : Fin n} (axis : h≠0)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (first : ClosedFirst ms ⟨o,(h,u)⟩ i T)
    (firstTip : advance o (h,u) T=(ms i).startPoint ∨ advance o (h,u) T=(ms i).endPoint)
    (second : ClosedFirst ms (afterHit ⟨o,(h,u)⟩ (ms i) T) j U)
    (secondTip : let r := afterHit ⟨o,(h,u)⟩ (ms i) T
      advance r.origin r.direction U=(ms j).startPoint ∨
        advance r.origin r.direction U=(ms j).endPoint)
    (finalClear : ∀ k s, ¬ClosedContact
      (afterHit (afterHit ⟨o,(h,u)⟩ (ms i) T) (ms j) U) (ms k) s) :
    ∃ a b, a≠0 ∧ HoldsNear 0 (fun e => 0<e → ∃ z,
      ClearPrefix ms (shiftedLaunch o h u a b e) [i,j] z ∧
      (∀ k s, ¬ClosedContact z (ms k) s) ∧
      EscapesWithReflectingTips ms (shiftedLaunch o h u a b e) ∧
      Escapes ms (shiftedLaunch o h u a b e)) := by
  obtain ⟨a,b,shifted,pivotBefore,near⟩ := two_tip_first_contacts_persist_under_joint_shift
    axis outside different disjoint first firstTip second secondTip
  let word := [i,j]
  let finish := T+U
  let scene := copy ms word
  let z := afterHit (afterHit ⟨o,(h,u)⟩ (ms i) T) (ms j) U
  have initialPath : ClosedFollows ms [i] ⟨o,(h,u)⟩ (afterHit ⟨o,(h,u)⟩ (ms i) T) :=
    .hit first (.nil _)
  have path : ClosedFollows ms word ⟨o,(h,u)⟩ z := append_first initialPath second
  have chart : ClosedCheckpoint ms word o h u z finish :=
    checkpoint_next_mirror axis initialPath (checkpoint_one_mirror axis first) second
  obtain ⟨R,_,box⟩ := UnboundedCell.closed_mirror_box scene o
  let upper := R/|h|
  have timeBound (e s : ℝ) (k : Fin n) (positive : 0≤s)
      (member : advance (shiftedLaunch o h u a b e).origin (shiftedLaunch o h u a b e).direction s
        ∈(scene k).closedSegment) : s≤upper := by
    have x := (box k _ member).1
    change |o.1+s*h-o.1|≤R at x
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg positive] at x
    exact (le_div_iff₀ (abs_pos.mpr axis)).mpr x
  obtain ⟨δ,dPos,clear⟩ := joint_scene_clear scene (fun k => k=j)
    (lower := finish) (upper := upper) (o := o) (h := h) (u := u) (a := a) (b := b) (by
      intro k other across s bound _ member
      rcases bound.lt_or_eq with later | eq
      · have positive := sub_pos.mpr later
        have hit : ClosedContact ⟨o,(h,u)⟩ (scene k) (finish+(s-finish)) := by
          rw [show finish+(s-finish)=s by ring]
          exact ⟨chart.time_nonnegative.trans_lt later,member,across⟩
        exact finalClear k (s-finish) ((closed_chart_contact chart positive k).mpr hit)
      · rw [←eq] at member
        exact closed_chart_clearance_at_start outside disjoint path chart k
          (fun same => other (Option.some.inj same)) member) (by
      intro k _ _ _ s _ bound _ pivot
      exact ((pivotBefore s pivot).not_ge bound).elim)
  refine ⟨a,b,shifted,((near δ dPos).and clear).imp ?_⟩
  intro e nearby ePos
  obtain ⟨w,S,close,prefixPath,atS⟩ := nearby.1 ePos
  have noContact (k : Fin n) (τ : ℝ) : ¬ClosedContact w (ms k) τ := by
    intro contact
    have mapped := (closed_chart_contact atS contact.1 k).mp contact
    by_cases departed : k=j
    · subst k
      have same := closed_contact_time_unique mapped (atS.previous_hit j rfl)
      linarith only [same,contact.1]
    have bound := timeBound e (S+τ) k mapped.1.le mapped.2.1
    exact nearby.2 k departed (S+τ) (by linarith only [(abs_lt.mp close).1,contact.1])
      (by linarith only [bound,dPos]) mapped
  have moving : w.direction≠(0,0) := by
    intro stopped
    have speed := congrArg Ray.direction atS.ray_eq
    change (frame (word.map ms)).vector w.direction=(h,u+e*b) at speed
    rw [stopped,MirrorFrame.vector_zero] at speed
    exact axis (congrArg Prod.fst speed).symm
  exact ⟨w,prefixPath,noContact,both_escape_of_clear_prefix prefixPath moving noContact⟩

/-- A transverse interior contact persists under a joint source
and angle change, with its time close to the original time. -/
theorem joint_interior_hit_near {o : Point} {m : Mirror} {h u a b T ε : ℝ}
    (hit : Hit ⟨o,(h,u)⟩ m T) (pos : 0<ε) :
    HoldsNear 0 (fun e => ∃ t, |t-T|<ε ∧ Hit (shiftedLaunch o h u a b e) m t) := by
  have nz : rate o m h u a b 0≠0 := by
    dsimp only [rate]
    rw [zero_launch]
    exact sub_ne_zero.mpr hit.2.2
  obtain ⟨s,lo,hi,location⟩ := hit.2.1
  have actual : advance (shiftedLaunch o h u a b 0).origin (shiftedLaunch o h u a b 0).direction T=
      advance m.startPoint m.tangent s := by
    rw [zero_launch]
    exact location
  obtain ⟨tEq,sEq⟩ := (parameter_equations nz).mp actual
  have fromTime := ((eq_div_iff nz).mpr tEq).symm
  have fromPosition := ((eq_div_iff nz).mpr sEq).symm
  let margin := min (min ε T) (min s (1-s))
  have mPos : 0<margin := lt_min (lt_min pos hit.1) (lt_min lo (sub_pos.mpr hi))
  have mClose : margin≤ε := (min_le_left _ _).trans (min_le_left _ _)
  have mTime : margin≤T := (min_le_left _ _).trans (min_le_right _ _)
  have mLo : margin≤s := (min_le_right _ _).trans (min_le_left _ _)
  have mHi : margin≤1-s := (min_le_right _ _).trans (min_le_right _ _)
  apply (ratios_near nz mPos).imp
  intro e ⟨other,time,place⟩
  rw [fromTime] at time
  rw [fromPosition] at place
  refine ⟨_,time.trans_le mClose,interior_from_ratios other ?_ ?_ ?_⟩
  · linarith only [(abs_lt.mp time).1,mTime]
  · linarith only [(abs_lt.mp place).1,mLo]
  · linarith only [(abs_lt.mp place).2,mHi]

/-- For a nearby slope, any interior hit at an original unfolded
tip satisfies the affine sign condition, for every new source
height at the same horizontal coordinate. -/
private theorem joint_line_tip_sign_necessary_near_slope {o : Point} {m : Mirror} {h u T : ℝ}
    (contact : ClosedContact ⟨o,(h,u)⟩ m T)
    (endpoint : advance o (h,u) T=m.startPoint ∨ advance o (h,u) T=m.endPoint) :
    HoldsNear u (fun v => ∀ (y t : ℝ), advance (o.1,y) (h,v) t∈m.reflectingSegment →
      lineRate m h v≠0 → 0<tipFactor o m h u T*((y-o.2)+T*(v-u))) := by
  let D := lineRate m h u
  have nz : D≠0 := contact.2.2
  have positive : 0<D*(h*m.tangent.2)+(-(D*m.tangent.1))*u := by
    have equation : D*(h*m.tangent.2)+(-(D*m.tangent.1))*u=D*D := by
      conv_rhs => arg 2; unfold D lineRate
      ring
    rw [equation]
    exact mul_self_pos.mpr nz
  apply (affine_positive positive).imp
  intro v orientation y t hits transverse
  let a := y-o.2
  let b := v-u
  have rayEq : shiftedLaunch o h u a b 1=⟨(o.1,y),(h,v)⟩ := by
    dsimp [shiftedLaunch,a,b]
    simp
  have rateEq : rate o m h u a b 1=lineRate m h v := by
    dsimp only [rate]
    rw [rayEq]
    rfl
  have same : 0<D*rate o m h u a b 1 := by
    rw [rateEq]
    dsimp only [lineRate]
    linarith only [orientation]
  obtain ⟨s,insideLow,insideHigh,position⟩ := hits
  have shiftedPosition : advance (shiftedLaunch o h u a b 1).origin
      (shiftedLaunch o h u a b 1).direction t=advance m.startPoint m.tangent s := by
    rw [rayEq]
    exact position
  have nonzero : rate o m h u a b 1≠0 := rateEq.symm ▸ transverse
  have fraction := (eq_div_iff nonzero).mpr ((parameter_equations nonzero).mp shiftedPosition).2
  have low : 0<alongNum o m h u a b 1/rate o m h u a b 1 := fraction ▸ insideLow
  have high : alongNum o m h u a b 1/rate o m h u a b 1<1 := fraction ▸ insideHigh
  have endpointValue_eq {p : Point} (eq : advance o (h,u) T=p) :
      endpointValue (shiftedLaunch o h u a b 1).origin p h (u+1*b)= -(h*(a+b*T)) := by
    rw [←eq]
    dsimp [endpointValue,shiftedLaunch,advance]
    ring
  rcases endpoint with first | last
  · have numerator : alongNum o m h u a b 1=h*(a+b*T) := by
      unfold alongNum
      rw [endpointValue_eq first,neg_neg]
    have inequality := (ratio_pos_iff same).mp low
    rw [numerator] at inequality
    simpa only [tipFactor,first,if_true,D,a,b,mul_assoc,mul_comm T] using inequality
  · have different : advance o (h,u) T≠m.startPoint :=
      fun eq => m.nondegenerate (eq.symm.trans last)
    have numerator : rate o m h u a b 1-alongNum o m h u a b 1= -(h*(a+b*T)) := by
      rw [←endpointValue_eq last]
      dsimp [rate,alongNum,endpointValue,shiftedLaunch,Mirror.sideRate,Mirror.tangent]
      ring
    have dNz : rate o m h u a b 1≠0 := right_ne_zero_of_mul (ne_of_gt same)
    have fraction : 0<(rate o m h u a b 1-alongNum o m h u a b 1)/rate o m h u a b 1 := by
      rw [sub_div,div_self dNz]
      exact sub_pos.mpr high
    have inequality := (ratio_pos_iff same).mp fraction
    rw [numerator] at inequality
    simpa only [tipFactor,if_neg different,D,a,b,mul_neg,neg_mul,mul_assoc,mul_comm T] using inequality

/-- With the source's horizontal coordinate fixed, an interior hit
near a tip slope must satisfy its affine sign condition. -/
theorem joint_tip_sign_necessary_near_slope {o : Point} {m : Mirror} {h u T : ℝ}
    (contact : ClosedContact ⟨o,(h,u)⟩ m T)
    (endpoint : advance o (h,u) T=m.startPoint ∨ advance o (h,u) T=m.endPoint) :
    HoldsNear u (fun v => ∀ (y t : ℝ), Hit ⟨(o.1,y),(h,v)⟩ m t →
      0<tipFactor o m h u T*((y-o.2)+T*(v-u))) :=
  (joint_line_tip_sign_necessary_near_slope contact endpoint).imp
    (fun _ rule y t hit => rule y t hit.2.1 (sub_ne_zero.mpr hit.2.2))

/-- The necessary tip condition depends on the nearby oriented line,
so it applies with arbitrary source coordinates and positive speed
scaling. Its source parameter is the height at the original x. -/
theorem joint_tip_sign_necessary_for_oriented_lines {o : Point} {m : Mirror} {h u T : ℝ}
    (axis : h≠0) (contact : ClosedContact ⟨o,(h,u)⟩ m T)
    (endpoint : advance o (h,u) T=m.startPoint ∨ advance o (h,u) T=m.endPoint) :
    HoldsNear u (fun v => ∀ (r : Ray) (ρ t : ℝ), 0<ρ → r.direction=(ρ*h,ρ*v) →
      Hit r m t → 0<tipFactor o m h u T*
        ((r.origin.2-(r.origin.1-o.1)*(v/h)-o.2)+T*(v-u))) := by
  apply (joint_line_tip_sign_necessary_near_slope contact endpoint).imp
  intro v need r ρ t positive direction hit
  let y := r.origin.2-(r.origin.1-o.1)*(v/h)
  let s := ρ*t+(r.origin.1-o.1)/h
  have horizontal : ((r.origin.1-o.1)/h)*h=r.origin.1-o.1 := div_mul_cancel₀ _ axis
  have vertical : ((r.origin.1-o.1)/h)*v=(r.origin.1-o.1)*(v/h) := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
  have point : advance (o.1,y) (h,v) s=advance r.origin r.direction t := by
    rw [direction]
    apply Prod.ext
    · dsimp [s,advance]
      linarith only [horizontal]
    · dsimp [s,y,advance]
      linarith only [vertical]
  have transverse : lineRate m h v≠0 := by
    intro zero
    have measured : m.sideRate r.direction=ρ*lineRate m h v := by
      rw [direction]
      dsimp [Mirror.sideRate,lineRate]
      ring
    have original : m.sideRate r.direction≠0 := sub_ne_zero.mpr hit.2.2
    exact original (by rw [measured,zero,mul_zero])
  exact need y s (point.symm ▸ hit.2.1) transverse

#print axioms joint_tip_sign_necessary_for_oriented_lines
#print axioms joint_tip_sign_necessary_near_slope
#print axioms joint_interior_hit_near
#print axioms two_tip_escape_persists_under_joint_shift
#print axioms two_tip_first_contacts_persist_under_joint_shift
#print axioms joint_clear_window_with_margin
#print axioms joint_pivot_can_miss_competitors
#print axioms two_physical_tip_contacts_enter_interiors
#print axioms joint_pivot_position
#print axioms joint_collinear_contact_at_pivot
#print axioms joint_clear_flight_window
#print axioms joint_tip_hit_criterion
#print axioms two_joint_tip_hits
#print axioms opposing_joint_tip_hits_with_pivot
#print axioms three_alternating_tip_conditions_impossible

end OMA.S_mo_286155.ObtuseJointTipPerturbation
