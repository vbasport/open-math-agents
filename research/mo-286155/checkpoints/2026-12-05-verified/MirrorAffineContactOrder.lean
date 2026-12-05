import ObtuseTiltedReboundClearance

namespace OMA.S_mo_286155.MirrorAffineContactOrder

open RaySegmentTest MirrorEndpointEvents MirrorTipConventions MirrorEndpointFrame
open MirrorFrame MirrorSlopeSigns MirrorSlopeCells MirrorWordUnfold ObtusePrefixSlopeCells
open ObtuseRightTipAngleIntervals (AffineDirection)

/-- True marks a strict inequality, as required for an interior hit
or strictly positive extra flight time. -/
structure AngleConstraint where
  form : Affine
  strict : Bool

def AngleConstraint.holds (c : AngleConstraint) (u : ℝ) : Prop :=
  if c.strict then 0<c.form.eval u else 0≤c.form.eval u

def Satisfies (constraints : List AngleConstraint) (u : ℝ) : Prop :=
  ∀ c∈constraints, c.holds u

theorem satisfies_append (left right : List AngleConstraint) (u : ℝ) :
    Satisfies (left++right) u ↔ Satisfies left u ∧ Satisfies right u := by
  simp only [Satisfies,List.forall_mem_append]

private noncomputable def endpointForm (e p : Point) (v : AffineDirection) : Affine :=
  ⟨v.offset.1*(p.2-e.2)-v.offset.2*(p.1-e.1),
   v.rate.1*(p.2-e.2)-v.rate.2*(p.1-e.1)⟩

private noncomputable def denominatorForm (e : Point) (v : AffineDirection) (m : Mirror) : Affine :=
  (endpointForm e m.endPoint v).sub (endpointForm e m.startPoint v)

private theorem endpoint_form_eval (e p : Point) (v : AffineDirection) (u : ℝ) :
    (endpointForm e p v).eval u=rayDeterminant ⟨e,v.eval u⟩ p := by
  dsimp [endpointForm,Affine.eval,AffineDirection.eval,rayDeterminant]
  ring

private theorem affine_scale_eval (a : Affine) (c u : ℝ) :
    (a.scale c).eval u=c*a.eval u := by
  dsimp [Affine.scale,Affine.eval]
  ring

private theorem affine_sub_eval (a b : Affine) (u : ℝ) :
    (a.sub b).eval u=a.eval u-b.eval u := by
  dsimp [Affine.sub,Affine.eval]
  ring

private theorem denominator_form_eval (e : Point) (v : AffineDirection) (m : Mirror) (u : ℝ) :
    (denominatorForm e v m).eval u=rayDenominator ⟨e,v.eval u⟩ m := by
  simp only [denominatorForm,affine_sub_eval,endpoint_form_eval,rayDenominator]

/-- One strict forward-time condition and two endpoint conditions.
Endpoint inequalities are strict exactly for an interior contact. -/
noncomputable def contactConstraints (e : Point) (v : AffineDirection)
    (m : Mirror) (interior : Bool) : List AngleConstraint :=
  let N := numerator e m
  [⟨(denominatorForm e v m).scale N,true⟩,
   ⟨(endpointForm e m.startPoint v).scale (-N),interior⟩,
   ⟨(endpointForm e m.endPoint v).scale N,interior⟩]

private theorem nonpos_endpoint_products_of_forward {N P Q : ℝ}
    (forward : 0<N*(Q-P)) (split : P*Q≤0) : 0≤ -N*P ∧ 0≤N*Q := by
  rcases mul_pos_iff.mp forward with ⟨n,denom⟩ | ⟨n,denom⟩
  · have p : P≤0 := by
      by_contra! p
      have q : 0<Q := by linarith only [p,denom]
      exact split.not_gt (mul_pos p q)
    have q : 0≤Q := by
      by_contra! q
      have p : P<0 := by linarith only [q,denom]
      exact split.not_gt (mul_pos_of_neg_of_neg p q)
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr n.le) p,mul_nonneg n.le q⟩
  · have p : 0≤P := by
      by_contra! p
      have q : Q<0 := by linarith only [p,denom]
      exact split.not_gt (mul_pos_of_neg_of_neg p q)
    have q : Q≤0 := by
      by_contra! q
      have p : 0<P := by linarith only [q,denom]
      exact split.not_gt (mul_pos p q)
    exact ⟨mul_nonneg (neg_nonneg.mpr n.le) p,mul_nonneg_of_nonpos_of_nonpos n.le q⟩

private theorem split_of_endpoint_products {N P Q : ℝ} (n : N≠0)
    (a : 0≤ -N*P) (b : 0≤N*Q) : P*Q≤0 := by
  have fact : (-N*P)*(N*Q)=(N*N)*(-(P*Q)) := by ring
  have product := mul_nonneg a b
  rw [fact] at product
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_right product (mul_self_pos.mpr n))

theorem closed_contact_constraints_iff {e : Point} {v : AffineDirection} {m : Mirror} {u : ℝ} :
    Satisfies (contactConstraints e v m false) u ↔
      ∃ t, ClosedContact ⟨e,v.eval u⟩ m t := by
  let r : Ray := ⟨e,v.eval u⟩
  let N := numerator e m
  let P := rayDeterminant r m.startPoint
  let Q := rayDeterminant r m.endPoint
  have nil : (∀ c∈([] : List AngleConstraint), c.holds u) ↔ True := by simp
  simp only [Satisfies,contactConstraints,List.forall_mem_cons,nil,and_true]
  simp only [AngleConstraint.holds,if_true,Bool.false_eq_true,if_false,affine_scale_eval,
    endpoint_form_eval,denominator_form_eval]
  change (0<N*(Q-P) ∧ 0≤ -N*P ∧ 0≤N*Q) ↔ ∃ t, ClosedContact r m t
  constructor
  · rintro ⟨forward,lo,hi⟩
    have n : N≠0 := left_ne_zero_of_mul forward.ne'
    have d : Q-P≠0 := right_ne_zero_of_mul forward.ne'
    have positive : 0<N/(Q-P) := by
      rcases mul_pos_iff.mp forward with ⟨pos,rate⟩ | ⟨neg,rate⟩
      · exact div_pos pos rate
      · exact div_pos_of_neg_of_neg neg rate
    exact ⟨N/(Q-P),closed_contact_determinants.mpr ⟨d,rfl,positive,split_of_endpoint_products n lo hi⟩⟩
  · rintro ⟨t,actual⟩
    obtain ⟨_,time,positive,split⟩ := closed_contact_determinants.mp actual
    rw [time] at positive
    change 0<N/(Q-P) at positive
    have forward : 0<N*(Q-P) := by
      rcases div_pos_iff.mp positive with ⟨pos,rate⟩ | ⟨neg,rate⟩
      · exact mul_pos pos rate
      · exact mul_pos_of_neg_of_neg neg rate
    exact ⟨forward,nonpos_endpoint_products_of_forward forward split⟩

private theorem arbitrary_ray_crossing_iff (r : Ray) (m : Mirror) :
    (∃ t, Hit r m t) ↔ rayDeterminant r m.startPoint*rayDeterminant r m.endPoint<0 ∧
      0<numerator r.origin m*rayDeterminant r m.endPoint := by
  let target := advance r.origin r.direction 1
  have aim : toward r.origin target=r.direction := by
    apply Prod.ext <;> dsimp [target,toward,advance] <;> ring
  have angular (p : Point) : orient r.origin target p=rayDeterminant r p := by
    dsimp [target,orient,advance,rayDeterminant]
    ring
  have equiv := crossing_iff r.origin target m
  rw [aim,angular,angular] at equiv
  cases r
  exact equiv

theorem interior_contact_constraints_iff {e : Point} {v : AffineDirection} {m : Mirror} {u : ℝ} :
    Satisfies (contactConstraints e v m true) u ↔
      ∃ t, Hit ⟨e,v.eval u⟩ m t := by
  let r : Ray := ⟨e,v.eval u⟩
  let N := numerator e m
  let P := rayDeterminant r m.startPoint
  let Q := rayDeterminant r m.endPoint
  have nil : (∀ c∈([] : List AngleConstraint), c.holds u) ↔ True := by simp
  simp only [Satisfies,contactConstraints,List.forall_mem_cons,nil,and_true]
  simp only [AngleConstraint.holds,if_true,affine_scale_eval,endpoint_form_eval,denominator_form_eval]
  rw [arbitrary_ray_crossing_iff]
  change (0<N*(Q-P) ∧ 0< -N*P ∧ 0<N*Q) ↔ P*Q<0 ∧ 0<N*Q
  constructor
  · rintro ⟨_,lo,hi⟩
    have product := mul_pos lo hi
    rw [show (-N*P)*(N*Q)=(N*N)*(-(P*Q)) by ring] at product
    exact ⟨neg_pos.mp (pos_of_mul_pos_right product (mul_self_nonneg N)),hi⟩
  · rintro ⟨split,hi⟩
    have nP : 0< -N*P := by
      rcases mul_pos_iff.mp hi with ⟨n,q⟩ | ⟨n,q⟩
      · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr n) (neg_of_mul_neg_left split q.le)
      · exact mul_pos (neg_pos.mpr n) (pos_of_mul_neg_left split q.le)
    have forward : 0<N*(Q-P) := by linarith only [nP,hi]
    exact ⟨forward,nP,hi⟩

/-- Forward difference of the intersection times, multiplied by
positive factors when both transverse contacts exist. -/
noncomputable def orderForm (e : Point) (v : AffineDirection) (first second : Mirror) : Affine :=
  let N₁ := numerator e first
  let N₂ := numerator e second
  (((denominatorForm e v first).scale N₂).sub ((denominatorForm e v second).scale N₁)).scale (N₁*N₂)

theorem order_form_iff {e : Point} {v : AffineDirection} {first second : Mirror} {u t s : ℝ}
    (hit₁ : ClosedContact ⟨e,v.eval u⟩ first t)
    (hit₂ : ClosedContact ⟨e,v.eval u⟩ second s) :
    0<(orderForm e v first second).eval u ↔ t<s := by
  let r : Ray := ⟨e,v.eval u⟩
  let N₁ := numerator e first
  let N₂ := numerator e second
  let D₁ := rayDenominator r first
  let D₂ := rayDenominator r second
  obtain ⟨d₁,t₁,positive₁,_⟩ := closed_contact_determinants.mp hit₁
  obtain ⟨d₂,t₂,positive₂,_⟩ := closed_contact_determinants.mp hit₂
  have time₁ : t*D₁=N₁ := (eq_div_iff d₁).mp t₁
  have time₂ : s*D₂=N₂ := (eq_div_iff d₂).mp t₂
  have sign₁ : 0<N₁*D₁ := by
    rw [←time₁,mul_assoc]
    exact mul_pos positive₁ (mul_self_pos.mpr d₁)
  have sign₂ : 0<N₂*D₂ := by
    rw [←time₂,mul_assoc]
    exact mul_pos positive₂ (mul_self_pos.mpr d₂)
  have difference : N₂*D₁-N₁*D₂=D₁*D₂*(s-t) := by
    rw [←time₁,←time₂]
    ring
  simp only [orderForm,affine_scale_eval,affine_sub_eval,denominator_form_eval]
  change 0<(N₁*N₂)*(N₂*D₁-N₁*D₂) ↔ t<s
  rw [difference,show (N₁*N₂)*(D₁*D₂*(s-t))=(N₁*D₁)*(N₂*D₂)*(s-t) by ring]
  constructor
  · intro positive
    exact sub_pos.mp (pos_of_mul_pos_right positive (mul_pos sign₁ sign₂).le)
  · intro later
    exact mul_pos (mul_pos sign₁ sign₂) (sub_pos.mpr later)

/-- The second mirror in the scene unfolded across the first. -/
noncomputable def mirrorAfterUnfolding (first second : Mirror) : Mirror :=
  (frame [first]).mirror second

private theorem frame_point_one (m : Mirror) (z : Point) :
    (frame [m]).point z=ObtuseTwoGlue.image m z := by
  rw [frame_point]
  rfl

private theorem frame_vector_one (m : Mirror) (v : Point) :
    (frame [m]).vector v=reflected m v := by
  rw [frame_vector,wordLinear,comp_apply,mirror_apply]
  congr 1
  apply Prod.ext <;> simp [wordLinear,identity,Orthogonal.apply]

private theorem closed_contact_shift {r : Ray} {m : Mirror} {t s : ℝ} (prefixTime : 0<t) :
    ClosedContact ⟨advance r.origin r.direction t,r.direction⟩ m s ↔
      0<s ∧ ClosedContact r m (t+s) := by
  have pos : advance (advance r.origin r.direction t) r.direction s=
      advance r.origin r.direction (t+s) := by
    apply Prod.ext <;> dsimp [advance] <;> ring
  change (0<s ∧ advance (advance r.origin r.direction t) r.direction s∈m.closedSegment ∧
    m.sideRate r.direction≠0) ↔ _
  rw [pos]
  exact ⟨fun hit => ⟨hit.1,add_pos prefixTime hit.1,hit.2⟩,
    fun hit => ⟨hit.1,hit.2.2⟩⟩

/-- A positive second flight is a later contact on the same
unfolded ray. The equivalence includes transverse tip contacts. -/
theorem second_contact_iff_later_unfolded {r : Ray} {first second : Mirror} {t s : ℝ}
    (hit : ClosedContact r first t) :
    ClosedContact (afterHit r first t) second s ↔
      0<s ∧ ClosedContact r (mirrorAfterUnfolding first second) (t+s) := by
  let F := frame [first]
  have point : F.point (advance r.origin r.direction t)=advance r.origin r.direction t := by
    rw [frame_point_one]
    exact ObtuseTwoGlue.image_fixes_closed first _ hit.2.1
  have direction : F.vector (reflected first r.direction)=r.direction := by
    rw [frame_vector_one,mirror_involution]
  have ray : F.ray (afterHit r first t)=⟨advance r.origin r.direction t,r.direction⟩ := by
    unfold Frame.ray afterHit
    rw [point,direction]
  have map := map_closed_contact F second (afterHit r first t) s
  rw [ray] at map
  rw [←map,closed_contact_shift hit.1,mirrorAfterUnfolding]

/-- Two geometrically ordered contacts along an arrival and a reflected
flight. Other segments can still obstruct either contact. -/
def OrderedReflectedContacts (r : Ray) (first second : Mirror) : Prop :=
  ∃ t s, Hit r first t ∧ ClosedContact (afterHit r first t) second s

noncomputable def reflectedContactConstraints (e : Point) (v : AffineDirection)
    (first second : Mirror) : List AngleConstraint :=
  contactConstraints e v first true ++ contactConstraints e v (mirrorAfterUnfolding first second) false ++
    [⟨orderForm e v first (mirrorAfterUnfolding first second),true⟩]

theorem reflected_contact_constraints_iff {e : Point} {v : AffineDirection} {u : ℝ}
    {first second : Mirror} :
    Satisfies (reflectedContactConstraints e v first second) u ↔
      OrderedReflectedContacts ⟨e,v.eval u⟩ first second := by
  let r : Ray := ⟨e,v.eval u⟩
  have singleton : Satisfies [⟨orderForm e v first (mirrorAfterUnfolding first second),true⟩] u ↔
      0<(orderForm e v first (mirrorAfterUnfolding first second)).eval u := by
    simp [Satisfies,AngleConstraint.holds]
  unfold reflectedContactConstraints
  rw [satisfies_append,satisfies_append,interior_contact_constraints_iff,
    closed_contact_constraints_iff,singleton]
  constructor
  · rintro ⟨⟨⟨t,firstHit⟩,⟨s,secondHit⟩⟩,ordered⟩
    have firstClosed := closed_contact_of_hit firstHit
    have later := (order_form_iff firstClosed secondHit).mp ordered
    refine ⟨t,s-t,firstHit,(second_contact_iff_later_unfolded firstClosed).mpr ⟨sub_pos.mpr later,?_⟩⟩
    rwa [show t+(s-t)=s by ring]
  · rintro ⟨t,s,firstHit,secondHit⟩
    have firstClosed := closed_contact_of_hit firstHit
    obtain ⟨positive,later⟩ := (second_contact_iff_later_unfolded firstClosed).mp secondHit
    exact ⟨⟨⟨t,firstHit⟩,⟨t+s,later⟩⟩,(order_form_iff firstClosed later).mpr (lt_add_of_pos_right t positive)⟩

/-- One representative per cut and interval for a finite mixture of
strict and weak affine constraints. -/
noncomputable def constraintSamples (constraints : List AngleConstraint) : List ℝ :=
  ObtusePairedTipSlopeCells.slopeSamples (constraints.flatMap fun c => c.form.cuts)

theorem constraint_samples_length (constraints : List AngleConstraint) :
    (constraintSamples constraints).length≤2*constraints.length+1 := by
  have cuts (cs : List AngleConstraint) : (cs.flatMap fun c => c.form.cuts).length≤cs.length := by
    induction cs with
    | nil => simp
    | cons c tail ih =>
      have own : c.form.cuts.length≤1 := by unfold Affine.cuts; split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  unfold constraintSamples
  rw [ObtusePairedTipSlopeCells.slope_samples_count]
  have count := cuts constraints
  omega

/-- A representative preserves each recorded inequality, so the same
samples also work for combinations involving forbidden conjunctions. -/
theorem constraints_have_equivalent_sample (constraints : List AngleConstraint) (u : ℝ) :
    ∃ v∈constraintSamples constraints, ∀ c∈constraints, c.holds u ↔ c.holds v := by
  let cuts := constraints.flatMap fun c => c.form.cuts
  obtain ⟨v,listed,same⟩ := ObtusePairedTipSlopeCells.slope_samples_meet_each_cell cuts u
  refine ⟨v,listed,?_⟩
  rcases same with rfl | clear
  · exact fun _ _ => Iff.rfl
  · intro c member
    have localCut (x : ℝ) (listedCut : x∈c.form.cuts) : (x<u ∧ x<v) ∨ (u<x ∧ v<x) :=
      clear x (List.mem_flatMap.mpr ⟨c,member,listedCut⟩)
    have signs : SameSign (c.form.eval u) (c.form.eval v) := by
      rcases le_total u v with order | order
      · exact sign_between _ _ _ (fun x h => (localCut x h).imp And.left And.right) order
      · have reverse := sign_between _ _ _ (fun x h => (localCut x h).imp And.right And.left) order
        exact ⟨reverse.1.symm,reverse.2.symm⟩
    cases flag : c.strict
    · simp only [AngleConstraint.holds,flag,Bool.false_eq_true,if_false]
      simpa only [not_lt] using not_congr signs.1
    · simp only [AngleConstraint.holds,flag,if_true]
      exact signs.2

/-- Testing only these representatives is exact for simultaneous
satisfaction, including endpoint equalities. -/
theorem constraints_feasible_iff_sample (constraints : List AngleConstraint) :
    (∃ u, Satisfies constraints u) ↔ ∃ u∈constraintSamples constraints, Satisfies constraints u := by
  refine ⟨?_,fun ⟨u,_,valid⟩ => ⟨u,valid⟩⟩
  rintro ⟨u,valid⟩
  obtain ⟨v,listed,same⟩ := constraints_have_equivalent_sample constraints u
  exact ⟨v,listed,fun c member => (same c member).mp (valid c member)⟩

/-- The probe labels the endpoints with two scalar values and tests
whether their interpolated value at the contact is below the limit.
This lets an unfolded mirror retain its original physical heights. -/
noncomputable def contactBelowForm (e : Point) (v : AffineDirection) (m : Mirror)
    (startValue endValue limit : ℝ) : Affine :=
  let N := numerator e m
  ((denominatorForm e v m).scale ((limit-startValue)*N)).sub
    ((endpointForm e m.startPoint v).scale (-(endValue-startValue)*N))

theorem contact_below_form_iff {e : Point} {v : AffineDirection} {m : Mirror}
    {u t a startValue endValue limit : ℝ}
    (hit : ClosedContact ⟨e,v.eval u⟩ m t)
    (parameter : advance e (v.eval u) t=advance m.startPoint m.tangent a) :
    0<(contactBelowForm e v m startValue endValue limit).eval u ↔
      startValue+a*(endValue-startValue)<limit := by
  let r : Ray := ⟨e,v.eval u⟩
  let N := numerator e m
  let D := rayDenominator r m
  let P := rayDeterminant r m.startPoint
  obtain ⟨nonzero,time,positive,_⟩ := closed_contact_determinants.mp hit
  have sign : 0<N*D := by
    have equal : t*D=N := (eq_div_iff nonzero).mp time
    rw [←equal,mul_assoc]
    exact mul_pos positive (mul_self_pos.mpr nonzero)
  have endpoint : P+a*D=0 := by
    have along : rayDeterminant r (advance e (v.eval u) t)=0 := by
      dsimp [r,rayDeterminant,advance]
      ring
    have affine : rayDeterminant r (advance m.startPoint m.tangent a)=P+a*D := by
      dsimp [P,D,rayDeterminant,rayDenominator,advance,Mirror.tangent]
      ring
    rw [parameter,affine] at along
    exact along
  simp only [contactBelowForm,affine_sub_eval,affine_scale_eval,denominator_form_eval,endpoint_form_eval]
  change 0<(limit-startValue)*N*D - (-(endValue-startValue)*N)*P ↔ _
  have factor : (limit-startValue)*N*D - (-(endValue-startValue)*N)*P =
      (N*D)*(limit-(startValue+a*(endValue-startValue))) := by
    rw [show P= -(a*D) by linarith only [endpoint]]
    ring
  rw [factor,mul_pos_iff_of_pos_left sign,sub_pos]

#print axioms contact_below_form_iff
#print axioms closed_contact_constraints_iff
#print axioms interior_contact_constraints_iff
#print axioms order_form_iff
#print axioms second_contact_iff_later_unfolded
#print axioms reflected_contact_constraints_iff
#print axioms constraint_samples_length
#print axioms constraints_have_equivalent_sample
#print axioms constraints_feasible_iff_sample

end OMA.S_mo_286155.MirrorAffineContactOrder
