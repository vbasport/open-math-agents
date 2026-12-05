import MirrorAffineVisibility

namespace OMA.S_mo_286155.MirrorAngleCompression

open MirrorSlopeCells MirrorAffineContactOrder MirrorAffineVisibility

/-- A lower bound and whether equality is excluded. An upper bound
is stored as a lower bound on the negative slope. -/
structure SlopeBound where
  cut : ℝ
  strict : Bool

def SlopeBound.holds (bound : SlopeBound) (u : ℝ) : Prop :=
  if bound.strict then bound.cut < u else bound.cut ≤ u

private noncomputable def stronger (a b : SlopeBound) : SlopeBound :=
  if a.cut < b.cut then b
  else if b.cut < a.cut then a
  else ⟨a.cut, a.strict || b.strict⟩

private theorem stronger_iff (a b : SlopeBound) (u : ℝ) :
    (stronger a b).holds u ↔ a.holds u ∧ b.holds u := by
  rcases lt_trichotomy a.cut b.cut with ab | eq | ba
  · rw [stronger,if_pos ab]
    refine ⟨fun right => ⟨?_,right⟩,And.right⟩
    have upper : b.cut≤u := by
      cases flag : b.strict
      · simpa [SlopeBound.holds,flag] using right
      · exact (by simpa [SlopeBound.holds,flag] using right : b.cut<u).le
    cases flag : a.strict <;>
      simp [SlopeBound.holds,flag,(ab.trans_le upper),(ab.trans_le upper).le]
  · have notAB := not_lt_of_ge eq.ge
    have notBA := not_lt_of_ge eq.le
    cases af : a.strict <;> cases bf : b.strict <;>
      simp [stronger,SlopeBound.holds,af,bf,eq] <;> exact le_of_lt
  · rw [stronger,if_neg ba.not_gt,if_pos ba]
    refine ⟨fun left => ⟨left,?_⟩,And.left⟩
    have upper : a.cut≤u := by
      cases flag : a.strict
      · simpa [SlopeBound.holds,flag] using left
      · exact (by simpa [SlopeBound.holds,flag] using left : a.cut<u).le
    cases flag : b.strict <;>
      simp [SlopeBound.holds,flag,(ba.trans_le upper),(ba.trans_le upper).le]

private def permits (bound : Option SlopeBound) (u : ℝ) : Prop :=
  match bound with
  | none => True
  | some b => b.holds u

private noncomputable def meet (a b : Option SlopeBound) : Option SlopeBound :=
  match a,b with
  | none,b => b
  | a,none => a
  | some a,some b => some (stronger a b)

private theorem meet_iff (a b : Option SlopeBound) (u : ℝ) :
    permits (meet a b) u ↔ permits a u ∧ permits b u := by
  cases a <;> cases b <;> simp [meet,permits,stronger_iff]

structure SlopeInterval where
  lower : Option SlopeBound
  reversedUpper : Option SlopeBound

def SlopeInterval.holds (interval : SlopeInterval) (u : ℝ) : Prop :=
  permits interval.lower u ∧ permits interval.reversedUpper (-u)

private noncomputable def intersect (a b : SlopeInterval) : SlopeInterval :=
  ⟨meet a.lower b.lower,meet a.reversedUpper b.reversedUpper⟩

private theorem intersect_iff (a b : SlopeInterval) (u : ℝ) :
    (intersect a b).holds u ↔ a.holds u ∧ b.holds u := by
  simp only [intersect,SlopeInterval.holds,meet_iff]
  tauto

private def feasible (interval : Option SlopeInterval) (u : ℝ) : Prop :=
  match interval with
  | none => False
  | some limits => limits.holds u

private noncomputable def intervalOf (c : AngleConstraint) : Option SlopeInterval := by
  classical
  exact if 0 < c.form.rate then some ⟨some ⟨-c.form.offset/c.form.rate,c.strict⟩,none⟩
    else if c.form.rate < 0 then some ⟨none,some ⟨c.form.offset/c.form.rate,c.strict⟩⟩
    else if c.holds 0 then some ⟨none,none⟩ else none

private theorem interval_of_iff (c : AngleConstraint) (u : ℝ) :
    feasible (intervalOf c) u ↔ c.holds u := by
  rcases lt_trichotomy c.form.rate 0 with negative | zero | positive
  · have neg := neg_pos.mpr negative
    have ltBound : c.form.offset / c.form.rate < -u ↔ 0 < c.form.eval u := by
      rw [div_lt_iff_of_neg negative]
      unfold Affine.eval
      rw [neg_mul, mul_comm u c.form.rate]
      constructor <;> intro bound <;> linarith only [bound]
    have leBound : c.form.offset / c.form.rate ≤ -u ↔ 0 ≤ c.form.eval u := by
      rw [div_le_iff_of_neg negative]
      unfold Affine.eval
      rw [neg_mul, mul_comm u c.form.rate]
      constructor <;> intro bound <;> linarith only [bound]
    cases flag : c.strict <;>
      simp [intervalOf,negative.not_gt,negative,feasible,SlopeInterval.holds,permits,
        SlopeBound.holds,AngleConstraint.holds,flag,ltBound,leBound]
  · have constant : c.holds 0 ↔ c.holds u := by
      simp [AngleConstraint.holds,Affine.eval,zero]
    by_cases good : c.holds 0 <;>
      simp [intervalOf,zero,good,feasible,SlopeInterval.holds,permits,←constant]
  · have ltBound : -c.form.offset / c.form.rate < u ↔ 0 < c.form.eval u := by
      rw [div_lt_iff₀ positive]
      unfold Affine.eval
      rw [mul_comm u c.form.rate]
      constructor <;> intro bound <;> linarith only [bound]
    have leBound : -c.form.offset / c.form.rate ≤ u ↔ 0 ≤ c.form.eval u := by
      rw [div_le_iff₀ positive]
      unfold Affine.eval
      rw [mul_comm u c.form.rate]
      constructor <;> intro bound <;> linarith only [bound]
    cases flag : c.strict <;>
      simp [intervalOf,positive,feasible,SlopeInterval.holds,permits,
        SlopeBound.holds,AngleConstraint.holds,flag,ltBound,leBound]

/-- Intersect every inequality. The result requires at most a lower
and upper bound, with the exact endpoint conventions. -/
noncomputable def slopeInterval : List AngleConstraint → Option SlopeInterval
  | [] => some ⟨none,none⟩
  | c::tail => (intervalOf c).bind fun a => (slopeInterval tail).map (intersect a)

theorem slope_interval_iff (cs : List AngleConstraint) (u : ℝ) :
    feasible (slopeInterval cs) u ↔ Satisfies cs u := by
  induction cs with
  | nil => simp [slopeInterval,feasible,SlopeInterval.holds,permits,Satisfies]
  | cons c tail ih =>
    rw [show Satisfies (c::tail) u ↔ c.holds u ∧ Satisfies tail u by
      simp [Satisfies]]
    rw [←interval_of_iff,←ih]
    change feasible ((intervalOf c).bind fun a => (slopeInterval tail).map (intersect a)) u ↔ _
    cases intervalOf c <;> cases slopeInterval tail <;>
      simp [feasible,intersect_iff]

private noncomputable def lowerConstraint (b : SlopeBound) : AngleConstraint :=
  ⟨⟨-b.cut,1⟩,b.strict⟩

private noncomputable def upperConstraint (b : SlopeBound) : AngleConstraint :=
  ⟨⟨-b.cut,-1⟩,b.strict⟩

private theorem lower_constraint_iff (b : SlopeBound) (u : ℝ) :
    (lowerConstraint b).holds u ↔ b.holds u := by
  cases flag : b.strict <;>
    simp [lowerConstraint,AngleConstraint.holds,Affine.eval,SlopeBound.holds,flag]

private theorem upper_constraint_iff (b : SlopeBound) (u : ℝ) :
    (upperConstraint b).holds u ↔ b.holds (-u) := by
  cases flag : b.strict <;>
    simp [upperConstraint,AngleConstraint.holds,Affine.eval,SlopeBound.holds,flag] <;>
    constructor <;> intro bound <;> linarith only [bound]

private noncomputable def render : Option SlopeInterval → List AngleConstraint
  | none => [⟨⟨0,0⟩,true⟩]
  | some limits =>
    limits.lower.toList.map lowerConstraint ++ limits.reversedUpper.toList.map upperConstraint

private theorem render_iff (interval : Option SlopeInterval) (u : ℝ) :
    Satisfies (render interval) u ↔ feasible interval u := by
  cases interval with
  | none => simp [render,Satisfies,feasible,AngleConstraint.holds,Affine.eval]
  | some limits =>
    obtain ⟨lower,upper⟩ := limits
    cases lower <;> cases upper <;>
      simp [render,Satisfies,feasible,SlopeInterval.holds,permits,
        lower_constraint_iff,upper_constraint_iff]

private theorem render_length (interval : Option SlopeInterval) : (render interval).length ≤ 2 := by
  cases interval with
  | none => simp [render]
  | some limits =>
    obtain ⟨lower,upper⟩ := limits
    cases lower <;> cases upper <;> simp [render]

noncomputable def compress (checks : VisibilityChecks) : VisibilityChecks :=
  ⟨render (slopeInterval checks.required),
    checks.forbidden.map fun cs => render (slopeInterval cs)⟩

theorem compress_iff (checks : VisibilityChecks) (u : ℝ) :
    (compress checks).holds u ↔ checks.holds u := by
  simp [compress,VisibilityChecks.holds,render_iff,slope_interval_iff]

private theorem combined_length (groups : List (List AngleConstraint)) :
    (groups.map fun cs => render (slopeInterval cs)).flatten.length ≤ 2*groups.length := by
  induction groups with
  | nil => simp
  | cons cs rest ih =>
    have head := render_length (slopeInterval cs)
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- Every forbidden group contributes at most two relevant cuts. -/
theorem compressed_samples_length (checks : VisibilityChecks) :
    (visibilitySamples (compress checks)).length ≤ 5+4*checks.forbidden.length := by
  have count := constraint_samples_length (compress checks).allConstraints
  have required := render_length (slopeInterval checks.required)
  have forbidden := combined_length checks.forbidden
  unfold visibilitySamples
  simp only [compress,VisibilityChecks.allConstraints,List.length_append] at count ⊢
  omega

theorem compressed_feasible_iff_sample (checks : VisibilityChecks) :
    (∃ u, checks.holds u) ↔ ∃ u∈visibilitySamples (compress checks), checks.holds u := by
  simpa only [compress_iff] using visibility_feasible_iff_sample (compress checks)

#print axioms slope_interval_iff
#print axioms compress_iff
#print axioms compressed_samples_length
#print axioms compressed_feasible_iff_sample

end OMA.S_mo_286155.MirrorAngleCompression
