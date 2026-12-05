import AdaptiveApexEscapeFan

namespace OMA.S_mo_286155.AdaptiveApex

open MirrorEndpointEvents MirrorEndpointPerturbation MirrorTipConventions

private theorem subinterval_avoids (xs : List ℝ) {a b : ℝ} (room : a<b) :
    ∃ c d : ℝ, a<c ∧ c<d ∧ d<b ∧ (∀ u, c≤u → u≤d → u∉xs) := by
  induction xs generalizing a b with
  | nil =>
    refine ⟨(2*a+b)/3,(a+2*b)/3,?_,?_,?_,?_⟩
    · linarith only [room]
    · linarith only [room]
    · linarith only [room]
    · simp
  | cons v rest ih =>
    obtain ⟨c,d,ac,cd,db,avoids⟩ := ih room
    by_cases low : v≤(c+d)/2
    · refine ⟨(c+2*d)/3,(c+3*d)/4,?_,?_,?_,?_⟩
      · linarith only [ac,cd]
      · linarith only [cd]
      · linarith only [cd,db]
      · intro u lo hi member
        rcases List.mem_cons.mp member with equal | inRest
        · linarith only [lo,equal,low,cd]
        · exact avoids u (by linarith only [lo,cd]) (by linarith only [hi,cd]) inRest
    · refine ⟨(3*c+d)/4,(2*c+d)/3,?_,?_,?_,?_⟩
      · linarith only [ac,cd]
      · linarith only [cd]
      · linarith only [cd,db]
      · intro u lo hi member
        rcases List.mem_cons.mp member with equal | inRest
        · have upper := lt_of_not_ge low
          linarith only [hi,equal,upper,cd]
        · exact avoids u (by linarith only [lo,cd]) (by linarith only [hi,cd]) inRest

private structure Slice where
  lo : ℝ
  hi : ℝ
  inside : lo<hi

private noncomputable def trim (s : Slice) (xs : List ℝ) : Slice :=
  ⟨(subinterval_avoids xs s.inside).choose,
    (subinterval_avoids xs s.inside).choose_spec.choose,
    (subinterval_avoids xs s.inside).choose_spec.choose_spec.2.1⟩

private theorem trim_bounds (s : Slice) (xs : List ℝ) :
    s.lo<(trim s xs).lo ∧ (trim s xs).hi<s.hi ∧
      (∀ u, (trim s xs).lo≤u → u≤(trim s xs).hi → u∉xs) := by
  have c := (subinterval_avoids xs s.inside).choose_spec.choose_spec
  exact ⟨c.1,c.2.2.1,c.2.2.2⟩

private theorem avoid_all_finite_lists (excluded : ℕ → List ℝ) {a b : ℝ} (room : a<b) :
    ∃ u∈Set.Ioo a b, ∀ n, u∉excluded n := by
  let initial : Slice := ⟨(2*a+b)/3,(a+2*b)/3,by linarith only [room]⟩
  let chain : ℕ → Slice := Nat.rec initial (fun n s => trim s (excluded n))
  have tighter (n : ℕ) :
      (chain n).lo<(chain (n+1)).lo ∧ (chain (n+1)).hi<(chain n).hi :=
    ⟨(trim_bounds (chain n) (excluded n)).1,(trim_bounds (chain n) (excluded n)).2.1⟩
  have rise (i j : ℕ) (order : i≤j) : (chain i).lo≤(chain j).lo := by
    induction j with
    | zero => rw [show i=0 by omega]
    | succ j ih =>
      rcases eq_or_lt_of_le order with eq | lt
      · rw [eq]
      · exact (ih (by omega)).trans (tighter j).1.le
  have fall (i j : ℕ) (order : i≤j) : (chain j).hi≤(chain i).hi := by
    induction j with
    | zero => rw [show i=0 by omega]
    | succ j ih =>
      rcases eq_or_lt_of_le order with eq | lt
      · rw [eq]
      · exact (tighter j).2.le.trans (ih (by omega))
  let ends : Set ℝ := Set.range (fun n => (chain n).lo)
  have nonempty : ends.Nonempty := ⟨(chain 0).lo,⟨0,rfl⟩⟩
  have maxima (n : ℕ) : ∀ u∈ends, u≤(chain n).hi := by
    rintro u ⟨j,rfl⟩
    rcases le_total j n with earlier | later
    · exact (rise j n earlier).trans (chain n).inside.le
    · exact (chain j).inside.le.trans (fall n j later)
  have bounded : BddAbove ends := ⟨_,maxima 0⟩
  let u := sSup ends
  have lower (n : ℕ) : (chain n).lo≤u := le_csSup bounded ⟨n,rfl⟩
  have upper (n : ℕ) : u≤(chain n).hi := csSup_le nonempty (maxima n)
  have between : u∈Set.Ioo a b := by
    change a<u ∧ u<b
    have lo := lower 0
    have hi := upper 0
    change (2*a+b)/3≤u at lo
    change u≤(a+2*b)/3 at hi
    exact ⟨by linarith only [lo,room],by linarith only [hi,room]⟩
  exact ⟨u,between,fun n => (trim_bounds (chain n) (excluded n)).2.2 u
    (lower (n+1)) (upper (n+1))⟩

private theorem chart_parameter {base step : Point} {u s : ℝ}
    (transverse : orientedArea base step≠0) (axis : (advance base step u).1≠0)
    (slope : (advance base step u).2/(advance base step u).1=s) :
    u=(s*base.1-base.2)/(step.2-s*step.1) := by
  have rate := (div_eq_iff axis).mp slope
  change base.2+u*step.2=s*(base.1+u*step.1) at rate
  have relation : u*(step.2-s*step.1)=s*base.1-base.2 := by nlinarith only [rate]
  have den : step.2-s*step.1≠0 := by
    intro zero
    apply transverse
    dsimp [orientedArea]
    have a := congrArg (fun r : ℝ => r*base.1) zero
    have b := congrArg (fun r : ℝ => r*step.1) relation
    have c := congrArg (fun r : ℝ => r*u*step.1) zero
    nlinarith only [a,b,c]
  exact (eq_div_iff den).mpr relation

/-- An affine escape fan contains a direction that avoids every
unfolded endpoint list. Its horizontal component also stays nonzero. -/
theorem regular_ray_of_escape_fan {ms : Fin 4 → Mirror} {o : Point}
    (fan : EscapeFan ms o) :
    ∃ h s : ℝ, h≠0 ∧ (∀ n, s∉endpointSlopes ms o n) ∧ EscapesWithReflectingTips ms ⟨o,(h,h*s)⟩ := by
  obtain ⟨base,step,δ,positive,transverse,escape⟩ := fan
  let exceptional (v : ℝ) := (v*base.1-base.2)/(step.2-v*step.1)
  let excluded (n : ℕ) := (-base.1/step.1)::(endpointSlopes ms o n).map exceptional
  obtain ⟨u,inside,avoid⟩ := avoid_all_finite_lists excluded positive
  let w := advance base step u
  have axis : w.1≠0 := by
    intro zero
    change base.1+u*step.1=0 at zero
    have stepActive : step.1≠0 := by
      intro noStep
      apply transverse
      have baseZero : base.1=0 := by simpa [noStep] using zero
      simp [orientedArea,baseZero,noStep]
    have equal : u= -base.1/step.1 := (eq_div_iff stepActive).mpr (by linarith only [zero])
    exact avoid 0 (List.mem_cons.mpr (Or.inl equal))
  let s := w.2/w.1
  have regular (n : ℕ) : s∉endpointSlopes ms o n := by
    intro entry
    have equal := chart_parameter transverse axis (show w.2/w.1=s from rfl)
    have member : u∈(endpointSlopes ms o n).map exceptional := by
      exact List.mem_map.mpr ⟨s,entry,equal.symm⟩
    exact avoid n (List.mem_cons.mpr (Or.inr member))
  have velocity : (w.1,w.1*s)=w := by
    apply Prod.ext
    · rfl
    · dsimp only [s]
      field_simp [axis]
  refine ⟨w.1,s,axis,regular,?_⟩
  rw [velocity]
  exact escape u inside

/-- Under separation of the mirrors, every affine escape fan yields an
open interval escaping under both endpoint conventions. -/
theorem common_escape_interval_of_fan {ms : Fin 4 → Mirror} {o : Point}
    (outside : ∀ i, o∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (fan : EscapeFan ms o) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨o,(h,h*v)⟩ ∧ Escapes ms ⟨o,(h,h*v)⟩) := by
  obtain ⟨h,s,axis,regular,escape⟩ := regular_ray_of_escape_fan fan
  exact ⟨h,s,axis,MirrorEscapeStability.regular_escape_gives_common_interval
    axis regular outside disjoint (Or.inl escape)⟩

#print axioms regular_ray_of_escape_fan
#print axioms common_escape_interval_of_fan

end OMA.S_mo_286155.AdaptiveApex
