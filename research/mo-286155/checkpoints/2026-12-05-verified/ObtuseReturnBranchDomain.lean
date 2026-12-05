import ObtuseReflectingEndpointNeighborhood
import ObtuseClosedCapTransport

namespace OMA.S_mo_286155.ObtuseReturnBranchDomain

open MirrorEndpointEvents MirrorTipConventions MirrorSlopePaths
open ObtuseReflectingEndpointNeighborhood
open MirrorWordUnfold ObtuseLowerGapMap

/-- A downward ray normalized to vertical speed one. The signed
angular moment about the apex is J. -/
noncomputable def downwardRay (H u J : ℝ) : Ray := ⟨(J-H*u,H),(u,-1)⟩

noncomputable def projection (u : ℝ) (z : Point) : ℝ := z.1+u*z.2

noncomputable def crossingRate (m : Mirror) (u : ℝ) : ℝ := m.tangent.1+m.tangent.2*u

private noncomputable def heightConstant (m : Mirror) : ℝ :=
  m.startPoint.2*m.tangent.1-m.startPoint.1*m.tangent.2

noncomputable def heightNumerator (m : Mirror) (J : ℝ) : ℝ :=
  heightConstant m+m.tangent.2*J

noncomputable def crossingHeight (m : Mirror) (u J : ℝ) : ℝ :=
  heightNumerator m J/crossingRate m u

/-- The unfolded line crosses the closed segment transversely. This
uses only affine tests and permits either endpoint equality. -/
def CrossesSegment (m : Mirror) (u J : ℝ) : Prop :=
  (0<crossingRate m u ∧ projection u m.startPoint≤J ∧ J≤projection u m.endPoint) ∨
  (crossingRate m u<0 ∧ projection u m.endPoint≤J ∧ J≤projection u m.startPoint)

theorem CrossesSegment.transverse {m : Mirror} {u J : ℝ} (crosses : CrossesSegment m u J) :
    crossingRate m u≠0 := crosses.elim (fun pos => pos.1.ne') (fun neg => neg.1.ne)

private theorem projection_advance (u : ℝ) (z v : Point) (t : ℝ) :
    projection u (advance z v t)=projection u z+t*projection u v := by
  dsimp only [projection,advance]
  ring

private theorem projected_span (m : Mirror) (u : ℝ) :
    projection u m.endPoint-projection u m.startPoint=crossingRate m u := by
  dsimp only [projection,crossingRate,Mirror.tangent]
  ring

private theorem projection_tangent (m : Mirror) (u : ℝ) :
    projection u m.tangent=crossingRate m u := by
  dsimp only [projection,crossingRate]
  ring

private theorem projection_launch (H u J t : ℝ) :
    projection u (advance (downwardRay H u J).origin (downwardRay H u J).direction t)=J := by
  dsimp only [projection,advance,downwardRay]
  ring

private theorem height_at_crossing {m : Mirror} {u J s : ℝ}
    (rate : crossingRate m u≠0)
    (equation : projection u m.startPoint+s*crossingRate m u=J) :
    (advance m.startPoint m.tangent s).2=crossingHeight m u J := by
  unfold crossingHeight
  apply (eq_div_iff rate).mpr
  dsimp only [advance,heightNumerator,heightConstant]
  have transverse := congrArg (fun z : ℝ => m.tangent.2*z) equation
  dsimp only [projection,crossingRate] at transverse ⊢
  nlinarith only [transverse]

private theorem ray_rate (m : Mirror) (H u J : ℝ) :
    m.sideRate (downwardRay H u J).direction=crossingRate m u := by
  dsimp only [Mirror.sideRate,downwardRay,crossingRate]
  ring

/-- Every closed contact has exactly the time computed from the
crossing height, including equalities at the mirror endpoints. -/
theorem closed_contact_iff {m : Mirror} {H u J t : ℝ} :
    ClosedContact (downwardRay H u J) m t ↔
      0<t ∧ CrossesSegment m u J ∧ t=H-crossingHeight m u J := by
  constructor
  · rintro ⟨positive,⟨s,lower,upper,position⟩,transverse⟩
    rw [ray_rate] at transverse
    have equation := congrArg (projection u) position
    rw [projection_launch,projection_advance,projection_tangent] at equation
    have height := height_at_crossing transverse equation.symm
    have y := congrArg Prod.snd position
    change H+t*(-1)=(advance m.startPoint m.tangent s).2 at y
    refine ⟨positive,?_,by linarith only [height,y]⟩
    rcases lt_or_gt_of_ne transverse with neg | pos
    · exact .inr ⟨neg,by
        linarith only [projected_span m u,equation,mul_le_mul_of_nonpos_right upper neg.le],
        by linarith only [equation,mul_nonpos_of_nonneg_of_nonpos lower neg.le]⟩
    · exact .inl ⟨pos,by linarith only [equation,mul_nonneg lower pos.le],by
        linarith only [projected_span m u,equation,mul_le_mul_of_nonneg_right upper pos.le]⟩
  · rintro ⟨positive,crosses,time⟩
    have nz := crosses.transverse
    let s := (J-projection u m.startPoint)/crossingRate m u
    have scaled : s*crossingRate m u=J-projection u m.startPoint := div_mul_cancel₀ _ nz
    have bounds : 0≤s ∧ s≤1 := by
      rcases crosses with ⟨pos,lower,upper⟩ | ⟨neg,lower,upper⟩
      · exact ⟨div_nonneg (sub_nonneg.mpr lower) pos.le,(div_le_iff₀ pos).mpr
          (by linarith only [projected_span m u,upper])⟩
      · exact ⟨(le_div_iff_of_neg neg).mpr (by simpa using sub_nonpos.mpr upper),
          (div_le_iff_of_neg neg).mpr (by linarith only [projected_span m u,lower])⟩
    have height := height_at_crossing nz (show projection u m.startPoint+s*crossingRate m u=J by
      linarith only [scaled])
    refine ⟨positive,⟨s,bounds.1,bounds.2,?_⟩,by rwa [ray_rate]⟩
    have sameHeight : (advance (downwardRay H u J).origin (downwardRay H u J).direction t).2=
        (advance m.startPoint m.tangent s).2 := by
      change H+t*(-1)=(advance m.startPoint m.tangent s).2
      linarith only [height,time]
    have projected := projection_launch H u J t
    have onSegment : projection u (advance m.startPoint m.tangent s)=J := by
      rw [projection_advance,projection_tangent,scaled]
      ring
    apply Prod.ext _ sameHeight
    unfold projection at projected onSegment
    rw [sameHeight] at projected
    linarith only [projected,onSegment]

/-- Comparing two crossing heights has an affine numerator. Terms
involving the product of the slope and the moment cancel. -/
noncomputable def heightDifference (m l : Mirror) (u J : ℝ) : ℝ :=
  heightNumerator m J*l.tangent.1-heightNumerator l J*m.tangent.1+
    (heightConstant m*l.tangent.2-heightConstant l*m.tangent.2)*u

theorem height_difference_eq (m l : Mirror) (u J : ℝ) :
    heightDifference m l u J=
      heightNumerator m J*crossingRate l u-heightNumerator l J*crossingRate m u := by
  dsimp only [heightDifference,heightNumerator,crossingRate]
  ring

/-- The crossing of m is strictly earlier than that of l in a
downward chart. Every sign test is affine in slope and moment. -/
def EarlierCrossing (m l : Mirror) (u J : ℝ) : Prop :=
  (((0<crossingRate m u ∧ 0<crossingRate l u) ∨
    (crossingRate m u<0 ∧ crossingRate l u<0)) ∧ 0<heightDifference m l u J) ∨
  (((0<crossingRate m u ∧ crossingRate l u<0) ∨
    (crossingRate m u<0 ∧ 0<crossingRate l u)) ∧ heightDifference m l u J<0)

theorem earlier_crossing_iff {m l : Mirror} {u J : ℝ}
    (rateM : crossingRate m u≠0) (rateL : crossingRate l u≠0) :
    EarlierCrossing m l u J ↔ crossingHeight l u J<crossingHeight m u J := by
  have balance : heightDifference m l u J=
      (crossingHeight m u J-crossingHeight l u J)*(crossingRate m u*crossingRate l u) := by
    rw [height_difference_eq]
    have mHeight : crossingHeight m u J*crossingRate m u=heightNumerator m J := div_mul_cancel₀ _ rateM
    have lHeight : crossingHeight l u J*crossingRate l u=heightNumerator l J := div_mul_cancel₀ _ rateL
    rw [←mHeight,←lHeight]
    ring
  have negFactor {x y : ℝ} (neg : y<0) : x*y<0 ↔ 0<x := by
    refine ⟨?_,fun pos => mul_neg_of_pos_of_neg pos neg⟩
    intro negative
    by_contra! nonpos
    exact negative.not_ge (mul_nonneg_of_nonpos_of_nonpos nonpos neg.le)
  rcases lt_or_gt_of_ne rateM with negM | posM <;>
    rcases lt_or_gt_of_ne rateL with negL | posL
  · simp [EarlierCrossing,negM,negL,not_lt_of_gt negM,not_lt_of_gt negL,balance,
      mul_pos_iff_of_pos_right (mul_pos_of_neg_of_neg negM negL),sub_pos]
  · simp [EarlierCrossing,negM,posL,not_lt_of_gt negM,not_lt_of_gt posL,balance,
      negFactor (mul_neg_of_neg_of_pos negM posL),sub_pos]
  · simp [EarlierCrossing,posM,negL,not_lt_of_gt posM,not_lt_of_gt negL,balance,
      negFactor (mul_neg_of_pos_of_neg posM negL),sub_pos]
  · simp [EarlierCrossing,posM,posL,not_lt_of_gt posM,not_lt_of_gt posL,balance,
      mul_pos_iff_of_pos_right (mul_pos posM posL),sub_pos]

private def BelowStart (m : Mirror) (H u J : ℝ) : Prop :=
  (0<crossingRate m u ∧ heightNumerator m J<H*crossingRate m u) ∨
  (crossingRate m u<0 ∧ H*crossingRate m u<heightNumerator m J)

private theorem below_start_iff {m : Mirror} {H u J : ℝ} (rate : crossingRate m u≠0) :
    BelowStart m H u J ↔ crossingHeight m u J<H := by
  rcases lt_or_gt_of_ne rate with neg | pos
  · simp [BelowStart,crossingHeight,neg,not_lt_of_gt neg,div_lt_iff_of_neg neg]
  · simp [BelowStart,crossingHeight,pos,not_lt_of_gt pos,div_lt_iff₀ pos]

/-- A transverse candidate below the previous contact in the
unfolded chart, or below the source if there was no contact yet. -/
def AfterPrevious {n : ℕ} (scene : Fin n → Mirror) (H u J : ℝ)
    (previous : Option (Fin n)) (i : Fin n) : Prop :=
  CrossesSegment (scene i) u J ∧ match previous with
    | none => BelowStart (scene i) H u J
    | some j => EarlierCrossing (scene j) (scene i) u J

/-- A candidate is the first contact when no other candidate lies
strictly above it and strictly below the previous contact. -/
def FirstGuard {n : ℕ} (scene : Fin n → Mirror) (H u J : ℝ)
    (previous : Option (Fin n)) (i : Fin n) : Prop :=
  AfterPrevious scene H u J previous i ∧
    ∀ j, AfterPrevious scene H u J previous j → ¬EarlierCrossing (scene j) (scene i) u J

/-- The affine guard gives exactly the physical first contact after
a prescribed reflecting prefix. -/
theorem first_guard_iff {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {H u J T : ℝ} {r : Ray} {i : Fin n}
    (state : ClosedCheckpoint ms word (J-H*u,H) u (-1) r T) :
    FirstGuard (copy ms word) H u J word.getLast? i ↔ ∃ t, ClosedFirst ms r i t := by
  let scene := copy ms word
  let height (j : Fin n) := crossingHeight (scene j) u J
  have contact (j : Fin n) (t : ℝ) : ClosedContact r (ms j) t ↔
      0<t ∧ CrossesSegment (scene j) u J ∧ T+t=H-height j := by
    constructor
    · intro meets
      have unfolds := (closed_chart_contact state meets.1 j).mp meets
      obtain ⟨_,crosses,time⟩ := (closed_contact_iff (m := scene j)).mp unfolds
      exact ⟨meets.1,crosses,time⟩
    · rintro ⟨positive,crosses,time⟩
      apply (closed_chart_contact state positive j).mpr
      exact closed_contact_iff.mpr ⟨add_pos_of_nonneg_of_pos state.time_nonnegative positive,crosses,time⟩
  have after (j : Fin n) : AfterPrevious scene H u J word.getLast? j ↔
      CrossesSegment (scene j) u J ∧ T<H-height j := by
    unfold AfterPrevious
    cases last : word.getLast? with
    | none =>
      have zero := state.empty_time (List.getLast?_eq_none_iff.mp last)
      rw [zero]
      refine and_congr_right (fun crosses => ?_)
      exact (below_start_iff crosses.transverse).trans (by
        change height j<H ↔ 0<H-height j
        rw [sub_pos])
    | some k =>
      have atLast := state.previous_hit k last.symm
      obtain ⟨_,crossesLast,timeLast⟩ := (closed_contact_iff (m := scene k)).mp atLast
      refine and_congr_right (fun crosses => ?_)
      change EarlierCrossing (scene k) (scene j) u J ↔ _
      rw [earlier_crossing_iff crossesLast.transverse crosses.transverse]
      change height j<height k ↔ T<H-height j
      change T=H-height k at timeLast
      constructor <;> intro order <;> linarith only [timeLast,order]
  constructor
  · rintro ⟨candidate,earliest⟩
    obtain ⟨crosses,beyond⟩ := (after i).mp candidate
    let t := H-height i-T
    refine ⟨t,(contact i t).mpr ⟨sub_pos.mpr beyond,crosses,by dsimp [t]; ring⟩,?_⟩
    intro j s earlier meets
    obtain ⟨positive,other,time⟩ := (contact j s).mp meets
    have available := (after j).mpr ⟨other,by linarith only [positive,time]⟩
    apply earliest j available
    apply (earlier_crossing_iff other.transverse crosses.transverse).mpr
    change s<H-height i-T at earlier
    change height i<height j
    linarith only [time,earlier]
  · rintro ⟨t,first⟩
    obtain ⟨positive,crosses,time⟩ := (contact i t).mp first.1
    refine ⟨(after i).mpr ⟨crosses,by linarith only [positive,time]⟩,?_⟩
    intro j candidate earlier
    obtain ⟨other,beyond⟩ := (after j).mp candidate
    have order := (earlier_crossing_iff other.transverse crosses.transverse).mp earlier
    change height i<height j at order
    let s := H-height j-T
    have meets := (contact j s).mpr ⟨sub_pos.mpr beyond,other,by dsimp [s]; ring⟩
    exact first.2 j s (by dsimp [s]; linarith only [order,time]) meets

/-- Test a prescribed suffix by finite affine first-contact guards
in the unfolded charts of all its prefixes. -/
def WordGuard {n : ℕ} (ms : Fin n → Mirror) (H u J : ℝ) : List (Fin n) → List (Fin n) → Prop
  | _,[] => True
  | prior,i::rest => FirstGuard (copy ms prior) H u J prior.getLast? i ∧
      WordGuard ms H u J (prior++[i]) rest

/-- The word guard and the physical first-hit relation have exactly
the same domain, including tip reflections. -/
theorem word_guard_iff {n : ℕ} {ms : Fin n → Mirror} {H u J : ℝ}
    {prior : List (Fin n)} {r : Ray} (prefixPath : ClosedFollows ms prior (downwardRay H u J) r)
    (word : List (Fin n)) :
    WordGuard ms H u J prior word ↔ ∃ z, ClosedFollows ms word r z := by
  induction word generalizing prior r with
  | nil => exact ⟨fun _ => ⟨r,.nil _⟩,fun _ => trivial⟩
  | cons i rest ih =>
    obtain ⟨_,state⟩ := exists_closed_checkpoint prefixPath
    constructor
    · rintro ⟨first,tail⟩
      obtain ⟨t,contact⟩ := (first_guard_iff state).mp first
      have extended := append_first prefixPath contact
      obtain ⟨z,path⟩ := (ih extended).mp tail
      exact ⟨z,.hit contact path⟩
    · rintro ⟨z,path⟩
      cases path with
      | hit contact tail =>
        exact ⟨(first_guard_iff state).mpr ⟨_,contact⟩,(ih (append_first prefixPath contact)).mpr ⟨z,tail⟩⟩

theorem launch_word_guard_iff {n : ℕ} (ms : Fin n → Mirror) (H u J : ℝ) (word : List (Fin n)) :
    WordGuard ms H u J [] word ↔ ∃ z, ClosedFollows ms word (downwardRay H u J) z :=
  word_guard_iff (.nil _) word

/-- The final unfolded chart must have no first-contact guard for
the outgoing half-line to be clear. -/
def ClearWordGuard {n : ℕ} (ms : Fin n → Mirror) (H u J : ℝ) (word : List (Fin n)) : Prop :=
  WordGuard ms H u J [] word ∧ ∀ j, ¬FirstGuard (copy ms word) H u J word.getLast? j

/-- The finite guards certify precisely the escaping words, with
the same closed endpoint convention as the physical relation. -/
theorem clear_word_guard_iff {n : ℕ} (ms : Fin n → Mirror) (H u J : ℝ) (word : List (Fin n)) :
    ClearWordGuard ms H u J word ↔
      ∃ a, ClosedFollows ms word (downwardRay H u J) a ∧ a.direction≠(0,0) ∧
        ∀ j t, ¬ClosedContact a (ms j) t := by
  constructor
  · rintro ⟨checks,clear⟩
    obtain ⟨a,path⟩ := (launch_word_guard_iff ms H u J word).mp checks
    obtain ⟨_,state⟩ := exists_closed_checkpoint path
    refine ⟨a,path,?_,?_⟩
    · intro zero
      have move := (closed_unfolded path).1
      rw [zero] at move
      have y := congrArg Prod.snd move
      norm_num [Orthogonal.apply,downwardRay] at y
    · intro j t hit
      obtain ⟨i,s,first⟩ := ReflectingBranchCertificate.exists_first_of_contact ⟨j,t,hit⟩
      exact clear i ((first_guard_iff state).mpr ⟨s,first⟩)
  · rintro ⟨a,path,_,clear⟩
    obtain ⟨_,state⟩ := exists_closed_checkpoint path
    refine ⟨(launch_word_guard_iff ms H u J word).mpr ⟨a,path⟩,?_⟩
    intro j candidate
    obtain ⟨t,first⟩ := (first_guard_iff state).mp candidate
    exact clear j t first.1

/-- Every certified escaping word gives an actual escaping launch. -/
theorem escapes_of_clear_word_guard {n : ℕ} {ms : Fin n → Mirror} {H u J : ℝ}
    {word : List (Fin n)} (certificate : ClearWordGuard ms H u J word) :
    EscapesWithReflectingTips ms (downwardRay H u J) := by
  obtain ⟨a,path,moving,clear⟩ := (clear_word_guard_iff ms H u J word).mp certificate
  exact ⟨word,a,path,moving,clear⟩

/-- The coefficients of an affine guard in the two launch parameters. -/
structure AffineForm where
  constant : ℝ
  slope : ℝ
  offset : ℝ

noncomputable def AffineForm.eval (f : AffineForm) (u J : ℝ) : ℝ :=
  f.constant+f.slope*u+f.offset*J

private noncomputable def rateForm (m : Mirror) : AffineForm := ⟨m.tangent.1,m.tangent.2,0⟩
private noncomputable def endpointForm (p : Point) : AffineForm := ⟨-p.1,-p.2,1⟩
private noncomputable def sourceForm (H : ℝ) (m : Mirror) : AffineForm :=
  ⟨H*m.tangent.1-heightConstant m,H*m.tangent.2,-m.tangent.2⟩
private noncomputable def comparisonForm (m l : Mirror) : AffineForm :=
  ⟨heightConstant m*l.tangent.1-heightConstant l*m.tangent.1,
    heightConstant m*l.tangent.2-heightConstant l*m.tangent.2,
    m.tangent.2*l.tangent.1-l.tangent.2*m.tangent.1⟩

private noncomputable def chartForms {n : ℕ} (scene : Fin n → Mirror) (H : ℝ) : List AffineForm :=
  (List.finRange n).flatMap fun i =>
    [rateForm (scene i),endpointForm (scene i).startPoint,endpointForm (scene i).endPoint,
      sourceForm H (scene i)] ++ (List.finRange n).map (fun j => comparisonForm (scene i) (scene j))

/-- One finite list partitions the downward launch chart for every
word up to the given reflection depth. -/
noncomputable def boundedWordForms {n : ℕ} (ms : Fin n → Mirror) (H : ℝ) (depth : ℕ) : List AffineForm :=
  (words n depth).flatMap (fun prior => chartForms (copy ms prior) H)

def SameSigns (forms : List AffineForm) (u J v K : ℝ) : Prop :=
  ∀ f∈forms, (0<f.eval u J ↔ 0<f.eval v K) ∧ (f.eval u J<0 ↔ f.eval v K<0)

private theorem first_guard_same_signs {n : ℕ} (scene : Fin n → Mirror)
    {H u J v K : ℝ} (signs : SameSigns (chartForms scene H) u J v K)
    (previous : Option (Fin n)) (i : Fin n) :
    FirstGuard scene H u J previous i ↔ FirstGuard scene H v K previous i := by
  have listed (j : Fin n) (f : AffineForm) (given : f∈
      [rateForm (scene j),endpointForm (scene j).startPoint,endpointForm (scene j).endPoint,
        sourceForm H (scene j)] ++ (List.finRange n).map (fun k => comparisonForm (scene j) (scene k))) :
      f∈chartForms scene H := List.mem_flatMap.mpr ⟨j,List.mem_finRange j,given⟩
  have rate (j : Fin n) : (0<crossingRate (scene j) u ↔ 0<crossingRate (scene j) v) ∧
      (crossingRate (scene j) u<0 ↔ crossingRate (scene j) v<0) := by
    simpa [rateForm,AffineForm.eval,crossingRate] using
      signs (rateForm (scene j)) (listed j (rateForm (scene j)) (by simp))
  have endpoint (p : Point) (member : endpointForm p∈chartForms scene H) :
      (projection u p≤J ↔ projection v p≤K) ∧ (J≤projection u p ↔ K≤projection v p) := by
    have eval (s M : ℝ) : (endpointForm p).eval s M=M-projection s p := by
      dsimp only [endpointForm,AffineForm.eval,projection]
      ring
    obtain ⟨positive,negative⟩ := signs _ member
    simp only [eval,sub_pos,sub_neg] at positive negative
    exact ⟨⟨fun le => le_of_not_gt (fun gt => le.not_gt (negative.mpr gt)),
      fun le => le_of_not_gt (fun gt => le.not_gt (negative.mp gt))⟩,
      ⟨fun le => le_of_not_gt (fun gt => le.not_gt (positive.mpr gt)),
       fun le => le_of_not_gt (fun gt => le.not_gt (positive.mp gt))⟩⟩
  have crossing (j : Fin n) : CrossesSegment (scene j) u J ↔ CrossesSegment (scene j) v K := by
    have a := endpoint (scene j).startPoint (listed j _ (by simp))
    have b := endpoint (scene j).endPoint (listed j _ (by simp))
    simp only [CrossesSegment,(rate j).1,(rate j).2,a.1,a.2,b.1,b.2]
  have below (j : Fin n) : BelowStart (scene j) H u J ↔ BelowStart (scene j) H v K := by
    have eval (s M : ℝ) : (sourceForm H (scene j)).eval s M=
        H*crossingRate (scene j) s-heightNumerator (scene j) M := by
      dsimp only [sourceForm,AffineForm.eval,crossingRate,heightNumerator]
      ring
    obtain ⟨positive,negative⟩ := signs _ (listed j (sourceForm H (scene j)) (by simp))
    simp only [eval,sub_pos,sub_neg] at positive negative
    simp only [BelowStart,(rate j).1,(rate j).2,positive,negative]
  have earlier (j k : Fin n) : EarlierCrossing (scene j) (scene k) u J ↔
      EarlierCrossing (scene j) (scene k) v K := by
    have eval (s M : ℝ) : (comparisonForm (scene j) (scene k)).eval s M=
        heightDifference (scene j) (scene k) s M := by
      dsimp only [comparisonForm,AffineForm.eval,heightDifference,heightNumerator]
      ring
    have included : comparisonForm (scene j) (scene k)∈
        (List.finRange n).map (fun l => comparisonForm (scene j) (scene l)) :=
      List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩
    obtain ⟨positive,negative⟩ := signs _ (listed j (comparisonForm (scene j) (scene k))
      (List.mem_append_right _ included))
    simp only [eval] at positive negative
    simp only [EarlierCrossing,(rate j).1,(rate j).2,(rate k).1,(rate k).2,positive,negative]
  have after (j : Fin n) : AfterPrevious scene H u J previous j ↔ AfterPrevious scene H v K previous j := by
    cases previous <;> simp only [AfterPrevious,crossing,below,earlier]
  simp only [FirstGuard,after,earlier]

private theorem bounded_word_guard_same_signs {n : ℕ} (ms : Fin n → Mirror)
    {H u J v K : ℝ} {depth : ℕ} (signs : SameSigns (boundedWordForms ms H depth) u J v K)
    (word : List (Fin n)) (within : word.length≤depth) :
    WordGuard ms H u J [] word ↔ WordGuard ms H v K [] word := by
  have same (prior next : List (Fin n)) (size : prior.length+next.length≤depth) :
      WordGuard ms H u J prior next ↔ WordGuard ms H v K prior next := by
    induction next generalizing prior with
    | nil => rfl
    | cons i rest ih =>
      have chart : SameSigns (chartForms (copy ms prior) H) u J v K := by
        intro f member
        exact signs f (List.mem_flatMap.mpr ⟨prior,mem_words depth prior (by omega),member⟩)
      have tailSize : (prior++[i]).length+rest.length≤depth := by
        simp only [List.length_append,List.length_cons,List.length_nil] at size ⊢
        omega
      exact and_congr (first_guard_same_signs _ chart prior.getLast? i) (ih _ tailSize)
  exact same [] word (by simpa using within)

/-- Every point in a sign cell has the same set of physical words
through the prescribed depth, including cells on equality walls. -/
theorem bounded_words_constant_on_sign_cells {n : ℕ} (ms : Fin n → Mirror)
    {H u J v K : ℝ} {depth : ℕ} (signs : SameSigns (boundedWordForms ms H depth) u J v K)
    (word : List (Fin n)) (within : word.length≤depth) :
    (∃ a, ClosedFollows ms word (downwardRay H u J) a) ↔
      ∃ b, ClosedFollows ms word (downwardRay H v K) b :=
  (launch_word_guard_iff ms H u J word).symm.trans
    ((bounded_word_guard_same_signs ms signs word within).trans (launch_word_guard_iff ms H v K word))

/-- The same finite sign partition decides which words through the
depth bound actually finish in a clear escaping flight. -/
theorem bounded_escaping_words_constant_on_sign_cells {n : ℕ} (ms : Fin n → Mirror)
    {H u J v K : ℝ} {depth : ℕ} (signs : SameSigns (boundedWordForms ms H depth) u J v K)
    (word : List (Fin n)) (within : word.length≤depth) :
    ClearWordGuard ms H u J word ↔ ClearWordGuard ms H v K word := by
  have chart : SameSigns (chartForms (copy ms word) H) u J v K := by
    intro f member
    exact signs f (List.mem_flatMap.mpr ⟨word,mem_words depth word within,member⟩)
  refine and_congr (bounded_word_guard_same_signs ms signs word within) (forall_congr' (fun i => ?_))
  exact not_congr (first_guard_same_signs _ chart word.getLast? i)

private theorem moment_orthogonal (A : Orthogonal) (p v : Point) :
    moment (A.apply p) (A.apply v)=A.sign*moment p v := by
  calc
    _ = A.sign*(A.a*A.a+A.b*A.b)*moment p v := by dsimp [moment,Orthogonal.apply]; ring
    _ = _ := by rw [A.unit,mul_one]

/-- The unfolded affine reflection word determines the outgoing
moment exactly. The coefficient of the incoming moment is its parity. -/
theorem word_moment_transport {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {a b : Ray} (path : ClosedFollows ms word a b) :
    moment b.origin b.direction=(wordLinear (word.map ms)).sign*
      (moment a.origin a.direction-moment (wordPoint (word.map ms) (0,0)) a.direction) := by
  obtain ⟨turned,t,_,_,position⟩ := closed_unfolded path
  let A := wordLinear (word.map ms)
  let c := wordPoint (word.map ms) (0,0)
  have move : A.apply b.direction=a.direction := turned
  rw [word_affine] at position
  change advance c (A.apply b.origin) 1=advance a.origin a.direction t at position
  have projected := congrArg (fun z => moment z a.direction) position
  rw [moment_on_flight] at projected
  have linear : moment (advance c (A.apply b.origin) 1) a.direction=
      moment c a.direction+moment (A.apply b.origin) a.direction := by
    dsimp only [advance,moment]
    ring
  rw [linear] at projected
  have orient := moment_orthogonal A b.origin b.direction
  rw [move] at orient
  rw [orient] at projected
  have signed := congrArg (fun z : ℝ => A.sign*z) projected
  change moment b.origin b.direction=A.sign*(moment a.origin a.direction-moment c a.direction)
  nlinarith only [signed,congrArg (fun z : ℝ => z*moment b.origin b.direction) A.handed]

/-- An actual word fixes its final velocity independently of the
launch position. -/
theorem word_velocity_transport {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {a b : Ray} (path : ClosedFollows ms word a b) :
    b.direction=word.foldl (fun v j => reflected (ms j) v) a.direction := by
  induction path with
  | nil => rfl
  | hit _ _ ih => exact ih

/-- Two normalized downward launches of the same heading that share
a word retain the magnitude of their angular-moment separation. -/
theorem shared_word_preserves_moment_separation {n : ℕ} {ms : Fin n → Mirror}
    {H u J K : ℝ} {word : List (Fin n)} {a b : Ray}
    (first : ClosedFollows ms word (downwardRay H u J) a)
    (second : ClosedFollows ms word (downwardRay H u K) b) :
    a.direction=b.direction ∧
      |moment a.origin a.direction-moment b.origin b.direction|=|J-K| := by
  have momentInit (g : ℝ) : moment (downwardRay H u g).origin (downwardRay H u g).direction=g := by
    dsimp only [downwardRay,moment]
    ring
  have m := word_moment_transport first
  have l := word_moment_transport second
  rw [momentInit] at m l
  change moment a.origin a.direction=(wordLinear (word.map ms)).sign*
    (J-moment (wordPoint (word.map ms) (0,0)) (u,-1)) at m
  change moment b.origin b.direction=(wordLinear (word.map ms)).sign*
    (K-moment (wordPoint (word.map ms) (0,0)) (u,-1)) at l
  refine ⟨(word_velocity_transport first).trans (word_velocity_transport second).symm,?_⟩
  rw [m,l,←mul_sub,sub_sub_sub_cancel_right,abs_mul,word_sign_parity,abs_pow,abs_neg,abs_one,one_pow,one_mul]

/-- The landing point on a horizontal level is determined by the
word and the two incoming coordinates. The final downward speed is
positive, so the outgoing ray can be normalized for the next word. -/
theorem downward_return_state {n : ℕ} {ms : Fin n → Mirror} {H u J L : ℝ}
    {word : List (Fin n)} {b : Ray} (path : ClosedFollows ms word (downwardRay H u J) b)
    (level : b.origin.2=L) (down : b.direction.2<0) :
    let v := word.foldl (fun v j => reflected (ms j) v) (u,-1)
    let d := -v.2
    let nextSlope := v.1/d
    let nextMoment := (wordLinear (word.map ms)).sign*
      (J-moment (wordPoint (word.map ms) (0,0)) (u,-1))/d
    0<d ∧ b.origin=(downwardRay L nextSlope nextMoment).origin ∧
      b.direction=(d*nextSlope,-d) := by
  dsimp only
  rw [←show b.direction=word.foldl (fun v j => reflected (ms j) v) (u,-1)
    from word_velocity_transport path]
  have init : moment (downwardRay H u J).origin (downwardRay H u J).direction=J := by
    dsimp only [downwardRay,moment]
    ring
  have formula := word_moment_transport path
  rw [init] at formula
  change moment b.origin b.direction=(wordLinear (word.map ms)).sign*
    (J-moment (wordPoint (word.map ms) (0,0)) (u,-1)) at formula
  have nonzero : -b.direction.2≠0 := (neg_pos.mpr down).ne'
  refine ⟨neg_pos.mpr down,?_,?_⟩
  · refine Prod.ext ?_ level
    dsimp only [downwardRay]
    rw [←formula]
    apply mul_right_cancel₀ nonzero
    rw [sub_mul,div_mul_cancel₀ _ nonzero,mul_assoc,div_mul_cancel₀ _ nonzero]
    rw [moment,level]
    ring
  · apply Prod.ext
    · change b.direction.1=(-b.direction.2)*(b.direction.1/(-b.direction.2))
      rw [mul_comm,div_mul_cancel₀ _ nonzero]
    · simp

#print axioms closed_contact_iff
#print axioms first_guard_iff
#print axioms launch_word_guard_iff
#print axioms clear_word_guard_iff
#print axioms escapes_of_clear_word_guard
#print axioms bounded_words_constant_on_sign_cells
#print axioms bounded_escaping_words_constant_on_sign_cells
#print axioms word_moment_transport
#print axioms shared_word_preserves_moment_separation
#print axioms downward_return_state

end OMA.S_mo_286155.ObtuseReturnBranchDomain
