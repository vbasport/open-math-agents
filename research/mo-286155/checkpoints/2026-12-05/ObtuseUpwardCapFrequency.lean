import ObtuseTiltOnlyTermination
import ObtuseRotatingRepeatBound
import ObtuseReflectingTiltRuns
import MirrorReflectingWordSpread

namespace OMA.S_mo_286155.ObtuseUpwardCapFrequency

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseRotatingRepeatBound

private noncomputable def radialLoss {n : ℕ} (height : Fin n → Option ℝ) (i : Fin n) (v : Point) : ℝ :=
  (height i).elim 0 (fun h => 2*h*v.2)

/-- The horizontal mirror removes twice its height times the incoming
vertical component from the radial projection. A tilt through the apex
preserves the projection at the reflection point. -/
private theorem radial_step {n : ℕ} {ms : Fin n → Mirror} {height : Fin n → Option ℝ}
    {K : ℝ} (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0)
    {r : Ray} {i : Fin n} {t : ℝ} (hit : ClosedContact r (ms i) t) :
    dot (afterHit r (ms i) t).origin (afterHit r (ms i) t).direction =
      dot r.origin r.direction+t*dot r.direction r.direction-radialLoss height i r.direction := by
  let z := advance r.origin r.direction t
  have flight : dot z r.direction=dot r.origin r.direction+t*dot r.direction r.direction := by
    dsimp only [z,dot,advance]
    ring
  change dot z (reflected (ms i) r.direction)=_
  rw [←flight]
  have form := shape i
  cases eq : height i with
  | none =>
    rw [eq] at form
    obtain ⟨p,line⟩ := form
    rw [(ObtusePhaseTermination.radial_reflection line r.direction z
      (side_at_closed_point line hit.2.1)).1]
    simp [radialLoss,eq]
  | some h =>
    rw [eq] at form
    have position : z.2=h := level_at_closed_point form.1 hit.2.1
    have bounce := reflected_base form.1 r.direction.1 r.direction.2
    rw [Prod.eta] at bounce
    rw [bounce]
    simp only [dot,position,radialLoss,eq,Option.elim_some]
    ring

private theorem energy_comparison (v : Point) :
    dot v v≤(length₁ v)^2 ∧ (length₁ v)^2≤2*dot v v := by
  have cross := mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)
  have square := sq_nonneg (|v.1|-|v.2|)
  dsimp only [dot,length₁]
  constructor <;> nlinarith only [cross,square,sq_abs v.1,sq_abs v.2]

private theorem component_bound {u v : Point} (same : dot u u=dot v v) :
    |u.1|≤length₁ v ∧ |u.2|≤length₁ v := by
  have energy := (energy_comparison v).1
  have pos : 0≤length₁ v := add_nonneg (abs_nonneg _) (abs_nonneg _)
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) pos).mp
    rw [sq_abs]
    dsimp only [dot] at same energy
    nlinarith only [same,energy,sq_nonneg u.2]
  · apply (sq_le_sq₀ (abs_nonneg _) pos).mp
    rw [sq_abs]
    dsimp only [dot] at same energy
    nlinarith only [same,energy,sq_nonneg u.1]

/-- A horizontal contact with upward incoming vertical component
exceeding the chosen fraction of the launch's coordinate speed. -/
def SteepUpwardCap {n : ℕ} (height : Fin n → Option ℝ) (i : Fin n) (v : Point)
    (threshold : ℝ) : Prop := (height i).isSome=true ∧ threshold<v.2

noncomputable def steepUpwardCount {n : ℕ} (height : Fin n → Option ℝ)
    (r : ℕ → Ray) (i : ℕ → Fin n) (threshold : ℝ) (a count : ℕ) : ℕ := by
  classical
  exact (List.range' a count).countP fun j => decide (SteepUpwardCap height (i j) (r j).direction threshold)

open scoped Classical in
private theorem steepUpwardCount_succ {n : ℕ} (height : Fin n → Option ℝ)
    (r : ℕ → Ray) (i : ℕ → Fin n) (threshold : ℝ) (a count : ℕ) :
    steepUpwardCount height r i threshold a (count+1) =
      steepUpwardCount height r i threshold (a+1) count+
       (if SteepUpwardCap height (i a) (r a).direction threshold then 1 else 0) := by
  classical
  by_cases atCap : SteepUpwardCap height (i a) (r a).direction threshold <;>
    simp [steepUpwardCount,List.range'_succ,atCap]

/-- A long block of actual reflections needs many non-grazing upward
horizontal arrivals. The bound depends on the separation and size of
the mirror layout and is insensitive to the launch speed. -/
theorem steep_upward_frequency {n : ℕ} {ms : Fin n → Mirror}
    (height : Fin n → Option ℝ) {K R δ η : ℝ} (cap : 0≤K) (radius : 0≤R) (eta : 0≤η)
    (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0)
    (box : ∀ i z, z∈(ms i).closedSegment → |z.1|≤R ∧ |z.2|≤R)
    (gap : ∀ i j, i≠j → ∀ z∈(ms i).closedSegment, ∀ w∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance z w)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (moving : (r 0).direction≠(0,0))
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    (a count : ℕ) (afterFirst : 0<a) :
    (count:ℝ)*(δ-8*K*η)≤16*R+8*K*(steepUpwardCount height r i (η*length₁ (r 0).direction) a count : ℝ) := by
  classical
  let v := (r 0).direction
  let S := length₁ v
  let E := dot v v
  let Q (j : ℕ) := dot (r j).origin (r j).direction
  let hits := steepUpwardCount height r i (η*S)
  have Epos : 0<E := ObtusePhaseTermination.energy_positive moving
  have Snonnegative : 0≤S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have Spos : 0<S := by
    have inequality : E≤S^2 := (energy_comparison v).1
    exact lt_of_le_of_ne Snonnegative (by intro zero; rw [←zero,zero_pow (by decide)] at inequality; linarith)
  have same (j : ℕ) : dot (r j).direction (r j).direction=E := by
    induction j with
    | zero => rfl
    | succ j ih => rw [(steps j).2]; exact (ObtuseReturnPressure.conserve_motion _ _).trans ih
  have onMirror (j : ℕ) (positive : 0<j) : ∃ k, (r j).origin∈(ms k).closedSegment := by
    cases j with
    | zero => omega
    | succ j => rw [(steps j).2]; exact ⟨i j,(steps j).1.1.2.1⟩
  have projection (j : ℕ) (positive : 0<j) : -(2*R*S)≤Q j ∧ Q j≤2*R*S := by
    obtain ⟨k,member⟩ := onMirror j positive
    obtain ⟨x,y⟩ := box k _ member
    obtain ⟨u,w⟩ := component_bound (same j)
    have bx := mul_le_mul x u (abs_nonneg _) radius
    have by' := mul_le_mul y w (abs_nonneg _) radius
    rw [←abs_mul,abs_le] at bx by'
    dsimp only [Q,dot]
    exact ⟨by linarith only [bx.1,by'.1],by linarith only [bx.2,by'.2]⟩
  have flight (j : ℕ) (positive : 0<j) : δ*S≤4*(t j*E) := by
    obtain ⟨k,member⟩ := onMirror j positive
    have contact := (steps j).1.1
    have different : k≠i j := fun eq =>
      ObtuseProjectionTrimming.no_contact_from_own_segment (eq ▸ member) contact
    have distance := gap k (i j) different _ member _ contact.2.1
    rw [ObtuseReturnPressure.flight_distance _ _ _ contact.1.le] at distance
    obtain ⟨u,w⟩ := component_bound (same j)
    have gain := distance.trans (mul_le_mul_of_nonneg_left (add_le_add u w) contact.1.le)
    have square : S^2≤2*E := (energy_comparison v).2
    have value := mul_le_mul_of_nonneg_right gain Snonnegative
    have scaled := mul_le_mul_of_nonneg_left square contact.1.le
    nlinarith only [value,scaled]
  have loss (j : ℕ) : radialLoss height (i j) (r j).direction≤
      2*K*S*(η+(if SteepUpwardCap height (i j) (r j).direction (η*S) then 1 else 0)) := by
    have threshold : 0≤η*S := mul_nonneg eta Snonnegative
    have magnitude := (component_bound (same j)).2
    have profile := shape (i j)
    cases tag : height (i j) with
    | none =>
      simp only [radialLoss,SteepUpwardCap,tag,Option.elim_none,Option.isSome_none,
        Bool.false_eq_true,false_and,if_false,add_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) cap) Snonnegative) eta
    | some h =>
      rw [tag] at profile
      have hBound : 0≤h ∧ h≤K := profile.2
      simp only [radialLoss,SteepUpwardCap,tag,Option.elim_some,Option.isSome_some,true_and]
      by_cases steep : η*S<(r j).direction.2
      · rw [if_pos steep]
        have rise := threshold.trans_lt steep
        have high := (le_abs_self _).trans magnitude
        have left := mul_le_mul hBound.2 high rise.le cap
        have right := mul_nonneg (mul_nonneg cap Snonnegative) eta
        nlinarith only [left,right]
      · rw [if_neg steep,add_zero]
        have left := mul_le_mul_of_nonneg_left (le_of_not_gt steep) hBound.1
        have right := mul_le_mul_of_nonneg_right hBound.2 threshold
        nlinarith only [left,right]
  have perStep (j : ℕ) (positive : 0<j) :
      S*(δ-8*K*η)≤4*(Q (j+1)-Q j)+
        8*K*S*(if SteepUpwardCap height (i j) (r j).direction (η*S) then 1 else 0) := by
    have change := radial_step shape (steps j).1.1
    rw [←(steps j).2,same j] at change
    change Q (j+1)=Q j+t j*E-radialLoss height (i j) (r j).direction at change
    nlinarith only [flight j positive,loss j,change]
  have total (count a : ℕ) (positive : 0<a) :
      (count:ℝ)*S*(δ-8*K*η)≤4*(Q (a+count)-Q a)+8*K*S*(hits a count:ℝ) := by
    induction count generalizing a with
    | zero => simp [hits,steepUpwardCount]
    | succ count ih =>
      have previous := ih (a+1) (by omega)
      rw [show a+1+count=a+(count+1) by omega] at previous
      rw [show hits a (count+1)=hits (a+1) count+
        (if SteepUpwardCap height (i a) (r a).direction (η*S) then 1 else 0) from
          steepUpwardCount_succ height r i (η*S) a count]
      push_cast
      by_cases atCap : SteepUpwardCap height (i a) (r a).direction (η*S)
      · simp only [atCap,if_true]
        have step := perStep a positive
        rw [if_pos atCap] at step
        nlinarith only [previous,step]
      · simp only [atCap,if_false]
        have step := perStep a positive
        rw [if_neg atCap] at step
        nlinarith only [previous,step]
  have bound := total count a afterFirst
  have start := (projection a afterFirst).1
  have finish := (projection (a+count) (by omega)).2
  apply le_of_mul_le_mul_left _ Spos
  change S*((count:ℝ)*(δ-8*K*η))≤S*(16*R+8*K*(hits a count:ℝ))
  nlinarith only [bound,start,finish]

/-- Between any two sufficiently distant reflection indices, there
is an upward horizontal arrival with slope bounded away from grazing.
The spacing and incidence margin depend only on the mirror layout. -/
theorem uniform_steep_upward_caps {n : ℕ} (ms : Fin n → Mirror)
    (height : Fin n → Option ℝ) {K : ℝ} (cap : 0<K)
    (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ η>0, ∃ B : ℕ, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      (r 0).direction≠(0,0) →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ a : ℕ, ∃ j, a<j ∧ j≤a+B ∧
        SteepUpwardCap height (i j) (r j).direction (η*length₁ (r 0).direction) := by
  classical
  obtain ⟨δ,positive,gap⟩ := MirrorSeparation.finite ms different disjoint
  obtain ⟨R,nonnegative,box⟩ := UnboundedCell.closed_mirror_box ms (0,0)
  let η := δ/(16*K)
  have denominator : 0<16*K := mul_pos (by norm_num) cap
  have eta : 0<η := div_pos positive denominator
  have margin : δ-8*K*η=δ/2 := by
    have formula : η*(16*K)=δ := div_mul_cancel₀ _ denominator.ne'
    linarith only [formula]
  obtain ⟨B,large⟩ := exists_nat_gt (32*R/δ)
  refine ⟨η,eta,B,?_⟩
  intro r i t moving steps a
  have tight := steep_upward_frequency height cap.le nonnegative eta.le shape
    (fun j z member => by simpa using box j z member) gap r i t moving steps (a+1) B (by omega)
  by_contra! absent
  have empty : steepUpwardCount height r i (η*length₁ (r 0).direction) (a+1) B=0 := by
    unfold steepUpwardCount
    apply List.countP_eq_zero.mpr
    intro j member
    have bounds := List.mem_range'.mp member
    intro yes
    exact absent j (by omega) (by omega) (of_decide_eq_true yes)
  rw [margin,empty] at tight
  have longer := (div_lt_iff₀ positive).mp large
  norm_num at tight
  linarith only [tight,longer]

/-- One finite collection of words suffices for every physical return
to a horizontal mirror with a uniformly non-grazing downward departure. -/
theorem finite_words_to_steep_cap {n : ℕ} (ms : Fin n → Mirror)
    (height : Fin n → Option ℝ) {K : ℝ} (cap : 0<K)
    (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ η>0, ∃ words : List (List (Fin n)), ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      (r 0).direction≠(0,0) →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ a : ℕ, ∃ j>a, ∃ word∈words,
        word≠[] ∧ ClosedFollows ms word (r (a+1)) (r (j+1)) ∧
        ∃ h, height (i j)=some h ∧ (r (j+1)).origin.2=h ∧
          (r (j+1)).direction.2 < -(η*length₁ (r 0).direction) := by
  obtain ⟨η,positive,B,regular⟩ := uniform_steep_upward_caps ms height cap shape different disjoint
  refine ⟨η,positive,MirrorWordUnfold.words n B,?_⟩
  intro r i t moving steps a
  obtain ⟨j,after,within,tag,rises⟩ := regular r i t moving steps a
  let word := (List.range' (a+1) (j-a)).map i
  have size : word.length=j-a := by simp [word]
  have withinWord : word.length≤B := by rw [size]; omega
  have nonempty : word≠[] := by
    intro empty
    rw [empty,List.length_nil] at size
    omega
  have path := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps (a+1) (j-a)
  rw [show a+1+(j-a)=j+1 by omega] at path
  refine ⟨j,after,word,MirrorWordUnfold.mem_words B word withinWord,nonempty,path,?_⟩
  cases horizontal : height (i j) with
  | none => simp [horizontal] at tag
  | some h =>
    have profile := shape (i j)
    rw [horizontal] at profile
    refine ⟨h,rfl,?_,?_⟩
    · rw [(steps j).2]
      exact level_at_closed_point profile.1 (steps j).1.1.2.1
    · rw [(steps j).2]
      have turn := reflected_base profile.1 (r j).direction.1 (r j).direction.2
      rw [Prod.eta] at turn
      change (reflected (ms (i j)) (r j).direction).2 < _
      rw [turn]
      exact neg_lt_neg rises

/-- In the four-mirror layout, if an open angular interval contains
no escape, it contains a nonperiodic ray that repeatedly returns to
the non-grazing horizontal section using a finite set of words. -/
theorem trapped_interval_has_nonperiodic_steep_returns {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) {p q H K : ℝ} (ordered : p<q) (positiveH : 0≤H) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ η>0, ∃ words : List (List (Fin n)), ∀ o : Point, ∀ {h lo hi : ℝ}, h≠0 → lo<hi →
      (∀ v, lo<v → v<hi → ¬EscapesWithReflectingTips ms ⟨o,(h,v)⟩) →
      ∃ v, lo<v ∧ v<hi ∧ ¬RepeatsWithReflectingTips ms ⟨o,(h,v)⟩ ∧
        ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨o,(h,v)⟩ ∧
          (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) ∧
          ∀ a, ∃ j>a, ∃ word∈words, word≠[] ∧ ClosedFollows ms word (r (a+1)) (r (j+1)) ∧
            (i j=C ∨ i j=D) ∧ (r (j+1)).direction.2 < -(η*length₁ (h,v)) := by
  let height (i : Fin n) : Option ℝ := if i=C then some H else if i=D then some K else none
  have positiveK := positiveH.trans_lt levels
  have shape (i : Fin n) : match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0 := by
    by_cases lower : i=C
    · subst i
      simpa only [height,if_pos rfl] using And.intro near (And.intro positiveH levels.le)
    by_cases upper : i=D
    · subst i
      simpa only [height,if_neg lower,if_pos rfl,if_true] using And.intro far (And.intro positiveK.le le_rfl)
    have tilted : i=P ∨ i=Q := by
      rcases complete i with atP | atQ | onC | onD
      · exact .inl atP
      · exact .inr atQ
      · exact (lower onC).elim
      · exact (upper onD).elim
    simp only [height,if_neg lower,if_neg upper]
    rcases tilted with rfl | rfl
    · exact ⟨p,left⟩
    · exact ⟨q,right⟩
  have different := ObtuseFourReturns.distinct_layout ms P Q C D p q H K levels ordered
    complete left right near far
  obtain ⟨η,positive,words,returns⟩ := finite_words_to_steep_cap ms height positiveK shape different disjoint
  refine ⟨η,positive,words,?_⟩
  intro o h lo hi axis width trapped
  obtain ⟨v,lower,upper,escapeOrTrace⟩ := MirrorReflectingWordSpread.escapes_or_nonperiodic_in_interval
    ms different disjoint o axis width
  obtain ⟨aperiodic,r,i,t,initial,steps⟩ := escapeOrTrace.resolve_left (trapped v lower upper)
  have moving : (r 0).direction≠(0,0) := by
    rw [initial]
    exact fun zero => axis (congrArg Prod.fst zero)
  refine ⟨v,lower,upper,aperiodic,r,i,t,initial,steps,?_⟩
  intro a
  obtain ⟨j,after,word,listed,nonempty,path,L,face,_,down⟩ := returns r i t moving steps a
  have horizontal : i j=C ∨ i j=D := by
    by_contra! unsupported
    simp [height,unsupported.1,unsupported.2] at face
  rw [initial] at down
  exact ⟨j,after,word,listed,nonempty,path,horizontal,down⟩

#print axioms steep_upward_frequency
#print axioms uniform_steep_upward_caps
#print axioms finite_words_to_steep_cap
#print axioms trapped_interval_has_nonperiodic_steep_returns

end OMA.S_mo_286155.ObtuseUpwardCapFrequency
