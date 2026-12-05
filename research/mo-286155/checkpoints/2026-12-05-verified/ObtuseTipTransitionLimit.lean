import MirrorOpenChord
import AdaptiveApexChord

namespace OMA.S_mo_286155.ObtuseTipTransitionLimit

open AdaptiveApex MirrorSeparation MirrorWordUnfold MirrorDoubleTip
open MirrorTipConventions MirrorEndpointEvents ObtuseTrappedTipDensity ObtuseFarTargetSource
open ObtuseProjectionTrimming ObtuseTwoGlue RaySegmentTest MirrorOpenChord

/-- On unfolding the reflection at the middle mirror, the tip lies
strictly between a point on the incoming mirror and the reflected
image of a point on the outgoing mirror. -/
def LimitingTipTransition (before middle next : Mirror) (tip : Point) : Prop :=
  ∃ a∈before.closedSegment, ∃ b∈next.closedSegment, ∃ weight : ℝ,
    0<weight ∧ weight<1 ∧ tip=blend a (image middle b) weight

/-- The limiting reflection satisfies the unfolded equation and
neither open flight has a transverse interior blocker. -/
def VisibleLimitingTipTransition {n : ℕ} (ms : Fin n → Mirror)
    (before middle next : Mirror) (tip : Point) : Prop :=
  ∃ a∈before.closedSegment, ∃ b∈next.closedSegment, ∃ weight : ℝ,
    0<weight ∧ weight<1 ∧ tip=blend a (image middle b) weight ∧
    ClearOpenChord ms a tip ∧ ClearOpenChord ms tip b

theorem VisibleLimitingTipTransition.reflection_condition {n : ℕ} {ms : Fin n → Mirror}
    {before middle next : Mirror} {tip : Point}
    (visible : VisibleLimitingTipTransition ms before middle next tip) :
    LimitingTipTransition before middle next tip := by
  obtain ⟨a,ha,b,hb,w,wLo,wHi,eq,_,_⟩ := visible
  exact ⟨a,ha,b,hb,w,wLo,wHi,eq⟩

private theorem blend_advance (a v : Point) (t weight : ℝ) :
    blend a (advance a v t) weight=advance a v (weight*t) := by
  apply Prod.ext <;> dsimp [blend,advance] <;> ring

private theorem image_twice (m : Mirror) (z : Point) : image m (image m z)=z := by
  have fixed : image m m.startPoint=m.startPoint := by
    simp [image,toward,advance,reflected,dot]
  change image m (advance m.startPoint (reflected m (toward m.startPoint z)) 1)=z
  rw [image_advance,fixed,mirror_involution]
  apply Prod.ext <;> dsimp [advance,toward] <;> ring

/-- The outgoing displacement has the direction of the specular
reflection of the incoming displacement, with positive flight scale. -/
theorem limiting_tip_reflects {before middle next : Mirror} {tip : Point}
    (onMiddle : tip∈middle.closedSegment)
    (transition : LimitingTipTransition before middle next tip) :
    ∃ a∈before.closedSegment, ∃ b∈next.closedSegment, ∃ scale : ℝ,
      0<scale ∧ b=advance tip (reflected middle (toward a tip)) scale := by
  obtain ⟨a,ha,b,hb,w,wPos,wLt,position⟩ := transition
  let scale := (1-w)/w
  have scalePos : 0<scale := div_pos (sub_pos.mpr wLt) wPos
  have relation : scale*w=1-w := div_mul_cancel₀ _ wPos.ne'
  have unfolded : image middle b=advance tip (toward a tip) scale := by
    apply Prod.ext
    · have coordinate := congrArg Prod.fst position
      dsimp [blend] at coordinate
      change (image middle b).1=tip.1+scale*(tip.1-a.1)
      apply mul_right_cancel₀ wPos.ne'
      calc
        (image middle b).1*w = tip.1-(1-w)*a.1 := by linarith only [coordinate]
        _ = (tip.1+scale*(tip.1-a.1))*w := by
          rw [add_mul,mul_right_comm scale,relation]
          ring
    · have coordinate := congrArg Prod.snd position
      dsimp [blend] at coordinate
      change (image middle b).2=tip.2+scale*(tip.2-a.2)
      apply mul_right_cancel₀ wPos.ne'
      calc
        (image middle b).2*w = tip.2-(1-w)*a.2 := by linarith only [coordinate]
        _ = (tip.2+scale*(tip.2-a.2))*w := by
          rw [add_mul,mul_right_comm scale,relation]
          ring
  have folded := congrArg (image middle) unfolded
  rw [image_twice,image_advance,image_fixes_closed middle tip onMiddle] at folded
  exact ⟨a,ha,b,hb,scale,scalePos,folded⟩

/-- A visible transition whose incoming displacement is transverse
to the middle mirror's supporting line. -/
def TransverseVisibleTipTransition {n : ℕ} (ms : Fin n → Mirror)
    (before middle next : Mirror) (tip : Point) : Prop :=
  ∃ a∈before.closedSegment, ∃ b∈next.closedSegment, ∃ weight : ℝ,
    0<weight ∧ weight<1 ∧ tip=blend a (image middle b) weight ∧
    ClearOpenChord ms a tip ∧ ClearOpenChord ms tip b ∧
    middle.sideRate (toward a tip)≠0

theorem TransverseVisibleTipTransition.visible {n : ℕ} {ms : Fin n → Mirror}
    {before middle next : Mirror} {tip : Point}
    (actual : TransverseVisibleTipTransition ms before middle next tip) :
    VisibleLimitingTipTransition ms before middle next tip := by
  obtain ⟨a,ha,b,hb,w,wLo,wHi,eq,left,right,_⟩ := actual
  exact ⟨a,ha,b,hb,w,wLo,wHi,eq,left,right⟩

private theorem unfold_two_contacts {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    {i : Fin n} {t τ : ℝ} (first : ClosedContact r (ms i) t) (τPos : 0<τ)
    (left : ClearOpenChord ms r.origin (afterHit r (ms i) t).origin)
    (right : ClearOpenChord ms (afterHit r (ms i) t).origin
      (advance (afterHit r (ms i) t).origin (afterHit r (ms i) t).direction τ)) :
    let middle := afterHit r (ms i) t
    let landing := advance middle.origin middle.direction τ
    ∃ weight : ℝ, 0<weight ∧ weight<1 ∧
      middle.origin=blend r.origin (image (ms i) landing) weight ∧
      ClearOpenChord ms r.origin middle.origin ∧ ClearOpenChord ms middle.origin landing ∧
      (ms i).sideRate (toward r.origin middle.origin)≠0 := by
  dsimp only
  let middle := afterHit r (ms i) t
  let landing := advance middle.origin middle.direction τ
  have onMiddle : middle.origin∈(ms i).closedSegment := first.2.1
  have span : 0<t+τ := add_pos first.1 τPos
  let weight := t/(t+τ)
  have travel : weight*(t+τ)=t := div_mul_cancel₀ _ span.ne'
  have unfolded : image (ms i) landing=advance r.origin r.direction (t+τ) := by
    dsimp only [landing]
    rw [image_advance,image_fixes_closed (ms i) _ onMiddle]
    change advance (advance r.origin r.direction t)
      (reflected (ms i) (reflected (ms i) r.direction)) τ=_
    rw [mirror_involution]
    apply Prod.ext <;> dsimp [advance] <;> ring
  have exactPoint : middle.origin=blend r.origin (image (ms i) landing) weight := by
    rw [unfolded,blend_advance,travel]
    rfl
  have transverse : (ms i).sideRate (toward r.origin middle.origin)≠0 := by
    have rate : (ms i).sideRate (toward r.origin middle.origin)=t*(ms i).sideRate r.direction := by
      dsimp [middle,afterHit,Mirror.sideRate,advance,toward]
      ring
    rw [rate]
    exact mul_ne_zero first.1.ne' first.2.2
  exact ⟨weight,div_pos first.1 span,
    (div_lt_one span).mpr (by linarith only [τPos]),exactPoint,
    left,right,transverse⟩

/-- An exact first-tip transition supplies a transverse clear
reflection at the tip, using the same two neighboring mirrors. -/
theorem first_tip_transition_is_transverse_visible {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {before i : Fin n} {tip : Bool} {j : Fin n} {depth : ℕ} {u : ℝ}
    (visit : FirstTipTransitionAfter ms o before i tip j depth u) :
    TransverseVisibleTipTransition ms (ms before) (ms i) (ms j)
      (if tip then (ms i).endPoint else (ms i).startPoint) := by
  obtain ⟨word,z,t,τ,_,last,event,position,next⟩ := visit
  obtain ⟨past,shape⟩ := List.getLast?_eq_some_iff.mp last
  have prefixPath := event.path.follows
  rw [shape] at prefixPath
  obtain ⟨a,s,_,incoming,previous⟩ := MirrorSlopePaths.split_last prefixPath
  have onBefore : z.origin∈(ms before).closedSegment := by
    rw [previous]
    exact reflecting_closed incoming.1.2.1
  have onMiddle : advance z.origin z.direction t∈(ms i).closedSegment := by
    rcases event.endpoint with start | stop
    · exact ⟨0,le_rfl,zero_le_one,by rw [start]; simp [advance]⟩
    · refine ⟨1,zero_le_one,le_rfl,?_⟩
      rw [stop]
      apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring
  have first : ClosedFirst ms z i t := ⟨⟨event.positive,onMiddle,event.transverse⟩,event.first⟩
  obtain ⟨weight,positive,small,eq,incomingClear,outgoingClear,transverse⟩ :=
    unfold_two_contacts first.1 next.1.1
      (clear_open_chord_of_closed_first first) (clear_open_chord_of_closed_first next)
  rw [←position]
  exact ⟨z.origin,onBefore,_,next.1.2.1,weight,positive,small,eq,incomingClear,outgoingClear,transverse⟩

private theorem visit_in_unfolded_chord {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {before i : Fin n} {tip : Bool} {j : Fin n} {depth : ℕ} {u : ℝ}
    (visit : ApproachesTipThenHits ms o before i tip j depth u) :
    before≠i ∧ j≠i ∧
      ∃ z a b : Point, a∈(ms before).closedSegment ∧ b∈(ms j).closedSegment ∧
        ∃ weight : ℝ, 0<weight ∧ weight<1 ∧ z=blend a (image (ms i) b) weight ∧
          distance z (if tip then (ms i).endPoint else (ms i).startPoint)<1/((depth:ℝ)+1) ∧
          ClearOpenChord ms a z ∧ ClearOpenChord ms z b := by
  obtain ⟨word,m,τ,_,last,path,next,close⟩ := visit
  obtain ⟨a,t,early,first,middle⟩ := MirrorSlopePaths.split_last path
  obtain ⟨past,shape⟩ := List.getLast?_eq_some_iff.mp last
  rw [shape] at early
  obtain ⟨b,s,_,incoming,previous⟩ := MirrorSlopePaths.split_last early
  have beforeOn : a.origin∈(ms before).closedSegment := by
    rw [previous]
    exact reflecting_closed incoming.1.2.1
  have atMiddle : m.origin∈(ms i).closedSegment := by
    rw [middle]
    exact reflecting_closed first.1.2.1
  let landing := advance m.origin m.direction τ
  have landingOn : landing∈(ms j).closedSegment := reflecting_closed next.1.2.1
  have incomingDifferent : before≠i := by
    intro same
    rw [same] at beforeOn
    exact no_contact_from_own_segment beforeOn (closed_contact_of_hit first.1)
  have outgoingDifferent : j≠i := by
    intro same
    rw [same] at next
    exact no_contact_from_own_segment atMiddle (closed_contact_of_hit next.1)
  have leftClear : ClearOpenChord ms a.origin (afterHit a (ms i) t).origin :=
    clear_open_chord_of_first first
  have rightClear : ClearOpenChord ms (afterHit a (ms i) t).origin
      (advance (afterHit a (ms i) t).origin (afterHit a (ms i) t).direction τ) := by
    rw [←middle]
    exact clear_open_chord_of_first next
  obtain ⟨weight,wPos,wHi,eq,left,right,_⟩ :=
    unfold_two_contacts (closed_contact_of_hit first.1) next.1.1 leftClear rightClear
  rw [←middle] at eq left right
  exact ⟨incomingDifferent,outgoingDifferent,m.origin,a.origin,landing,beforeOn,landingOn,
    weight,wPos,wHi,eq,close,left,right⟩

private theorem select_nested_unit_parameter (F : ℝ → Set ℝ)
    (nonempty : ∀ ε>0, (F ε).Nonempty)
    (nested : ∀ {a b}, a≤b → F a ⊆ F b)
    (unit : ∀ {ε v}, v∈F ε → 0≤v ∧ v≤1) :
    ∃ v₀, 0≤v₀ ∧ v₀≤1 ∧ ∀ ε>0, ∃ v∈F ε, |v-v₀|<ε := by
  let cap (ε : ℝ) := sSup (F ε)
  let caps : Set ℝ := {r | ∃ ε>0, r=cap ε}
  have bounded (ε : ℝ) : BddAbove (F ε) := ⟨1,fun _ hv => (unit hv).2⟩
  have lower (ε : ℝ) (pos : 0<ε) : 0≤cap ε := by
    obtain ⟨v,hv⟩ := nonempty ε pos
    exact (unit hv).1.trans (le_csSup (bounded ε) hv)
  have hasCap : caps.Nonempty := ⟨cap 1,1,zero_lt_one,rfl⟩
  have down : BddBelow caps := ⟨0,fun _ ⟨ε,pos,value⟩ => value ▸ lower ε pos⟩
  let v₀ := sInf caps
  refine ⟨v₀,le_csInf hasCap (fun _ ⟨ε,pos,value⟩ => value ▸ lower ε pos),
    (csInf_le down (show cap 1∈caps from ⟨1,zero_lt_one,rfl⟩)).trans
      (csSup_le (nonempty 1 zero_lt_one) (fun _ hv => (unit hv).2)),?_⟩
  intro ε pos
  obtain ⟨bound,⟨δ,δPos,atCap⟩,lt⟩ := exists_lt_of_csInf_lt hasCap (lt_add_of_pos_right v₀ pos)
  rw [atCap] at lt
  let tiny := min δ ε
  have tinyPos : 0<tiny := lt_min δPos pos
  have mid : v₀-ε<cap tiny :=
    (sub_lt_self v₀ pos).trans_le (csInf_le down (show cap tiny∈caps from ⟨tiny,tinyPos,rfl⟩))
  obtain ⟨v,hv,near⟩ := exists_lt_of_lt_csSup (nonempty tiny tinyPos) mid
  have nearAbove := (le_csSup (bounded δ) (nested (min_le_left _ _) hv)).trans_lt lt
  exact ⟨v,nested (min_le_right _ _) hv,abs_lt.mpr ⟨by linarith only [near],by linarith only [nearAbove]⟩⟩

private theorem unit_cube_limit (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (existsNear : ∀ ε>0, ∃ a b r, a∈Set.Icc 0 1 ∧ b∈Set.Icc 0 1 ∧ r∈Set.Icc 0 1 ∧ P ε a b r)
    (loosen : ∀ {ε δ a b r}, ε≤δ → P ε a b r → P δ a b r) :
    ∃ A B R : ℝ, A∈Set.Icc 0 1 ∧ B∈Set.Icc 0 1 ∧ R∈Set.Icc 0 1 ∧
      ∀ ε>0, ∃ a b r, a∈Set.Icc 0 1 ∧ b∈Set.Icc 0 1 ∧ r∈Set.Icc 0 1 ∧
        |a-A|<ε ∧ |b-B|<ε ∧ |r-R|<ε ∧ P ε a b r := by
  let first (ε : ℝ) : Set ℝ :=
    {a | a∈Set.Icc 0 1 ∧ ∃ b r, b∈Set.Icc 0 1 ∧ r∈Set.Icc 0 1 ∧ P ε a b r}
  obtain ⟨A,Alo,Ahi,approxA⟩ := select_nested_unit_parameter first
    (fun ε pos => by
      obtain ⟨a,b,r,ha,hb,hr,valid⟩ := existsNear ε pos
      exact ⟨a,ha,b,r,hb,hr,valid⟩)
    (fun order _ ⟨ha,b,r,hb,hr,valid⟩ => ⟨ha,b,r,hb,hr,loosen order valid⟩)
    (fun member => member.1)
  let second (ε : ℝ) : Set ℝ :=
    {b | b∈Set.Icc 0 1 ∧ ∃ a r, a∈Set.Icc 0 1 ∧ r∈Set.Icc 0 1 ∧ |a-A|<ε ∧ P ε a b r}
  obtain ⟨B,Blo,Bhi,approxB⟩ := select_nested_unit_parameter second
    (fun ε pos => by
      obtain ⟨a,⟨ha,b,r,hb,hr,valid⟩,near⟩ := approxA ε pos
      exact ⟨b,hb,a,r,ha,hr,near,valid⟩)
    (fun order _ ⟨hb,a,r,ha,hr,near,valid⟩ =>
      ⟨hb,a,r,ha,hr,near.trans_le order,loosen order valid⟩)
    (fun member => member.1)
  let third (ε : ℝ) : Set ℝ :=
    {r | r∈Set.Icc 0 1 ∧ ∃ a b, a∈Set.Icc 0 1 ∧ b∈Set.Icc 0 1 ∧
      |a-A|<ε ∧ |b-B|<ε ∧ P ε a b r}
  obtain ⟨R,Rlo,Rhi,approxR⟩ := select_nested_unit_parameter third
    (fun ε pos => by
      obtain ⟨b,⟨hb,a,r,ha,hr,nearA,valid⟩,nearB⟩ := approxB ε pos
      exact ⟨r,hr,a,b,ha,hb,nearA,nearB,valid⟩)
    (fun order _ ⟨hr,a,b,ha,hb,nearA,nearB,valid⟩ =>
      ⟨hr,a,b,ha,hb,nearA.trans_le order,nearB.trans_le order,loosen order valid⟩)
    (fun member => member.1)
  refine ⟨A,B,R,⟨Alo,Ahi⟩,⟨Blo,Bhi⟩,⟨Rlo,Rhi⟩,fun ε pos => ?_⟩
  obtain ⟨r,⟨hr,a,b,ha,hb,nearA,nearB,valid⟩,nearR⟩ := approxR ε pos
  exact ⟨a,b,r,ha,hb,hr,nearA,nearB,nearR,valid⟩

private theorem scalar_chord_limit {A₀ A₁ B₀ B₁ A B R z : ℝ}
    (near : ∀ ε>0, ∃ a b r, r∈Set.Icc (0:ℝ) 1 ∧ |a-A|<ε ∧ |b-B|<ε ∧ |r-R|<ε ∧
      |(1-r)*(A₀+a*A₁)+r*(B₀+b*B₁)-z|<ε) :
    (1-R)*(A₀+A*A₁)+R*(B₀+B*B₁)=z := by
  let limit := (1-R)*(A₀+A*A₁)+R*(B₀+B*B₁)
  let slope := B₀+B*B₁-(A₀+A*A₁)
  let C := 1+|A₁|+|B₁|+|slope|
  have Cpos : 0<C := by dsimp [C]; positivity
  by_contra different
  let gap := |limit-z|
  have gapPos : 0<gap := abs_pos.mpr (sub_ne_zero.mpr different)
  let ε := gap/C
  obtain ⟨a,b,r,hr,nearA,nearB,nearR,nearZ⟩ := near ε (div_pos gapPos Cpos)
  let f := (1-r)*(A₀+a*A₁)+r*(B₀+b*B₁)
  have eq : f-limit=(1-r)*(A₁*(a-A)) + r*(B₁*(b-B)) + slope*(r-R) := by
    dsimp [f,limit,slope]
    ring
  have first : |(1-r)*(A₁*(a-A))|≤|A₁| *ε := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2)]
    calc
      _ ≤ 1*(|A₁| *|a-A|) :=
        mul_le_mul_of_nonneg_right (by linarith only [hr.1]) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left nearA.le (abs_nonneg _)
  have second : |r*(B₁*(b-B))|≤|B₁| *ε := by
    rw [abs_mul,abs_mul,abs_of_nonneg hr.1]
    calc
      _ ≤ 1*(|B₁| *|b-B|) := mul_le_mul_of_nonneg_right hr.2 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left nearB.le (abs_nonneg _)
  have third : |slope*(r-R)|≤|slope| *ε := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left nearR.le (abs_nonneg _)
  have total : |f-limit|≤|A₁| *ε+|B₁| *ε+|slope| *ε := by
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add first second)) third)
  have triangle := abs_sub_le limit f z
  rw [abs_sub_comm limit f] at triangle
  have tight : gap<C*ε := by
    dsimp only [C,gap]
    nlinarith only [triangle,total,nearZ]
  exact tight.not_ge (by dsimp only [ε]; rw [mul_div_cancel₀ _ Cpos.ne'])

private theorem advance_parameter_distance (start v : Point) (s t : ℝ) :
    distance (advance start v s) (advance start v t) =
      |s-t| *(|v.1|+|v.2|) := by
  have x : start.1+s*v.1-(start.1+t*v.1)=(s-t)*v.1 := by ring
  have y : start.2+s*v.2-(start.2+t*v.2)=(s-t)*v.2 := by ring
  dsimp [distance,advance]
  rw [x,y,abs_mul,abs_mul,mul_add]

private theorem limit_of_unfolded_chords {n : ℕ} {ms : Fin n → Mirror} {before middle next : Mirror} {tip : Point}
    (onMiddle : tip∈middle.closedSegment)
    (beforeApart : Disjoint before.closedSegment middle.closedSegment)
    (nextApart : Disjoint next.closedSegment middle.closedSegment)
    (approach : ∀ ε>0, ∃ q, distance q tip<ε ∧
      ∃ a∈before.closedSegment, ∃ b∈next.closedSegment, ∃ weight : ℝ,
        0≤weight ∧ weight≤1 ∧ q=blend a (image middle b) weight ∧
        ClearOpenChord ms a q ∧ ClearOpenChord ms q b) :
    VisibleLimitingTipTransition ms before middle next tip := by
  let a (u : ℝ) := advance before.startPoint before.tangent u
  let b (v : ℝ) := advance next.startPoint next.tangent v
  let f (u v r : ℝ) := blend (a u) (image middle (b v)) r
  have full : ∀ ε>0, ∃ u v r, u∈Set.Icc 0 1 ∧ v∈Set.Icc 0 1 ∧ r∈Set.Icc 0 1 ∧
      distance (f u v r) tip<ε ∧ ClearOpenChord ms (a u) (f u v r) ∧
        ClearOpenChord ms (f u v r) (b v) := by
    intro ε pos
    obtain ⟨_,near,_,⟨u,ulo,uhi,rfl⟩,_,⟨v,vlo,vhi,rfl⟩,r,rlo,rhi,rfl,left,right⟩ := approach ε pos
    exact ⟨u,v,r,⟨ulo,uhi⟩,⟨vlo,vhi⟩,⟨rlo,rhi⟩,near,left,right⟩
  obtain ⟨A,B,R,hA,hB,hR,near⟩ :=
    unit_cube_limit (fun ε u v r => distance (f u v r) tip<ε ∧
        ClearOpenChord ms (a u) (f u v r) ∧ ClearOpenChord ms (f u v r) (b v))
      full (fun order ⟨bound,left,right⟩ => ⟨bound.trans_le order,left,right⟩)
  have formula (u v r : ℝ) :
      f u v r=blend (advance before.startPoint before.tangent u)
        (advance (image middle next.startPoint) (reflected middle next.tangent) v) r := by
    dsimp [f,a,b]
    rw [image_advance]
  have point : f A B R=tip := by
    apply Prod.ext
    · rw [formula]
      apply scalar_chord_limit
      intro ε pos
      obtain ⟨u,v,r,_,_,hr,hu,hv,hweight,close,_,_⟩ := near ε pos
      have bound := (le_add_of_nonneg_right (abs_nonneg _) :
        |(f u v r).1-tip.1|≤distance (f u v r) tip).trans_lt close
      rw [formula] at bound
      exact ⟨u,v,r,hr,hu,hv,hweight,bound⟩
    · rw [formula]
      apply scalar_chord_limit
      intro ε pos
      obtain ⟨u,v,r,_,_,hr,hu,hv,hweight,close,_,_⟩ := near ε pos
      exact ⟨u,v,r,hr,hu,hv,hweight,by
        have bound := (le_add_of_nonneg_left (abs_nonneg _) :
          |(f u v r).2-tip.2|≤distance (f u v r) tip).trans_lt close
        rw [formula] at bound
        exact bound⟩
  have previous : a A∈before.closedSegment := ⟨A,hA.1,hA.2,rfl⟩
  have following : b B∈next.closedSegment := ⟨B,hB.1,hB.2,rfl⟩
  have interiorLeft : 0<R := by
    refine lt_of_le_of_ne hR.1 ?_
    intro zero
    have equal : tip=a A := by
      rw [←point,←zero]
      simp [f,blend]
    exact Set.disjoint_left.mp beforeApart previous (equal ▸ onMiddle)
  have interiorRight : R<1 := by
    refine lt_of_le_of_ne hR.2 ?_
    intro one
    have equal : tip=image middle (b B) := by
      rw [←point,one]
      simp [f,blend]
    have back := congrArg (image middle) equal
    rw [image_fixes_closed middle _ onMiddle,image_twice] at back
    exact Set.disjoint_left.mp nextApart following (back ▸ onMiddle)
  have approximate (ε : ℝ) (positive : 0<ε) :
      ∃ x z y : Point, distance x (a A)<ε ∧ distance z tip<ε ∧ distance y (b B)<ε ∧
        ClearOpenChord ms x z ∧ ClearOpenChord ms z y := by
    let leftSize := |before.tangent.1|+|before.tangent.2|
    let rightSize := |next.tangent.1|+|next.tangent.2|
    have leftNonneg : 0≤leftSize := by dsimp [leftSize]; positivity
    have rightNonneg : 0≤rightSize := by dsimp [rightSize]; positivity
    let C := 1+leftSize+rightSize
    have cPos : 0<C := by dsimp [C]; linarith only [leftNonneg,rightNonneg]
    let δ := ε/C
    have δPos : 0<δ := div_pos positive cPos
    have product : δ*C=ε := div_mul_cancel₀ _ cPos.ne'
    have δSmall : δ≤ε := by
      have one : 1≤C := by dsimp [C]; linarith only [leftNonneg,rightNonneg]
      have bound := mul_le_mul_of_nonneg_left one δPos.le
      linarith only [product,bound]
    obtain ⟨u,v,r,_,_,_,uNear,vNear,_,close,left,right⟩ := near δ δPos
    have leftNear : distance (a u) (a A)<ε := by
      dsimp [a]
      rw [advance_parameter_distance]
      have coefficient : leftSize<C := by dsimp [C]; linarith only [rightNonneg]
      exact (mul_le_mul_of_nonneg_right uNear.le leftNonneg).trans_lt
        (product ▸ mul_lt_mul_of_pos_left coefficient δPos)
    have rightNear : distance (b v) (b B)<ε := by
      dsimp [b]
      rw [advance_parameter_distance]
      have coefficient : rightSize<C := by dsimp [C]; linarith only [leftNonneg]
      exact (mul_le_mul_of_nonneg_right vNear.le rightNonneg).trans_lt
        (product ▸ mul_lt_mul_of_pos_left coefficient δPos)
    exact ⟨a u,f u v r,b v,leftNear,close.trans_le δSmall,rightNear,left,right⟩
  have leftClear : ClearOpenChord ms (a A) tip :=
    clear_open_chord_of_approximation (fun ε pos => by
      obtain ⟨x,z,_,left,middle,_,clear,_⟩ := approximate ε pos
      exact ⟨x,z,left,middle,clear⟩)
  have rightClear : ClearOpenChord ms tip (b B) :=
    clear_open_chord_of_approximation (fun ε pos => by
      obtain ⟨_,z,y,_,middle,right,_,clear⟩ := approximate ε pos
      exact ⟨z,y,middle,right,clear⟩)
  exact ⟨a A,previous,b B,following,R,interiorLeft,interiorRight,point.symm,leftClear,rightClear⟩

/-- Every fully trapped launch interval at a generic source forces a
recurring three-mirror transition whose limiting ray obeys the
reflection equation at the tip and has neither open flight blocked. -/
theorem trapped_interval_requires_visible_limiting_allowed_tip_transition {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi) (allowed : Fin n → Bool → Prop)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩)
    (restrict : RestrictsFirstEndpoints ms o lo hi allowed) :
    ∃ (before i : Fin n) (tip : Bool) (j : Fin n), before≠i ∧ j≠i ∧ allowed i tip ∧
      (∀ depth, ∃ u, lo<u ∧ u<hi ∧ FirstTipTransitionAfter ms o before i tip j depth u) ∧
      (∃ u, lo<u ∧ u<hi ∧ ∀ depth, ApproachesTipThenHits ms o before i tip j depth u) ∧
      VisibleLimitingTipTransition ms (ms before) (ms i) (ms j)
        (if tip then (ms i).endPoint else (ms i).startPoint) := by
  obtain ⟨before,i,tip,j,lower,upper,stage,allowedTip,loLower,interval,upperHi,exactVisits,_,_,joint,properties⟩ :=
    trapped_interval_has_residual_tip_transition_with_allowed_tips ms o width allowed
      outside different disjoint generic trapped restrict
  obtain ⟨u,left,right,all⟩ := joint lower upper le_rfl interval le_rfl
  have visits := (properties u all).2.2
  obtain ⟨beforeNe,nextNe,_⟩ := visit_in_unfolded_chord (visits 0)
  let target := if tip then (ms i).endPoint else (ms i).startPoint
  have onMiddle : target∈(ms i).closedSegment := by
    cases tip
    · exact ⟨0,le_rfl,zero_le_one,by simp [target,advance]⟩
    · refine ⟨1,zero_le_one,le_rfl,?_⟩
      apply Prod.ext <;> dsimp [target,advance,Mirror.tangent] <;> ring
  refine ⟨before,i,tip,j,beforeNe,nextNe,allowedTip,exactVisits,
    ⟨u,loLower.trans_lt left,right.trans_le upperHi,visits⟩,
    limit_of_unfolded_chords onMiddle (disjoint before i beforeNe) (disjoint j i nextNe) ?_⟩
  intro ε pos
  obtain ⟨depth,big⟩ := exists_nat_gt (1/ε)
  have bound : 1/((depth:ℝ)+1)<ε := by
    have denom : 0<(depth:ℝ)+1 := by positivity
    apply (div_lt_iff₀ denom).mpr
    have product := (div_lt_iff₀ pos).mp big
    nlinarith only [product,pos]
  obtain ⟨_,_,q,a,b,previous,following,r,rPos,rLt,point,close,leftClear,rightClear⟩ :=
    visit_in_unfolded_chord (visits depth)
  exact ⟨q,close.trans bound,a,previous,b,following,r,rPos.le,rLt.le,point,leftClear,rightClear⟩

theorem trapped_interval_requires_visible_limiting_tip_transition {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) :
    ∃ (before i : Fin n) (tip : Bool) (j : Fin n), before≠i ∧ j≠i ∧
      (∃ u, lo<u ∧ u<hi ∧ ∀ depth, ApproachesTipThenHits ms o before i tip j depth u) ∧
      VisibleLimitingTipTransition ms (ms before) (ms i) (ms j)
        (if tip then (ms i).endPoint else (ms i).startPoint) := by
  obtain ⟨before,i,tip,j,beforeNe,nextNe,_,_,visits,visible⟩ :=
    trapped_interval_requires_visible_limiting_allowed_tip_transition ms o width (fun _ _ => True)
      outside different disjoint generic trapped (by intro; intros; trivial)
  exact ⟨before,i,tip,j,beforeNe,nextNe,visits,visible⟩

theorem trapped_interval_requires_limiting_tip_transition {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) :
    ∃ (before i : Fin n) (tip : Bool) (j : Fin n), before≠i ∧ j≠i ∧
      (∃ u, lo<u ∧ u<hi ∧ ∀ depth, ApproachesTipThenHits ms o before i tip j depth u) ∧
      LimitingTipTransition (ms before) (ms i) (ms j)
        (if tip then (ms i).endPoint else (ms i).startPoint) := by
  obtain ⟨before,i,tip,j,beforeNe,nextNe,witness,visible⟩ :=
    trapped_interval_requires_visible_limiting_tip_transition ms o width outside different disjoint generic trapped
  exact ⟨before,i,tip,j,beforeNe,nextNe,witness,visible.reflection_condition⟩

/-- Excluding every recurring transition, either by a depth cutoff or
by failure of the limiting reflection equation, proves escape. -/
theorem escape_in_interval_of_no_limiting_tip_transition {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (excluded : ∀ (before i : Fin n) (tip : Bool) (j : Fin n), before≠i → j≠i →
      (∃ depth, ∀ u, lo<u → u<hi → ¬ApproachesTipThenHits ms o before i tip j depth u) ∨
      ¬LimitingTipTransition (ms before) (ms i) (ms j)
        (if tip then (ms i).endPoint else (ms i).startPoint)) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  by_contra! trapped
  obtain ⟨before,i,tip,j,beforeNe,nextNe,⟨u,lu,uh,visits⟩,transition⟩ :=
    trapped_interval_requires_limiting_tip_transition ms o width outside different disjoint generic trapped
  rcases excluded before i tip j beforeNe nextNe with ⟨depth,absent⟩ | impossible
  · exact absent u lu uh (visits depth)
  · exact impossible transition

/-- Excluding every recurring transition, either by a depth cutoff or
by failure of the visible limiting reflection condition, proves escape. -/
theorem escape_in_interval_of_no_visible_limiting_tip_transition {n : ℕ} (ms : Fin n → Mirror)
    (o : Point) {lo hi : ℝ} (width : lo<hi)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (excluded : ∀ (before i : Fin n) (tip : Bool) (j : Fin n), before≠i → j≠i →
      (∃ depth, ∀ u, lo<u → u<hi → ¬ApproachesTipThenHits ms o before i tip j depth u) ∨
      ¬VisibleLimitingTipTransition ms (ms before) (ms i) (ms j)
        (if tip then (ms i).endPoint else (ms i).startPoint)) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  by_contra! trapped
  obtain ⟨before,i,tip,j,beforeNe,nextNe,⟨u,lu,uh,visits⟩,transition⟩ :=
    trapped_interval_requires_visible_limiting_tip_transition ms o width outside different disjoint generic trapped
  rcases excluded before i tip j beforeNe nextNe with ⟨depth,absent⟩ | impossible
  · exact absent u lu uh (visits depth)
  · exact impossible transition

private theorem dot_blend_le (axis a b : Point) {upper weight : ℝ}
    (wLo : 0≤weight) (wHi : weight≤1) (left : dot axis a≤upper) (right : dot axis b≤upper) :
    dot axis (blend a b weight)≤upper := by
  have formula : dot axis (blend a b weight)=
      (1-weight)*dot axis a + weight*dot axis b := by
    dsimp [dot,blend]
    ring
  rw [formula]
  have l := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr wHi)
  have r := mul_le_mul_of_nonneg_left right wLo
  nlinarith only [l,r]

private theorem segment_blend (m : Mirror) (t : ℝ) :
    blend m.startPoint m.endPoint t=advance m.startPoint m.tangent t := by
  have endpoint : advance m.startPoint m.tangent 1=m.endPoint := by
    apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring
  rw [←endpoint,blend_advance,mul_one]

private theorem image_segment_blend (middle m : Mirror) (t : ℝ) :
    image middle (advance m.startPoint m.tangent t)=
      blend (image middle m.startPoint) (image middle m.endPoint) t := by
  have endpoint : advance m.startPoint m.tangent 1=m.endPoint := by
    apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring
  rw [←endpoint,image_advance,image_advance,blend_advance,mul_one]

/-- A linear functional separating the tip from all four unfolded
neighbor endpoints rules out the limiting reflection equation. -/
theorem unfolded_endpoint_separator_excludes_transition {before middle next : Mirror}
    {tip axis : Point} {upper : ℝ} (separate : upper<dot axis tip)
    (beforeStart : dot axis before.startPoint≤upper)
    (beforeEnd : dot axis before.endPoint≤upper)
    (nextStart : dot axis (image middle next.startPoint)≤upper)
    (nextEnd : dot axis (image middle next.endPoint)≤upper) :
    ¬LimitingTipTransition before middle next tip := by
  rintro ⟨_,⟨a,aLo,aHi,rfl⟩,_,⟨b,bLo,bHi,rfl⟩,r,rLo,rHi,eq⟩
  have previous : dot axis (advance before.startPoint before.tangent a)≤upper := by
    rw [←segment_blend]
    exact dot_blend_le _ _ _ aLo aHi beforeStart beforeEnd
  have following : dot axis (image middle (advance next.startPoint next.tangent b))≤upper := by
    rw [image_segment_blend]
    exact dot_blend_le _ _ _ bLo bHi nextStart nextEnd
  rw [eq] at separate
  exact separate.not_ge (dot_blend_le _ _ _ rLo.le rHi.le previous following)

private noncomputable def exampleBefore : Mirror :=
  ⟨(-1,1),(-1,5/4),by
    intro same
    have height := congrArg Prod.snd same
    norm_num at height⟩

private def exampleMiddle : Mirror :=
  ⟨(0,0),(2,0),by
    intro same
    have width := congrArg Prod.fst same
    norm_num at width⟩

private def exampleNext : Mirror :=
  ⟨(1,3),(1,4),by
    intro same
    have height := congrArg Prod.snd same
    norm_num at height⟩

/-- Both tangent directions pass the old span test in this example.
The reflected endpoints are separated from the tip by the axis (2,1). -/
example :
    (∀ orientation upper,
      (∀ p∈exampleBefore.closedSegment, tangentProjection exampleMiddle orientation p≤upper) →
      (∀ p∈exampleNext.closedSegment, tangentProjection exampleMiddle orientation p≤upper) →
      tangentProjection exampleMiddle orientation exampleMiddle.startPoint≤upper) ∧
    ¬LimitingTipTransition exampleBefore exampleMiddle exampleNext exampleMiddle.startPoint := by
  constructor
  · intro orientation upper beforeBound nextBound
    have before := beforeBound exampleBefore.startPoint ⟨0,le_rfl,zero_le_one,by simp [advance]⟩
    have next := nextBound exampleNext.startPoint ⟨0,le_rfl,zero_le_one,by simp [advance]⟩
    norm_num [tangentProjection,exampleMiddle,exampleBefore,exampleNext,Mirror.tangent,dot] at before next ⊢
    linarith only [before,next]
  · apply unfolded_endpoint_separator_excludes_transition (axis := (2,1)) (upper := -1/2) <;>
      norm_num [exampleBefore,exampleMiddle,exampleNext,image,advance,reflected,Mirror.tangent,dot,toward]

/-- One mirror rules out the transition if it blocks the two open
chords from the incoming mirror's endpoints to the tip. -/
theorem shadowed_incoming_excludes_visible_transition {n : ℕ} {ms : Fin n → Mirror}
    {before middle next : Mirror} {tip : Point} {blocker : Fin n}
    (startHit : ∃ t, t<1 ∧ Hit ⟨before.startPoint,toward before.startPoint tip⟩ (ms blocker) t)
    (endHit : ∃ t, t<1 ∧ Hit ⟨before.endPoint,toward before.endPoint tip⟩ (ms blocker) t) :
    ¬VisibleLimitingTipTransition ms before middle next tip := by
  rintro ⟨a,onBefore,b,onNext,w,wPos,wLt,reflection,clear,_⟩
  obtain ⟨t,early,hit⟩ := blocker_shadows_segment_to_point startHit endHit onBefore
  exact clear blocker t early hit

/-- The analogous two chords from the outgoing mirror's endpoints
to the tip can rule out the outgoing flight. -/
theorem shadowed_outgoing_excludes_visible_transition {n : ℕ} {ms : Fin n → Mirror}
    {before middle next : Mirror} {tip : Point} {blocker : Fin n}
    (startHit : ∃ t, t<1 ∧ Hit ⟨next.startPoint,toward next.startPoint tip⟩ (ms blocker) t)
    (endHit : ∃ t, t<1 ∧ Hit ⟨next.endPoint,toward next.endPoint tip⟩ (ms blocker) t) :
    ¬VisibleLimitingTipTransition ms before middle next tip := by
  rintro ⟨a,onBefore,b,onNext,w,wPos,wLt,reflection,_,clear⟩
  obtain ⟨t,early,hit⟩ :=
    open_chord_crossing_reverse (blocker_shadows_segment_to_point startHit endHit onNext)
  exact clear blocker t early hit

#print axioms shadowed_incoming_excludes_visible_transition
#print axioms shadowed_outgoing_excludes_visible_transition

private def blockedBefore : Mirror :=
  ⟨(-2,2),(-2,3),by
    intro same
    have height := congrArg Prod.snd same
    norm_num at height⟩

private def blockedNext : Mirror :=
  ⟨(2,2),(2,3),by
    intro same
    have height := congrArg Prod.snd same
    norm_num at height⟩

private noncomputable def blocker : Mirror :=
  ⟨(-1,1/2),(-1,2),by
    intro same
    have height := congrArg Prod.snd same
    norm_num at height⟩

private noncomputable def blockedScene (i : Fin 4) : Mirror :=
  if i=0 then blockedBefore else if i=1 then exampleMiddle else if i=2 then blockedNext else blocker

/-- These neighbors admit the exact reflection at the middle tip.
Every incoming chord to the tip meets a fourth mirror first. -/
example :
    LimitingTipTransition blockedBefore exampleMiddle blockedNext exampleMiddle.startPoint ∧
    ¬VisibleLimitingTipTransition blockedScene blockedBefore exampleMiddle blockedNext exampleMiddle.startPoint := by
  constructor
  · refine ⟨blockedBefore.startPoint,⟨0,le_rfl,zero_le_one,by simp [advance]⟩,
      blockedNext.startPoint,⟨0,le_rfl,zero_le_one,by simp [advance]⟩,
      1/2,by norm_num,by norm_num,?_⟩
    norm_num [blockedBefore,blockedNext,exampleMiddle,blend,image,advance,reflected,toward,Mirror.tangent,dot]
  · apply shadowed_incoming_excludes_visible_transition (blocker := (3 : Fin 4))
    · refine ⟨1/2,by norm_num,by
        change Hit ⟨blockedBefore.startPoint,toward blockedBefore.startPoint exampleMiddle.startPoint⟩ blocker (1/2)
        refine ⟨by norm_num,⟨1/3,by norm_num,by norm_num,?_⟩,?_⟩
        · norm_num [advance,toward,blockedBefore,blocker,exampleMiddle,Mirror.tangent]
        · norm_num [toward,blockedBefore,blocker,exampleMiddle,Mirror.tangent]⟩
    · refine ⟨1/2,by norm_num,by
        change Hit ⟨blockedBefore.endPoint,toward blockedBefore.endPoint exampleMiddle.startPoint⟩ blocker (1/2)
        refine ⟨by norm_num,⟨2/3,by norm_num,by norm_num,?_⟩,?_⟩
        · norm_num [advance,toward,blockedBefore,blocker,exampleMiddle,Mirror.tangent]
        · norm_num [toward,blockedBefore,blocker,exampleMiddle,Mirror.tangent]⟩

#print axioms VisibleLimitingTipTransition.reflection_condition
#print axioms TransverseVisibleTipTransition.visible
#print axioms first_tip_transition_is_transverse_visible
#print axioms trapped_interval_requires_visible_limiting_allowed_tip_transition
#print axioms trapped_interval_requires_visible_limiting_tip_transition
#print axioms escape_in_interval_of_no_visible_limiting_tip_transition
#print axioms limiting_tip_reflects
#print axioms unfolded_endpoint_separator_excludes_transition

#print axioms trapped_interval_requires_limiting_tip_transition
#print axioms escape_in_interval_of_no_limiting_tip_transition

end OMA.S_mo_286155.ObtuseTipTransitionLimit
