import ObtuseNearApexTipBound

namespace OMA.S_mo_286155.MirrorForcedHorizontalLanding

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorWordUnfold MirrorClearPath MirrorEndpointPerturbation MirrorSlopeSigns MirrorSlopePaths
open ObtuseDirectTipAim ObtuseApexEscapeFan ObtuseNearApexEscape AdaptiveApex

private theorem same_state {n : ℕ} {ms : Fin n → Mirror} {r a b : Ray}
    {word : List (Fin n)}
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (first : Follows ms word r a) (second : Follows ms word r b) : a=b := by
  induction first generalizing b with
  | nil => cases second; rfl
  | hit first _ ih =>
    cases second with
    | hit other tail =>
      rw [←(MirrorWordUnfold.first_unique disjoint first other).2] at tail
      exact ih tail

/-- Other than the specified mirror, a clear final flight stays clear
for nearby launches with this finite itinerary. -/
theorem clear_except_near {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {h u : ℝ} {a : Ray} {i : Fin n} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word a)
    (finalClear : ∀ j, j≠i → ∀ t, ¬ClosedContact a (ms j) t) :
    HoldsNear u (fun v => ∃ (b : Ray) (S : ℝ),
      ClearPrefix ms ⟨o,(h,v)⟩ word b ∧ Checkpoint ms word o h v b S ∧
      ∀ j, j≠i → ∀ t, ¬ClosedContact b (ms j) t) := by
  obtain ⟨T,atT⟩ := exists_checkpoint path.follows
  obtain ⟨R,_,box⟩ := UnboundedCell.closed_mirror_box (copy ms word) o
  let upper := R/|h|
  have timeBound (v s : ℝ) (j : Fin n) (nonnegative : 0≤s)
      (contact : advance o (h,v) s∈(copy ms word j).closedSegment) : s≤upper := by
    have x := (box j _ contact).1
    change |o.1+s*h-o.1|≤R at x
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg nonnegative] at x
    exact (le_div_iff₀ (abs_pos.mpr axis)).mpr x
  obtain ⟨δ,positive,safe⟩ := transverse_closed_scene_around (copy ms word)
    (some i) word.getLast? none (lower := T) (upper := upper) (by
      intro j other notPrev _ across s lower _ meets
      rcases lower.lt_or_eq with past | eq
      · have contact : ClosedContact ⟨o,(h,u)⟩ (copy ms word j) (T+(s-T)) := by
          rw [show T+(s-T)=s by ring]
          exact ⟨atT.time_nonnegative.trans_lt past,meets,across⟩
        exact finalClear j (fun eq => other (congrArg some eq)) (s-T)
          ((MirrorEscapeStability.chart_closed_contact atT (sub_pos.mpr past) j).mpr contact)
      · rw [←eq] at meets
        exact MirrorEscapeStability.chart_clearance_at_start outside disjoint path.follows atT j notPrev meets)
  have near := MirrorEscapeStability.closed_clear_prefix_near outside disjoint path
  have times := checkpoint_near atT positive (near.imp (fun _ ⟨b,prefixPath⟩ => ⟨b,prefixPath.follows⟩))
  apply ((times.and near).and safe).imp
  rintro v ⟨⟨⟨b,S,openPath,atS,close⟩,⟨c,clearPath⟩⟩,clear⟩
  have same : c=b := same_state disjoint clearPath.follows openPath
  subst c
  refine ⟨b,S,clearPath,atS,?_⟩
  intro j other t contact
  have mapped := (MirrorEscapeStability.chart_closed_contact atS contact.1 j).mp contact
  by_cases previous : some j=word.getLast?
  · have sameTime := closed_contact_time_unique mapped (closed_contact_of_hit (atS.previous_hit j previous))
    linarith only [sameTime,contact.1]
  have bound := timeBound v (S+t) j mapped.1.le mapped.2.1
  have early := (abs_lt.mp close).1
  exact clear j (fun eq => other (Option.some.inj eq)) previous (Option.some_ne_none _) (S+t)
    mapped.1 (by linarith only [early,contact.1]) (by linarith only [bound,positive]) mapped.2.2 mapped.2.1

/-- Varying a launch with a clear prefix varies its landing along the
only possible next support. A trap must cover an open range of these points. -/
private theorem covered_near_line_parameter_of_near_contacts {ms : Fin 4 → Mirror}
    {o p e : Point} {word : List (Fin 4)} {h u x₀ : ℝ} {a : Ray} {i : Fin 4} {t : ℝ}
    (axis : h≠0) (path : ClearPrefix ms ⟨o,(h,u)⟩ word a)
    (hit : ClosedContact a (ms i) t)
    (nearContacts : HoldsNear u fun v => ∃ (b : Ray) (S s : ℝ),
      Checkpoint ms word o h v b S ∧ ClosedContact b (ms i) s)
    (centerOnLine : advance a.origin a.direction t=advance p e x₀)
    (sameTime : ∀ (b : Ray) s τ x, ClosedContact b (ms i) s →
      advance b.origin b.direction τ=advance p e x → τ=s) :
    HoldsNear x₀ (fun x => advance p e x∈(ms i).closedSegment) := by
  let F := frame (word.map ms)
  obtain ⟨T,atT⟩ := exists_checkpoint path.follows
  have center : F.point (advance p e x₀)=advance o (h,u) (T+t) := by
    rw [←centerOnLine]
    exact MirrorEscapeStability.chart_point atT t
  let aim (x : ℝ) := F.point (advance p e x)
  let τ (x : ℝ) := ((aim x).1-o.1)/h
  let slope (x : ℝ) := ((aim x).2-o.2)/τ x
  have τCenter : τ x₀=T+t := by
    unfold τ aim
    rw [center]
    exact (div_eq_iff axis).mpr (by simp [advance])
  have τPositive : 0<τ x₀ := by
    rw [τCenter]
    exact add_pos_of_nonneg_of_pos atT.time_nonnegative hit.1
  have slopeCenter : slope x₀=u := by
    unfold slope aim
    rw [center,τCenter]
    exact (div_eq_iff (by rw [←τCenter]; exact τPositive.ne')).mpr (by
      simp [advance,mul_comm])
  let c := ((aim 0).1-o.1)/h
  let d := (F.vector e).1/h
  let A := (aim 0).2-o.2
  let B := (F.vector e).2
  have affineTime (x : ℝ) : τ x=c+d*x := by
    dsimp [τ,c,d,aim,MirrorFrame.Frame.point,MirrorFrame.Frame.vector,advance]
    simp only [div_eq_mul_inv]
    ring
  have affineSlope (x : ℝ) : slope x=(A+B*x)/(c+d*x) := by
    rw [show slope x=((aim x).2-o.2)/τ x from rfl,affineTime]
    congr 1
    dsimp [A,B,aim,MirrorFrame.Frame.point,MirrorFrame.Frame.vector,advance]
    ring
  obtain ⟨ε,εPos,near⟩ := nearContacts
  have denom : c+d*x₀≠0 := (affineTime x₀) ▸ τPositive.ne'
  obtain ⟨δ,δPos,close⟩ := affine_ratio_near (a := A) (b := B) denom εPos
  refine ⟨δ,δPos,?_⟩
  intro x xClose
  obtain ⟨nonzero,ratio⟩ := close x xClose
  have vClose : |slope x-u|<ε := by
    rwa [←affineSlope,←affineSlope,slopeCenter] at ratio
  have τNonzero : τ x≠0 := (affineTime x).symm ▸ nonzero
  obtain ⟨b,S,s,atS,contact⟩ := near (slope x) vClose
  have reaches : advance b.origin b.direction (τ x-S)=advance p e x := by
    apply MirrorFrame.point_inj F
    rw [MirrorEscapeStability.chart_point atS,show S+(τ x-S)=τ x by ring]
    apply Prod.ext
    · change o.1+τ x*h=(aim x).1
      have scale : τ x*h=(aim x).1-o.1 := div_mul_cancel₀ _ axis
      linarith only [scale]
    · change o.2+τ x*slope x=(aim x).2
      have scale : slope x*τ x=(aim x).2-o.2 := div_mul_cancel₀ _ τNonzero
      linarith only [scale]
  have equalTime := sameTime b s (τ x-S) x contact reaches
  rw [equalTime] at reaches
  exact reaches ▸ contact.2.1

private theorem near_contacts_of_clearance {ms : Fin 4 → Mirror} {o : Point} {word : List (Fin 4)}
    {h u : ℝ} {a : Ray} {i : Fin 4}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word a)
    (finalClear : ∀ j, j≠i → ∀ s, ¬ClosedContact a (ms j) s)
    (noFan : ¬EscapeFan ms o) :
    HoldsNear u fun v => ∃ (b : Ray) (S s : ℝ),
      Checkpoint ms word o h v b S ∧ ClosedContact b (ms i) s := by
  refine (clear_except_near axis outside disjoint path finalClear).imp ?_
  intro v nearby
  obtain ⟨b,S,bPath,atS,bClear⟩ := nearby
  obtain ⟨j,s,contact⟩ := contact_after_interior_prefix_of_no_fan axis outside disjoint bPath noFan
  have same : j=i := by
    by_contra other
    exact bClear j other s contact
  subst j
  exact ⟨b,S,s,atS,contact⟩

private theorem covered_near_line_parameter {ms : Fin 4 → Mirror}
    {o p e : Point} {word : List (Fin 4)} {h u x₀ : ℝ} {a : Ray} {i : Fin 4} {t : ℝ}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word a)
    (finalClear : ∀ j, j≠i → ∀ s, ¬ClosedContact a (ms j) s)
    (hit : ClosedContact a (ms i) t) (noFan : ¬EscapeFan ms o)
    (centerOnLine : advance a.origin a.direction t=advance p e x₀)
    (sameTime : ∀ (b : Ray) s τ x, ClosedContact b (ms i) s →
      advance b.origin b.direction τ=advance p e x → τ=s) :
    HoldsNear x₀ (fun x => advance p e x∈(ms i).closedSegment) :=
  covered_near_line_parameter_of_near_contacts axis path hit
    (near_contacts_of_clearance axis outside disjoint path finalClear noFan) centerOnLine sameTime

/-- A landing covered for a neighborhood of launch directions is interior. -/
theorem contact_is_interior_of_near_contacts {ms : Fin 4 → Mirror}
    {o : Point} {word : List (Fin 4)} {h u : ℝ} {a : Ray} {i : Fin 4} {t : ℝ}
    (axis : h≠0) (path : ClearPrefix ms ⟨o,(h,u)⟩ word a)
    (hit : ClosedContact a (ms i) t)
    (nearContacts : HoldsNear u fun v => ∃ (b : Ray) (S s : ℝ),
      Checkpoint ms word o h v b S ∧ ClosedContact b (ms i) s) :
    advance a.origin a.direction t∈(ms i).reflectingSegment := by
  let m := ms i
  obtain ⟨ξ,_,_,atParameter⟩ := hit.2.1
  have sameTime (b : Ray) (s τ x : ℝ) (contact : ClosedContact b m s)
      (reaches : advance b.origin b.direction τ=advance m.startPoint m.tangent x) : τ=s := by
    obtain ⟨y,_,_,original⟩ := contact.2.1
    have difference : ((advance b.origin b.direction τ).1-(advance b.origin b.direction s).1)*m.tangent.2 -
        ((advance b.origin b.direction τ).2-(advance b.origin b.direction s).2)*m.tangent.1=0 := by
      rw [reaches,original]
      dsimp [advance]
      ring
    have product : (τ-s)*m.sideRate b.direction=0 := by
      convert difference using 1
      dsimp [Mirror.sideRate,advance]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right contact.2.2)
  obtain ⟨δ,positive,near⟩ := covered_near_line_parameter_of_near_contacts axis path hit
    nearContacts atParameter sameTime
  have injective : Function.Injective (advance m.startPoint m.tangent) := by
    intro x y same
    by_contra ne
    have eq1 := congrArg Prod.fst same
    have eq2 := congrArg Prod.snd same
    have t1 : (x-y)*m.tangent.1=0 := by
      dsimp only [advance] at eq1
      linarith only [eq1]
    have t2 : (x-y)*m.tangent.2=0 := by
      dsimp only [advance] at eq2
      linarith only [eq2]
    exact m.nondegenerate (Prod.ext
      (sub_eq_zero.mp ((mul_eq_zero.mp t1).resolve_left (sub_ne_zero.mpr ne))).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp t2).resolve_left (sub_ne_zero.mpr ne))).symm)
  have within (x : ℝ) (close : |x-ξ|<δ) : 0≤x ∧ x≤1 := by
    obtain ⟨y,lo,hi,eq⟩ := near x close
    rw [injective eq]
    exact ⟨lo,hi⟩
  have lower := (within (ξ-δ/2) (by
    rw [show ξ-δ/2-ξ = -(δ/2) by ring,abs_neg,abs_of_pos (by positivity)]
    linarith only [positive])).1
  have upper := (within (ξ+δ/2) (by
    rw [show ξ+δ/2-ξ = δ/2 by ring,abs_of_pos (by positivity)]
    linarith only [positive])).2
  exact ⟨ξ,by linarith only [lower,positive],by linarith only [upper,positive],atParameter⟩

/-- The claimed arrival cannot be a tip if every nearby ray must be caught
by this same support after the same prefix. -/
theorem isolated_contact_is_interior {ms : Fin 4 → Mirror}
    {o : Point} {word : List (Fin 4)} {h u : ℝ} {a : Ray} {i : Fin 4} {t : ℝ}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word a)
    (finalClear : ∀ j, j≠i → ∀ s, ¬ClosedContact a (ms j) s)
    (hit : ClosedContact a (ms i) t) (noFan : ¬EscapeFan ms o) :
    advance a.origin a.direction t∈(ms i).reflectingSegment :=
  contact_is_interior_of_near_contacts axis path hit
    (near_contacts_of_clearance axis outside disjoint path finalClear noFan)

theorem covered_near_horizontal_landing {ms : Fin 4 → Mirror}
    {o : Point} {word : List (Fin 4)} {h u K : ℝ} {a : Ray} {i : Fin 4} {t : ℝ}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word a)
    (line : base (ms i) K)
    (finalClear : ∀ j, j≠i → ∀ s, ¬ClosedContact a (ms j) s)
    (hit : ClosedContact a (ms i) t) (noFan : ¬EscapeFan ms o) :
    HoldsNear (advance a.origin a.direction t).1 (fun x => (x,K)∈(ms i).closedSegment) := by
  have shape (x : ℝ) : advance (0,K) (1,0) x=(x,K) := by simp [advance]
  have center : advance a.origin a.direction t=advance (0,K) (1,0) (advance a.origin a.direction t).1 := by
    rw [shape]
    exact Prod.ext rfl (level_at_closed_point line hit.2.1)
  have sameTime (b : Ray) (s τ x : ℝ) (contact : ClosedContact b (ms i) s)
      (landing : advance b.origin b.direction τ=advance (0,K) (1,0) x) : τ=s := by
    have vertical : b.direction.2≠0 := by
      intro flat
      apply contact.2.2
      have horizontal : (ms i).tangent.2=0 := sub_eq_zero.mpr (line.2.trans line.1.symm)
      simp [Mirror.sideRate,horizontal,flat]
    have level := level_at_closed_point line contact.2.1
    rw [shape] at landing
    have eq := congrArg Prod.snd landing
    change b.origin.2+τ*b.direction.2=K at eq
    change b.origin.2+s*b.direction.2=K at level
    exact mul_right_cancel₀ vertical (by linarith only [eq,level])
  apply (covered_near_line_parameter axis outside disjoint path finalClear hit noFan center sameTime).imp
  intro x member
  rwa [shape] at member

theorem horizontal_interior_of_near_coverage {m : Mirror} {x K : ℝ}
    (line : base m K)
    (coverage : HoldsNear x (fun z => (z,K)∈m.closedSegment)) :
    (x,K)∈m.reflectingSegment := by
  obtain ⟨δ,positive,near⟩ := coverage
  have low : x-δ/2<x := by linarith only [positive]
  have high : x<x+δ/2 := by linarith only [positive]
  have left := near (x-δ/2) (by
    rw [show x-δ/2-x = -(δ/2) by ring,abs_neg,abs_of_pos (by positivity)]
    linarith only [positive])
  have right := near (x+δ/2) (by
    rw [show x+δ/2-x = δ/2 by ring,abs_of_pos (by positivity)]
    linarith only [positive])
  exact horizontal_interior_of_strict_bounds line
    (((ObtuseCornerReduction.horizontal_closed line _).mp left).1.trans_lt low)
    (high.trans_le ((ObtuseCornerReduction.horizontal_closed line _).mp right).2)

theorem horizontal_landing_interior {ms : Fin 4 → Mirror}
    {o : Point} {word : List (Fin 4)} {h u K : ℝ} {a : Ray} {i : Fin 4} {t : ℝ}
    (axis : h≠0) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word a)
    (line : base (ms i) K)
    (finalClear : ∀ j, j≠i → ∀ s, ¬ClosedContact a (ms j) s)
    (hit : ClosedContact a (ms i) t) (noFan : ¬EscapeFan ms o) :
    advance a.origin a.direction t∈(ms i).reflectingSegment := by
  have interior := horizontal_interior_of_near_coverage line
    (covered_near_horizontal_landing axis outside disjoint path line finalClear hit noFan)
  rw [←level_at_closed_point line hit.2.1] at interior
  exact interior

/-- In a layout without an escape fan, the projections of the two
far corners fall strictly within the nearer reflecting segment. -/
theorem near_far_projections_interior_of_no_fan {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : MirrorInteriorLeg.Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    (x+(H-y)*(p*K-x)/(K-y),H)∈(ms 2).reflectingSegment ∧
      (x+(H-y)*(q*K-x)/(K-y),H)∈(ms 2).reflectingSegment := by
  obtain ⟨low,high⟩ := ReflectingCornerEscapeFan.near_far_projection_bounds_of_no_fan
    geo pNeg qPos wide yPos below left right disjoint noFan
  have positive : 0<K := yPos.trans (below.trans geo.heights)
  have differ : p*K-x<q*K-x :=
    sub_lt_sub_right (mul_lt_mul_of_pos_right (pNeg.trans qPos) positive) x
  have ratio : (H-y)*(p*K-x)/(K-y)<(H-y)*(q*K-x)/(K-y) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left differ (sub_pos.mpr below))
      (sub_pos.mpr (below.trans geo.heights))
  have ordered : x+(H-y)*(p*K-x)/(K-y)<x+(H-y)*(q*K-x)/(K-y) := by
    linarith only [ratio]
  exact ⟨horizontal_interior_of_strict_bounds geo.near low (ordered.trans high),
    horizontal_interior_of_strict_bounds geo.near (low.trans ordered) high⟩

/-- A projected far corner at a tip or beyond it gives a common
escape interval for reflecting and transparent tips. -/
theorem common_escape_interval_of_near_projection_miss {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : MirrorInteriorLeg.Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0)
    (yPos : 0<y) (below : y<H) (left : p*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (miss : (x+(H-y)*(p*K-x)/(K-y),H)∉(ms 2).reflectingSegment ∨
      (x+(H-y)*(q*K-x)/(K-y),H)∉(ms 2).reflectingSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  classical
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  by_contra noFan
  obtain ⟨a,b⟩ := near_far_projections_interior_of_no_fan geo pNeg qPos wide
    yPos below left right disjoint noFan
  exact miss.elim (fun bad => bad a) (fun bad => bad b)

#print axioms near_far_projections_interior_of_no_fan
#print axioms common_escape_interval_of_near_projection_miss
#print axioms isolated_contact_is_interior
#print axioms covered_near_horizontal_landing
#print axioms horizontal_landing_interior

end OMA.S_mo_286155.MirrorForcedHorizontalLanding
