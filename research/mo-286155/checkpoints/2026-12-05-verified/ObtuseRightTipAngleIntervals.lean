import ObtuseFarReboundShadows
import ObtuseNearApexEscapeFan
import ObtusePairedTipDepthExample

namespace OMA.S_mo_286155.ObtuseRightTipAngleIntervals

open TrapezoidBase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions MirrorSeparation
open ObtuseWedgePhase MirrorSlopeCells MirrorDoubleTip ObtuseFarTargetSource MirrorWordUnfold
open ObtuseTrappedTipDensity ObtuseRightTipCandidates ObtuseExactTipBranches ObtuseTipProjectionPair
open ObtuseFarReboundShadows

/-- A finite open interval. Reversed or equal bounds denote the empty set. -/
abbrev AngleInterval := ℝ × ℝ

def AngleInterval.contains (I : AngleInterval) (ρ : ℝ) : Prop := I.1<ρ ∧ ρ<I.2

private noncomputable def requirePositive (I : AngleInterval) (f : Affine) : AngleInterval :=
  if 0<f.rate then (max I.1 (-f.offset/f.rate),I.2)
  else if f.rate<0 then (I.1,min I.2 (-f.offset/f.rate))
  else if 0<f.offset then I else (0,0)

private theorem require_positive_iff {I : AngleInterval} {f : Affine} {ρ : ℝ} :
    (requirePositive I f).contains ρ ↔ I.contains ρ ∧ 0<f.eval ρ := by
  rcases lt_trichotomy f.rate 0 with negative | zero | positive
  · have bound : ρ< -f.offset/f.rate ↔ 0<f.eval ρ := by
      rw [lt_div_iff_of_neg negative]
      unfold Affine.eval
      constructor <;> intro h <;> linarith only [h,show ρ*f.rate=f.rate*ρ by ring]
    simp only [requirePositive,negative.not_gt,if_false,negative,if_true,AngleInterval.contains,
      lt_min_iff,bound]
    tauto
  · simp only [requirePositive,zero,lt_irrefl,if_false,Affine.eval,zero_mul,add_zero]
    by_cases pos : 0<f.offset
    · simp [pos]
    · simp only [pos,if_false,and_false,AngleInterval.contains,iff_false]
      exact fun h => (lt_asymm h.1 h.2)
  · have bound : -f.offset/f.rate<ρ ↔ 0<f.eval ρ := by
      rw [div_lt_iff₀ positive]
      unfold Affine.eval
      constructor <;> intro h <;> linarith only [h,show ρ*f.rate=f.rate*ρ by ring]
    simp only [requirePositive,positive,if_true,AngleInterval.contains,max_lt_iff,bound]
    tauto

private noncomputable def restrictByForms (I : AngleInterval) (forms : List Affine) : AngleInterval :=
  forms.foldl requirePositive I

private theorem restrict_by_forms_iff (I : AngleInterval) (forms : List Affine) (ρ : ℝ) :
    (restrictByForms I forms).contains ρ ↔ I.contains ρ ∧ ∀ f∈forms, 0<f.eval ρ := by
  induction forms generalizing I with
  | nil => simp [restrictByForms]
  | cons f tail ih =>
    change (restrictByForms (requirePositive I f) tail).contains ρ ↔ _
    rw [ih,require_positive_iff]
    simp only [List.forall_mem_cons]
    tauto

/-- A velocity whose coordinates are affine functions of the arrival ratio. -/
structure AffineDirection where
  offset : Point
  rate : Point

noncomputable def AffineDirection.eval (v : AffineDirection) (ρ : ℝ) : Point :=
  (v.offset.1+v.rate.1*ρ,v.offset.2+v.rate.2*ρ)

noncomputable def AffineDirection.turn (v : AffineDirection) (m : Mirror) : AffineDirection :=
  ⟨reflected m v.offset,reflected m v.rate⟩

theorem affine_direction_turn_eval (v : AffineDirection) (m : Mirror) (ρ : ℝ) :
    (v.turn m).eval ρ=reflected m (v.eval ρ) := by
  apply Prod.ext <;> dsimp [AffineDirection.turn,AffineDirection.eval,reflected,dot] <;>
    simp only [div_eq_mul_inv] <;> ring

private theorem projected_landing_rescale_iff {m : Mirror} {A V : Point} {c Y : ℝ}
    (pos : 0<c) : ProjectedLanding ⟨A,(c*V.1,c*V.2)⟩ m Y ↔ ProjectedLanding ⟨A,V⟩ m Y := by
  let h := (Y-A.2)/V.2
  have time : (Y-A.2)/(c*V.2)=h/c := by
    dsimp only [h]
    rw [div_div,mul_comm c V.2]
  have position : ((Y-A.2)/(c*V.2))*(c*V.1)=h*V.1 := by
    rw [time,←mul_assoc,div_mul_cancel₀ _ pos.ne']
  change c*V.2≠0 ∧ 0<(Y-A.2)/(c*V.2) ∧
    (A.1+((Y-A.2)/(c*V.2))*(c*V.1),Y)∈m.reflectingSegment ↔
      V.2≠0 ∧ 0<h ∧ (A.1+h*V.1,Y)∈m.reflectingSegment
  rw [position,time]
  simp [pos.ne',lt_div_iff₀ pos]

private theorem reflection_of_scaled (m : Mirror) (c : ℝ) (v : Point) :
    reflected m (c*v.1,c*v.2)=(c*(reflected m v).1,c*(reflected m v).2) := by
  apply Prod.ext <;> dsimp [reflected,dot] <;> simp only [div_eq_mul_inv] <;> ring

private theorem reflecting_horizontal_bounds {m : Mirror} {x Y : ℝ} (flat : base m Y) :
    (x,Y)∈m.reflectingSegment ↔ min m.startPoint.1 m.endPoint.1<x ∧
      x<max m.startPoint.1 m.endPoint.1 := by
  constructor
  · rintro ⟨t,tPos,tSmall,atPoint⟩
    have projection : x=m.startPoint.1+t*(m.endPoint.1-m.startPoint.1) := congrArg Prod.fst atPoint
    have distinct : m.startPoint.1≠m.endPoint.1 :=
      fun same => m.nondegenerate (Prod.ext same (flat.1.trans flat.2.symm))
    rcases lt_or_gt_of_ne distinct with lo | hi
    · rw [min_eq_left lo.le,max_eq_right lo.le]
      refine ⟨?_,?_⟩
      · linarith only [projection,mul_pos tPos (sub_pos.mpr lo)]
      · linarith only [projection,mul_pos (sub_pos.mpr tSmall) (sub_pos.mpr lo)]
    · rw [min_eq_right hi.le,max_eq_left hi.le]
      refine ⟨?_,?_⟩
      · linarith only [projection,mul_neg_of_pos_of_neg (sub_pos.mpr tSmall) (sub_neg.mpr hi)]
      · linarith only [projection,mul_neg_of_pos_of_neg tPos (sub_neg.mpr hi)]
  · exact fun bounds => ObtuseNearApexEscape.horizontal_interior_of_strict_bounds flat bounds.1 bounds.2

/-- Positive vertical rate and strict horizontal endpoint tests for a
projection above its launch point. All three are affine in the arrival ratio. -/
noncomputable def landingForms (m : Mirror) (A : Point) (Y : ℝ) (v : AffineDirection) : List Affine :=
  let a := min m.startPoint.1 m.endPoint.1
  let b := max m.startPoint.1 m.endPoint.1
  let rise := Y-A.2
  [⟨v.offset.2,v.rate.2⟩,
   ⟨(A.1-a)*v.offset.2+rise*v.offset.1,(A.1-a)*v.rate.2+rise*v.rate.1⟩,
   ⟨(b-A.1)*v.offset.2-rise*v.offset.1,(b-A.1)*v.rate.2-rise*v.rate.1⟩]

theorem landing_forms_iff {m : Mirror} {A : Point} {Y ρ : ℝ} {v : AffineDirection}
    (flat : base m Y) (above : A.2<Y) :
    (∀ f∈landingForms m A Y v, 0<f.eval ρ) ↔ ProjectedLanding ⟨A,v.eval ρ⟩ m Y := by
  let a := min m.startPoint.1 m.endPoint.1
  let b := max m.startPoint.1 m.endPoint.1
  let rise := Y-A.2
  let V := v.eval ρ
  let first : Affine := ⟨v.offset.2,v.rate.2⟩
  let left : Affine := ⟨(A.1-a)*v.offset.2+rise*v.offset.1,(A.1-a)*v.rate.2+rise*v.rate.1⟩
  let right : Affine := ⟨(b-A.1)*v.offset.2-rise*v.offset.1,(b-A.1)*v.rate.2-rise*v.rate.1⟩
  have coordinates (pos : 0<V.2) :
      0<left.eval ρ ↔ a<A.1+(rise/V.2)*V.1 := by
    have value : left.eval ρ=(A.1-a)*V.2+rise*V.1 := by
      dsimp [left,Affine.eval,V,AffineDirection.eval]
      ring
    rw [value]
    constructor
    · intro positive
      apply lt_of_mul_lt_mul_right _ pos.le
      calc
        a*V.2 < A.1*V.2+(rise*V.1) := by linarith only [positive]
        _ = (A.1+(rise/V.2)*V.1)*V.2 := by
          rw [add_mul,mul_right_comm (rise/V.2),div_mul_cancel₀ _ pos.ne']
    · intro positive
      have product := mul_lt_mul_of_pos_right positive pos
      rw [add_mul,mul_right_comm (rise/V.2),div_mul_cancel₀ _ pos.ne'] at product
      linarith only [product]
  have other (pos : 0<V.2) :
      0<right.eval ρ ↔ A.1+(rise/V.2)*V.1<b := by
    have value : right.eval ρ=(b-A.1)*V.2-rise*V.1 := by
      dsimp [right,Affine.eval,V,AffineDirection.eval]
      ring
    rw [value]
    constructor
    · intro positive
      apply lt_of_mul_lt_mul_right _ pos.le
      rw [add_mul,mul_right_comm (rise/V.2),div_mul_cancel₀ _ pos.ne']
      linarith only [positive]
    · intro positive
      have product := mul_lt_mul_of_pos_right positive pos
      rw [add_mul,mul_right_comm (rise/V.2),div_mul_cancel₀ _ pos.ne'] at product
      linarith only [product]
  change (∀ f∈[first,left,right], 0<f.eval ρ) ↔
    V.2≠0 ∧ 0<rise/V.2 ∧ (A.1+(rise/V.2)*V.1,Y)∈m.reflectingSegment
  rw [reflecting_horizontal_bounds flat]
  have emptyTest : (∀ f∈([] : List Affine), 0<f.eval ρ) ↔ True := by simp
  simp only [List.forall_mem_cons,emptyTest,and_true]
  constructor
  · rintro ⟨pos,leftOk,rightOk⟩
    have upward : 0<V.2 := pos
    exact ⟨upward.ne',div_pos (sub_pos.mpr above) upward,
      (coordinates upward).mp leftOk,(other upward).mp rightOk⟩
  · rintro ⟨nonzero,positive,lo,hi⟩
    have upward : 0<V.2 := by
      rcases div_pos_iff.mp positive with right | wrong
      · exact right.2
      · exact (above.not_gt (sub_neg.mp wrong.1)).elim
    exact ⟨upward,(coordinates upward).mpr lo,(other upward).mpr hi⟩

/-- False selects the near horizontal mirror and true the far mirror. -/
def capIndex (far : Bool) : Fin 4 := if far then 3 else 2

def capHeight (far : Bool) (H K : ℝ) : ℝ := if far then K else H

theorem cap_is_horizontal {ms : Fin 4 → Mirror} {p q H K : ℝ} (geo : Layout ms p q H K)
    (far : Bool) : base (ms (capIndex far)) (capHeight far H K) := by
  cases far
  · exact geo.near
  · exact geo.far

private theorem cap_height_at_least_near {H K : ℝ} (levels : H<K) (far : Bool) :
    H≤capHeight far H K := by
  cases far
  · exact le_rfl
  · exact levels.le

noncomputable def rightTipHeight (ms : Fin 4 → Mirror) : ℝ :=
  min (ms 1).startPoint.2 (ms 1).endPoint.2

noncomputable def rightTipPoint (ms : Fin 4 → Mirror) (q : ℝ) : Point :=
  (q*rightTipHeight ms,rightTipHeight ms)

private def upArrival : AffineDirection := ⟨(0,1),(1,0)⟩
private def downArrival : AffineDirection := ⟨(0,-1),(-1,0)⟩

private theorem up_arrival_eval (ρ : ℝ) : upArrival.eval ρ=(ρ,1) := by
  simp [upArrival,AffineDirection.eval]

private theorem down_arrival_eval (ρ : ℝ) : downArrival.eval ρ=(-ρ,-1) := by
  simp [downArrival,AffineDirection.eval]

/-- The reflected branch either goes to a horizontal mirror directly,
or reaches it in the scene unfolded across the left support. -/
noncomputable def rightTipReturnChart (ms : Fin 4 → Mirror) (q : ℝ) (viaLeft : Bool) :
    Point × AffineDirection :=
  let E := rightTipPoint ms q
  let V := downArrival.turn (ms 1)
  if viaLeft then (ObtuseTwoGlue.image (ms 0) E,V.turn (ms 0)) else (E,V)

noncomputable def rightTipReturnRay (ms : Fin 4 → Mirror) (q : ℝ) (viaLeft : Bool) (ρ : ℝ) : Ray :=
  let chart := rightTipReturnChart ms q viaLeft
  ⟨chart.1,chart.2.eval ρ⟩

theorem right_tip_return_direct (ms : Fin 4 → Mirror) (q ρ : ℝ) :
    rightTipReturnRay ms q false ρ=⟨rightTipPoint ms q,reflected (ms 1) (-ρ,-1)⟩ := by
  simp [rightTipReturnRay,rightTipReturnChart,affine_direction_turn_eval,down_arrival_eval]

theorem right_tip_return_via_left (ms : Fin 4 → Mirror) (q ρ : ℝ) :
    rightTipReturnRay ms q true ρ=
      virtualRay ⟨rightTipPoint ms q,reflected (ms 1) (-ρ,-1)⟩ (ms 0) := by
  simp [rightTipReturnRay,rightTipReturnChart,affine_direction_turn_eval,down_arrival_eval,virtualRay]

/-- Intersect the predecessor and both outgoing projection constraints
in the physical right-tip arrival range. -/
noncomputable def rightTipRouteAngles (ms : Fin 4 → Mirror) (p q H K : ℝ)
    (viaLeft prior pass bounce : Bool) : AngleInterval :=
  let E := rightTipPoint ms q
  let A := ObtuseTwoGlue.image (ms 0) E
  let route := rightTipReturnChart ms q viaLeft
  restrictByForms (1/(-p),q)
    (landingForms (ms (capIndex prior)) E (capHeight prior H K) upArrival ++
     landingForms (ms (capIndex pass)) A (capHeight pass H K) (downArrival.turn (ms 0)) ++
     landingForms (ms (capIndex bounce)) route.1 (capHeight bounce H K) route.2)

noncomputable def rightTipAngles (ms : Fin 4 → Mirror) (p q H K : ℝ)
    (prior pass bounce : Bool) : AngleInterval :=
  rightTipRouteAngles ms p q H K true prior pass bounce

/-- The interval characterizes the three projections at a common
arrival ratio. Physical paths also obey the first-contact order. -/
theorem right_tip_route_angles_iff {ms : Fin 4 → Mirror} {p q H K ρ : ℝ}
    (geo : Layout ms p q H K) (obtuse : 1+p*q≤0)
    (rightPositive : 0<rightTipHeight ms) (rightBelow : rightTipHeight ms<H)
    (viaLeft prior pass bounce : Bool) :
    (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).contains ρ ↔
      1/(-p)<ρ ∧ ρ<q ∧
      ProjectedLanding ⟨rightTipPoint ms q,(ρ,1)⟩ (ms (capIndex prior)) (capHeight prior H K) ∧
      ProjectedLanding (virtualRay ⟨rightTipPoint ms q,(-ρ,-1)⟩ (ms 0))
        (ms (capIndex pass)) (capHeight pass H K) ∧
      ProjectedLanding (rightTipReturnRay ms q viaLeft ρ) (ms (capIndex bounce)) (capHeight bounce H K) := by
  let E := rightTipPoint ms q
  let A := ObtuseTwoGlue.image (ms 0) E
  let route := rightTipReturnChart ms q viaLeft
  have up : E.2<capHeight prior H K := rightBelow.trans_le (cap_height_at_least_near geo.heights prior)
  have anchor : A.2<H := by
    have low := left_image_below_tip geo.left obtuse rightPositive
    change A.2≤ -rightTipHeight ms at low
    linarith only [low,rightPositive,rightBelow]
  have rise : A.2<capHeight pass H K :=
    anchor.trans_le (cap_height_at_least_near geo.heights pass)
  have bounceRise : route.1.2<capHeight bounce H K := by
    cases viaLeft
    · exact rightBelow.trans_le (cap_height_at_least_near geo.heights bounce)
    · exact anchor.trans_le (cap_height_at_least_near geo.heights bounce)
  unfold rightTipRouteAngles
  rw [restrict_by_forms_iff]
  simp only [AngleInterval.contains,List.forall_mem_append]
  rw [landing_forms_iff (ρ := ρ) (v := upArrival) (cap_is_horizontal geo prior) up,
    landing_forms_iff (ρ := ρ) (v := downArrival.turn (ms 0)) (cap_is_horizontal geo pass) rise,
    landing_forms_iff (ρ := ρ) (v := route.2) (cap_is_horizontal geo bounce) bounceRise]
  simp only [affine_direction_turn_eval,up_arrival_eval,down_arrival_eval,virtualRay,rightTipReturnRay]
  tauto

/-- The interval test when the reflected branch uses the left mirror. -/
theorem right_tip_angles_iff {ms : Fin 4 → Mirror} {p q H K ρ : ℝ}
    (geo : Layout ms p q H K) (obtuse : 1+p*q≤0)
    (rightPositive : 0<rightTipHeight ms) (rightBelow : rightTipHeight ms<H)
    (prior pass bounce : Bool) :
    (rightTipAngles ms p q H K prior pass bounce).contains ρ ↔
      1/(-p)<ρ ∧ ρ<q ∧
      ProjectedLanding ⟨rightTipPoint ms q,(ρ,1)⟩ (ms (capIndex prior)) (capHeight prior H K) ∧
      ProjectedLanding (virtualRay ⟨rightTipPoint ms q,(-ρ,-1)⟩ (ms 0))
        (ms (capIndex pass)) (capHeight pass H K) ∧
      ProjectedLanding (virtualRay ⟨rightTipPoint ms q,reflected (ms 1) (-ρ,-1)⟩ (ms 0))
        (ms (capIndex bounce)) (capHeight bounce H K) := by
  simpa only [rightTipAngles,right_tip_return_via_left] using
    (right_tip_route_angles_iff (ρ := ρ) geo obtuse rightPositive rightBelow true prior pass bounce)

private theorem projected_landing_on_larger_mirror {m larger : Mirror} {r : Ray} {Y : ℝ}
    (subset : m.reflectingSegment⊆larger.reflectingSegment)
    (landing : ProjectedLanding r m Y) : ProjectedLanding r larger Y :=
  ⟨landing.1,landing.2.1,subset landing.2.2⟩

/-- Testing enlarged horizontal segments is conservative for all
trimmed layouts with the same tilted mirrors and support levels. -/
theorem right_tip_route_angles_mono_of_caps {ms larger : Fin 4 → Mirror} {p q H K ρ : ℝ}
    (geo : Layout ms p q H K) (largerGeo : Layout larger p q H K)
    (sameLeft : ms 0=larger 0) (sameRight : ms 1=larger 1)
    (caps : ∀ b : Bool, (ms (capIndex b)).reflectingSegment⊆(larger (capIndex b)).reflectingSegment)
    (obtuse : 1+p*q≤0) (positive : 0<rightTipHeight ms) (below : rightTipHeight ms<H)
    {viaLeft prior pass bounce : Bool} (valid : (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).contains ρ) :
    (rightTipRouteAngles larger p q H K viaLeft prior pass bounce).contains ρ := by
  have height : rightTipHeight ms=rightTipHeight larger := by
    unfold rightTipHeight
    rw [sameRight]
  have point : rightTipPoint ms q=rightTipPoint larger q := by unfold rightTipPoint; rw [height]
  obtain ⟨lo,hi,predecessor,passed,bounced⟩ :=
    (right_tip_route_angles_iff geo obtuse positive below viaLeft prior pass bounce).mp valid
  rw [point] at predecessor
  rw [point,sameLeft] at passed
  have returnRay : rightTipReturnRay ms q viaLeft ρ=rightTipReturnRay larger q viaLeft ρ := by
    cases viaLeft
    · rw [right_tip_return_direct,right_tip_return_direct,point,sameRight]
    · rw [right_tip_return_via_left,right_tip_return_via_left,point,sameRight,sameLeft]
  rw [returnRay] at bounced
  exact (right_tip_route_angles_iff largerGeo obtuse (height ▸ positive) (height ▸ below)
    viaLeft prior pass bounce).mpr ⟨lo,hi,projected_landing_on_larger_mirror (caps prior) predecessor,
    projected_landing_on_larger_mirror (caps pass) passed,
    projected_landing_on_larger_mirror (caps bounce) bounced⟩

theorem right_tip_angles_mono_of_caps {ms larger : Fin 4 → Mirror} {p q H K ρ : ℝ}
    (geo : Layout ms p q H K) (largerGeo : Layout larger p q H K)
    (sameLeft : ms 0=larger 0) (sameRight : ms 1=larger 1)
    (caps : ∀ b : Bool, (ms (capIndex b)).reflectingSegment⊆(larger (capIndex b)).reflectingSegment)
    (obtuse : 1+p*q≤0) (positive : 0<rightTipHeight ms) (below : rightTipHeight ms<H)
    {prior pass bounce : Bool} (valid : (rightTipAngles ms p q H K prior pass bounce).contains ρ) :
    (rightTipAngles larger p q H K prior pass bounce).contains ρ := by
  exact right_tip_route_angles_mono_of_caps geo largerGeo sameLeft sameRight caps obtuse positive below valid

/-- Each cap choice leaves one open interval. An interval with
ordered bounds has its midpoint as a feasible projected angle. -/
theorem right_tip_route_angles_nonempty_iff {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (viaLeft prior pass bounce : Bool) :
    (∃ ρ, (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).contains ρ) ↔
    (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).1<
      (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).2 := by
  let I := rightTipRouteAngles ms p q H K viaLeft prior pass bounce
  refine ⟨fun ⟨ρ,inside⟩ => inside.1.trans inside.2,?_⟩
  intro wide
  exact ⟨(I.1+I.2)/2,by change I.1<(I.1+I.2)/2 ∧ (I.1+I.2)/2<I.2; constructor <;> linarith only [wide]⟩

theorem right_tip_angles_nonempty_iff {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (prior pass bounce : Bool) :
    (∃ ρ, (rightTipAngles ms p q H K prior pass bounce).contains ρ) ↔
    (rightTipAngles ms p q H K prior pass bounce).1<
      (rightTipAngles ms p q H K prior pass bounce).2 := by
  exact right_tip_route_angles_nonempty_iff true prior pass bounce

private theorem transmitted_cap_projection {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (ordinary : ¬∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩)
    (rightBelow : rightTipHeight ms<H)
    {v : Point} {word : List (Fin 4)} {a : Ray} {t : ℝ} (moving : v≠(0,0))
    (event : FirstEndpoint ms ⟨(x,y),v⟩ word a 1 t)
    (atLower : (advance a.origin a.direction t).2=rightTipHeight ms)
    (outward : 0<sideValue q a.direction)
    (tipAt : advance a.origin a.direction t=rightTipPoint ms q) :
    ∃ pass : Bool, ProjectedLanding (virtualRay ⟨rightTipPoint ms q,a.direction⟩ (ms 0))
      (ms (capIndex pass)) (capHeight pass H K) := by
  let r : Ray := ⟨rightTipPoint ms q,a.direction⟩
  have clear (j : Fin 4) (s : ℝ) (early : s<t) : ¬Hit a (ms j) s :=
    fun hit => event.first j s early (closed_contact_of_hit hit)
  obtain ⟨_,_,_,down,_,s,j,v₁,_,later,leftHit,_,atCap,capHit,_,_⟩ :=
    ObtuseLowerTipExcursion.outward_lower_tip_crosses_normal ms 0 1 2 3
      p q H K x y pNeg qPos obtuse yPos under geo.heights west east index_values geo.left geo.right
      geo.near geo.far apex apart generic ordinary moving event.path.follows event.positive
      event.endpoint atLower outward clear
  have position (u : ℝ) : advance r.origin r.direction u=advance a.origin a.direction (t+u) := by
    dsimp only [r]
    rw [←tipAt]
    apply Prod.ext <;> dsimp [advance] <;> ring
  have landing : advance r.origin r.direction (s-t)=advance a.origin a.direction s := by
    rw [position,show t+(s-t)=s by ring]
  have next : First ms r 0 (s-t) := by
    refine ⟨⟨sub_pos.mpr later,?_,leftHit.1.2.2⟩,?_⟩
    · rw [landing]
      exact leftHit.1.2.1
    · intro k u early hit
      apply leftHit.2 k (t+u) (by linarith only [early])
      exact ⟨add_pos event.positive hit.1,position u ▸ hit.2.1,hit.2.2⟩
  have bounce : afterHit r (ms 0) (s-t)=afterHit a (ms 0) s := by
    unfold afterHit
    rw [landing]
  have path : Follows ms [0] r (afterHit a (ms 0) s) := by
    rw [←bounce]
    exact .hit next (.nil _)
  have projects (pass : Bool) (same : j=capIndex pass) :
      ProjectedLanding (virtualRay r (ms 0)) (ms (capIndex pass)) (capHeight pass H K) := by
    rw [same] at capHit
    rcases short_horizontal_landing_projection 0 (by simp) (by simp) path
      (cap_is_horizontal geo pass) capHit.1 with direct | image
    · have above : r.origin.2<capHeight pass H K :=
        rightBelow.trans_le (cap_height_at_least_near geo.heights pass)
      exact ((div_neg_of_pos_of_neg (sub_pos.mpr above) down).not_gt direct.2.1).elim
    · exact image
  exact atCap.elim (fun same => ⟨false,projects false same⟩) (fun same => ⟨true,projects true same⟩)

/-- The direct reflected route rises precisely below this arrival
ratio threshold. -/
theorem direct_right_tip_rate {m : Mirror} {q ρ : ℝ} (line : side m q 0) :
    (reflected m (-ρ,-1)).2*(1+q*q)=q*q-1-2*q*ρ := by
  rw [AcuteCapRates.reflection line]
  let k := AcuteCapRates.kick q (-ρ) (-1)
  have rate := AcuteCapRates.kick_eq q (-ρ) (-1)
  change k*(1+q*q)=2*(q*(-1)-(-ρ)) at rate
  change (-1-q*k)*(1+q*q)=_
  calc
    _ = -(1+q*q)-q*(k*(1+q*q)) := by ring
    _ = _ := by rw [rate]; ring

/-- A direct reflected return requires a sufficiently steep right
support. The weaker quadratic threshold covers some slopes above one. -/
theorem right_tip_direct_angles_require_steepness {ms : Fin 4 → Mirror} {p q H K ρ : ℝ}
    (geo : Layout ms p q H K) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (positive : 0<rightTipHeight ms) (below : rightTipHeight ms<H)
    {prior pass bounce : Bool}
    (valid : (rightTipRouteAngles ms p q H K false prior pass bounce).contains ρ) :
    1+2*q/(-p)<q*q := by
  obtain ⟨lo,_,_,_,landing⟩ :=
    (right_tip_route_angles_iff geo obtuse positive below false prior pass bounce).mp valid
  rw [right_tip_return_direct] at landing
  have above : (rightTipPoint ms q).2<capHeight bounce H K :=
    below.trans_le (cap_height_at_least_near geo.heights bounce)
  have upward : 0<(reflected (ms 1) (-ρ,-1)).2 := by
    rcases div_pos_iff.mp landing.2.1 with correct | wrong
    · exact correct.2
    · exact (above.not_gt (sub_neg.mp wrong.1)).elim
  have climbed := mul_pos upward (AcuteCapRates.denom_pos q)
  rw [direct_right_tip_rate geo.right] at climbed
  have product : 0<2*q := mul_pos (by norm_num : (0:ℝ)<2) qPos
  have ratio := mul_lt_mul_of_pos_left lo product
  have fraction : (2*q)*(1/(-p))=2*q/(-p) := by rw [mul_one_div]
  rw [fraction] at ratio
  linarith only [climbed,ratio]

/-- Every exact right-tip arrival in the obtuse trap case has a ratio
in one of the simultaneous intervals, including direct returns. -/
theorem right_tip_visit_needs_a_route_interval {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {before after : Fin 4} {tip : Bool} {depth : ℕ} {u : ℝ}
    (visit : FirstTipTransitionAfter ms (x,y) before 1 tip after depth u) :
    ∃ (viaLeft prior pass bounce : Bool) (ρ : ℝ),
      (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).contains ρ := by
  let E := rightTipPoint ms q
  let A := ObtuseTwoGlue.image (ms 0) E
  obtain ⟨word,a,t,τ,_,last,event,_,_⟩ := visit
  have moving : (1,u)≠((0,0):Point) := fun same => one_ne_zero (congrArg Prod.fst same)
  have ordinary := MirrorTipFrame.reflecting_tip_trap_implies_transparent_trap ms 0
    (x,y) outside apart generic trapped
  obtain ⟨positive,belowSource,_⟩ := ObtuseLowerGapMap.necessary_source_margin
    ms 0 1 2 3 p q H K x y pNeg qPos obtuse yPos under geo.heights west east index_values
    geo.left geo.right geo.near geo.far apex apart ordinary
  have rightBelow : rightTipHeight ms<H := belowSource.trans under
  have restricted := ObtuseExteriorCertificate.first_endpoint_restriction
    ms 0 1 2 3 p q H K x y pNeg qPos obtuse yPos under geo.heights west east index_values
    geo.left geo.right geo.near geo.far apex apart outside ordinary one_ne_zero event
  have atRight := restricted.resolve_left (by decide : (1:Fin 4)≠2)
  obtain ⟨ratioLo,ratioHi,fromAbove,arrival,previous,returned⟩ :=
    exact_lower_tip_branches ms 0 1 2 3 p q H K x y pNeg qPos obtuse yPos under
      geo.heights west east index_values geo.left geo.right geo.near geo.far apex apart outside
      generic trapped moving event atRight.2.1 atRight.2.2
  have tipAt : advance a.origin a.direction t=E := by
    have support : (advance a.origin a.direction t).1=q*(advance a.origin a.direction t).2+0 :=
      event.endpoint.elim (fun eq => eq.symm ▸ geo.right.1) (fun eq => eq.symm ▸ geo.right.2)
    have height : (advance a.origin a.direction t).2=rightTipHeight ms := atRight.2.1
    apply Prod.ext
    · change _=q*rightTipHeight ms
      rw [support,height,add_zero]
    · exact height
  obtain ⟨pass,through⟩ := transmitted_cap_projection geo pNeg qPos obtuse yPos under west east
    apex apart generic ordinary rightBelow moving event atRight.2.1 atRight.2.2 tipAt
  obtain ⟨_,_,j,s,_,_,_,flat,_,projected,_⟩ := returned
  have directRay : afterHit a (ms 1) t=⟨E,reflected (ms 1) a.direction⟩ := by
    unfold afterHit
    rw [tipAt]
  have returnedFromTip (b : Bool) (label : j=capIndex b) :
      ProjectedLanding ⟨E,reflected (ms 1) a.direction⟩ (ms (capIndex b)) (capHeight b H K) ∨
      ProjectedLanding (virtualRay ⟨E,reflected (ms 1) a.direction⟩ (ms 0))
        (ms (capIndex b)) (capHeight b H K) := by
    rw [label,directRay] at projected
    exact projected _ (cap_is_horizontal geo b)
  have caps : j=2 ∨ j=3 := by
    rcases index_values j with rfl | rfl | rfl | rfl
    · exact (flat.elim (ObtuseCornerReduction.side_not_base geo.left)
        (ObtuseCornerReduction.side_not_base geo.left)).elim
    · exact (flat.elim (ObtuseCornerReduction.side_not_base geo.right)
        (ObtuseCornerReduction.side_not_base geo.right)).elim
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨bounce,turned⟩ : ∃ bounce : Bool,
      ProjectedLanding ⟨E,reflected (ms 1) a.direction⟩ (ms (capIndex bounce)) (capHeight bounce H K) ∨
      ProjectedLanding (virtualRay ⟨E,reflected (ms 1) a.direction⟩ (ms 0))
        (ms (capIndex bounce)) (capHeight bounce H K) :=
    caps.elim (fun label => ⟨false,returnedFromTip false label⟩)
      (fun label => ⟨true,returnedFromTip true label⟩)
  have beforeFlat : before=2 ∨ before=3 := by
    rcases previous with empty | ⟨w,j,shape,kind⟩
    · simp [empty] at last
    · rw [shape] at last
      have same : j=before := by simpa using last
      exact same ▸ kind
  obtain ⟨past,shape⟩ := List.getLast?_eq_some_iff.mp last
  have path := event.path.follows
  rw [shape] at path
  obtain ⟨r,v,_,prior,aEq⟩ := MirrorSlopePaths.split_last path
  have beforeOn : a.origin∈(ms before).reflectingSegment := by
    rw [aEq]
    exact prior.1.2.1
  let ρ := a.direction.1/a.direction.2
  let c := -a.direction.2
  have atLevel : a.origin.2+t*a.direction.2=rightTipHeight ms := atRight.2.1
  change rightTipHeight ms<a.origin.2 at fromAbove
  have down : a.direction.2<0 := by
    by_contra! up
    linarith only [atLevel,fromAbove,mul_nonneg event.positive.le up]
  have cPos : 0<c := neg_pos.mpr down
  have xComponent : a.direction.1=ρ*a.direction.2 := (div_mul_cancel₀ _ down.ne).symm
  have direction : a.direction=(c*(-ρ),c*(-1)) := by
    apply Prod.ext
    · change a.direction.1=c*(-ρ)
      rw [xComponent]
      dsimp [c]
      ring
    · change a.direction.2=c*(-1)
      dsimp [c]
      ring
  have priorProjects (b : Bool) (label : before=capIndex b) :
      ProjectedLanding ⟨E,(ρ,1)⟩ (ms (capIndex b)) (capHeight b H K) := by
    rw [label] at beforeOn
    have yEq := ObtuseDirectTipAim.level_at_closed_point (cap_is_horizontal geo b) (reflecting_closed beforeOn)
    have positiveTime : 0<capHeight b H K-E.2 :=
      sub_pos.mpr (rightBelow.trans_le (cap_height_at_least_near geo.heights b))
    have align : (E.1+(capHeight b H K-E.2)*ρ,capHeight b H K)=a.origin := by
      apply Prod.ext
      · change q*rightTipHeight ms+(capHeight b H K-rightTipHeight ms)*ρ=a.origin.1
        rw [←yEq]
        exact arrival.symm
      · exact yEq.symm
    exact ⟨one_ne_zero,by simpa only [div_one] using positiveTime,
      by simpa only [div_one,align] using beforeOn⟩
  have passProjects {m : Mirror} {Y : ℝ} (landing : ProjectedLanding (virtualRay ⟨E,a.direction⟩ (ms 0)) m Y) :
      ProjectedLanding (virtualRay ⟨E,(-ρ,-1)⟩ (ms 0)) m Y := by
    change ProjectedLanding ⟨A,reflected (ms 0) a.direction⟩ m Y at landing
    rw [direction,reflection_of_scaled (ms 0) c (-ρ,-1)] at landing
    exact (projected_landing_rescale_iff cPos).mp landing
  have bounceProjects {m : Mirror} {Y : ℝ}
      (landing : ProjectedLanding (virtualRay ⟨E,reflected (ms 1) a.direction⟩ (ms 0)) m Y) :
      ProjectedLanding (virtualRay ⟨E,reflected (ms 1) (-ρ,-1)⟩ (ms 0)) m Y := by
    change ProjectedLanding ⟨A,reflected (ms 0) (reflected (ms 1) a.direction)⟩ m Y at landing
    rw [direction,reflection_of_scaled (ms 1) c (-ρ,-1),
      reflection_of_scaled (ms 0) c (reflected (ms 1) (-ρ,-1))] at landing
    exact (projected_landing_rescale_iff cPos).mp landing
  obtain ⟨b,predecessor⟩ : ∃ b : Bool,
      ProjectedLanding ⟨E,(ρ,1)⟩ (ms (capIndex b)) (capHeight b H K) :=
    beforeFlat.elim (fun label => ⟨false,priorProjects false label⟩)
      (fun label => ⟨true,priorProjects true label⟩)
  have passed := passProjects through
  have bounced : ∃ viaLeft : Bool,
      ProjectedLanding (rightTipReturnRay ms q viaLeft ρ) (ms (capIndex bounce)) (capHeight bounce H K) := by
    rcases turned with direct | image
    · refine ⟨false,?_⟩
      rw [right_tip_return_direct]
      rw [direction,reflection_of_scaled (ms 1) c (-ρ,-1)] at direct
      exact (projected_landing_rescale_iff cPos).mp direct
    · exact ⟨true,by rw [right_tip_return_via_left]; exact bounceProjects image⟩
  obtain ⟨viaLeft,returnHit⟩ := bounced
  exact ⟨viaLeft,b,pass,bounce,ρ,(right_tip_route_angles_iff geo obtuse positive rightBelow
    viaLeft b pass bounce).mpr ⟨ratioLo,ratioHi,predecessor,passed,returnHit⟩⟩

private theorem quadratic_bound_of_shallow {p q : ℝ} (pNeg : p<0) (qPos : 0<q) (shallow : q≤1) :
    q*q≤1+2*q/(-p) := by
  have square : q*q≤1 := (mul_le_mul_of_nonneg_left shallow qPos.le).trans (by simpa using shallow)
  have factor : 0≤2*q/(-p) := div_nonneg (by positivity) (neg_nonneg.mpr pNeg.le)
  linarith only [square,factor]

/-- The quadratic threshold suffices to exclude the direct branch. -/
theorem right_tip_visit_needs_left_route {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (obtuse : 1+p*q≤0) (descends : q*q≤1+2*q/(-p))
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {before after : Fin 4} {tip : Bool} {depth : ℕ} {u : ℝ}
    (visit : FirstTipTransitionAfter ms (x,y) before 1 tip after depth u) :
    ∃ (prior pass bounce : Bool) (ρ : ℝ), (rightTipAngles ms p q H K prior pass bounce).contains ρ := by
  obtain ⟨viaLeft,prior,pass,bounce,ρ,angle⟩ := right_tip_visit_needs_a_route_interval
    geo pNeg qPos obtuse yPos under west east apex outside apart generic trapped visit
  cases viaLeft
  · have ordinary := MirrorTipFrame.reflecting_tip_trap_implies_transparent_trap ms 0
      (x,y) outside apart generic trapped
    obtain ⟨positive,belowSource,_⟩ := ObtuseLowerGapMap.necessary_source_margin
      ms 0 1 2 3 p q H K x y pNeg qPos obtuse yPos under geo.heights west east index_values
      geo.left geo.right geo.near geo.far apex apart ordinary
    have steep := right_tip_direct_angles_require_steepness geo qPos obtuse positive
      (belowSource.trans under) angle
    exact (descends.not_gt steep).elim
  · exact ⟨prior,pass,bounce,ρ,angle⟩

/-- For the shallow range the reflected ray must use the left mirror. -/
theorem right_tip_visit_needs_an_angle_interval {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (obtuse : 1+p*q≤0) (shallow : q≤1)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {before after : Fin 4} {tip : Bool} {depth : ℕ} {u : ℝ}
    (visit : FirstTipTransitionAfter ms (x,y) before 1 tip after depth u) :
    ∃ (prior pass bounce : Bool) (ρ : ℝ), (rightTipAngles ms p q H K prior pass bounce).contains ρ := by
  exact right_tip_visit_needs_left_route geo pNeg qPos obtuse
    (quadratic_bound_of_shallow pNeg qPos shallow) yPos under west east apex
    outside apart generic trapped visit

/-- Both lower tips fail the rebound test and neither right-tip
route can meet the three horizontal projection requirements. -/
theorem escape_of_empty_right_tip_route_intervals {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (region : NearFarReboundClearance ms H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (empty : ∀ (viaLeft prior pass bounce : Bool),
      (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).2≤
        (rightTipRouteAngles ms p q H K viaLeft prior pass bounce).1) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  obtain ⟨before,i,tip,after,listed,_,_,visits,_⟩ :=
    obtuse_trap_requires_pruned_candidate geo (show (0:ℝ)<1 by norm_num)
      pNeg qPos obtuse yPos under west east apex outside apart generic trapped
  obtain ⟨u,_,_,visit⟩ := visits 0
  rcases pruned_candidate_middle listed with ⟨rfl,_,_⟩ | rfl
  · obtain ⟨pass,tails⟩ := ObtusePairedTipContinuations.first_tip_has_paired_tails
      apart outside generic trapped visit 1
    exact no_paired_tails_at_either_near_tip geo region tip tails
  · obtain ⟨viaLeft,prior,pass,bounce,ρ,angle⟩ := right_tip_visit_needs_a_route_interval
      geo pNeg qPos obtuse yPos under west east apex outside apart generic trapped visit
    exact (empty viaLeft prior pass bounce).not_gt (angle.1.trans angle.2)

/-- Below the quadratic threshold, only the eight left-reflection
intervals are needed in the right-tip escape criterion. -/
theorem escape_of_empty_right_tip_intervals_under_quadratic {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (region : NearFarReboundClearance ms H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0) (descends : q*q≤1+2*q/(-p))
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (empty : ∀ (prior pass bounce : Bool),
      (rightTipAngles ms p q H K prior pass bounce).2≤(rightTipAngles ms p q H K prior pass bounce).1) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  obtain ⟨before,i,tip,after,listed,_,_,visits,_⟩ :=
    obtuse_trap_requires_pruned_candidate geo (show (0:ℝ)<1 by norm_num)
      pNeg qPos obtuse yPos under west east apex outside apart generic trapped
  obtain ⟨u,_,_,visit⟩ := visits 0
  rcases pruned_candidate_middle listed with ⟨rfl,_,_⟩ | rfl
  · obtain ⟨pass,tails⟩ := ObtusePairedTipContinuations.first_tip_has_paired_tails
      apart outside generic trapped visit 1
    exact no_paired_tails_at_either_near_tip geo region tip tails
  · obtain ⟨prior,pass,bounce,ρ,angle⟩ := right_tip_visit_needs_left_route
      geo pNeg qPos obtuse descends yPos under west east apex outside apart generic trapped visit
    exact (empty prior pass bounce).not_gt (angle.1.trans angle.2)

/-- The eight-interval criterion for shallow right tilts. -/
theorem escape_of_empty_right_tip_intervals {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (region : NearFarReboundClearance ms H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0) (shallow : q≤1)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (empty : ∀ (prior pass bounce : Bool),
      (rightTipAngles ms p q H K prior pass bounce).2≤(rightTipAngles ms p q H K prior pass bounce).1) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact escape_of_empty_right_tip_intervals_under_quadratic geo region pNeg qPos obtuse
    (quadratic_bound_of_shallow pNeg qPos shallow) yPos under west east apex outside apart generic empty

private theorem start_mem_closed (m : Mirror) : m.startPoint∈m.closedSegment :=
  ⟨0,le_rfl,zero_le_one,by simp [advance]⟩

private theorem end_mem_closed (m : Mirror) : m.endPoint∈m.closedSegment := by
  refine ⟨1,zero_le_one,le_rfl,?_⟩
  apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring

private theorem flat_closed_x_bounds {m : Mirror} {Y : ℝ} {z : Point}
    (flat : base m Y) (onMirror : z∈m.closedSegment) :
    min m.startPoint.1 m.endPoint.1≤z.1 ∧ z.1≤max m.startPoint.1 m.endPoint.1 := by
  have atHeight := ObtuseDirectTipAim.level_at_closed_point flat onMirror
  have point : z=(z.1,Y) := Prod.ext rfl atHeight
  exact (ObtuseCornerReduction.horizontal_closed flat z.1).mp (point ▸ onMirror)

private theorem horizontal_trim_interior_subset {m outer : Mirror} {Y : ℝ}
    (flat : base m Y) (outerFlat : base outer Y) (subset : m.closedSegment⊆outer.closedSegment) :
    m.reflectingSegment⊆outer.reflectingSegment := by
  intro z interior
  have start := flat_closed_x_bounds outerFlat (subset (start_mem_closed m))
  have stop := flat_closed_x_bounds outerFlat (subset (end_mem_closed m))
  have zy := ObtuseDirectTipAim.level_at_closed_point flat (reflecting_closed interior)
  have point : z=(z.1,Y) := Prod.ext rfl zy
  rw [point] at interior ⊢
  obtain ⟨low,high⟩ := (reflecting_horizontal_bounds flat).mp interior
  exact (reflecting_horizontal_bounds outerFlat).mpr
    ⟨(le_min start.1 stop.1).trans_lt low,high.trans_le (max_le start.2 stop.2)⟩

private theorem projection_at_near_height {E H K : ℝ} {z : Point}
    (levels : H<K) (atNear : z.2=H) : reboundProjection E H K z=(z.1+E)/2 := by
  unfold reboundProjection
  rw [atNear]
  apply (div_eq_iff (by positivity : (K-H+(K-H))≠0)).mpr
  ring

/-- Trimming the two horizontal segments preserves a separation
certificate for far rebounds from either lower tip. -/
theorem rebound_clearance_of_horizontal_trimming {ms outer : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (outerGeo : Layout outer p q H K)
    (region : NearFarReboundClearance outer H K)
    (sameLeft : ms 0=outer 0) (sameRight : ms 1=outer 1)
    (caps : ∀ b : Bool, (ms (capIndex b)).closedSegment⊆(outer (capIndex b)).closedSegment) :
    NearFarReboundClearance ms H K := by
  let E := max (ms 2).startPoint.1 (ms 2).endPoint.1
  let E₀ := max (outer 2).startPoint.1 (outer 2).endPoint.1
  let F := min (ms 3).startPoint.1 (ms 3).endPoint.1
  let F₀ := min (outer 3).startPoint.1 (outer 3).endPoint.1
  have nearSub : (ms 2).closedSegment⊆(outer 2).closedSegment := caps false
  have farSub : (ms 3).closedSegment⊆(outer 3).closedSegment := caps true
  have nearOrdered : E≤E₀ :=
    max_le (flat_closed_x_bounds outerGeo.near (nearSub (start_mem_closed (ms 2)))).2
      (flat_closed_x_bounds outerGeo.near (nearSub (end_mem_closed (ms 2)))).2
  have farOrdered : F₀≤F :=
    le_min (flat_closed_x_bounds outerGeo.far (farSub (start_mem_closed (ms 3)))).1
      (flat_closed_x_bounds outerGeo.far (farSub (end_mem_closed (ms 3)))).1
  have nearGap : E₀<F₀ := by
    have old := region.east 2 (by decide)
    change max (reboundProjection E₀ H K (outer 2).startPoint)
      (reboundProjection E₀ H K (outer 2).endPoint)<F₀ at old
    rw [projection_at_near_height outerGeo.heights outerGeo.near.1,
      projection_at_near_height outerGeo.heights outerGeo.near.2] at old
    rcases le_total (outer 2).startPoint.1 (outer 2).endPoint.1 with forward | backward
    · have bound := (le_max_right _ _).trans_lt old
      dsimp only [E₀] at bound ⊢
      rw [max_eq_right forward] at bound ⊢
      linarith only [bound]
    · have bound := (le_max_left _ _).trans_lt old
      dsimp only [E₀] at bound ⊢
      rw [max_eq_left backward] at bound ⊢
      linarith only [bound]
  have oldTilt {i : Fin 4} (other : i≠3) :
      max (reboundProjection E H K (outer i).startPoint)
        (reboundProjection E H K (outer i).endPoint)<F := by
    have old := region.east i other
    have yBound := (region.belowNear i other).trans geo.heights.le
    have lo := rebound_projection_mono geo.heights ((le_max_left _ _).trans yBound) nearOrdered
    have hi := rebound_projection_mono geo.heights ((le_max_right _ _).trans yBound) nearOrdered
    exact ((max_le_max lo hi).trans_lt old).trans_le farOrdered
  constructor
  · intro i other
    rcases index_values i with rfl | rfl | rfl | rfl
    · rw [sameLeft]; exact region.belowNear _ (by decide)
    · rw [sameRight]; exact region.belowNear _ (by decide)
    · rw [geo.near.1,geo.near.2,max_self]
    · exact (other rfl).elim
  · intro i other
    change max (reboundProjection E H K (ms i).startPoint) (reboundProjection E H K (ms i).endPoint)<F
    rcases index_values i with rfl | rfl | rfl | rfl
    · rw [sameLeft]; exact oldTilt (by decide : (0:Fin 4)≠3)
    · rw [sameRight]; exact oldTilt (by decide : (1:Fin 4)≠3)
    · rw [projection_at_near_height geo.heights geo.near.1,
        projection_at_near_height geo.heights geo.near.2]
      have start : (ms 2).startPoint.1≤E := le_max_left _ _
      have stop : (ms 2).endPoint.1≤E := le_max_right _ _
      have upper : E<F := (nearOrdered.trans_lt nearGap).trans_le farOrdered
      exact max_lt (by linarith only [start,upper]) (by linarith only [stop,upper])
    · exact (other rfl).elim

section Example

open ObtusePairedTipDepthExample

private theorem leftStart : (scene 0).startPoint=(-3,3/2) := rfl
private theorem leftEnd : (scene 0).endPoint=(2,-1) := rfl
private theorem rightStart : (scene 1).startPoint=(1/2,1/2) := rfl
private theorem rightEnd : (scene 1).endPoint=(3/2,3/2) := rfl
private theorem nearStart : (scene 2).startPoint=(0,2) := rfl
private theorem nearEnd : (scene 2).endPoint=(1/2,2) := rfl
private theorem farStart : (scene 3).startPoint=(3/2,3) := rfl
private theorem farEnd : (scene 3).endPoint=(5/2,3) := rfl

private theorem example_tip_point : rightTipPoint scene 1=(1/2,1/2) := by
  norm_num [rightTipPoint,rightTipHeight,rightStart,rightEnd,min_def]

private theorem example_tip_image : ObtuseTwoGlue.image (scene 0) (1/2,1/2)=(-1/10,-7/10) := by
  rw [image_eq_reflected_of_support obtuse_example_layout.left]
  norm_num [reflected,dot,Mirror.tangent,leftStart,leftEnd]

/-- The predecessor's far interval and both near return intervals have
no common arrival even though the projection constraints are nonempty
when the predecessor and the returns are considered separately. -/
theorem example_far_near_near_interval :
    rightTipAngles scene (-2) 1 2 3 true false false=(6/7,4/5) := by
  norm_num [rightTipAngles,rightTipRouteAngles,rightTipReturnChart,restrictByForms,requirePositive,landingForms,capIndex,capHeight,
    upArrival,downArrival,AffineDirection.turn,example_tip_point,example_tip_image,
    leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd,farStart,farEnd,
    min_def,max_def,reflected,dot,Mirror.tangent]

theorem example_all_eight_right_tip_intervals_empty (prior pass bounce : Bool) :
    (rightTipAngles scene (-2) 1 2 3 prior pass bounce).2≤
      (rightTipAngles scene (-2) 1 2 3 prior pass bounce).1 := by
  cases prior <;> cases pass <;> cases bounce <;>
    norm_num [rightTipAngles,rightTipRouteAngles,rightTipReturnChart,restrictByForms,requirePositive,landingForms,capIndex,capHeight,
      upArrival,downArrival,AffineDirection.turn,example_tip_point,example_tip_image,
      leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd,farStart,farEnd,
      min_def,max_def,reflected,dot,Mirror.tangent]

theorem example_predecessor_projection :
    ProjectedLanding ⟨rightTipPoint scene 1,(7/10,1)⟩ (scene 3) 3 := by
  refine ⟨by norm_num,by norm_num [example_tip_point],⟨3/4,by norm_num,by norm_num,?_⟩⟩
  norm_num [example_tip_point,advance,Mirror.tangent,farStart,farEnd]

theorem example_both_return_projections :
    ProjectedLanding (virtualRay ⟨rightTipPoint scene 1,(-19/20,-1)⟩ (scene 0)) (scene 2) 2 ∧
    ProjectedLanding (virtualRay ⟨rightTipPoint scene 1,reflected (scene 1) (-19/20,-1)⟩ (scene 0))
      (scene 2) 2 := by
  constructor
  · refine ⟨?_,?_,⟨97/136,by norm_num,by norm_num,?_⟩⟩ <;>
      norm_num [virtualRay,example_tip_point,example_tip_image,reflected,dot,advance,Mirror.tangent,
        leftStart,leftEnd,nearStart,nearEnd]
  · refine ⟨?_,?_,⟨59/137,by norm_num,by norm_num,?_⟩⟩ <;>
      norm_num [virtualRay,example_tip_point,example_tip_image,reflected,dot,advance,Mirror.tangent,
        leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd]

private noncomputable def enlargedFarMirror : Mirror :=
  ⟨(3/2,3),(13/5,3),by
    intro same
    have x := congrArg Prod.fst same
    norm_num at x⟩

/-- The example with its far right endpoint moved outward to 13/5. -/
noncomputable def enlargedScene (i : Fin 4) : Mirror :=
  if i=3 then enlargedFarMirror else scene i

private theorem enlargedLeft : enlargedScene (0:Fin 4)=scene 0 := rfl
private theorem enlargedRight : enlargedScene (1:Fin 4)=scene 1 := rfl
private theorem enlargedNear : enlargedScene (2:Fin 4)=scene 2 := rfl
private theorem enlargedFarStart : (enlargedScene 3).startPoint=(3/2,3) := rfl
private theorem enlargedFarEnd : (enlargedScene 3).endPoint=(13/5,3) := rfl

theorem enlarged_example_layout : Layout enlargedScene (-2) 1 2 3 := by
  refine ⟨?_,?_,?_,?_,by norm_num⟩
  · rw [enlargedLeft]; exact obtuse_example_layout.left
  · rw [enlargedRight]; exact obtuse_example_layout.right
  · rw [enlargedNear]; exact obtuse_example_layout.near
  · exact ⟨rfl,rfl⟩

private theorem enlarged_tip_point : rightTipPoint enlargedScene 1=(1/2,1/2) := by
  norm_num [rightTipPoint,rightTipHeight,enlargedRight,rightStart,rightEnd,min_def]

theorem enlarged_example_right_tip_intervals_empty (prior pass bounce : Bool) :
    (rightTipAngles enlargedScene (-2) 1 2 3 prior pass bounce).2≤
      (rightTipAngles enlargedScene (-2) 1 2 3 prior pass bounce).1 := by
  cases prior <;> cases pass <;> cases bounce <;>
    norm_num [rightTipAngles,rightTipRouteAngles,rightTipReturnChart,restrictByForms,requirePositive,landingForms,capIndex,capHeight,
      upArrival,downArrival,AffineDirection.turn,enlarged_tip_point,example_tip_image,
      enlargedLeft,enlargedRight,enlargedNear,leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd,
      enlargedFarStart,enlargedFarEnd,min_def,max_def,reflected,dot,Mirror.tangent]

/-- The predecessor and reflected return are jointly feasible here.
The straight-through return removes that apparent possibility. -/
theorem enlarged_example_one_sided_projections :
    ProjectedLanding ⟨rightTipPoint enlargedScene 1,(5/6,1)⟩ (enlargedScene 3) 3 ∧
    ProjectedLanding (virtualRay
      ⟨rightTipPoint enlargedScene 1,reflected (enlargedScene 1) (-5/6,-1)⟩ (enlargedScene 0))
      (enlargedScene 2) 2 := by
  constructor
  · refine ⟨by norm_num,by norm_num [enlarged_tip_point],⟨65/66,by norm_num,by norm_num,?_⟩⟩
    norm_num [enlarged_tip_point,advance,Mirror.tangent,enlargedFarStart,enlargedFarEnd]
  · refine ⟨?_,?_,⟨1/13,by norm_num,by norm_num,?_⟩⟩ <;>
      norm_num [virtualRay,enlarged_tip_point,example_tip_image,reflected,dot,advance,Mirror.tangent,
        enlargedLeft,enlargedRight,enlargedNear,leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd]

/-- With the same tilts, any horizontal segments lying inside
those of the enlarged example also fail all eight right-tip tests. -/
theorem trimmed_example_right_tip_intervals_empty {ms : Fin 4 → Mirror}
    (geo : Layout ms (-2) 1 2 3) (sameLeft : ms 0=scene 0) (sameRight : ms 1=scene 1)
    (caps : ∀ b : Bool, (ms (capIndex b)).reflectingSegment⊆(enlargedScene (capIndex b)).reflectingSegment)
    (prior pass bounce : Bool) :
    (rightTipAngles ms (-2) 1 2 3 prior pass bounce).2≤
      (rightTipAngles ms (-2) 1 2 3 prior pass bounce).1 := by
  by_contra! openBand
  obtain ⟨ρ,allowed⟩ := (right_tip_angles_nonempty_iff prior pass bounce).mpr openBand
  have height : rightTipHeight ms=1/2 := by
    norm_num [rightTipHeight,sameRight,rightStart,rightEnd,min_def]
  have enlarged := right_tip_angles_mono_of_caps geo enlarged_example_layout
    (sameLeft.trans enlargedLeft.symm) (sameRight.trans enlargedRight.symm) caps
    (by norm_num) (by norm_num [height]) (by norm_num [height]) allowed
  exact (enlarged_example_right_tip_intervals_empty prior pass bounce).not_gt (enlarged.1.trans enlarged.2)

private theorem enlarged_rebound_clearance : NearFarReboundClearance enlargedScene 2 3 := by
  have E : max (enlargedScene 2).startPoint.1 (enlargedScene 2).endPoint.1=1/2 := by
    norm_num [enlargedNear,nearStart,nearEnd,max_def]
  have F : min (enlargedScene 3).startPoint.1 (enlargedScene 3).endPoint.1=3/2 := by
    norm_num [enlargedFarStart,enlargedFarEnd,min_def]
  constructor
  · intro j distinct
    rcases index_values j with rfl | rfl | rfl | rfl
    · norm_num [enlargedLeft,leftStart,leftEnd,max_def]
    · norm_num [enlargedRight,rightStart,rightEnd,max_def]
    · norm_num [enlargedNear,nearStart,nearEnd,max_def]
    · exact (distinct rfl).elim
  · intro j distinct
    dsimp only
    rw [E,F]
    rcases index_values j with rfl | rfl | rfl | rfl
    · norm_num [enlargedLeft,leftStart,leftEnd,reboundProjection,max_def]
    · norm_num [enlargedRight,rightStart,rightEnd,reboundProjection,max_def]
    · norm_num [enlargedNear,nearStart,nearEnd,reboundProjection,max_def]
    · exact (distinct rfl).elim

private theorem enlarged_example_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (enlargedScene i).closedSegment (enlargedScene j).closedSegment := by
  by_cases iFar : i=3
  · subst i
    apply Set.disjoint_left.mpr
    intro z onFar onOther
    have high := ObtuseDirectTipAim.level_at_closed_point enlarged_example_layout.far onFar
    have low := (ObtusePairedTipContinuations.closed_point_height_bounds onOther).2.trans
      (enlarged_rebound_clearance.belowNear j different.symm)
    linarith only [high,low]
  · by_cases jFar : j=3
    · subst j
      apply Set.disjoint_left.mpr
      intro z onOther onFar
      have high := ObtuseDirectTipAim.level_at_closed_point enlarged_example_layout.far onFar
      have low := (ObtusePairedTipContinuations.closed_point_height_bounds onOther).2.trans
        (enlarged_rebound_clearance.belowNear i iFar)
      linarith only [high,low]
    · simpa only [enlargedScene,iFar,jFar,if_false] using obtuse_example_disjoint i j different

/-- Any nondegenerate horizontal trims of the enlarged layout
have an escape from each generic interior source. -/
theorem trimmed_example_escapes {ms : Fin 4 → Mirror} {x y : ℝ}
    (geo : Layout ms (-2) 1 2 3) (sameLeft : ms 0=scene 0) (sameRight : ms 1=scene 1)
    (caps : ∀ b : Bool, (ms (capIndex b)).closedSegment⊆(enlargedScene (capIndex b)).closedSegment)
    (yPos : 0<y) (under : y<2) (west : -2*y<x) (east : x<y)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have leftEq := sameLeft.trans enlargedLeft.symm
  have rightEq := sameRight.trans enlargedRight.symm
  have region := rebound_clearance_of_horizontal_trimming geo enlarged_example_layout
    enlarged_rebound_clearance leftEq rightEq caps
  have interiorCaps (b : Bool) :
      (ms (capIndex b)).reflectingSegment⊆(enlargedScene (capIndex b)).reflectingSegment :=
    horizontal_trim_interior_subset (cap_is_horizontal geo b) (cap_is_horizontal enlarged_example_layout b) (caps b)
  have sub (i : Fin 4) : (ms i).closedSegment⊆(enlargedScene i).closedSegment := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · rw [leftEq]
    · rw [rightEq]
    · exact caps false
    · exact caps true
  have apart (i j : Fin 4) (different : i≠j) : Disjoint (ms i).closedSegment (ms j).closedSegment :=
    (enlarged_example_disjoint i j different).mono (sub i) (sub j)
  have outside (i : Fin 4) : (x,y)∉(ms i).closedSegment := by
    intro onMirror
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact (sub_pos.mpr west).ne' (ObtuseDirectTipAim.side_at_closed_point geo.left onMirror)
    · have side : sideValue 1 (x,y)<0 := by simpa [sideValue] using sub_neg.mpr east
      exact side.ne (ObtuseDirectTipAim.side_at_closed_point geo.right onMirror)
    · exact under.ne (ObtuseDirectTipAim.level_at_closed_point geo.near onMirror)
    · exact (under.trans (by norm_num : (2:ℝ)<3)).ne
        (ObtuseDirectTipAim.level_at_closed_point geo.far onMirror)
  exact escape_of_empty_right_tip_intervals geo region (by norm_num) (by norm_num) (by norm_num)
    le_rfl yPos under west (by simpa using east) (sameLeft.symm ▸ obtuse_example_apex)
    outside apart generic (trimmed_example_right_tip_intervals_empty geo sameLeft sameRight interiorCaps)

private noncomputable def steepRightMirror : Mirror :=
  ⟨(1,1/2),(3,3/2),by
    intro same
    have x := congrArg Prod.fst same
    norm_num at x⟩

private noncomputable def steepFarMirror : Mirror :=
  ⟨(2,3),(13/5,3),by
    intro same
    have x := congrArg Prod.fst same
    norm_num at x⟩

/-- A normalized obtuse layout whose right slope exceeds the
quadratic threshold for omitting the direct return. -/
noncomputable def steepScene (i : Fin 4) : Mirror :=
  if i=1 then steepRightMirror else if i=3 then steepFarMirror else scene i

private theorem steepLeft : steepScene (0:Fin 4)=scene 0 := rfl
private theorem steepNear : steepScene (2:Fin 4)=scene 2 := rfl
private theorem steepRightStart : (steepScene 1).startPoint=(1,1/2) := rfl
private theorem steepRightEnd : (steepScene 1).endPoint=(3,3/2) := rfl
private theorem steepFarStart : (steepScene 3).startPoint=(2,3) := rfl
private theorem steepFarEnd : (steepScene 3).endPoint=(13/5,3) := rfl

theorem steep_example_layout : Layout steepScene (-2) 2 2 3 := by
  refine ⟨?_,?_,?_,⟨rfl,rfl⟩,by norm_num⟩
  · rw [steepLeft]; exact obtuse_example_layout.left
  · norm_num [side,steepRightStart,steepRightEnd]
  · rw [steepNear]; exact obtuse_example_layout.near

theorem steep_example_apex : (0,0)∈(steepScene 0).reflectingSegment := by
  rw [steepLeft]
  exact obtuse_example_apex

private theorem steep_tip_point : rightTipPoint steepScene 2=(1,1/2) := by
  norm_num [rightTipPoint,rightTipHeight,steepRightStart,steepRightEnd,min_def]

private theorem steep_tip_image : ObtuseTwoGlue.image (scene 0) (1,1/2)=(1/5,-11/10) := by
  rw [image_eq_reflected_of_support obtuse_example_layout.left]
  norm_num [reflected,dot,Mirror.tangent,leftStart,leftEnd]

theorem steep_example_route_intervals_empty (viaLeft prior pass bounce : Bool) :
    (rightTipRouteAngles steepScene (-2) 2 2 3 viaLeft prior pass bounce).2≤
      (rightTipRouteAngles steepScene (-2) 2 2 3 viaLeft prior pass bounce).1 := by
  cases viaLeft <;> cases prior <;> cases pass <;> cases bounce <;>
    norm_num [rightTipRouteAngles,rightTipReturnChart,restrictByForms,requirePositive,landingForms,
      capIndex,capHeight,upArrival,downArrival,AffineDirection.turn,steep_tip_point,steep_tip_image,
      steepLeft,steepNear,leftStart,leftEnd,nearStart,nearEnd,steepRightStart,steepRightEnd,
      steepFarStart,steepFarEnd,min_def,max_def,reflected,dot,Mirror.tangent]

theorem steep_example_rebound_clearance : NearFarReboundClearance steepScene 2 3 := by
  have E : max (steepScene 2).startPoint.1 (steepScene 2).endPoint.1=1/2 := by
    norm_num [steepNear,nearStart,nearEnd,max_def]
  have F : min (steepScene 3).startPoint.1 (steepScene 3).endPoint.1=2 := by
    norm_num [steepFarStart,steepFarEnd,min_def]
  constructor
  · intro j distinct
    rcases index_values j with rfl | rfl | rfl | rfl
    · norm_num [steepLeft,leftStart,leftEnd,max_def]
    · norm_num [steepRightStart,steepRightEnd,max_def]
    · norm_num [steepNear,nearStart,nearEnd,max_def]
    · exact (distinct rfl).elim
  · intro j distinct
    dsimp only
    rw [E,F]
    rcases index_values j with rfl | rfl | rfl | rfl
    · norm_num [steepLeft,leftStart,leftEnd,reboundProjection,max_def]
    · norm_num [steepRightStart,steepRightEnd,reboundProjection,max_def]
    · norm_num [steepNear,nearStart,nearEnd,reboundProjection,max_def]
    · exact (distinct rfl).elim

theorem steep_example_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (steepScene i).closedSegment (steepScene j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro z onI onJ
  obtain ⟨a,aLo,aHi,atA⟩ := onI
  obtain ⟨b,bLo,bHi,atB⟩ := onJ
  have X := congrArg Prod.fst (atA.symm.trans atB)
  have Y := congrArg Prod.snd (atA.symm.trans atB)
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact different rfl
  all_goals
    norm_num [steepLeft,steepNear,leftStart,leftEnd,nearStart,nearEnd,steepRightStart,steepRightEnd,
      steepFarStart,steepFarEnd,advance,Mirror.tangent] at X Y <;> linarith only [aLo,aHi,bLo,bHi,X,Y]

/-- The generalized interval criterion verifies escape in a layout
above the quadratic threshold for the right tilt. -/
theorem steep_example_escapes {x y : ℝ}
    (yPos : 0<y) (under : y<2) (west : -2*y<x) (east : x<2*y)
    (generic : ∀ B, ∀ pair∈doubleTipRays steepScene B, ¬OnSourceRay (x,y) pair) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips steepScene ⟨(x,y),v⟩ := by
  have outside (i : Fin 4) : (x,y)∉(steepScene i).closedSegment := by
    intro onMirror
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact (sub_pos.mpr west).ne' (ObtuseDirectTipAim.side_at_closed_point steep_example_layout.left onMirror)
    · exact (sub_neg.mpr east).ne (ObtuseDirectTipAim.side_at_closed_point steep_example_layout.right onMirror)
    · exact under.ne (ObtuseDirectTipAim.level_at_closed_point steep_example_layout.near onMirror)
    · exact (under.trans (by norm_num : (2:ℝ)<3)).ne
        (ObtuseDirectTipAim.level_at_closed_point steep_example_layout.far onMirror)
  exact escape_of_empty_right_tip_route_intervals steep_example_layout steep_example_rebound_clearance
    (by norm_num) (by norm_num) (by norm_num) yPos under west east steep_example_apex
    outside steep_example_disjoint generic steep_example_route_intervals_empty

end Example

#print axioms affine_direction_turn_eval
#print axioms landing_forms_iff
#print axioms right_tip_route_angles_iff
#print axioms right_tip_angles_iff
#print axioms right_tip_route_angles_nonempty_iff
#print axioms right_tip_angles_nonempty_iff
#print axioms right_tip_route_angles_mono_of_caps
#print axioms right_tip_angles_mono_of_caps
#print axioms direct_right_tip_rate
#print axioms right_tip_direct_angles_require_steepness
#print axioms right_tip_visit_needs_a_route_interval
#print axioms right_tip_visit_needs_left_route
#print axioms right_tip_visit_needs_an_angle_interval
#print axioms escape_of_empty_right_tip_route_intervals
#print axioms escape_of_empty_right_tip_intervals_under_quadratic
#print axioms escape_of_empty_right_tip_intervals
#print axioms rebound_clearance_of_horizontal_trimming
#print axioms example_far_near_near_interval
#print axioms example_all_eight_right_tip_intervals_empty
#print axioms example_predecessor_projection
#print axioms example_both_return_projections
#print axioms enlarged_example_right_tip_intervals_empty
#print axioms enlarged_example_one_sided_projections
#print axioms trimmed_example_right_tip_intervals_empty
#print axioms trimmed_example_escapes
#print axioms steep_example_route_intervals_empty
#print axioms steep_example_escapes

end OMA.S_mo_286155.ObtuseRightTipAngleIntervals
