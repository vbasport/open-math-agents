import ObtusePairedTipSlopeCells

namespace OMA.S_mo_286155.ObtuseFarReboundShadows

open TrapezoidBase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions
open ObtuseWedgePhase MirrorSeparation
open ObtusePairedTipContinuations ObtusePairedTipSlopeCells
open MirrorDoubleTip ObtuseFarTargetSource ObtuseTrappedTipDensity ObtuseRightTipCandidates
open ObtuseExactTipBranches

/-- Unfold the target point across the far horizontal line. This is
the horizontal coordinate where the straight line from the original
tip to that unfolded point passes through the far line. -/
noncomputable def reboundProjection (E H K : ℝ) (z : Point) : ℝ :=
  ((K-H)*z.1+(K-z.2)*E)/(K-H+(K-z.2))

/-- A normalized downward ray after a far reflection at X. -/
noncomputable def reboundRay (E H K X : ℝ) : Ray :=
  ⟨(X,K),((X-E)/(K-H),-1)⟩

private noncomputable def separationValue (E H K X : ℝ) (z : Point) : ℝ :=
  (K-H)*(z.1-X)-(K-z.2)*(X-E)

private theorem separation_value_interp (E H K X : ℝ) (m : Mirror) (v : ℝ) :
    separationValue E H K X (advance m.startPoint m.tangent v)=
      (1-v)*separationValue E H K X m.startPoint+v*separationValue E H K X m.endPoint := by
  dsimp [separationValue,advance,Mirror.tangent]
  ring

private theorem separation_value_factor {E H K X : ℝ} {z : Point}
    (positive : 0<K-H+(K-z.2)) :
    separationValue E H K X z=(K-H+(K-z.2))*(reboundProjection E H K z-X) := by
  unfold reboundProjection separationValue
  symm
  rw [mul_sub,mul_comm (K-H+(K-z.2)) (((K-H)*z.1+(K-z.2)*E)/(K-H+(K-z.2))),
    div_mul_cancel₀ _ positive.ne']
  ring

private theorem separation_value_rate {E H K X : ℝ} (m : Mirror) (levels : H<K) :
    separationValue E H K X m.endPoint-separationValue E H K X m.startPoint =
      (K-H)*m.sideRate (reboundRay E H K X).direction := by
  unfold separationValue
  dsimp [Mirror.sideRate,reboundRay,Mirror.tangent]
  field_simp [sub_ne_zero.mpr levels.ne']
  ring

private theorem rebound_ray_at {E H K X : ℝ} (levels : H<K) (z : Point) :
    advance (reboundRay E H K X).origin (reboundRay E H K X).direction (K-z.2)=z ↔
      separationValue E H K X z=0 := by
  constructor
  · intro point
    have x : X+(K-z.2)*((X-E)/(K-H))=z.1 := congrArg Prod.fst point
    have scaled := congrArg (fun a : ℝ => a*(K-H)) x
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr levels.ne')] at scaled
    dsimp [separationValue]
    nlinarith only [scaled]
  · intro align
    apply Prod.ext
    · change X+(K-z.2)*((X-E)/(K-H))=z.1
      apply mul_right_cancel₀ (sub_ne_zero.mpr levels.ne')
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr levels.ne')]
      dsimp [separationValue] at align
      nlinarith only [align]
    · change K+(K-z.2)*(-1)=z.2
      ring

private theorem segment_height_below {m : Mirror} {K : ℝ}
    (below : max m.startPoint.2 m.endPoint.2<K) {z : Point}
    (onMirror : z∈m.closedSegment) : z.2<K :=
  (closed_point_height_bounds onMirror).2.trans_lt below

/-- A segment below the far line can receive the rebound exactly
when the far landing coordinate lies in its unfolded projection.
Equal projected endpoints give only collinear travel. -/
theorem rebound_contact_iff {m : Mirror} {E H K X : ℝ}
    (levels : H<K) (below : max m.startPoint.2 m.endPoint.2<K) :
    let a := reboundProjection E H K m.startPoint
    let b := reboundProjection E H K m.endPoint
    (∃ s, ClosedContact (reboundRay E H K X) m s) ↔
      a≠b ∧ min a b≤X ∧ X≤max a b := by
  let a := reboundProjection E H K m.startPoint
  let b := reboundProjection E H K m.endPoint
  let A := separationValue E H K X m.startPoint
  let B := separationValue E H K X m.endPoint
  have denomA : 0<K-H+(K-m.startPoint.2) :=
    add_pos (sub_pos.mpr levels) (sub_pos.mpr ((le_max_left _ _).trans_lt below))
  have denomB : 0<K-H+(K-m.endPoint.2) :=
    add_pos (sub_pos.mpr levels) (sub_pos.mpr ((le_max_right _ _).trans_lt below))
  have factA : A=(K-H+(K-m.startPoint.2))*(a-X) := separation_value_factor denomA
  have factB : B=(K-H+(K-m.endPoint.2))*(b-X) := separation_value_factor denomB
  have rate : B-A=(K-H)*m.sideRate (reboundRay E H K X).direction :=
    separation_value_rate m levels
  change (∃ s, ClosedContact (reboundRay E H K X) m s) ↔
    a≠b ∧ min a b≤X ∧ X≤max a b
  constructor
  · rintro ⟨s,contact⟩
    let z := advance (reboundRay E H K X).origin (reboundRay E H K X).direction s
    have time : s=K-z.2 := by dsimp [z,reboundRay,advance]; ring
    have onRay : separationValue E H K X z=0 :=
      (rebound_ray_at levels z).mp (by rw [←time])
    obtain ⟨v,vLo,vHi,eq⟩ := contact.2.1
    change z=advance m.startPoint m.tangent v at eq
    rw [eq,separation_value_interp] at onRay
    change (1-v)*A+v*B=0 at onRay
    have positive_block (lo : 0<A) (hi : 0<B) : False := by
      have second := mul_le_mul_of_nonneg_left (min_le_right A B) vLo
      have first' := mul_le_mul_of_nonneg_left (min_le_left A B) (sub_nonneg.mpr vHi)
      linarith only [first',second,onRay,lt_min lo hi]
    have negative_block (lo : A<0) (hi : B<0) : False := by
      have first := mul_le_mul_of_nonneg_left (le_max_left A B) (sub_nonneg.mpr vHi)
      have second := mul_le_mul_of_nonneg_left (le_max_right A B) vLo
      linarith only [first,second,onRay,max_lt lo hi]
    have lower : min a b≤X := by
      by_contra! low
      apply positive_block
      · rw [factA]
        exact mul_pos denomA (sub_pos.mpr (low.trans_le (min_le_left _ _)))
      · rw [factB]
        exact mul_pos denomB (sub_pos.mpr (low.trans_le (min_le_right _ _)))
    have upper : X≤max a b := by
      by_contra! high
      apply negative_block
      · rw [factA]
        exact mul_neg_of_pos_of_neg denomA (sub_neg.mpr ((le_max_left _ _).trans_lt high))
      · rw [factB]
        exact mul_neg_of_pos_of_neg denomB (sub_neg.mpr ((le_max_right _ _).trans_lt high))
    refine ⟨?_,lower,upper⟩
    intro same
    have atX : X=b := le_antisymm
      (by simpa only [same,max_self] using upper) (by simpa only [same,min_self] using lower)
    have zeroA : A=0 := by simp [factA,same,atX]
    have zeroB : B=0 := by simp [factB,atX]
    exact (mul_ne_zero (sub_ne_zero.mpr levels.ne') contact.2.2)
      (by rw [←rate,zeroA,zeroB,sub_zero])
  · rintro ⟨distinct,lower,upper⟩
    have interval : (A≤0 ∧ 0≤B ∧ A<B) ∨ (B≤0 ∧ 0≤A ∧ B<A) := by
      rcases lt_or_gt_of_ne distinct with ab | ba
      · rw [min_eq_left ab.le] at lower
        rw [max_eq_right ab.le] at upper
        have aNonpos := mul_nonpos_of_nonneg_of_nonpos denomA.le (sub_nonpos.mpr lower)
        have bNonneg := mul_nonneg denomB.le (sub_nonneg.mpr upper)
        rw [←factA] at aNonpos
        rw [←factB] at bNonneg
        refine .inl ⟨aNonpos,bNonneg,?_⟩
        rcases lower.lt_or_eq with strict | equal
        · exact (factA ▸ mul_neg_of_pos_of_neg denomA (sub_neg.mpr strict)).trans_le bNonneg
        · exact aNonpos.trans_lt (factB ▸ mul_pos denomB (sub_pos.mpr (equal.symm ▸ ab)))
      · rw [min_eq_right ba.le] at lower
        rw [max_eq_left ba.le] at upper
        have bNonpos := mul_nonpos_of_nonneg_of_nonpos denomB.le (sub_nonpos.mpr lower)
        have aNonneg := mul_nonneg denomA.le (sub_nonneg.mpr upper)
        rw [←factA] at aNonneg
        rw [←factB] at bNonpos
        refine .inr ⟨bNonpos,aNonneg,?_⟩
        rcases lower.lt_or_eq with strict | equal
        · exact (factB ▸ mul_neg_of_pos_of_neg denomB (sub_neg.mpr strict)).trans_le aNonneg
        · exact bNonpos.trans_lt (factA ▸ mul_pos denomA (sub_pos.mpr (equal.symm ▸ ba)))
    have difference : B-A≠0 := by
      rcases interval with ⟨_,_,h⟩ | ⟨_,_,h⟩
      · exact sub_ne_zero.mpr h.ne'
      · exact sub_ne_zero.mpr h.ne
    let v := -A/(B-A)
    have unit : 0≤v ∧ v≤1 := by
      rcases interval with ⟨aLow,bHigh,ordered⟩ | ⟨bLow,aHigh,ordered⟩
      · have pos := sub_pos.mpr ordered
        exact ⟨div_nonneg (neg_nonneg.mpr aLow) pos.le,
          (div_le_iff₀ pos).mpr (by linarith only [bHigh])⟩
      · have neg := sub_neg.mpr ordered
        exact ⟨div_nonneg_iff.mpr (.inr ⟨neg_nonpos.mpr aHigh,neg.le⟩),
          (div_le_iff_of_neg neg).mpr (by linarith only [bLow])⟩
    let z := advance m.startPoint m.tangent v
    have member : z∈m.closedSegment := ⟨v,unit.1,unit.2,rfl⟩
    have zero : separationValue E H K X z=0 := by
      rw [separation_value_interp]
      change (1-v)*A+v*B=0
      have weighted : v*(B-A)= -A := div_mul_cancel₀ _ difference
      linarith only [weighted]
    refine ⟨K-z.2,sub_pos.mpr (segment_height_below below member),?_,?_⟩
    · exact ((rebound_ray_at levels z).mpr zero).symm ▸ member
    · intro parallel
      exact difference (by rw [rate,parallel,mul_zero])

/-- The projected interval misses the far segment, or both projected
endpoints coincide and any intersection is collinear. -/
def ReboundShadowMisses (far m : Mirror) (E H K : ℝ) : Prop :=
  let a := reboundProjection E H K m.startPoint
  let b := reboundProjection E H K m.endPoint
  a=b ∨ max a b<min far.startPoint.1 far.endPoint.1 ∨
    max far.startPoint.1 far.endPoint.1<min a b

private theorem far_hit_rebound_ray {m : Mirror} {E H K u t : ℝ}
    (levels : H<K) (flat : base m K) (hit : ClosedContact ⟨(E,H),(u,1)⟩ m t) :
    t=K-H ∧ afterHit ⟨(E,H),(u,1)⟩ m t=reboundRay E H K (E+(K-H)*u) := by
  have height := ObtuseDirectTipAim.level_at_closed_point flat hit.2.1
  have time : t=K-H := by
    change H+t*1=K at height
    linarith only [height]
  refine ⟨time,?_⟩
  subst t
  have slope : (E+(K-H)*u-E)/(K-H)=u := by
    apply (div_eq_iff (sub_ne_zero.mpr levels.ne')).mpr
    ring
  unfold reboundRay afterHit
  rw [reflected_base flat,slope]
  have point : advance (E,H) (u,1) (K-H)=(E+(K-H)*u,K) := by
    apply Prod.ext
    · rfl
    · dsimp [advance]
      ring
  rw [point]

/-- A ray that reaches the far horizontal mirror from the indicated
height and horizontal coordinate has a clear outgoing flight. -/
theorem far_rebound_is_clear {n : ℕ} {ms : Fin n → Mirror} {far : Fin n}
    {E H K u t : ℝ} (levels : H<K) (flat : base (ms far) K)
    (below : ∀ j, j≠far → max (ms j).startPoint.2 (ms j).endPoint.2<K)
    (separated : ∀ j, j≠far → ReboundShadowMisses (ms far) (ms j) E H K)
    (hit : ClosedContact ⟨(E,H),(u,1)⟩ (ms far) t) :
    ∀ j s, ¬ClosedContact (afterHit ⟨(E,H),(u,1)⟩ (ms far) t) (ms j) s := by
  obtain ⟨time,ray⟩ := far_hit_rebound_ray levels flat hit
  let X := E+(K-H)*u
  have position : advance (E,H) (u,1) t=(X,K) := by
    rw [time]
    apply Prod.ext
    · rfl
    · dsimp [advance]
      ring
  have bounds := (ObtuseCornerReduction.horizontal_closed flat X).mp (position ▸ hit.2.1)
  intro j s contact
  by_cases same : j=far
  · subst j
    exact ObtuseProjectionTrimming.no_contact_from_own_segment hit.2.1 contact
  · rw [ray] at contact
    obtain ⟨different,lo,hi⟩ := (rebound_contact_iff levels (below j same)).mp ⟨s,contact⟩
    rcases separated j same with flatShadow | west | east
    · exact different flatShadow
    · exact ((bounds.1.trans_lt' west)).not_ge hi
    · exact ((bounds.2.trans_lt east)).not_ge lo

/-- Projected landing positions are monotone in the tip's horizontal
coordinate when the target endpoint is below the reflecting line. -/
theorem rebound_projection_mono {E F H K : ℝ} {z : Point} (levels : H<K)
    (targetBelow : z.2≤K) (ordered : E≤F) :
    reboundProjection E H K z≤reboundProjection F H K z := by
  unfold reboundProjection
  apply div_le_div_of_nonneg_right _ (add_nonneg (sub_nonneg.mpr levels.le) (sub_nonneg.mpr targetBelow))
  exact add_le_add_right (mul_le_mul_of_nonneg_left ordered (sub_nonneg.mpr targetBelow)) _

/-- The two tilted mirrors lie below the upper-going flight, and the
far mirror lies strictly to the east of every possible rebound
receiver projected from the rightmost lower tip. -/
structure NearFarReboundClearance (ms : Fin 4 → Mirror) (H K : ℝ) : Prop where
  belowNear : ∀ j, j≠3 → max (ms j).startPoint.2 (ms j).endPoint.2≤H
  east : ∀ j, j≠3 →
    let E := max (ms 2).startPoint.1 (ms 2).endPoint.1
    max (reboundProjection E H K (ms j).startPoint) (reboundProjection E H K (ms j).endPoint)
      <min (ms 3).startPoint.1 (ms 3).endPoint.1

theorem near_rebound_shadows_miss {ms : Fin 4 → Mirror} {H K E : ℝ} (levels : H<K)
    (region : NearFarReboundClearance ms H K)
    (tipWest : E≤max (ms 2).startPoint.1 (ms 2).endPoint.1) :
    ∀ j, j≠3 → ReboundShadowMisses (ms 3) (ms j) E H K := by
  intro j other
  have below := (region.belowNear j other).trans levels.le
  have start := rebound_projection_mono (z := (ms j).startPoint) levels
    ((le_max_left _ _).trans below) tipWest
  have stop := rebound_projection_mono (z := (ms j).endPoint) levels
    ((le_max_right _ _).trans below) tipWest
  exact .inr (.inl ((max_le_max start stop).trans_lt (region.east j other)))

private theorem no_second_hit_upward_from_near {ms : Fin 4 → Mirror} {p q H K E u : ℝ}
    (geo : Layout ms p q H K) (region : NearFarReboundClearance ms H K)
    (tipWest : E≤max (ms 2).startPoint.1 (ms 2).endPoint.1) (i : Fin 4) :
    ¬HasClosedPrefixAfter ms 1 i ⟨(E,H),(u,1)⟩ := by
  rintro ⟨word,z,length,walk⟩
  cases walk with
  | hit first tail =>
    have far : i=3 := by
      by_contra other
      have height := (closed_point_height_bounds first.1.2.1).2.trans (region.belowNear i other)
      change H+_*1≤H at height
      have positive := first.1.1
      linarith only [height,positive]
    subst i
    cases word with
    | nil => simp at length
    | cons j rest =>
      cases tail with
      | hit next _ =>
        exact far_rebound_is_clear geo.heights geo.far
          (fun k other => (region.belowNear k other).trans_lt geo.heights)
          (near_rebound_shadows_miss geo.heights region tipWest) first.1 j _ next.1

/-- At either lower tip, the necessarily upward branch cannot have
two reflections under the layout-wide rebound separation condition. -/
theorem no_paired_tails_at_either_near_tip {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (region : NearFarReboundClearance ms H K)
    {before after pass : Fin 4} (tip : Bool) :
    ¬PairedTipTails ms 1 before 2 after pass (if tip then (ms 2).endPoint else (ms 2).startPoint) := by
  intro tails
  let e := if tip then (ms 2).endPoint else (ms 2).startPoint
  have height : e.2=H := by cases tip; exact geo.near.1; exact geo.near.2
  have tipWest : e.1≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    cases tip
    · exact le_max_left _ _
    · exact le_max_right _ _
  have point : e=(e.1,H) := Prod.ext rfl height
  obtain ⟨d,u,rfl | rfl,flights⟩ := paired_horizontal_tip_has_deeper_flights geo.near tails
  · have upward : HasClosedPrefixAfter ms 1 pass ⟨e,(u,1)⟩ := flights.2.2
    rw [point] at upward
    exact no_second_hit_upward_from_near geo region tipWest pass upward
  · have upward : HasClosedPrefixAfter ms 1 after ⟨e,(u,1)⟩ := by
      simpa only [neg_neg] using flights.2.1
    rw [point] at upward
    exact no_second_hit_upward_from_near geo region tipWest after upward

private theorem horizontal_cannot_be_tilt {m : Mirror} {k Y : ℝ}
    (tilt : side m k 0) (flat : base m Y) : False := by
  have x : m.startPoint.1=m.endPoint.1 := by rw [tilt.1,tilt.2,flat.1,flat.2]
  exact m.nondegenerate (Prod.ext x (flat.1.trans flat.2.symm))

/-- Under the far rebound exclusions, any trap in the normalized
obtuse case needs an exact right-tip arrival from a horizontal mirror.
The right reflection or its image across the left support must have
an interior horizontal landing. -/
theorem trapped_needs_right_tip_projection {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K) (region : NearFarReboundClearance ms H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
    ∃ (before : Fin 4) (a : Ray),
      (before=2 ∨ before=3) ∧ a.origin∈(ms before).reflectingSegment ∧
      a.direction.2<0 ∧ 1/(-p)<a.direction.1/a.direction.2 ∧
      a.direction.1/a.direction.2<q ∧
      a.origin.1=q*L+(a.origin.2-L)*(a.direction.1/a.direction.2) ∧
      let b : Ray := ⟨(q*L,L),reflected (ms 1) a.direction⟩
      (ProjectedLanding b (ms 2) H ∨ ProjectedLanding (virtualRay b (ms 0)) (ms 2) H) ∨
      (ProjectedLanding b (ms 3) K ∨ ProjectedLanding (virtualRay b (ms 0)) (ms 3) K) := by
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  obtain ⟨before,i,tip,after,listed,_,_,visits,_⟩ :=
    obtuse_trap_requires_pruned_candidate geo (show (0:ℝ)<1 by norm_num)
      pNeg qPos obtuse yPos under west east apex outside apart generic trapped
  obtain ⟨u,_,_,visit⟩ := visits 0
  rcases pruned_candidate_middle listed with ⟨rfl,_,_⟩ | rfl
  · obtain ⟨pass,tails⟩ := first_tip_has_paired_tails apart outside generic trapped visit 1
    exact (no_paired_tails_at_either_near_tip geo region tip tails).elim
  · obtain ⟨word,a,t,τ,_,last,event,_,_⟩ := visit
    have moving : (1,u)≠((0,0):Point) := fun same => one_ne_zero (congrArg Prod.fst same)
    have ordinary := MirrorTipFrame.reflecting_tip_trap_implies_transparent_trap ms 0
      (x,y) outside apart generic trapped
    have restricted := ObtuseExteriorCertificate.first_endpoint_restriction
      ms 0 1 2 3 p q H K x y pNeg qPos obtuse yPos under geo.heights west east index_values
      geo.left geo.right geo.near geo.far apex apart outside ordinary one_ne_zero event
    have atRight := restricted.resolve_left (by decide : (1:Fin 4)≠2)
    obtain ⟨ratioLo,ratioHi,fromAbove,arrival,previous,_,z,j,s,_,_,_,flat,_,projected,_⟩ :=
      exact_lower_tip_branches ms 0 1 2 3 p q H K x y pNeg qPos obtuse yPos under
        geo.heights west east index_values geo.left geo.right geo.near geo.far apex apart outside
        generic trapped moving event atRight.2.1 atRight.2.2
    have beforeFlat : before=2 ∨ before=3 := by
      rcases previous with empty | ⟨w,j,shape,kind⟩
      · simp [empty] at last
      · rw [shape] at last
        have same : j=before := by simpa using last
        exact same ▸ kind
    obtain ⟨past,shape⟩ := List.getLast?_eq_some_iff.mp last
    have path := event.path.follows
    rw [shape] at path
    obtain ⟨r,v,_,prior,eq⟩ := MirrorSlopePaths.split_last path
    have beforeOn : a.origin∈(ms before).reflectingSegment := by
      rw [eq]
      exact prior.1.2.1
    have atLevel : a.origin.2+t*a.direction.2=L := atRight.2.1
    have down : a.direction.2<0 := by
      by_contra! up
      linarith only [atLevel,fromAbove,mul_nonneg event.positive.le up]
    let b := afterHit a (ms 1) t
    have bHeight : b.origin.2=L := atRight.2.1
    have support : b.origin.1=q*b.origin.2+0 := by
      rcases event.endpoint with atStart | atEnd
      · change b.origin=(ms 1).startPoint at atStart
        rw [atStart]
        exact geo.right.1
      · change b.origin=(ms 1).endPoint at atEnd
        rw [atEnd]
        exact geo.right.2
    have bRay : b=⟨(q*L,L),reflected (ms 1) a.direction⟩ := by
      have position : b.origin=(q*L,L) := Prod.ext (by rw [support,bHeight,add_zero]) bHeight
      show (⟨b.origin,reflected (ms 1) a.direction⟩ : Ray)=_
      rw [position]
    refine ⟨before,a,beforeFlat,beforeOn,down,ratioLo,ratioHi,arrival,?_⟩
    rw [←bRay]
    rcases index_values j with rfl | rfl | rfl | rfl
    · exact (flat.elim (horizontal_cannot_be_tilt geo.left) (horizontal_cannot_be_tilt geo.left)).elim
    · exact (flat.elim (horizontal_cannot_be_tilt geo.right) (horizontal_cannot_be_tilt geo.right)).elim
    · exact .inl (projected H geo.near)
    · exact .inr (projected K geo.far)


#print axioms rebound_contact_iff
#print axioms far_rebound_is_clear
#print axioms rebound_projection_mono
#print axioms near_rebound_shadows_miss
#print axioms no_paired_tails_at_either_near_tip
#print axioms trapped_needs_right_tip_projection

end OMA.S_mo_286155.ObtuseFarReboundShadows
