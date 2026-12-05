import ObtuseRightTipAngleIntervals

namespace OMA.S_mo_286155.ObtuseTiltedReboundClearance

open AdaptiveApex RaySegmentTest MirrorSeparation MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg TrapezoidBase ObtuseWedgePhase MirrorDoubleTip ObtuseFarTargetSource
open ObtusePairedTipContinuations ObtusePairedTipSlopeCells
open ObtuseTrappedTipDensity ObtuseRightTipCandidates ObtuseRightTipAngleIntervals

/-- A closed range of candidate hit points, with equal endpoints
allowed when the hit point is fixed. -/
def InEndpointRange (a b z : Point) : Prop :=
  ∃ t : ℝ, 0≤t ∧ t≤1 ∧ z=blend a b t

theorem in_endpoint_range_of_closed {m : Mirror} {z : Point} (inside : z∈m.closedSegment) :
    InEndpointRange m.startPoint m.endPoint z := by
  obtain ⟨t,lo,hi,eq⟩ := inside
  refine ⟨t,lo,hi,eq.trans ?_⟩
  apply Prod.ext <;> dsimp [advance,Mirror.tangent,blend] <;> ring

private theorem strict_blend {w a b : ℝ} (lo : 0≤w) (hi : w≤1)
    (first : 0<a) (last : 0<b) : 0<(1-w)*a+w*b := by
  have low := mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr hi)
  have high := mul_le_mul_of_nonneg_left (min_le_right a b) lo
  linarith only [low,high,lt_min first last]

private theorem orient_first_blend (o a b z : Point) (w sign : ℝ) :
    sign*orient o (blend a b w) z=(1-w)*(sign*orient o a z)+w*(sign*orient o b z) := by
  dsimp [orient,blend]
  ring

private theorem orient_last_blend (o a b z : Point) (w sign : ℝ) :
    sign*orient o z (blend a b w)=(1-w)*(sign*orient o z a)+w*(sign*orient o z b) := by
  dsimp [orient,blend]
  ring

/-- All four endpoint pairs have a common nonzero orientation from
the virtual source. This excludes every pair of interior points. -/
def EndpointReboundSeparation (virtual low high : Point) (target : Mirror) : Prop :=
  ∃ sign : ℝ,
    0<sign*orient virtual low target.startPoint ∧ 0<sign*orient virtual low target.endPoint ∧
    0<sign*orient virtual high target.startPoint ∧ 0<sign*orient virtual high target.endPoint

theorem orientation_of_endpoint_rebound_separation {virtual low high b z : Point} {target : Mirror}
    (separate : EndpointReboundSeparation virtual low high target)
    (onRange : InEndpointRange low high b) (onTarget : z∈target.closedSegment) :
    orient virtual b z≠0 := by
  obtain ⟨sign,as₀,as₁,bs₀,bs₁⟩ := separate
  obtain ⟨a,lo,hi,rfl⟩ := onRange
  obtain ⟨c,cLo,cHi,rfl⟩ := in_endpoint_range_of_closed onTarget
  have start : 0<sign*orient virtual low (blend target.startPoint target.endPoint c) := by
    rw [orient_last_blend]
    exact strict_blend cLo cHi as₀ as₁
  have finish : 0<sign*orient virtual high (blend target.startPoint target.endPoint c) := by
    rw [orient_last_blend]
    exact strict_blend cLo cHi bs₀ bs₁
  have positive : 0<sign*orient virtual (blend low high a) (blend target.startPoint target.endPoint c) := by
    rw [orient_first_blend]
    exact strict_blend lo hi start finish
  intro aligned
  rw [aligned,mul_zero] at positive
  exact (lt_irrefl 0) positive

/-- After a transverse reflection, every positive-time point remains
on the source side of the reflecting support. -/
theorem rebound_same_side {r : Ray} {m : Mirror} {t s : ℝ}
    (hit : ClosedContact r m t) (later : 0<s) :
    0<m.signedSide r.origin *
      m.signedSide (advance (afterHit r m t).origin (afterHit r m t).direction s) := by
  have support := on_support hit.2.1
  have arrival : m.signedSide r.origin= -(t*m.sideRate r.direction) := by
    rw [Mirror.signedSide_advance] at support
    linarith only [support]
  have reflection : m.sideRate (reflected m r.direction)= -m.sideRate r.direction := by
    dsimp [Mirror.sideRate,reflected]
    ring
  change 0<m.signedSide r.origin *
    m.signedSide (advance (advance r.origin r.direction t) (reflected m r.direction) s)
  rw [arrival,Mirror.signedSide_advance,support,reflection,zero_add]
  have product : (-(t*m.sideRate r.direction))*(s*(-m.sideRate r.direction)) =
      (t*s)*(m.sideRate r.direction*m.sideRate r.direction) := by ring
  rw [product]
  exact mul_pos (mul_pos hit.1 later) (mul_self_pos.mpr hit.2.2)

/-- Points beyond a reflection are collinear with the incident point
reflected across the supporting line and the point of contact. -/
theorem rebound_is_collinear {r : Ray} {m : Mirror} {t : ℝ}
    (hit : ClosedContact r m t) (s : ℝ) :
    orient (ObtuseTwoGlue.image m r.origin) (afterHit r m t).origin
      (advance (afterHit r m t).origin (afterHit r m t).direction s)=0 := by
  have unfolded := ObtuseTwoGlue.image_fixes_closed m _ hit.2.1
  rw [ObtuseTwoGlue.image_advance] at unfolded
  change orient (ObtuseTwoGlue.image m r.origin) (advance r.origin r.direction t)
    (advance (advance r.origin r.direction t) (reflected m r.direction) s)=0
  rw [←unfolded]
  dsimp [orient,advance]
  ring

/-- A second mirror is excluded either by endpoint orientation or
because it lies across the reflecting support from the launch. -/
def ReboundReceiverExcluded (first target : Mirror) (launch low high : Point) : Prop :=
  EndpointReboundSeparation (ObtuseTwoGlue.image first launch) low high target ∨
    (first.signedSide launch*first.signedSide target.startPoint≤0 ∧
     first.signedSide launch*first.signedSide target.endPoint≤0)

theorem no_rebound_contact_of_receiver_excluded {r : Ray} {first target : Mirror}
    {t s : ℝ} {low high : Point}
    (hit : ClosedContact r first t)
    (inRange : InEndpointRange low high (afterHit r first t).origin)
    (excluded : ReboundReceiverExcluded first target r.origin low high) :
    ¬ClosedContact (afterHit r first t) target s := by
  intro next
  rcases excluded with separated | ⟨start,stop⟩
  · exact (orientation_of_endpoint_rebound_separation separated inRange next.2.1)
      (rebound_is_collinear hit s)
  · have positive := rebound_same_side hit next.1
    obtain ⟨w,lo,hi,eq⟩ := in_endpoint_range_of_closed next.2.1
    have value : first.signedSide r.origin*first.signedSide (blend target.startPoint target.endPoint w)=
        (1-w)*(first.signedSide r.origin*first.signedSide target.startPoint)+
          w*(first.signedSide r.origin*first.signedSide target.endPoint) := by
      dsimp [Mirror.signedSide,blend]
      ring
    rw [eq,value] at positive
    exact positive.not_ge (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) start)
      (mul_nonpos_of_nonneg_of_nonpos lo stop))

def OnVerticalSide (up : Bool) (H : ℝ) (z : Point) : Prop := if up then H<z.2 else z.2<H

def MirrorReachesSide (up : Bool) (H : ℝ) (m : Mirror) : Prop :=
  if up then H<max m.startPoint.2 m.endPoint.2 else min m.startPoint.2 m.endPoint.2<H

/-- A ray from the tip heading to the selected side of its horizontal
line has a clear flight after any first contact. The tested endpoint
range only needs to cover the portion of each mirror on that side. -/
def ClearTipReboundsOnSide {n : ℕ} (ms : Fin n → Mirror) (e : Point) (H : ℝ) (up : Bool) : Prop :=
  ∀ i, MirrorReachesSide up H (ms i) → ∃ low high : Point,
    (∀ z∈(ms i).closedSegment, OnVerticalSide up H z → InEndpointRange low high z) ∧
    ∀ j, j≠i → ReboundReceiverExcluded (ms i) (ms j) e low high

/-- The points of an inclined segment between two given heights
lie in the endpoint range at those heights. -/
theorem inclined_height_endpoint_range {m : Mirror} {p lo hi : ℝ} {z : Point}
    (line : side m p 0) (onMirror : z∈m.closedSegment) (bottom : lo≤z.2) (top : z.2≤hi) :
    InEndpointRange (p*lo,lo) (p*hi,hi) z := by
  have onLine : z.1=p*z.2 := sub_eq_zero.mp (ObtuseDirectTipAim.side_at_closed_point line onMirror)
  rcases (bottom.trans top).lt_or_eq with strict | same
  · let t := (z.2-lo)/(hi-lo)
    have delta := sub_pos.mpr strict
    have clock : t*(hi-lo)=z.2-lo := div_mul_cancel₀ _ delta.ne'
    refine ⟨t,div_nonneg (sub_nonneg.mpr bottom) delta.le,
      (div_le_iff₀ delta).mpr (by linarith only [top]),?_⟩
    apply Prod.ext
    · rw [onLine]
      dsimp [blend]
      calc
        p*z.2=p*(lo+t*(hi-lo)) := by rw [clock]; ring
        _ = _ := by ring
    · dsimp [blend]
      rw [show z.2=lo+t*(hi-lo) by rw [clock]; ring]
      ring
  · have height : z.2=lo := le_antisymm (same.symm ▸ top) bottom
    refine ⟨0,le_rfl,zero_le_one,?_⟩
    apply Prod.ext
    · rw [onLine,height]
      simp [blend]
    · rw [height]
      simp [blend]

theorem no_second_hit_on_certified_side {n : ℕ} {ms : Fin n → Mirror} {e : Point} {H u : ℝ}
    (height : e.2=H) (up : Bool) (certified : ClearTipReboundsOnSide ms e H up) (i : Fin n) :
    ¬HasClosedPrefixAfter ms 1 i ⟨e,(u,verticalSign up)⟩ := by
  rintro ⟨word,_,length,walk⟩
  cases walk with
  | @hit _ t _ _ _ first tail =>
    let z := advance e (u,verticalSign up) t
    have side : OnVerticalSide up H z := by
      have positive := first.1.1
      cases up
      · change e.2+t*(-1)<H
        linarith only [height,positive]
      · change H<e.2+t*1
        linarith only [height,positive]
    have reachable : MirrorReachesSide up H (ms i) := by
      have bounds := closed_point_height_bounds first.1.2.1
      cases up
      · exact bounds.1.trans_lt side
      · exact side.trans_le bounds.2
    obtain ⟨low,high,range,excluded⟩ := certified i reachable
    have fits := range z first.1.2.1 side
    cases word with
    | nil => simp at length
    | cons j rest =>
      cases tail with
      | hit next _ =>
        by_cases same : j=i
        · subst j
          exact ObtuseProjectionTrimming.no_contact_from_own_segment first.1.2.1 next.1
        · exact no_rebound_contact_of_receiver_excluded first.1 fits (excluded j same) next.1

/-- At an exact horizontal tip, one outgoing ray heads to each
vertical side. A clearance certificate on either side rules out
an arrival whose two outgoing paths both continue. -/
theorem horizontal_tip_excluded_by_rebound_clearance {n : ℕ} {ms : Fin n → Mirror}
    {before i after pass : Fin n} {e : Point} {H : ℝ} (flat : base (ms i) H)
    (height : e.2=H) (up : Bool) (certified : ClearTipReboundsOnSide ms e H up) :
    ¬PairedTipTails ms 1 before i after pass e := by
  intro tails
  obtain ⟨d,u,rfl | rfl,flights⟩ := paired_horizontal_tip_has_deeper_flights flat tails
  · cases up
    · exact no_second_hit_on_certified_side height false certified after flights.2.1
    · exact no_second_hit_on_certified_side height true certified pass flights.2.2
  · cases up
    · exact no_second_hit_on_certified_side height false certified pass flights.2.2
    · exact no_second_hit_on_certified_side height true certified after (by simpa [verticalSign] using flights.2.1)

/-- Replacing the finite left segment along its supporting line
leaves the three projected right-tip constraints unchanged. -/
theorem right_tip_routes_unchanged_on_left_support {ms updated : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (newGeo : Layout updated p q H K)
    (unchanged : ∀ j, j≠0 → ms j=updated j) (viaLeft prior pass bounce : Bool) :
    rightTipRouteAngles ms p q H K viaLeft prior pass bounce=
      rightTipRouteAngles updated p q H K viaLeft prior pass bounce := by
  have reflect (v : Point) : reflected (ms 0) v=reflected (updated 0) v := by
    obtain ⟨X,Y⟩ := v
    rw [AcuteCapRates.reflection geo.left,AcuteCapRates.reflection newGeo.left]
  have image (z : Point) : ObtuseTwoGlue.image (ms 0) z=ObtuseTwoGlue.image (updated 0) z := by
    rw [ObtuseTipProjectionPair.image_eq_reflected_of_support geo.left,
      ObtuseTipProjectionPair.image_eq_reflected_of_support newGeo.left,reflect]
  have right := unchanged 1 (by decide : (1:Fin 4)≠0)
  have caps (b : Bool) : ms (capIndex b)=updated (capIndex b) := by
    apply unchanged
    cases b <;> decide
  have tip : rightTipPoint ms q=rightTipPoint updated q := by
    unfold rightTipPoint rightTipHeight
    rw [right]
  unfold rightTipRouteAngles rightTipReturnChart
  simp only [tip,caps,image,right,AffineDirection.turn,reflect]

/-- If one departure side at each lower tip has a rebound clearance
certificate and all right-tip route intervals are empty, escape follows. -/
theorem escape_of_tip_rebound_and_route_exclusions {ms : Fin 4 → Mirror}
    {p q H K x y : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (clearNear : ∀ tip : Bool, ∃ up : Bool,
      ClearTipReboundsOnSide ms (if tip then (ms 2).endPoint else (ms 2).startPoint) H up)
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
  · obtain ⟨pass,tails⟩ := first_tip_has_paired_tails apart outside generic trapped visit 1
    obtain ⟨up,certified⟩ := clearNear tip
    have height : (if tip then (ms 2).endPoint else (ms 2).startPoint).2=H := by
      cases tip
      · exact geo.near.1
      · exact geo.near.2
    exact horizontal_tip_excluded_by_rebound_clearance geo.near height up certified tails
  · obtain ⟨viaLeft,prior,pass,bounce,ρ,angle⟩ := right_tip_visit_needs_a_route_interval
      geo pNeg qPos obtuse yPos under west east apex outside apart generic trapped visit
    exact (empty viaLeft prior pass bounce).not_gt (angle.1.trans angle.2)

private theorem endpoint_start_closed (m : Mirror) : m.startPoint∈m.closedSegment :=
  ⟨0,le_rfl,zero_le_one,by simp [advance]⟩

private theorem endpoint_end_closed (m : Mirror) : m.endPoint∈m.closedSegment := by
  refine ⟨1,zero_le_one,le_rfl,?_⟩
  apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring

private theorem receiver_exclusion_of_subset {first smaller larger : Mirror}
    {e low high : Point} (inside : smaller.closedSegment⊆larger.closedSegment)
    (excluded : ReboundReceiverExcluded first larger e low high) :
    ReboundReceiverExcluded first smaller e low high := by
  rcases excluded with ⟨sign,a₀,a₁,b₀,b₁⟩ | ⟨start,stop⟩
  · let O := ObtuseTwoGlue.image first e
    have positive {a z : Point} (lo : 0<sign*orient O a larger.startPoint)
        (hi : 0<sign*orient O a larger.endPoint) (member : z∈larger.closedSegment) :
        0<sign*orient O a z := by
      obtain ⟨w,wLo,wHi,rfl⟩ := in_endpoint_range_of_closed member
      rw [orient_last_blend]
      exact strict_blend wLo wHi lo hi
    have s := inside (endpoint_start_closed smaller)
    have t := inside (endpoint_end_closed smaller)
    exact .inl ⟨sign,positive a₀ a₁ s,positive a₀ a₁ t,positive b₀ b₁ s,positive b₀ b₁ t⟩
  · have side {z : Point} (member : z∈larger.closedSegment) :
        first.signedSide e*first.signedSide z≤0 := by
      obtain ⟨w,lo,hi,rfl⟩ := in_endpoint_range_of_closed member
      have value : first.signedSide e*first.signedSide (blend larger.startPoint larger.endPoint w)=
          (1-w)*(first.signedSide e*first.signedSide larger.startPoint)+
            w*(first.signedSide e*first.signedSide larger.endPoint) := by
        dsimp [Mirror.signedSide,blend]
        ring
      rw [value]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) start)
        (mul_nonpos_of_nonneg_of_nonpos lo stop)
    exact .inr ⟨side (inside (endpoint_start_closed smaller)),side (inside (endpoint_end_closed smaller))⟩

private theorem side_reachable_of_subset {m outer : Mirror} {H : ℝ} {up : Bool}
    (inside : m.closedSegment⊆outer.closedSegment) (reachable : MirrorReachesSide up H m) :
    MirrorReachesSide up H outer := by
  have a := closed_point_height_bounds (inside (endpoint_start_closed m))
  have b := closed_point_height_bounds (inside (endpoint_end_closed m))
  cases up
  · exact (le_min a.1 b.1).trans_lt reachable
  · exact reachable.trans_le (max_le a.2 b.2)

private theorem same_tilt_receiver_exclusion {old new target : Mirror} {p : ℝ} {e low high : Point}
    (oldLine : side old p 0) (newLine : side new p 0)
    (excluded : ReboundReceiverExcluded old target e low high) :
    ReboundReceiverExcluded new target e low high := by
  have sideValueFactor (m : Mirror) (line : side m p 0) (z : Point) :
      m.signedSide z=m.tangent.2*(z.1-p*z.2) := by
    dsimp [Mirror.signedSide,Mirror.sideRate,Mirror.tangent]
    rw [line.1,line.2]
    ring
  have nonhorizontal (m : Mirror) (line : side m p 0) : m.tangent.2≠0 := by
    intro still
    have y : m.endPoint.2=m.startPoint.2 := sub_eq_zero.mp still
    apply m.nondegenerate
    exact Prod.ext (by rw [line.1,line.2,y]) y.symm
  have prodSide (m : Mirror) (line : side m p 0) (z : Point) :
      m.signedSide e*m.signedSide z≤0 ↔ (e.1-p*e.2)*(z.1-p*z.2)≤0 := by
    rw [sideValueFactor m line e,sideValueFactor m line z]
    have h : 0<m.tangent.2*m.tangent.2 := mul_self_pos.mpr (nonhorizontal m line)
    rw [show (m.tangent.2*(e.1-p*e.2))*(m.tangent.2*(z.1-p*z.2)) =
      (m.tangent.2*m.tangent.2)*((e.1-p*e.2)*(z.1-p*z.2)) by ring]
    exact ⟨fun bound => nonpos_of_mul_nonpos_right bound h,
      fun bound => mul_nonpos_of_nonneg_of_nonpos h.le bound⟩
  rcases excluded with orient | ⟨a,b⟩
  · have same : ObtuseTwoGlue.image new e=ObtuseTwoGlue.image old e := by
      rw [ObtuseTipProjectionPair.image_eq_reflected_of_support newLine,
        ObtuseTipProjectionPair.image_eq_reflected_of_support oldLine]
      obtain ⟨X,Y⟩ := e
      rw [AcuteCapRates.reflection newLine,AcuteCapRates.reflection oldLine]
    exact .inl (same.symm ▸ orient)
  · exact .inr ⟨(prodSide new newLine _).mpr ((prodSide old oldLine _).mp a),
      (prodSide new newLine _).mpr ((prodSide old oldLine _).mp b)⟩

/-- The certificate survives shortening the left tilted segment
along the same supporting line. -/
theorem rebound_clearance_of_left_trim {ms trimmed : Fin 4 → Mirror} {p q H K : ℝ} {e : Point}
    {up : Bool} (geo : Layout ms p q H K) (newGeo : Layout trimmed p q H K)
    (leftInside : (trimmed 0).closedSegment⊆(ms 0).closedSegment)
    (unchanged : ∀ j, j≠0 → trimmed j=ms j)
    (clear : ClearTipReboundsOnSide ms e H up) : ClearTipReboundsOnSide trimmed e H up := by
  have subset (j : Fin 4) : (trimmed j).closedSegment⊆(ms j).closedSegment := by
    by_cases left : j=0
    · subst j; exact leftInside
    · rw [unchanged j left]
  intro i reachable
  obtain ⟨low,high,range,excluded⟩ := clear i (side_reachable_of_subset (subset i) reachable)
  refine ⟨low,high,fun z onSmaller side => range z (subset i onSmaller) side,?_⟩
  intro j distinct
  have avoid := receiver_exclusion_of_subset (subset j) (excluded j distinct)
  by_cases left : i=0
  · subst i
    exact same_tilt_receiver_exclusion geo.left newGeo.left avoid
  · rw [unchanged i left]
    exact avoid

#print axioms orientation_of_endpoint_rebound_separation
#print axioms rebound_same_side
#print axioms rebound_is_collinear
#print axioms no_rebound_contact_of_receiver_excluded
#print axioms inclined_height_endpoint_range
#print axioms no_second_hit_on_certified_side
#print axioms horizontal_tip_excluded_by_rebound_clearance
#print axioms right_tip_routes_unchanged_on_left_support
#print axioms escape_of_tip_rebound_and_route_exclusions
#print axioms rebound_clearance_of_left_trim

end OMA.S_mo_286155.ObtuseTiltedReboundClearance
