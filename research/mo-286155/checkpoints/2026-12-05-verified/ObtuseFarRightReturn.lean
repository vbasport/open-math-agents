import ObtuseRightApproachNeighborhood

namespace OMA.S_mo_286155.ObtuseFarGapReturn

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg MirrorClearPath MirrorEndpointPerturbation AdaptiveApex
open ObtuseDirectTipAim ObtuseApexEscapeFan ObtuseNearApexEscape ReflectingCornerEscapeFan
open MirrorWordUnfold

/-- If a descending ray misses the upper right tilt, the only possible
later contact is on the left tilt below the apex. A left reflection
that outruns the right support then forces escape. -/
theorem right_contact_on_far_descent_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y h u : ℝ} {word : List (Fin 4)} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) (axis : h≠0)
    (path : ClearPrefix ms ⟨(x,y),(h,u)⟩ word r)
    (atFar : r.origin.2=K) (originPos : 0<r.origin.1)
    (east : 0<r.direction.1) (down : r.direction.2<0)
    (nearBeyond : q*H<r.origin.1+(K-H)*(r.direction.1/(-r.direction.2)))
    (outward : let v := reflected (ms 0) r.direction; q*|v.2|<v.1) :
    ∃ t, ClosedFirst ms r 1 t ∧ H<(advance r.origin r.direction t).2 := by
  let T := (K-H)/(-r.direction.2)
  have pos : 0<T := div_pos (sub_pos.mpr geo.heights) (neg_pos.mpr down)
  have atNear : (advance r.origin r.direction T).2=H := by
    change r.origin.2+T*r.direction.2=H
    have eq : T*(-r.direction.2)=K-H := div_mul_cancel₀ _ (neg_pos.mpr down).ne'
    linarith only [eq,atFar]
  have horizontal : (advance r.origin r.direction T).1=
      r.origin.1+(K-H)*(r.direction.1/(-r.direction.2)) := by
    dsimp [advance,T]
    ring
  have beyond : 0<sideValue q (advance r.origin r.direction T) := by
    unfold sideValue
    rw [atNear,horizontal]
    exact sub_pos.mpr nearBeyond
  have rightRate : 0<sideValue q r.direction :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg qPos down).trans east)
  have atLeft (s : ℝ) (hit : ClosedContact r (ms 0) s) :
      0<(advance r.origin r.direction s).1 ∧ (advance r.origin r.direction s).2<0 := by
    have eastPoint : 0<(advance r.origin r.direction s).1 :=
      add_pos originPos (mul_pos hit.1 east)
    have side := side_at_closed_point geo.left hit.2.1
    refine ⟨eastPoint,?_⟩
    by_contra! positive
    change (advance r.origin r.direction s).1-(-k)*(advance r.origin r.direction s).2=0 at side
    linarith only [eastPoint,side,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr kPos.le) positive]
  have hPos := yPos.trans below
  have nearBound := ObtuseApexDeparture.near_right_extent_of_no_fan geo kPos qPos wide
    yPos below left right disjoint noFan
  have clearNear (s : ℝ) : ¬ClosedContact r (ms 2) s := by
    intro hit
    have level := level_at_closed_point geo.near hit.2.1
    have time : s=T := by
      change r.origin.2+s*r.direction.2=H at level
      change r.origin.2+T*r.direction.2=H at atNear
      exact mul_right_cancel₀ down.ne (by linarith only [level,atNear])
    subst s
    have shape : advance r.origin r.direction T=
        (r.origin.1+(K-H)*(r.direction.1/(-r.direction.2)),H) := Prod.ext horizontal atNear
    exact (nearBound.trans nearBeyond).not_ge
      ((ObtuseCornerReduction.horizontal_closed geo.near _).mp (shape ▸ hit.2.1)).2
  have clearFar (s : ℝ) : ¬ClosedContact r (ms 3) s := by
    intro hit
    have level := level_at_closed_point geo.far hit.2.1
    change r.origin.2+s*r.direction.2=K at level
    linarith only [level,atFar,mul_neg_of_pos_of_neg hit.1 down]
  have outside := source_outside_layout geo left right below
  have existsRight : ∃ t, ClosedContact r (ms 1) t := by
    by_contra! missing
    have clear : ∀ j, j≠0 → ∀ s, ¬ClosedContact r (ms j) s := by
      intro j other s
      rcases index_values j with rfl | rfl | rfl | rfl
      · exact fun _ => other rfl
      · exact missing s
      · exact clearNear s
      · exact clearFar s
    obtain ⟨s,first,interior⟩ := forced_next_interior axis outside disjoint path noFan clear
    obtain ⟨eastPoint,negative⟩ := atLeft s first.1
    have onLine := side_at_closed_point geo.left first.1.2.1
    let b := afterHit r (ms 0) s
    let w := reflected (ms 0) r.direction
    have vxPos : 0<w.1 := (mul_nonneg qPos.le (abs_nonneg _)).trans_lt outward
    have out : 0≤sideValue q b.origin := by
      change 0≤(advance r.origin r.direction s).1-q*(advance r.origin r.direction s).2
      exact sub_nonneg.mpr ((mul_neg_of_pos_of_neg qPos negative).le.trans eastPoint.le)
    have state : ReflectingApexDrift.State (-k) q H K w.1 (w.1/q) b :=
      ⟨eastPoint.le,onLine.ge,out,Or.inr (Or.inr ⟨onLine,negative.le⟩),le_rfl,by
        change |w.2|≤w.1/q
        exact (le_div_iff₀ qPos).mpr (by simpa only [mul_comm] using outward.le)⟩
    have dominance : q*(w.1/q)≤w.1 := by rw [mul_comm,div_mul_cancel₀ _ qPos.ne']
    exact ObtuseApexDeparture.exterior_prefix_impossible geo kPos qPos hPos vxPos
      (div_pos vxPos qPos) dominance nearBound outside disjoint noFan axis
      (extend_at_interior_contact path first interior) state (negative.trans hPos).ne
  obtain ⟨t,contact⟩ := existsRight
  have onRight := side_at_closed_point geo.right contact.2.1
  rw [sideValue_advance] at onRight beyond
  have early : t<T := by
    by_contra! late
    linarith only [onRight,beyond,mul_le_mul_of_nonneg_right late rightRate.le]
  have high : H<(advance r.origin r.direction t).2 := by
    rw [←atNear]
    change r.origin.2+T*r.direction.2<r.origin.2+t*r.direction.2
    linarith only [mul_lt_mul_of_neg_right early down]
  refine ⟨t,⟨contact,?_⟩,high⟩
  intro j s earlier hit
  rcases index_values j with rfl | rfl | rfl | rfl
  · have earlierHeight : (advance r.origin r.direction t).2<(advance r.origin r.direction s).2 := by
      change r.origin.2+t*r.direction.2<r.origin.2+s*r.direction.2
      exact add_lt_add_right (mul_lt_mul_of_neg_right earlier down) _
    exact ((hPos.trans high).trans earlierHeight).not_ge (atLeft s hit).2.le
  · exact earlier.ne (closed_contact_time_unique hit contact)
  · exact clearNear s hit
  · exact clearFar s hit

#print axioms right_contact_on_far_descent_of_no_fan


private noncomputable def crossingMargin (P velocity : Point) (X Y : ℝ) : ℝ :=
  (P.2-Y)*velocity.1+(X-P.1)*velocity.2

private theorem crossing_margin_of_far_level {P v : Point} {K X Y S : ℝ} {r : Ray}
    (org : r.origin=advance P v S) (atFar : r.origin.2=K)
    (down : v.2<0) :
    (r.origin.1+(K-Y)*(v.1/(-v.2))-X)*(-v.2)=crossingMargin P v X Y := by
  have time : P.2+S*v.2=K := by rw [org] at atFar; exact atFar
  rw [org,←time]
  change (P.1+S*v.1+(P.2+S*v.2-Y)*(v.1/(-v.2))-X)*(-v.2)=_
  calc
    _ = (P.1+S*v.1-X)*(-v.2)+(P.2+S*v.2-Y)*((v.1/(-v.2))*(-v.2)) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (neg_pos.mpr down).ne']; unfold crossingMargin; ring

private theorem reflected_margin_near (F : MirrorFrame.Frame) (m : Mirror) {h u C : ℝ}
    (positive : 0<(reflected m (F.unvector (h,u))).1+C*(reflected m (F.unvector (h,u))).2) :
    HoldsNear u (fun v => 0<(reflected m (F.unvector (h,v))).1+
      C*(reflected m (F.unvector (h,v))).2) := by
  let M := mirrorLinear m
  let B := M.a+C*M.b
  let D := -(M.sign*M.b)+C*M.sign*M.a
  have form (v : ℝ) : (reflected m (F.unvector (h,v))).1+C*(reflected m (F.unvector (h,v))).2 =
      0+B*(F.unvector (h,v)).1+D*(F.unvector (h,v)).2 := by
    rw [←mirror_apply]
    dsimp [M,B,D,Orthogonal.apply]
    ring
  rw [form] at positive
  simpa only [form] using linear_velocity_margin_near F positive

private theorem exterior_rate_iff {q : ℝ} (qPos : 0<q) (v : Point) :
    q*|v.2|<v.1 ↔ 0<v.1-q*v.2 ∧ 0<v.1+q*v.2 := by
  rw [←show |q*v.2|=q*|v.2| by rw [abs_mul,abs_of_pos qPos],abs_lt]
  constructor
  · intro h
    exact ⟨by linarith only [h.2],by linarith only [h.1]⟩
  · intro h
    exact ⟨by linarith only [h.2],by linarith only [h.1]⟩

set_option maxHeartbeats 1000000 in
/-- For a prefix ending at the far level, the right contact on the
subsequent descent is covered for an open interval of launch directions. -/
theorem interior_right_contact_on_far_descent_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y h u : ℝ} {word : List (Fin 4)} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) (axis : h≠0)
    (path : ClearPrefix ms ⟨(x,y),(h,u)⟩ (word++[3]) r)
    (originPos : 0<r.origin.1)
    (east : 0<r.direction.1) (down : r.direction.2<0)
    (nearBeyond : q*H<r.origin.1+(K-H)*(r.direction.1/(-r.direction.2)))
    (outward : let v := reflected (ms 0) r.direction; q*|v.2|<v.1) :
    ∃ t, ClosedFirst ms r 1 t ∧ H<(advance r.origin r.direction t).2 ∧
      advance r.origin r.direction t∈(ms 1).reflectingSegment ∧
      ClearPrefix ms ⟨(x,y),(h,u)⟩ (word++[3,1]) (afterHit r (ms 1) t) := by
  let w := word++[3]
  let F := MirrorSlopeSigns.frame (w.map ms)
  obtain ⟨P,image⟩ := MirrorFrame.point_surj F (x,y)
  let D (v : ℝ) := F.unvector (h,v)
  have atFar := level_at_closed_point geo.far (MirrorSeparation.reflecting_closed (ends_at path.follows).1)
  obtain ⟨S,center⟩ := exists_checkpoint path.follows
  obtain ⟨vel,origin⟩ := checkpoint_coordinates image center
  change r.direction=D u at vel
  change r.origin=advance P (D u) S at origin
  have centerDown : (D u).2<0 := vel ▸ down
  have centerEast : 0<(D u).1 := vel ▸ east
  have signs := (exterior_rate_iff qPos _).mp outward
  rw [vel] at signs
  have eastMargin : 0<crossingMargin P (D u) 0 K := by
    rw [←crossing_margin_of_far_level origin atFar centerDown]
    simpa using mul_pos originPos (neg_pos.mpr centerDown)
  have outsideMargin : 0<crossingMargin P (D u) (q*H) H := by
    rw [←crossing_margin_of_far_level origin atFar centerDown,←vel]
    exact mul_pos (sub_pos.mpr nearBeyond) (neg_pos.mpr down)
  have eastNear := linear_velocity_margin_near F (h := h) (u := u) (A := 0) (B := 1) (C := 0)
    (by simpa [D] using centerEast)
  have downNear := linear_velocity_margin_near F (h := h) (u := u) (A := 0) (B := 0) (C := -1)
    (by simpa [D] using neg_pos.mpr centerDown)
  have originNear := linear_velocity_margin_near F (h := h) (u := u) (A := 0) (B := P.2-K) (C := -P.1)
    (by simpa [crossingMargin,D] using eastMargin)
  have besideNear := linear_velocity_margin_near F (h := h) (u := u) (A := 0) (B := P.2-H) (C := q*H-P.1)
    (by simpa [crossingMargin,D] using outsideMargin)
  have leftTurnLower := reflected_margin_near F (ms 0) (h := h) (u := u) (C := -q)
    (by simpa [D,sub_eq_add_neg] using signs.1)
  have leftTurnUpper := reflected_margin_near F (ms 0) (h := h) (u := u) (C := q)
    (by simpa [D] using signs.2)
  have outside := source_outside_layout geo left right below
  have closePaths := MirrorEscapeStability.closed_clear_prefix_near outside disjoint path
  have covered : HoldsNear u (fun v => ∃ (b : Ray) (T t : ℝ),
      Checkpoint ms w (x,y) h v b T ∧ ClosedContact b (ms 1) t) := by
    apply (closePaths.and (eastNear.and (downNear.and
      (originNear.and (besideNear.and (leftTurnLower.and leftTurnUpper)))))).imp
    rintro v ⟨⟨b,bPath⟩,east',down',origin',beside',turnLower,turnUpper⟩
    obtain ⟨T,state⟩ := exists_checkpoint bPath.follows
    obtain ⟨newVel,newOrigin⟩ := checkpoint_coordinates image state
    change b.direction=D v at newVel
    change b.origin=advance P (D v) T at newOrigin
    have level := level_at_closed_point geo.far (MirrorSeparation.reflecting_closed (ends_at bPath.follows).1)
    have descends : (D v).2<0 := by simpa [D] using neg_neg_of_pos down'
    have goesEast : 0<b.direction.1 := by simpa [newVel,D] using east'
    have coor (X Y : ℝ) := crossing_margin_of_far_level newOrigin level descends (X := X) (Y := Y)
    have fromEast : 0<b.origin.1 := by
      have bound : 0<crossingMargin P (D v) 0 K := by simpa [crossingMargin,D] using origin'
      rw [←coor] at bound
      have product : 0<b.origin.1*(-(D v).2) := by
        simpa only [sub_self,zero_mul,add_zero,sub_zero] using bound
      exact pos_of_mul_pos_left product (neg_pos.mpr descends).le
    have pastNear : q*H<b.origin.1+(K-H)*(b.direction.1/(-b.direction.2)) := by
      have bound : 0<crossingMargin P (D v) (q*H) H := by simpa [crossingMargin,D] using beside'
      rw [←coor,←newVel] at bound
      exact sub_pos.mp (pos_of_mul_pos_left bound (by rw [newVel]; exact (neg_pos.mpr descends).le))
    have reflectOut : let turn := reflected (ms 0) b.direction; q*|turn.2|<turn.1 := by
      apply (exterior_rate_iff qPos _).mpr
      exact ⟨by simpa [newVel,sub_eq_add_neg,D] using turnLower,by simpa [newVel,D] using turnUpper⟩
    obtain ⟨t,first,_⟩ := right_contact_on_far_descent_of_no_fan geo kPos qPos wide
      yPos below left right disjoint noFan axis bPath level fromEast goesEast
      (newVel.symm ▸ descends) pastNear reflectOut
    exact ⟨b,T,t,state,first.1⟩
  obtain ⟨t,first,high⟩ := right_contact_on_far_descent_of_no_fan geo kPos qPos wide
    yPos below left right disjoint noFan axis path atFar originPos east down nearBeyond outward
  have interior := MirrorForcedHorizontalLanding.contact_is_interior_of_near_contacts
    axis path first.1 covered
  exact ⟨t,first,high,interior,by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      extend_at_interior_contact path first interior⟩

#print axioms interior_right_contact_on_far_descent_of_no_fan

end OMA.S_mo_286155.ObtuseFarGapReturn
