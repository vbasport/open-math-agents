import MirrorForcedHorizontalLanding

namespace OMA.S_mo_286155.ObtuseApexDeparture

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg MirrorClearPath AdaptiveApex
open ObtuseDirectTipAim ObtuseApexEscapeFan ObtuseNearApexEscape ReflectingCornerEscapeFan

/-- The final ray after a left mirror hit at height c. At c=0 its
vertical velocity is −d and its inward rate at the left support is m. -/
def departure (k m d c : ℝ) : Ray := ⟨((-k)*c,c),(m+k*d-k*c,c-d)⟩

private theorem leaves_left {ms : Fin 4 → Mirror} {k q H K m d c : ℝ}
    (geo : Layout ms (-k) q H K) (inward : 0<m) (t : ℝ) :
    ¬ClosedContact (departure k m d c) (ms 0) t := by
  intro hit
  have on := side_at_closed_point geo.left hit.2.1
  rw [sideValue_advance] at on
  have rate : sideValue (-k) (departure k m d c).direction=m := by
    dsimp [departure,sideValue]
    ring
  rw [show sideValue (-k) (departure k m d c).origin=0 by simp [departure,sideValue],rate] at on
  linarith only [on,mul_pos hit.1 inward]

theorem near_right_extent_of_no_fan {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    max (ms 2).startPoint.1 (ms 2).endPoint.1<q*H := by
  have corner : (q*H,H)∈(ms 1).closedSegment := by
    by_contra missing
    exact noFan (near_corner_escape_fan geo (neg_lt_zero.mpr kPos) qPos yPos below left right missing)
  let X := x+(H-y)*(q*K-x)/(K-y)
  obtain ⟨_,_,projection⟩ := corners_of_no_fan geo (neg_lt_zero.mpr kPos) qPos yPos
    below (by linarith only [wide]) left right disjoint noFan
  have den : 0<K-y := sub_pos.mpr (below.trans geo.heights)
  have gap : q*H-X=(K-H)*(q*y-x)/(K-y) := by
    dsimp [X]
    field_simp [den.ne']
    ring
  have belowCorner : X<q*H := by
    linarith only [gap,div_pos (mul_pos (sub_pos.mpr geo.heights) (sub_pos.mpr right)) den]
  have covered := (ObtuseCornerReduction.horizontal_closed geo.near X).mp projection
  by_contra! reaches
  exact Set.disjoint_left.mp (disjoint 1 2 (by decide)) corner
    ((ObtuseCornerReduction.horizontal_closed geo.near _).mpr ⟨covered.1.trans belowCorner.le,reaches⟩)

private theorem below_clears {ms : Fin 4 → Mirror} {k q H K m d : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (HPos : 0<H)
    (inward : 0<m) (down : 0≤d)
    (tip : 0<min (ms 1).startPoint.2 (ms 1).endPoint.2) :
    ∃ η>0, ∀ c∈Set.Ioo (0:ℝ) η, ∀ i t, ¬ClosedContact (departure k m d c) (ms i) t := by
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  obtain ⟨R,nonnegR,box⟩ := UnboundedCell.closed_mirror_box ms (0,0)
  let horizon := 2*(R+k*H)/m
  have horizonPos : 0<horizon :=
    div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos nonnegR (mul_pos kPos HPos))) inward
  let verticalLimit := min H L/(1+horizon)
  have verticalLimitPos : 0<verticalLimit :=
    div_pos (lt_min HPos tip) (add_pos zero_lt_one horizonPos)
  let speedLimit := m/(2*k)
  have speedLimitPos : 0<speedLimit := div_pos inward (mul_pos (by norm_num) kPos)
  refine ⟨min H (min speedLimit verticalLimit),
    lt_min HPos (lt_min speedLimitPos verticalLimitPos),?_⟩
  intro c inRange i t hit
  obtain ⟨cH,cSpeed,cVertical⟩ : c<H ∧ c<speedLimit ∧ c<verticalLimit := by
    simpa only [lt_min_iff] using inRange.2
  let r := departure k m d c
  have fast : m/2<r.direction.1 := by
    have speedCheck := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) kPos)).mp cSpeed
    change m/2<m+k*d-k*c
    nlinarith only [speedCheck,mul_nonneg kPos.le down]
  have coordinate : (advance r.origin r.direction t).1≤R := by
    have absBound := (box i _ hit.2.1).1
    simp only [sub_zero] at absBound
    exact (le_abs_self _).trans absBound
  have time : t<horizon := by
    have speedCheck := mul_lt_mul_of_pos_left fast hit.1
    change (-k)*c+t*r.direction.1≤R at coordinate
    have upper := mul_lt_mul_of_pos_left cH kPos
    exact (lt_div_iff₀ inward).mpr (by nlinarith only [speedCheck,coordinate,upper])
  have height : (advance r.origin r.direction t).2<min H L := by
    change c+t*(c-d)<min H L
    have upper := (lt_div_iff₀ (add_pos zero_lt_one horizonPos)).mp cVertical
    have timeCheck := mul_lt_mul_of_pos_right time inRange.1
    nlinarith only [upper,timeCheck,mul_nonneg hit.1.le down]
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact leaves_left geo inward t hit
  · exact (height.trans_le (min_le_right _ _)).not_ge (height_range hit.2.1).1
  · exact (height.trans_le (min_le_left _ _)).ne (level_at_closed_point geo.near hit.2.1)
  · exact ((height.trans_le (min_le_left H L)).trans geo.heights).ne
      (level_at_closed_point geo.far hit.2.1)

/-- Beyond the right support the near mirror is clear. The ray can
only alternate between the far cap and the left line below the apex.
Under the no-fan assumption each such contact has to be interior. -/
theorem exterior_prefix_impossible
    {ms : Fin 4 → Mirror} {k q H K A B : ℝ} {o : Point} {h v : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (HPos : 0<H)
    (aPos : 0<A) (bPos : 0<B) (dominance : q*B≤A)
    (nearBound : max (ms 2).startPoint.1 (ms 2).endPoint.1<q*H)
    (outside : ∀ i, o∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms o) (axis : h≠0)
    {word : List (Fin 4)} {r : Ray}
    (path : ClearPrefix ms ⟨o,(h,v)⟩ word r)
    (state : ReflectingApexDrift.State (-k) q H K A B r)
    (notNear : r.origin.2≠H) : False := by
  let gap := min H (K-H)
  let step := (gap/B)*A
  have stepPos : 0<step :=
    mul_pos (div_pos (lt_min HPos (sub_pos.mpr geo.heights)) bPos) aPos
  obtain ⟨R,_,box⟩ := UnboundedCell.closed_mirror_box ms (0,0)
  have finish (N : ℕ) {word : List (Fin 4)} {r : Ray}
      (state : ReflectingApexDrift.State (-k) q H K A B r) (notNear : r.origin.2≠H)
      (path : ClearPrefix ms ⟨o,(h,v)⟩ word r)
      (budget : R<r.origin.1+(N:ℝ)*step) : False := by
    induction N generalizing word r with
    | zero =>
      obtain ⟨i,t,hit⟩ := contact_after_interior_prefix_of_no_fan axis outside disjoint path noFan
      have bound := (le_abs_self _).trans ((box i _ hit.2.1).1)
      change r.origin.1+t*r.direction.1-0≤R at bound
      simp only [Nat.cast_zero,zero_mul,add_zero] at budget
      linarith only [bound,budget,mul_pos hit.1 (aPos.trans_le state.horizontal)]
    | succ N ih =>
      have rightRate : 0≤sideValue q r.direction := by
        have upper := mul_le_mul_of_nonneg_left (abs_le.mp state.vertical).2 qPos.le
        exact sub_nonneg.mpr ((upper.trans dominance).trans state.horizontal)
      have rightClear (t : ℝ) : ¬ClosedContact r (ms 1) t := by
        intro hit
        have candidate := ((ObtuseRightExtentCertificate.contact_iff geo.right rfl rfl).mp hit).1
        have positive : 0<sideValue q r.direction :=
          lt_of_le_of_ne rightRate candidate.2.2.symm
        have on := candidate.2.1
        rw [sideValue_advance] at on
        linarith only [on,state.outsideRight,mul_pos hit.1 positive]
      have nearClear (t : ℝ) : ¬ClosedContact r (ms 2) t := by
        intro hit
        let z := advance r.origin r.direction t
        have level : z.2=H := level_at_closed_point geo.near hit.2.1
        have shape : z=(z.1,H) := Prod.ext rfl level
        have bound := ((ObtuseCornerReduction.horizontal_closed geo.near z.1).mp
          (shape ▸ hit.2.1)).2.trans_lt nearBound
        have outsideZ : 0≤sideValue q z := by
          dsimp only [z]
          rw [sideValue_advance]
          exact add_nonneg state.outsideRight (mul_nonneg hit.1.le rightRate)
        change 0≤z.1-q*z.2 at outsideZ
        rw [level] at outsideZ
        linarith only [outsideZ,bound]
      obtain ⟨i,t,hit⟩ := contact_after_interior_prefix_of_no_fan axis outside disjoint path noFan
      have only : ∀ j, j≠i → ∀ s, ¬ClosedContact r (ms j) s := by
        have cases' : (∀ s, ¬ClosedContact r (ms 3) s) ∨ (∀ s, ¬ClosedContact r (ms 0) s) := by
          rcases state.located with near | far | ⟨onLeft,_⟩
          · exact (notNear near).elim
          · refine Or.inl (fun s contact => ?_)
            have hitLevel := level_at_closed_point geo.far contact.2.1
            change r.origin.2+s*r.direction.2=K at hitLevel
            have vz : r.direction.2=0 :=
              (mul_eq_zero.mp (by linarith only [far,hitLevel] : s*r.direction.2=0)).resolve_left contact.1.ne'
            exact ((ObtuseFarClip.horizontal_rate geo.far _).mp (sub_ne_zero.mp contact.2.2)) vz
          · refine Or.inr (fun s contact => ?_)
            have candidate := ((ObtuseRightExtentCertificate.contact_iff geo.left rfl rfl).mp contact).1
            have on := candidate.2.1
            rw [sideValue_advance,onLeft,zero_add] at on
            exact (mul_ne_zero contact.1.ne' candidate.2.2) on
        intro j other s contact
        rcases index_values j with rfl | rfl | rfl | rfl
        · rcases index_values i with rfl | rfl | rfl | rfl
          · exact other rfl
          · exact rightClear t hit
          · exact nearClear t hit
          · exact cases'.elim (fun no => no t hit) (fun no => no s contact)
        · exact rightClear s contact
        · exact nearClear s contact
        · rcases index_values i with rfl | rfl | rfl | rfl
          · exact cases'.elim (fun no => no s contact) (fun no => no t hit)
          · exact rightClear t hit
          · exact nearClear t hit
          · exact other rfl
      have first : ClosedFirst ms r i t := by
        refine ⟨hit,?_⟩
        intro j s earlier contact
        by_cases same : j=i
        · subst j
          exact earlier.ne (closed_contact_time_unique contact hit)
        · exact only j same s contact
      have interior := MirrorForcedHorizontalLanding.isolated_contact_is_interior
        axis outside disjoint path only hit noFan
      have pathNext := extend_at_interior_contact path first interior
      obtain ⟨next,progress⟩ := ReflectingApexDrift.state_after geo (neg_lt_zero.mpr kPos)
        qPos HPos aPos bPos dominance state hit
      have nextNotNear : (afterHit r (ms i) t).origin.2≠H := by
        intro atH
        rcases index_values i with rfl | rfl | rfl | rfl
        · have side := side_at_closed_point geo.left hit.2.1
          change sideValue (-k) (afterHit r (ms 0) t).origin=0 at side
          unfold sideValue at side
          rw [atH] at side
          linarith only [side,next.nonnegativeX,mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) HPos]
        · exact rightClear t hit
        · exact nearClear t hit
        · exact geo.heights.ne (atH.symm.trans (level_at_closed_point geo.far hit.2.1))
      apply ih next nextNotNear pathNext
      rw [Nat.cast_succ] at budget
      change r.origin.1+step≤(afterHit r (ms i) t).origin.1 at progress
      linarith only [budget,progress]
  obtain ⟨N,large⟩ := exists_nat_gt ((R-r.origin.1)/step)
  have required := (div_lt_iff₀ stepPos).mp large
  exact finish N state notNear path (by linarith only [required])

theorem exterior_after_far {ms : Fin 4 → Mirror} {k q H K : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (HPos : 0<H)
    {r : Ray} {t : ℝ} (far : ClosedContact r (ms 3) t)
    (outside : 0<sideValue q (advance r.origin r.direction t)) (up : 0<r.direction.2) :
    ReflectingApexDrift.State (-k) q H K r.direction.1 r.direction.2 (afterHit r (ms 3) t) := by
  let z := advance r.origin r.direction t
  have atK : z.2=K := level_at_closed_point geo.far far.2.1
  have KPos := HPos.trans geo.heights
  have xPos : 0<z.1 := by
    change 0<z.1-q*z.2 at outside
    rw [atK] at outside
    linarith only [outside,mul_pos qPos KPos]
  have leftStart : 0≤sideValue (-k) z := by
    dsimp only [sideValue]
    rw [atK]
    nlinarith only [xPos,mul_pos kPos KPos]
  have velocity : (afterHit r (ms 3) t).direction=(r.direction.1,-r.direction.2) := by
    change reflected (ms 3) r.direction=(r.direction.1,-r.direction.2)
    simpa only [Prod.eta] using reflected_base geo.far r.direction.1 r.direction.2
  refine ⟨xPos.le,leftStart,outside.le,Or.inr (Or.inl atK),?_,?_⟩
  · rw [velocity]
  · rw [velocity,show |-(r.direction.2)|=r.direction.2 by rw [abs_neg,abs_of_pos up]]

/-- The final aim escapes if it is downward or if its horizontal
speed outpaces the tilted supports. The latter route may have a final
interior reflection from the far mirror. -/
theorem no_fan_departure_contradiction_of_right_speed {ms : Fin 4 → Mirror} {k q H K x y m d : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) (inward : 0<m)
    (condition : 0≤d ∨ q*|d|<m+k*d) :
    ∃ η>0, ∀ c∈Set.Ioo (0:ℝ) η, ∀ {h v : ℝ} {word : List (Fin 4)},
      h≠0 → ClearPrefix ms ⟨(x,y),(h,v)⟩ word (departure k m d c) → False := by
  have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
  have HPos := yPos.trans below
  have outside := source_outside_layout geo left right below
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  have tip : 0<L := right_tip_above_apex_of_no_fan geo (neg_lt_zero.mpr kPos) qPos yPos
    below left right apex (disjoint 0 1 (by decide)) noFan
  by_cases down : 0≤d
  · obtain ⟨η,pos,clears⟩ := below_clears geo kPos HPos inward down tip
    refine ⟨η,pos,?_⟩
    intro c inRange h v word axis path
    obtain ⟨i,t,hit⟩ := contact_after_interior_prefix_of_no_fan axis outside disjoint path noFan
    exact clears c inRange i t hit
  have dNeg : d<0 := lt_of_not_ge down
  have fast := condition.resolve_left down
  rw [abs_of_neg dNeg] at fast
  let gap := m+k*d+q*d
  have gapPos : 0<gap := by dsimp [gap]; nlinarith only [fast]
  let speedLimit := gap/(2*(q+k))
  have speedPos : 0<speedLimit := div_pos gapPos
    (mul_pos (by norm_num) (add_pos qPos kPos))
  let duration := 2*(k+q)/gap
  have durationPos : 0<duration := div_pos (mul_pos (by norm_num) (add_pos kPos qPos)) gapPos
  let factor := 1+duration*(1-d)
  have factorPos : 0<factor := add_pos zero_lt_one
    (mul_pos durationPos (by linarith only [dNeg]))
  let heightLimit := min H L/factor
  have heightPos : 0<heightLimit := div_pos (lt_min HPos tip) factorPos
  refine ⟨min 1 (min speedLimit heightLimit),
    lt_min zero_lt_one (lt_min speedPos heightPos),?_⟩
  intro c inRange h v word axis path
  obtain ⟨cOne,cSpeed,cHeight⟩ : c<1 ∧ c<speedLimit ∧ c<heightLimit := by
    simpa only [lt_min_iff] using inRange.2
  let r := departure k m d c
  have up : 0<r.direction.2 := by change 0<c-d; linarith only [inRange.1,dNeg]
  have speedCheck := (lt_div_iff₀ (mul_pos (by norm_num) (add_pos qPos kPos))).mp cSpeed
  have fastRight : gap/2<r.direction.1-q*r.direction.2 := by
    change gap/2<m+k*d-k*c-q*(c-d)
    dsimp [gap] at *
    nlinarith only [speedCheck]
  have faster : q*r.direction.2<r.direction.1 := by linarith only [fastRight,gapPos]
  have rightRate : gap/2<sideValue q r.direction := fastRight
  have smallHeight (t : ℝ) (positive : 0<t)
      (inWedge : sideValue q (advance r.origin r.direction t)≤0) :
      (advance r.origin r.direction t).2<min H L := by
    rw [sideValue_advance] at inWedge
    have originSide : sideValue q r.origin= -(k+q)*c := by
      dsimp [r,departure,sideValue]
      ring
    rw [originSide] at inWedge
    have time : t<duration*c := by
      by_contra! late
      have ratio : duration*gap=2*(k+q) := div_mul_cancel₀ _ gapPos.ne'
      have positiveRate := mul_lt_mul_of_pos_left rightRate positive
      have order := mul_le_mul_of_nonneg_right late gapPos.le
      rw [mul_right_comm duration c gap,ratio] at order
      nlinarith only [inWedge,positiveRate,order]
    have rise : r.direction.2<1-d := by change c-d<1-d; linarith only [cOne]
    have finish := (lt_div_iff₀ factorPos).mp cHeight
    change c+t*r.direction.2<min H L
    have bound₁ := mul_lt_mul_of_pos_left rise positive
    have bound₂ := mul_lt_mul_of_pos_right time (show 0<1-d by linarith only [dNeg])
    dsimp [factor] at finish
    nlinarith only [finish,bound₁,bound₂]
  have nearBound := near_right_extent_of_no_fan geo kPos qPos wide yPos below left right disjoint noFan
  have clear : ∀ j, j≠3 → ∀ t, ¬ClosedContact r (ms j) t := by
    intro j other t hit
    rcases index_values j with rfl | rfl | rfl | rfl
    · exact leaves_left geo inward t hit
    · have on := side_at_closed_point geo.right hit.2.1
      exact ((smallHeight t hit.1 on.le).trans_le (min_le_right _ _)).not_ge (height_range hit.2.1).1
    · let z := advance r.origin r.direction t
      have level : z.2=H := level_at_closed_point geo.near hit.2.1
      have shape : z=(z.1,H) := Prod.ext rfl level
      have member := (ObtuseCornerReduction.horizontal_closed geo.near z.1).mp (shape ▸ hit.2.1)
      have inWedge : sideValue q z≤0 := by
        dsimp only [sideValue]
        rw [level]
        exact sub_nonpos.mpr (member.2.trans nearBound.le)
      exact ((smallHeight t hit.1 inWedge).trans_le (min_le_left _ _)).ne level
    · exact other rfl
  obtain ⟨i,t,hit⟩ := contact_after_interior_prefix_of_no_fan axis outside disjoint path noFan
  have identified : i=3 := by
    by_contra other
    exact clear i other t hit
  subst i
  have atFar := level_at_closed_point geo.far hit.2.1
  have east : 0<sideValue q (advance r.origin r.direction t) := by
    by_contra! inWedge
    exact (((smallHeight t hit.1 inWedge).trans_le (min_le_left _ _)).trans geo.heights).ne atFar
  have interior := MirrorForcedHorizontalLanding.isolated_contact_is_interior
    axis outside disjoint path clear hit noFan
  have first : ClosedFirst ms r 3 t := by
    refine ⟨hit,?_⟩
    intro j s before earlier
    by_cases same : j=3
    · subst j
      exact before.ne (closed_contact_time_unique earlier hit)
    · exact clear j same s earlier
  have continued := extend_at_interior_contact path first interior
  have state := exterior_after_far geo kPos qPos HPos hit east up
  have xPos : 0<r.direction.1 := (mul_pos qPos up).trans faster
  have notNear : (afterHit r (ms 3) t).origin.2≠H := fun level =>
    geo.heights.ne (level.symm.trans atFar)
  exact exterior_prefix_impossible geo kPos qPos HPos xPos up faster.le nearBound
    outside disjoint noFan axis continued state notNear

theorem no_fan_departure_contradiction {ms : Fin 4 → Mirror} {k q H K x y m d : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) (inward : 0<m)
    (condition : 0≤d ∨ max k q*|d|<m+k*d) :
    ∃ η>0, ∀ c∈Set.Ioo (0:ℝ) η, ∀ {h v : ℝ} {word : List (Fin 4)},
      h≠0 → ClearPrefix ms ⟨(x,y),(h,v)⟩ word (departure k m d c) → False := by
  apply no_fan_departure_contradiction_of_right_speed geo kPos wide yPos below left right
    apex disjoint noFan inward
  exact condition.imp id (fun speed =>
    (mul_le_mul_of_nonneg_right (le_max_right k q) (abs_nonneg d)).trans_lt speed)

#print axioms no_fan_departure_contradiction_of_right_speed

end OMA.S_mo_286155.ObtuseApexDeparture
