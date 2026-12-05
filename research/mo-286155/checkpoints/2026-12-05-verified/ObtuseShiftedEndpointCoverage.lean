import ObtuseFiniteProjectionTipBound

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorEndpointPerturbation AdaptiveApex
open MirrorWordUnfold
open ObtuseDirectApexRegion (sourceCutoff)

/-- An affine margin is nonnegative just to the right of zero
when it is positive at zero or has nonnegative slope from zero. -/
def rightMargin (a b : ℝ) : Prop := 0<a ∨ (a=0 ∧ 0≤b)

theorem right_margin_locally_iff (a b : ℝ) :
    HoldsNear 0 (fun e => 0<e → (0≤a+b*e ↔ rightMargin a b)) := by
  rcases lt_trichotomy a 0 with negative | zero | positive
  · have base : 0< -a+(-b)*0 := by simpa only [mul_zero,add_zero,neg_pos] using negative
    apply (affine_positive base).imp
    intro e sign _
    have below : a+b*e<0 := by linarith only [sign,show (-b)*e= -(b*e) by ring]
    simp only [rightMargin,not_le_of_gt below,not_lt_of_ge negative.le,negative.ne,false_and,
      or_self]
  · refine ⟨1,zero_lt_one,?_⟩
    intro e _ ePos
    rw [zero,zero_add,rightMargin]
    simp only [lt_irrefl,eq_self,true_and,false_or]
    exact ⟨fun h => nonneg_of_mul_nonneg_left h ePos, fun h => mul_nonneg h ePos.le⟩
  · have base : 0<a+b*0 := by simpa only [mul_zero,add_zero] using positive
    apply (affine_positive base).imp
    intro _ sign _
    exact ⟨fun _ => Or.inl positive,fun _ => sign.le⟩

/-- The two horizontal endpoint inequalities for a projected return
persist for small positive shifts exactly when both margins pass. -/
def horizontalCoversOnRight (m : Mirror) (P N V : ℝ) (v d : Point) : Prop :=
  let lo := min m.startPoint.1 m.endPoint.1
  let hi := max m.startPoint.1 m.endPoint.1
  rightMargin (P*v.1-N-lo*v.2) (P*d.1-V-lo*d.2) ∧
    rightMargin (hi*v.2-(P*v.1-N)) (hi*d.2-(P*d.1-V))

theorem horizontal_covers_on_right_locally_iff
    {m : Mirror} {P N V : ℝ} (line : base m P) {v d : Point} :
    HoldsNear 0 (fun e => 0<e → 0<v.2+e*d.2 →
      (((P*(v.1+e*d.1)-(N+e*V))/(v.2+e*d.2),P)∈m.closedSegment ↔
        horizontalCoversOnRight m P N V v d)) := by
  let lo := min m.startPoint.1 m.endPoint.1
  let hi := max m.startPoint.1 m.endPoint.1
  have lower := right_margin_locally_iff (P*v.1-N-lo*v.2) (P*d.1-V-lo*d.2)
  have upper := right_margin_locally_iff (hi*v.2-(P*v.1-N)) (hi*d.2-(P*d.1-V))
  apply (lower.and upper).imp
  intro e bounds ePos up
  rw [ObtuseCornerReduction.horizontal_closed line]
  change (lo≤_ ∧ _≤hi) ↔ _
  rw [le_div_iff₀ up, div_le_iff₀ up, ←sub_nonneg (b := lo*(v.2+e*d.2)),
    ←sub_nonneg (a := hi*(v.2+e*d.2))]
  have lowerEq : P*(v.1+e*d.1)-(N+e*V)-lo*(v.2+e*d.2)=
      (P*v.1-N-lo*v.2)+(P*d.1-V-lo*d.2)*e := by ring
  have upperEq : hi*(v.2+e*d.2)-(P*(v.1+e*d.1)-(N+e*V))=
      (hi*v.2-(P*v.1-N))+(hi*d.2-(P*d.1-V))*e := by ring
  rw [lowerEq,upperEq,bounds.1 ePos,bounds.2 ePos]
  all_goals rfl

/-- In a layout with no escape interval, at least one horizontal
segment covers all sufficiently small positive displacements in
this return family. The endpoint test includes the direction in
which each projected landing moves off its limiting value. -/
theorem shifted_return_endpoint_coverage_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (crossesBelow :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let A := q*q-1+2*q*k
      let F := (A*s+(2*q-k*(q*q-1)))*(H-y)
      (1+q*q)*((H-y)*(x-s*(2*H-y)))<H*F)
    (towardHorizontals :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      0<v.2 ∧ sideValue q v<0)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
    let b := H-y
    let V := 2*H-y
    let N := b*(x-s*V)
    let v := shiftedReturnDirection ms b s 0
    let d := reflected (ms 0) (reflected (ms 1) (1,0))
    horizontalCoversOnRight (ms 2) H N V v d ∨ horizontalCoversOnRight (ms 3) K N V v d := by
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let b := H-y
  let V := 2*H-y
  let N := b*(x-s*V)
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  obtain ⟨δ,positive,cover⟩ := shifted_return_horizontal_coverage_of_no_fan
    geo kPos qPos wide xLo yPos below right apex crossesBelow towardHorizontals disjoint noFan
  have near := horizontal_covers_on_right_locally_iff (N := N) (V := V) (v := v) (d := d) geo.near
  have far := horizontal_covers_on_right_locally_iff (N := N) (V := V) (v := v) (d := d) geo.far
  obtain ⟨ε,εPos,bounds⟩ := near.and far
  let e := min δ ε/2
  have ePos : 0<e := half_pos (lt_min positive εPos)
  have eSmall : e<min δ ε := half_lt_self (lt_min positive εPos)
  have eδ : e<δ := eSmall.trans_le (min_le_left δ ε)
  have eε : e<ε := eSmall.trans_le (min_le_right δ ε)
  obtain ⟨up,hit⟩ := cover e ⟨ePos,eδ⟩
  have nearCenter : |e-0|<ε := by simpa only [sub_zero,abs_of_pos ePos] using eε
  obtain ⟨limNear,limFar⟩ := bounds e nearCenter
  let w := shiftedReturnDirection ms b s e
  have wEq : w=(v.1+e*d.1,v.2+e*d.2) := shiftedReturnDirection_affine ms b s e
  change 0<w.2 at up
  change ((H*w.1-(N+e*V))/w.2,H)∈(ms 2).closedSegment ∨
    ((K*w.1-(N+e*V))/w.2,K)∈(ms 3).closedSegment at hit
  rw [wEq] at up hit
  exact hit.imp ((limNear ePos up).mp) ((limFar ePos up).mp)

#print axioms shifted_return_endpoint_coverage_of_no_fan

/-- After the two tilted reflections, the first basis direction
rotates into (a,b) and the second into (−b,a). -/
private theorem shifted_return_rotation (ms : Fin 4 → Mirror) (b s : ℝ) :
    let R := (mirrorLinear (ms 0)).comp (mirrorLinear (ms 1))
    let v := shiftedReturnDirection ms b s 0
    let d := reflected (ms 0) (reflected (ms 1) (1,0))
    v=(R.a*(-s*b)-R.b*(-b),R.b*(-s*b)+R.a*(-b)) ∧ d=(R.a,R.b) := by
  let R := (mirrorLinear (ms 0)).comp (mirrorLinear (ms 1))
  have rotate (u : Point) : reflected (ms 0) (reflected (ms 1) u)=R.apply u := by
    rw [comp_apply,mirror_apply,mirror_apply]
  have sign : R.sign=1 := by norm_num [R,Orthogonal.comp,mirrorLinear]
  constructor
  · change shiftedReturnDirection ms b s 0=
      (R.a*(-s*b)-R.b*(-b),R.b*(-s*b)+R.a*(-b))
    unfold shiftedReturnDirection
    rw [rotate]
    simp only [Orthogonal.apply,sign,one_mul,zero_sub,neg_mul]
  · change reflected (ms 0) (reflected (ms 1) (1,0))=(R.a,R.b)
    rw [rotate]
    simp [Orthogonal.apply]

/-- The projected landing moves left or right according to the sign
of x*d.y+V*d.x-P. Cross multiplication avoids any division by the
vertical component of the perturbed direction. -/
theorem shifted_return_projected_motion (ms : Fin 4 → Mirror) (b s x V P e : ℝ) :
    let d := reflected (ms 0) (reflected (ms 1) (1,0))
    let v := shiftedReturnDirection ms b s 0
    let N := b*(x-s*V)
    ((P*v.1-N)+(P*d.1-V)*e)*v.2-(P*v.1-N)*(v.2+e*d.2)=
      e*b*(x*d.2+V*d.1-P) := by
  let R := (mirrorLinear (ms 0)).comp (mirrorLinear (ms 1))
  obtain ⟨vEq,dEq⟩ := shifted_return_rotation ms b s
  dsimp only
  rw [vEq,dEq]
  change
    ((P*(R.a*(-s*b)-R.b*(-b))-b*(x-s*V))+(P*R.a-V)*e)*(R.b*(-s*b)+R.a*(-b))-
      (P*(R.a*(-s*b)-R.b*(-b))-b*(x-s*V))*((R.b*(-s*b)+R.a*(-b))+e*R.b)=_
  calc
    _ = e*b*(x*R.b+V*R.a-P)+e*b*P*(1-(R.a*R.a+R.b*R.b)) := by ring
    _ = _ := by rw [R.unit]; ring

/-- On the obtuse side of the perpendicular configuration, the two
tilted reflections send the rightward basis direction weakly down. -/
theorem shifted_tilt_rotation_direction_bounds
    {ms : Fin 4 → Mirror} {k q H K : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q) :
    let d := reflected (ms 0) (reflected (ms 1) (1,0))
    d.1≤1 ∧ d.2≤0 := by
  let L := mirrorLinear (ms 0)
  let R := mirrorLinear (ms 1)
  obtain ⟨_,dEq⟩ := shifted_return_rotation ms 1 0
  dsimp only
  rw [dEq]
  refine ⟨?_,?_⟩
  · change (L.comp R).a≤1
    by_contra! larger
    have unit := (L.comp R).unit
    nlinarith only [unit,sq_nonneg (L.comp R).b,
      mul_pos (sub_pos.mpr larger) (by linarith only [larger] : 0<(L.comp R).a+1)]
  · change (L.comp R).b≤0
    let U := 1+k*k
    let W := 1+q*q
    have uPos : 0<U := AcuteCapRates.denom_pos k
    have wPos : 0<W := AcuteCapRates.denom_pos q
    obtain ⟨lx,ly⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.left ((1,0):Point)
    obtain ⟨rx,ry⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.right ((1,0):Point)
    have leftX : L.a*U=k*k-1 := by
      change (reflected (ms 0) (1,0)).1*(1+k*k)=_
      norm_num at lx
      nlinarith only [lx]
    have leftY : L.b*U= -2*k := by
      change (reflected (ms 0) (1,0)).2*(1+k*k)=_
      norm_num at ly
      nlinarith only [ly]
    have rightX : R.a*W=q*q-1 := by
      simpa [R,mirrorLinear,W] using rx
    have rightY : R.b*W=2*q := by
      simpa [R,mirrorLinear,W] using ry
    have formula : (L.comp R).b*(U*W)= -2*(k+q)*(k*q-1) := by
      change (L.b*R.a+(-1)*L.a*R.b)*(U*W)=_
      calc
        _ = (L.b*U)*(R.a*W)-(L.a*U)*(R.b*W) := by ring
        _ = _ := by rw [leftX,leftY,rightX,rightY]; ring
    by_contra! pos
    have nonpositive : -2*(k+q)*(k*q-1)≤0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (add_pos kPos qPos).le) (sub_nonneg.mpr wide)
    exact (not_lt_of_ge nonpositive) (formula ▸ mul_pos pos (mul_pos uPos wPos))

/-- If the return begins at or left of the left tip and its
projection moves strictly left, the segment cannot cover the shifted
interval, even when the limiting ray hits a reflecting tip. -/
theorem shifted_return_left_tip_outward
    {ms : Fin 4 → Mirror} {m : Mirror} {b s x V P : ℝ} (bPos : 0<b)
    (up : 0<(shiftedReturnDirection ms b s 0).2)
    (movesLeft :
      let d := reflected (ms 0) (reflected (ms 1) (1,0))
      x*d.2+V*d.1<P)
    (startsLeft :
      let v := shiftedReturnDirection ms b s 0
      (P*v.1-b*(x-s*V))/v.2≤min m.startPoint.1 m.endPoint.1) :
    ¬horizontalCoversOnRight m P (b*(x-s*V)) V (shiftedReturnDirection ms b s 0)
      (reflected (ms 0) (reflected (ms 1) (1,0))) := by
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  let N := b*(x-s*V)
  let lo := min m.startPoint.1 m.endPoint.1
  change 0<v.2 at up
  change x*d.2+V*d.1<P at movesLeft
  change (P*v.1-N)/v.2≤lo at startsLeft
  have base := (div_le_iff₀ up).mp startsLeft
  intro cover
  obtain ⟨lower,_⟩ := cover
  rcases lower with inside | ⟨edge,slope⟩
  · exact (not_lt_of_ge base) (sub_pos.mp inside)
  · change P*v.1-N-lo*v.2=0 at edge
    change 0≤P*d.1-V-lo*d.2 at slope
    have identity := shifted_return_projected_motion ms b s x V P 1
    change ((P*v.1-N)+(P*d.1-V)*1)*v.2-(P*v.1-N)*(v.2+1*d.2)=
      1*b*(x*d.2+V*d.1-P) at identity
    have cancel : P*v.1-N=lo*v.2 := sub_eq_zero.mp edge
    rw [cancel] at identity
    have negative := mul_neg_of_pos_of_neg bPos (sub_neg.mpr movesLeft)
    nlinarith only [identity,negative,mul_nonneg slope up.le]

/-- At separation K ≥ 2H the far return projection always moves
left in this obtuse layout. A far mirror starting at or to the right
of the limiting landing cannot intercept the one-sided ray family. -/
theorem high_far_mirror_cannot_cover_left_tip
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (separation : 2*H≤K)
    {s : ℝ} (up : 0<(shiftedReturnDirection ms (H-y) s 0).2)
    (startsLeft :
      let v := shiftedReturnDirection ms (H-y) s 0
      (K*v.1-(H-y)*(x-s*(2*H-y)))/v.2≤min (ms 3).startPoint.1 (ms 3).endPoint.1) :
    ¬horizontalCoversOnRight (ms 3) K ((H-y)*(x-s*(2*H-y))) (2*H-y)
      (shiftedReturnDirection ms (H-y) s 0) (reflected (ms 0) (reflected (ms 1) (1,0))) := by
  apply shifted_return_left_tip_outward (sub_pos.mpr below) up _ startsLeft
  obtain ⟨dx,dy⟩ := shifted_tilt_rotation_direction_bounds geo kPos qPos wide
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  have Vpos : 0<2*H-y := by linarith only [yPos,below]
  change x*d.2+(2*H-y)*d.1<K
  have xPart : x*d.2≤0 := mul_nonpos_of_nonneg_of_nonpos xLo dy
  have vPart := mul_le_mul_of_nonneg_left dx Vpos.le
  linarith only [xPart,vPart,separation,yPos]

#print axioms shifted_return_projected_motion
#print axioms high_far_mirror_cannot_cover_left_tip

private theorem shifted_tilt_rotation_horizontal
    {ms : Fin 4 → Mirror} {k q H K : ℝ} (geo : Layout ms (-k) q H K) :
    let d := reflected (ms 0) (reflected (ms 1) (1,0))
    d.1*((1+k*k)*(1+q*q))=(k*k-1)*(q*q-1)-4*k*q := by
  let L := mirrorLinear (ms 0)
  let R := mirrorLinear (ms 1)
  obtain ⟨_,dEq⟩ := shifted_return_rotation ms 1 0
  obtain ⟨lx,ly⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.left ((1,0):Point)
  obtain ⟨rx,ry⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.right ((1,0):Point)
  have leftX : L.a*(1+k*k)=k*k-1 := by
    change (reflected (ms 0) (1,0)).1*(1+k*k)=_
    norm_num at lx
    nlinarith only [lx]
  have leftY : L.b*(1+k*k)= -2*k := by
    change (reflected (ms 0) (1,0)).2*(1+k*k)=_
    norm_num at ly
    nlinarith only [ly]
  have rightX : R.a*(1+q*q)=q*q-1 := by simpa [R,mirrorLinear] using rx
  have rightY : R.b*(1+q*q)=2*q := by simpa [R,mirrorLinear] using ry
  dsimp only
  rw [dEq]
  change (L.a*R.a-(-1)*L.b*R.b)*((1+k*k)*(1+q*q))=_
  calc
    _ = (L.a*(1+k*k))*(R.a*(1+q*q))+(L.b*(1+k*k))*(R.b*(1+q*q)) := by ring
    _ = _ := by rw [leftX,leftY,rightX,rightY]; ring

/-- In the upward branch of this return, the first basis direction
after the tilted reflections has a strictly negative horizontal component. -/
theorem upward_shifted_return_rotation_is_leftward
    {ms : Fin 4 → Mirror} {k q H K : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    {b s : ℝ} (bPos : 0<b) (bound : s≤sourceCutoff k q)
    (up : 0<(shiftedReturnDirection ms b s 0).2) :
    (reflected (ms 0) (reflected (ms 1) (1,0))).1<0 := by
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  obtain ⟨_,dy⟩ := shifted_tilt_rotation_direction_bounds geo kPos qPos wide
  change d.2≤0 at dy
  by_cases sNeg : 0≤s
  · have cNonneg := sNeg.trans bound
    have den : 0<k*k-1+2*k*q := by nlinarith only [wide,sq_nonneg k]
    have numer : 0≤2*k-q*(k*k-1) := by
      apply (le_div_iff₀ den).mp at cNonneg
      simpa only [zero_mul] using cNonneg
    have signed : (k*k-1)*(q*q-1)-4*k*q<0 := by
      by_cases kSmall : k≤1
      · have qLarge : 1≤q := by
          by_contra! qSmall
          have product := mul_le_mul_of_nonneg_right kSmall qPos.le
          nlinarith only [product,wide,qSmall]
        have leftNeg : k*k-1≤0 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr kSmall) (add_nonneg kPos.le zero_le_one)]
        have rightPos : 0≤q*q-1 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr qLarge) (add_nonneg qPos.le zero_le_one)]
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg leftNeg rightPos,mul_pos kPos qPos]
      · have leftPos : 0<k*k-1 := by
          nlinarith only [mul_pos (sub_pos.mpr (lt_of_not_ge kSmall)) (add_pos kPos zero_lt_one)]
        nlinarith only [mul_nonneg numer qPos.le,leftPos,mul_pos kPos qPos]
    have formula := shifted_tilt_rotation_horizontal geo
    change d.1*((1+k*k)*(1+q*q))=_ at formula
    exact neg_of_mul_neg_left (formula ▸ signed)
      (mul_pos (AcuteCapRates.denom_pos k) (AcuteCapRates.denom_pos q)).le
  · let R := (mirrorLinear (ms 0)).comp (mirrorLinear (ms 1))
    obtain ⟨vEq,dEq⟩ := shifted_return_rotation ms b s
    have rate : (shiftedReturnDirection ms b s 0).2= -(b*(s*d.2+d.1)) := by
      change d=(R.a,R.b) at dEq
      rw [vEq,dEq]
      dsimp
      ring
    have mixed : 0≤s*d.2 := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge sNeg) dy
    rw [rate] at up
    have positive : b*(s*d.2+d.1)<0 := neg_pos.mp up
    nlinarith only [neg_of_mul_neg_right positive bPos.le,mixed]

/-- In the upward return branch, if both horizontal segments start
at or to the right of the limiting contacts, nearby rays escape,
including when both limiting contacts are exactly at reflecting tips. -/
theorem open_fan_when_shifted_return_moves_left_of_both_tips
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (crossesBelow :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let A := q*q-1+2*q*k
      let F := (A*s+(2*q-k*(q*q-1)))*(H-y)
      (1+q*q)*((H-y)*(x-s*(2*H-y)))<H*F)
    (towardHorizontals :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      0<v.2 ∧ sideValue q v<0)
    (startsLeft :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      let N := (H-y)*(x-s*(2*H-y))
      (H*v.1-N)/v.2≤min (ms 2).startPoint.1 (ms 2).endPoint.1 ∧
        (K*v.1-N)/v.2≤min (ms 3).startPoint.1 (ms 3).endPoint.1)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  by_contra noFan
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  have bPos : 0<H-y := sub_pos.mpr below
  have hPos := yPos.trans below
  have vPos : 0<2*H-y := by linarith only [hPos,below]
  have dx : d.1<0 := upward_shifted_return_rotation_is_leftward geo kPos qPos wide bPos
    (min_le_left _ _) towardHorizontals.1
  have dy : d.2≤0 := (shifted_tilt_rotation_direction_bounds geo kPos qPos wide).2
  have motion : x*d.2+(2*H-y)*d.1<0 :=
    add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos xLo dy)
      (mul_neg_of_pos_of_neg vPos dx)
  have nearOut := shifted_return_left_tip_outward (s := s) bPos towardHorizontals.1
    (motion.trans hPos) startsLeft.1
  have farOut := shifted_return_left_tip_outward (s := s) bPos towardHorizontals.1
    (motion.trans (hPos.trans geo.heights)) startsLeft.2
  exact (shifted_return_endpoint_coverage_of_no_fan geo kPos qPos wide xLo yPos below right
    apex crossesBelow towardHorizontals disjoint noFan).elim nearOut farOut

#print axioms open_fan_when_shifted_return_moves_left_of_both_tips

/-- With strict leftward motion, the exact endpoint test is an
interval open on the left and closed on the right. -/
theorem shifted_return_covers_iff_left_open
    {ms : Fin 4 → Mirror} {m : Mirror} {b s x V P : ℝ} (bPos : 0<b)
    (up : 0<(shiftedReturnDirection ms b s 0).2)
    (movesLeft :
      let d := reflected (ms 0) (reflected (ms 1) (1,0))
      x*d.2+V*d.1<P) :
    let v := shiftedReturnDirection ms b s 0
    let X := (P*v.1-b*(x-s*V))/v.2
    horizontalCoversOnRight m P (b*(x-s*V)) V v
      (reflected (ms 0) (reflected (ms 1) (1,0))) ↔
    X∈Set.Ioc (min m.startPoint.1 m.endPoint.1) (max m.startPoint.1 m.endPoint.1) := by
  let v := shiftedReturnDirection ms b s 0
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  let N := b*(x-s*V)
  let lo := min m.startPoint.1 m.endPoint.1
  let hi := max m.startPoint.1 m.endPoint.1
  let X := (P*v.1-N)/v.2
  change 0<v.2 at up
  change x*d.2+V*d.1<P at movesLeft
  change horizontalCoversOnRight m P N V v d ↔ X∈Set.Ioc lo hi
  constructor
  · intro covered
    refine ⟨?_,?_⟩
    · by_contra! left
      exact shifted_return_left_tip_outward bPos up movesLeft left covered
    · apply (div_le_iff₀ up).mpr
      obtain ⟨_,high⟩ := covered
      rcases high with positive | ⟨equal,_⟩
      · exact (sub_pos.mp positive).le
      · exact (sub_eq_zero.mp equal).ge
  · intro range
    refine ⟨Or.inl (sub_pos.mpr ((lt_div_iff₀ up).mp range.1)),?_⟩
    rcases lt_or_eq_of_le range.2 with below | edge
    · exact Or.inl (sub_pos.mpr ((div_lt_iff₀ up).mp below))
    · have equal : P*v.1-N=hi*v.2 := (div_eq_iff up.ne').mp edge
      refine Or.inr ⟨by linarith only [equal],?_⟩
      have flow := shifted_return_projected_motion ms b s x V P 1
      change ((P*v.1-N)+(P*d.1-V)*1)*v.2-(P*v.1-N)*(v.2+1*d.2)=
        1*b*(x*d.2+V*d.1-P) at flow
      rw [equal] at flow
      have product : (hi*d.2-(P*d.1-V))*v.2>0 := by
        nlinarith only [flow,mul_neg_of_pos_of_neg bPos (sub_neg.mpr movesLeft)]
      exact (pos_of_mul_pos_left product up.le).le

#print axioms shifted_return_covers_iff_left_open

/-- A hypothetical trap in the upward return branch must catch
this family on at least one of its two horizontal segments. -/
theorem shifted_return_left_open_coverage_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (crossesBelow :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let A := q*q-1+2*q*k
      let F := (A*s+(2*q-k*(q*q-1)))*(H-y)
      (1+q*q)*((H-y)*(x-s*(2*H-y)))<H*F)
    (towardHorizontals :
      let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
      let v := shiftedReturnDirection ms (H-y) s 0
      0<v.2 ∧ sideValue q v<0)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) :
    let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
    let b := H-y
    let V := 2*H-y
    let N := b*(x-s*V)
    let v := shiftedReturnDirection ms b s 0
    ((H*v.1-N)/v.2)∈Set.Ioc (min (ms 2).startPoint.1 (ms 2).endPoint.1)
      (max (ms 2).startPoint.1 (ms 2).endPoint.1) ∨
    ((K*v.1-N)/v.2)∈Set.Ioc (min (ms 3).startPoint.1 (ms 3).endPoint.1)
      (max (ms 3).startPoint.1 (ms 3).endPoint.1) := by
  let s := min (sourceCutoff k q) ((k*K+x)/(K-y))
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  have bPos : 0<H-y := sub_pos.mpr below
  have hPos := yPos.trans below
  have vPos : 0<2*H-y := by linarith only [hPos,below]
  have dx : d.1<0 := upward_shifted_return_rotation_is_leftward geo kPos qPos wide bPos
    (min_le_left _ _) towardHorizontals.1
  have dy : d.2≤0 := (shifted_tilt_rotation_direction_bounds geo kPos qPos wide).2
  have motion : x*d.2+(2*H-y)*d.1<0 :=
    add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos xLo dy)
      (mul_neg_of_pos_of_neg vPos dx)
  have near := shifted_return_covers_iff_left_open (s := s) (m := ms 2) bPos
    towardHorizontals.1 (motion.trans hPos)
  have far := shifted_return_covers_iff_left_open (s := s) (m := ms 3) bPos
    towardHorizontals.1 (motion.trans (hPos.trans geo.heights))
  exact (shifted_return_endpoint_coverage_of_no_fan geo kPos qPos wide xLo yPos below right
    apex crossesBelow towardHorizontals disjoint noFan).imp near.mp far.mp

#print axioms shifted_return_left_open_coverage_of_no_fan

end OMA.S_mo_286155.FixedApex
