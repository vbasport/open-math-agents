import ObtuseBackwardNearHorizontalWindow
import ObtuseNearAboveExcursions
import RationalTransparentTrace

namespace OMA.S_mo_286155.ObtuseNearDirectRightPair

open TrapezoidBase ObtuseWedgePhase MirrorPhysicalTipLimits MirrorConfinedObtuseTipLimits MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseBackwardNearTipAngles ObtuseBackwardNearHorizontalWindow
open ObtuseNearAboveExcursions ObtusePairedTipContinuations
open ObtuseBackwardTipExclusions
open ObtuseBackwardPairedLimits ObtuseExactPairHeightGap
open MirrorTipReversal (along backward)

private noncomputable def postX (q u v : ℝ) : ℝ := (q*q-1)*u+2*q*v
private noncomputable def postY (q u v : ℝ) : ℝ := 2*q*u+(1-q*q)*v

private theorem reflected_coordinates {m : Mirror} {q : ℝ} (line : side m q 0) (u v : ℝ) :
    reflected m (u,v)=(postX q u v/(1+q*q),postY q u v/(1+q*q)) := by
  rw [AcuteCapRates.reflection line]
  apply Prod.ext <;> dsimp only [postX,postY,AcuteCapRates.turn,AcuteCapRates.kick] <;>
    field_simp [(AcuteCapRates.denom_pos q).ne'] <;> ring

private theorem reflected_source_abscissa {m : Mirror} {q e H : ℝ}
    (line : side m q 0) : (ObtuseTwoGlue.image m (e,H)).1=e-2*(e-q*H)/(1+q*q) := by
  change m.startPoint.1+1*(reflected m (e-m.startPoint.1,H-m.startPoint.2)).1=_
  rw [reflected_coordinates line,line.1]
  dsimp only [postX]
  field_simp [(AcuteCapRates.denom_pos q).ne']
  ring

private theorem reflected_source_height {m : Mirror} {q e H : ℝ}
    (line : side m q 0) : (ObtuseTwoGlue.image m (e,H)).2=H+2*q*(e-q*H)/(1+q*q) := by
  change m.startPoint.2+1*(reflected m (e-m.startPoint.1,H-m.startPoint.2)).2=_
  rw [reflected_coordinates line,line.1]
  dsimp only [postY]
  field_simp [(AcuteCapRates.denom_pos q).ne']
  ring

private theorem tilt_reflection_reaches_from_virtual_source {n : ℕ} {ms : Fin n → Mirror}
    {C Q j : Fin n} {e H u v t s : ℝ} {a b : Ray}
    (first : LimitingLeg ms C Q ⟨(e,H),(u,v)⟩ a t)
    (second : LimitingLeg ms Q j a b s) :
    b.origin=advance (ObtuseTwoGlue.image (ms Q) (e,H)) (reflected (ms Q) (u,v)) (t+s) := by
  have atQ : a.origin=advance (e,H) (u,v) t := congrArg Ray.origin first.2.2.2.2.1
  have velocity : a.direction=reflected (ms Q) (u,v) := congrArg Ray.direction first.2.2.2.2.1
  have line := ObtuseTwoGlue.image_fixes_closed (ms Q) a.origin first.2.2.1
  rw [atQ,ObtuseTwoGlue.image_advance,←atQ] at line
  have point : b.origin=advance a.origin a.direction s := congrArg Ray.origin second.2.2.2.2.1
  rw [point,←line,velocity]
  apply Prod.ext <;> dsimp only [advance] <;> ring

/-- Unfold two reflections on the same tilt, measuring horizontal position
with either orientation. Both upper landings are required to lie in the span. -/
private theorem direct_tilt_pair_constrains_upper_span {n : ℕ} {ms : Fin n → Mirror}
    {C Q D : Fin n} {σ q e H K u t₁ t₂ s₁ s₂ : ℝ} {a b z w : Ray}
    (orientation : σ=1 ∨ σ= -1) (toward : 0<σ*q) (uPos : 0<u)
    (levels : H<K) (inside : σ*(e-q*H)≤0)
    (right : side (ms Q) q 0) (far : base (ms D) K)
    (passes : LimitingLeg ms C Q ⟨(e,H),(σ*u,1)⟩ a t₁)
    (bounces : LimitingLeg ms C Q ⟨(e,H),(σ*u,-1)⟩ b t₂)
    (passesFar : LimitingLeg ms Q D a z s₁) (bouncesFar : LimitingLeg ms Q D b w s₂) :
    let width := max (ms D).startPoint.1 (ms D).endPoint.1 - min (ms D).startPoint.1 (ms D).endPoint.1
    (K-H)*(1+q*q)^2≤2*q*q*u*width ∧
      min (ms D).startPoint.1 (ms D).endPoint.1 < ObtuseWestLaunchEscape.eastLanding q H K ∧
      ObtuseWestLaunchEscape.eastLanding q H K < max (ms D).startPoint.1 (ms D).endPoint.1 := by
  let k := σ*q
  let Dq := 1+k*k
  let X₁ := postX k u 1
  let X₂ := postX k u (-1)
  let Y₁ := postY k u 1
  let Y₂ := postY k u (-1)
  let virtual := ObtuseTwoGlue.image (ms Q) (e,H)
  have kPos : 0<k := toward
  have denPos : 0<Dq := AcuteCapRates.denom_pos k
  have virtualBelow : virtual.2≤H := by
    change (ObtuseTwoGlue.image (ms Q) (e,H)).2≤H
    rw [reflected_source_height right]
    apply add_le_of_nonpos_right
    apply div_nonpos_of_nonpos_of_nonneg _ (AcuteCapRates.denom_pos q).le
    have twoK : 0≤2*k := mul_nonneg (by norm_num) kPos.le
    have product : (2*k)*(σ*(e-q*H))≤0 := mul_nonpos_of_nonneg_of_nonpos twoK inside
    dsimp only [k] at product
    rcases orientation with rfl | rfl <;> nlinarith only [product]
  have outward : 0<K-virtual.2 := sub_pos.mpr (virtualBelow.trans_lt levels)
  have rotated (v : ℝ) :
      σ*(reflected (ms Q) (σ*u,v)).1=postX k u v/Dq ∧
      (reflected (ms Q) (σ*u,v)).2=postY k u v/Dq := by
    rw [reflected_coordinates right]
    dsimp [postX,postY,k,Dq]
    rcases orientation with rfl | rfl <;>
      constructor <;> (field_simp [(AcuteCapRates.denom_pos q).ne']; try ring)
  have slopes {v t s : ℝ} {r land : Ray}
      (first : LimitingLeg ms C Q ⟨(e,H),(σ*u,v)⟩ r t) (second : LimitingLeg ms Q D r land s) :
      (σ*(land.origin.1-virtual.1))*postY k u v=(K-virtual.2)*postX k u v ∧
        0<postY k u v := by
    have pos := tilt_reflection_reaches_from_virtual_source first second
    have atK := level_at_closed_point far second.2.2.1
    have x := congrArg Prod.fst pos
    have y := congrArg Prod.snd pos
    change land.origin.1=virtual.1+(t+s)*(reflected (ms Q) (σ*u,v)).1 at x
    change land.origin.2=virtual.2+(t+s)*(reflected (ms Q) (σ*u,v)).2 at y
    rw [atK,(rotated v).2] at y
    have xScaled : (σ*(land.origin.1-virtual.1))*Dq=(t+s)*postX k u v := by
      rw [x,add_sub_cancel_left,←mul_left_comm,(rotated v).1,mul_assoc,div_mul_cancel₀ _ denPos.ne']
    have yScaled : (K-virtual.2)*Dq=(t+s)*postY k u v := by
      rw [y,add_sub_cancel_left,mul_assoc,div_mul_cancel₀ _ denPos.ne']
    constructor
    · apply mul_right_cancel₀ denPos.ne'
      linear_combination postY k u v*xScaled-postX k u v*yScaled
    · exact pos_of_mul_pos_right (yScaled ▸ mul_pos outward denPos)
        (add_nonneg first.2.2.2.1.le second.2.2.2.1.le)
  obtain ⟨x₁, positive₁⟩ := slopes passes passesFar
  obtain ⟨x₂, positive₂⟩ := slopes bounces bouncesFar
  have det : X₁*Y₂-X₂*Y₁=2*u*Dq^2 := by
    dsimp [X₁,X₂,Y₁,Y₂,Dq,postX,postY]
    ring
  have gap : (σ*(z.origin.1-w.origin.1))*(Y₁*Y₂)=2*u*(K-virtual.2)*Dq^2 := by
    linear_combination Y₂*x₁-Y₁*x₂+(K-virtual.2)*det
  have upperProduct : Y₁*Y₂≤(2*k*u)^2 := by
    dsimp only [Y₁,Y₂,postY]
    nlinarith only [sq_nonneg (1-k*k)]
  let width := max (ms D).startPoint.1 (ms D).endPoint.1 - min (ms D).startPoint.1 (ms D).endPoint.1
  have bounds (r : Ray) (mem : r.origin∈(ms D).closedSegment) :=
    (ObtuseCornerReduction.horizontal_closed far r.origin.1).mp
      (show (r.origin.1,K)∈(ms D).closedSegment from
        (Prod.ext rfl (level_at_closed_point far mem) : r.origin=(r.origin.1,K)) ▸ mem)
  have widthNonneg : 0≤width := sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))
  have gapWidth : σ*(z.origin.1-w.origin.1)≤width := by
    dsimp only [width]
    have hz := bounds z passesFar.2.2.1
    have hw := bounds w bouncesFar.2.2.1
    rcases orientation with rfl | rfl <;> nlinarith only [hz.1,hz.2,hw.1,hw.2]
  have bound : (2*u)*((K-H)*Dq^2)≤(2*u)*(2*k*k*u*width) := calc
    _ ≤ 2*u*(K-virtual.2)*Dq^2 := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left virtualBelow K)
        (by positivity)) (sq_nonneg Dq)
    _ = (σ*(z.origin.1-w.origin.1))*(Y₁*Y₂) := gap.symm
    _ ≤ width*(Y₁*Y₂) := mul_le_mul_of_nonneg_right gapWidth (mul_nonneg positive₁.le positive₂.le)
    _ ≤ width*(2*k*u)^2 := mul_le_mul_of_nonneg_left upperProduct widthNonneg
    _ = _ := by ring
  let center := ObtuseWestLaunchEscape.eastLanding q H K
  have centerLine : 2*k*(σ*(center-virtual.1))=(k*k-1)*(K-virtual.2) := by
    dsimp only [center,virtual]
    rw [reflected_source_abscissa right,reflected_source_height right]
    unfold ObtuseWestLaunchEscape.eastLanding
    have qNe : q≠0 := by
      intro zero
      rw [zero,mul_zero] at toward
      exact (lt_irrefl 0) toward
    have nonzero := (AcuteCapRates.denom_pos q).ne'
    dsimp only [k]
    rcases orientation with rfl | rfl <;> field_simp [qNe,nonzero] <;> ring
  have aSpread : 2*k*X₁-(k*k-1)*Y₁=Dq^2 := by
    dsimp [X₁,Y₁,Dq,postX,postY]
    ring
  have bSpread : (k*k-1)*Y₂-2*k*X₂=Dq^2 := by
    dsimp [X₂,Y₂,Dq,postX,postY]
    ring
  have aEast : 0<σ*(z.origin.1-center) := by
    have scale : 0<2*k*Y₁ := mul_pos (mul_pos (by norm_num) kPos) positive₁
    have identity : 2*k*Y₁*(σ*(z.origin.1-center))=(K-virtual.2)*Dq^2 := by
      linear_combination 2*k*x₁-Y₁*centerLine+(K-virtual.2)*aSpread
    apply pos_of_mul_pos_right _ scale.le
    change 0<2*k*Y₁*(σ*(z.origin.1-center))
    rw [identity]
    exact mul_pos (sub_pos.mpr (virtualBelow.trans_lt levels)) (sq_pos_of_pos denPos)
  have bWest : 0<σ*(center-w.origin.1) := by
    have scale : 0<2*k*Y₂ := mul_pos (mul_pos (by norm_num) kPos) positive₂
    have identity : 2*k*Y₂*(σ*(center-w.origin.1))=(K-virtual.2)*Dq^2 := by
      linear_combination Y₂*centerLine-2*k*x₂+(K-virtual.2)*bSpread
    apply pos_of_mul_pos_right _ scale.le
    change 0<2*k*Y₂*(σ*(center-w.origin.1))
    rw [identity]
    exact mul_pos (sub_pos.mpr (virtualBelow.trans_lt levels)) (sq_pos_of_pos denPos)
  have size := le_of_mul_le_mul_left bound (by positivity : 0<2*u)
  have hz := bounds z passesFar.2.2.1
  have hw := bounds w bouncesFar.2.2.1
  refine ⟨?_,?_,?_⟩
  · change (K-H)*(1+q*q)^2≤2*q*q*u*width
    have square : k*k=q*q := by
      dsimp only [k]
      rcases orientation with rfl | rfl <;> ring
    have product : 2*k*k=2*q*q := by rw [mul_assoc,square,←mul_assoc]
    simpa only [Dq,square,product] using size
  · rcases orientation with rfl | rfl <;> nlinarith only [aEast,bWest,hz.1,hw.1]
  · rcases orientation with rfl | rfl <;> nlinarith only [aEast,bWest,hz.2,hw.2]

/-- When both paths first reflect at the right tilt and then reach the
upper mirror, their landings bound the upper mirror's width and placement. -/
theorem direct_right_pair_constrains_upper_span {n : ℕ} {ms : Fin n → Mirror}
    {C Q D : Fin n} {q e H K u t₁ t₂ s₁ s₂ : ℝ} {a b z w : Ray}
    (steep : 1<q) (east : q<u) (levels : H<K) (inside : e<q*H)
    (right : side (ms Q) q 0) (far : base (ms D) K)
    (passes : LimitingLeg ms C Q ⟨(e,H),(u,1)⟩ a t₁)
    (bounces : LimitingLeg ms C Q ⟨(e,H),(u,-1)⟩ b t₂)
    (passesFar : LimitingLeg ms Q D a z s₁) (bouncesFar : LimitingLeg ms Q D b w s₂) :
    let width := max (ms D).startPoint.1 (ms D).endPoint.1 - min (ms D).startPoint.1 (ms D).endPoint.1
    (K-H)*(1+q*q)^2≤2*q*q*u*width ∧
      min (ms D).startPoint.1 (ms D).endPoint.1 < ObtuseWestLaunchEscape.eastLanding q H K ∧
      ObtuseWestLaunchEscape.eastLanding q H K < max (ms D).startPoint.1 (ms D).endPoint.1 := by
  have positive : 0<q := zero_lt_one.trans steep
  exact direct_tilt_pair_constrains_upper_span (Or.inl rfl)
    (by simpa only [one_mul] using positive) (positive.trans east) levels
    (by simpa only [one_mul] using sub_nonpos.mpr inside.le) right far
    (by simpa only [one_mul] using passes) (by simpa only [one_mul] using bounces) passesFar bouncesFar

/-- A westward pair taking the common left tilt and upper mirror must
straddle the upper landing of a horizontal westward probe. -/
theorem direct_left_pair_constrains_upper_span {n : ℕ} {ms : Fin n → Mirror}
    {C P D : Fin n} {p e H K u t₁ t₂ s₁ s₂ : ℝ} {a b z w : Ray}
    (pNeg : p<0) (west : 0<u) (levels : H<K) (inside : p*H<e)
    (left : side (ms P) p 0) (far : base (ms D) K)
    (passes : LimitingLeg ms C P ⟨(e,H),(-u,1)⟩ a t₁)
    (bounces : LimitingLeg ms C P ⟨(e,H),(-u,-1)⟩ b t₂)
    (passesFar : LimitingLeg ms P D a z s₁) (bouncesFar : LimitingLeg ms P D b w s₂) :
    let width := max (ms D).startPoint.1 (ms D).endPoint.1 - min (ms D).startPoint.1 (ms D).endPoint.1
    (K-H)*(1+p*p)^2≤2*p*p*u*width ∧
      min (ms D).startPoint.1 (ms D).endPoint.1 < ObtuseWestLaunchEscape.eastLanding p H K ∧
      ObtuseWestLaunchEscape.eastLanding p H K < max (ms D).startPoint.1 (ms D).endPoint.1 := by
  exact direct_tilt_pair_constrains_upper_span (Or.inr rfl)
    (by simpa only [neg_one_mul] using neg_pos.mpr pNeg) west levels
    (by simpa only [neg_one_mul] using neg_nonpos.mpr (sub_nonneg.mpr inside.le)) left far
    (by simpa only [neg_one_mul] using passes) (by simpa only [neg_one_mul] using bounces)
    passesFar bouncesFar

/-- After a downward westward shot hits the left tilt at or above
the apex, a sufficiently shallow rebound passes west of the near
mirror. The clearance inequality uses the exact return to height H. -/
theorem downward_near_left_rebound_only_far {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D j : Fin n} {p q e H u t s : ℝ} {a b : Ray}
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (shallow : 1 < -p*u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (above : 0≤a.origin.2)
    (clearance : (-2*p*u+p*p-1)*(e-min (ms C).startPoint.1 (ms C).endPoint.1)
      < 2*(e-p*H)*(-p*u-1))
    (first : LimitingLeg ms C P ⟨(e,H),(-u,-1)⟩ a t)
    (second : LimitingLeg ms P j a b s) : j=D := by
  let den := 1+p*p
  let A := postX p (-u) (-1)
  let B := postY p (-u) (-1)
  have denPos : 0<den := AcuteCapRates.denom_pos p
  have bPos : 0<B := by
    dsimp only [B,postY]
    nlinarith only [shallow,sq_nonneg p]
  have on := side_at_closed_point left first.2.2.1
  have supportX : a.origin.1=p*a.origin.2 := sub_eq_zero.mp on
  have east : sideValue q a.origin≤0 := by
    change a.origin.1-q*a.origin.2≤0
    rw [supportX,←sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pNeg.trans qPos).le) above
  have wasReflected : a.direction=reflected (ms P) (-u,-1) :=
    congrArg Ray.direction first.2.2.2.2.1
  have heading : a.direction=(A/den,B/den) := wasReflected.trans (reflected_coordinates left (-u) (-1))
  have qRate : sideValue q a.direction<0 := by
    rw [heading]
    change A/den-q*(B/den)<0
    rw [←mul_div_assoc,←sub_div]
    apply div_neg_of_neg_of_pos _ denPos
    have balance : p*A+B=den*(-p*u-1) := by dsimp [A,B,den,postX,postY]; ring
    have margin := mul_nonneg (show 0≤ -(1+p*q) by linarith only [obtuse]) bPos.le
    apply neg_of_mul_pos_left _ pNeg.le
    nlinarith only [balance,margin,mul_pos denPos (sub_pos.mpr shallow)]
  have point : b.origin=advance a.origin a.direction s := congrArg Ray.origin second.2.2.2.2.1
  rcases complete j with rfl | rfl | rfl | far
  · exact (second.1 rfl).elim
  · have onRight := side_at_closed_point right second.2.2.1
    rw [point,sideValue_advance] at onRight
    exact ((add_neg_of_nonpos_of_neg east (mul_neg_of_pos_of_neg second.2.2.2.1 qRate)).ne onRight).elim
  · have level := level_at_closed_point near second.2.2.1
    have capBounds := (ObtuseCornerReduction.horizontal_closed near b.origin.1).mp
      (show (b.origin.1,H)∈(ms j).closedSegment from
        (Prod.ext rfl level : b.origin=(b.origin.1,H)) ▸ second.2.2.1)
    obtain ⟨firstX,firstY⟩ := landing_coordinates first
    obtain ⟨secondX,secondY⟩ := landing_coordinates second
    change a.origin.1=e+t*(-u) at firstX
    change a.origin.2=H+t*(-1) at firstY
    have toLeft : t*(u-p)=e-p*H := by
      linear_combination firstX-supportX-p*firstY
    rw [heading,level] at secondY
    change H=a.origin.2+s*(B/den) at secondY
    have time : s*B=t*den := by
      have difference : s*(B/den)=t := by linarith only [firstY,secondY]
      rw [←difference,mul_assoc,div_mul_cancel₀ _ denPos.ne']
    rw [heading,firstX] at secondX
    change b.origin.1=e+t*(-u)+s*(A/den) at secondX
    have displacement : (b.origin.1-e)*den=t*(-u)*den+s*A := by
      rw [secondX,add_assoc,add_sub_cancel_left,add_mul,mul_assoc s,div_mul_cancel₀ _ denPos.ne']
    have gain : (-u)*B+A= -2*(-p*u-1)*(u-p) := by dsimp [B,A,postX,postY]; ring
    have gap : (b.origin.1-e)*(den*B)=(t*den)*((-u)*B+A) := by
      linear_combination B*displacement+A*time
    rw [gain] at gap
    have offset : B*(e-b.origin.1)=2*(e-p*H)*(-p*u-1) := by
      apply mul_right_cancel₀ denPos.ne'
      linear_combination -gap+2*den*(-p*u-1)*toLeft
    have coefficient : B= -2*p*u+p*p-1 := by dsimp [B,postY]; ring
    have spread : B*(e-min (ms j).startPoint.1 (ms j).endPoint.1)
        < 2*(e-p*H)*(-p*u-1) := coefficient ▸ clearance
    rw [←offset] at spread
    have tooFar : b.origin.1 < min (ms j).startPoint.1 (ms j).endPoint.1 := by
      have smaller := lt_of_mul_lt_mul_left spread bPos.le
      linarith only [smaller]
    exact (tooFar.not_ge capBounds.1).elim
  · exact far

/-- If both westward choices at the near tip first hit the left tilt,
the upward choice can continue only to the far mirror. For a downward
rebound that starts above the apex and clears the near mirror to the
west, confinement forces the far mirror to take both landings. -/
theorem direct_left_near_branches_force_far_width {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D j k : Fin n} {p q e H K u t₁ t₂ s₁ s₂ : ℝ} {a b z w : Ray}
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0) (high : 0≤H) (levels : H<K)
    (inside : p*H<e) (west : 0<u) (shallow : 1 < -p*u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ l, l=P ∨ l=Q ∨ l=C ∨ l=D)
    (above : 0≤b.origin.2)
    (clearance : (-2*p*u+p*p-1)*(e-min (ms C).startPoint.1 (ms C).endPoint.1)
      < 2*(e-p*H)*(-p*u-1))
    (passes : LimitingLeg ms C P ⟨(e,H),(-u,1)⟩ a t₁)
    (bounces : LimitingLeg ms C P ⟨(e,H),(-u,-1)⟩ b t₂)
    (passesNext : LimitingLeg ms P j a z s₁) (bouncesNext : LimitingLeg ms P k b w s₂) :
    let width := max (ms D).startPoint.1 (ms D).endPoint.1 - min (ms D).startPoint.1 (ms D).endPoint.1
    j=D ∧ k=D ∧ (K-H)*(1+p*p)^2≤2*p*p*u*width ∧
      min (ms D).startPoint.1 (ms D).endPoint.1 < ObtuseWestLaunchEscape.eastLanding p H K ∧
      ObtuseWestLaunchEscape.eastLanding p H K < max (ms D).startPoint.1 (ms D).endPoint.1 := by
  have inset : 0<sideValue p (e,H) := sub_pos.mpr inside
  have pos := passes.2.2.2.1
  have atSupport := side_at_closed_point left passes.2.2.1
  have atLine := congrArg Ray.origin passes.2.2.2.2.1
  change a.origin=advance (e,H) (-u,1) t₁ at atLine
  rw [atLine,sideValue_advance] at atSupport
  have rate : sideValue p (-u,1)<0 :=
    neg_of_mul_neg_right (show t₁*sideValue p (-u,1)<0 by linarith only [atSupport,inset]) pos.le
  have hit : ClosedContact ⟨(e,H),(-u,1)⟩ (ms P) t₁ :=
    ⟨pos,atLine ▸ passes.2.2.1,transverse_to_tilt left rate.ne⟩
  have wedge := rising_left_tilt_enters_wedge (a := ⟨(e,H),(-u,1)⟩) pNeg qPos obtuse high left le_rfl inset one_pos hit
  rw [←passes.2.2.2.2.1] at wedge
  have far₁ : j=D := by
    apply rising_inside_wedge_landing_only_far left right near complete wedge passesNext.2.2.2.1
    have position : z.origin=advance a.origin a.direction s₁ := congrArg Ray.origin passesNext.2.2.2.2.1
    exact position ▸ passesNext.2.2.1
  have far₂ := downward_near_left_rebound_only_far pNeg qPos obtuse shallow left right near
    complete above clearance bounces bouncesNext
  exact ⟨far₁,far₂,direct_left_pair_constrains_upper_span pNeg west levels inside left far
    passes bounces (far₁ ▸ passesNext) (far₂ ▸ bouncesNext)⟩

/-- A sufficiently shallow westward pair from the western end of
the near mirror requires either a far mirror that covers the left
unfolded landings or a long enough left tilt. -/
theorem westward_near_tip_pair_requires_far_coverage_or_left_span {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q e H K u : ℝ} {regionSet : Set Point}
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (high : 0≤H) (levels : H<K) (tipWest : e≤0) (tipInside : p*H<e)
    (west : 0<u) (shallow : 1 < -p*u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ l, l=P ∨ l=Q ∨ l=C ∨ l=D)
    (rightAbove : ∀ z∈(ms Q).closedSegment, 0≤z.2)
    (tip : min (ms C).startPoint.1 (ms C).endPoint.1=e)
    (passes : ConfinedForward ms regionSet C ⟨(e,H),(-u,1)⟩)
    (bounces : ConfinedForward ms regionSet C ⟨(e,H),(-u,-1)⟩) :
    let center := ObtuseWestLaunchEscape.eastLanding p H K
    let L := min (ms P).startPoint.2 (ms P).endPoint.2
    let Z := max (ms P).startPoint.2 (ms P).endPoint.2
    let width := max (ms D).startPoint.1 (ms D).endPoint.1-min (ms D).startPoint.1 (ms D).endPoint.1
    (min (ms D).startPoint.1 (ms D).endPoint.1<center ∧ center<max (ms D).startPoint.1 (ms D).endPoint.1 ∧
      (K-H)*(1+p*p)^2≤2*p*p*u*width) ∨
      2*(K-H)*(e-p*L)≤(e-p*H)*(Z-L) := by
  have westOfRight (z : Point) (closed : z∈(ms Q).closedSegment) : 0≤z.1 := by
    rw [sub_eq_zero.mp (side_at_closed_point right closed)]
    exact mul_nonneg qPos.le (rightAbove z closed)
  have nextWest {i j : Fin n} {r land : Ray} {t : ℝ} (rayWest : r.origin.1≤0)
      (direction : r.direction.1= -u) (leg : LimitingLeg ms i j r land t) :
      land.origin.1<0 := by
    rw [(landing_coordinates leg).1,direction]
    exact add_neg_of_nonpos_of_neg rayWest (mul_neg_of_pos_of_neg leg.2.2.2.1 (neg_neg_of_pos west))
  have chooseFirst {j : Fin n} {a : Ray} {t v : ℝ}
      (step : LimitingLeg ms C j ⟨(e,H),(-u,v)⟩ a t) : j=P ∨ j=D := by
    rcases complete j with h | h | h | h
    · exact .inl h
    · exact ((nextWest tipWest rfl step).not_ge (westOfRight _ (h ▸ step.2.2.1))).elim
    · exact (step.1 h.symm).elim
    · exact .inr h
  obtain ⟨a,ia,ta,startA,labelA,stepsA,_⟩ := passes
  obtain ⟨b,ib,tb,startB,labelB,stepsB,_⟩ := bounces
  have firstB : LimitingLeg ms C (ib 1) ⟨(e,H),(-u,-1)⟩ (b 1) (tb 0) := by
    simpa only [Nat.zero_add,startB,labelB] using stepsB 0
  have downLeft : ib 1=P := (chooseFirst firstB).resolve_right fun h => by
    have level := level_at_closed_point far (h ▸ firstB.2.2.1)
    have downY := (landing_coordinates firstB).2
    change (b 1).origin.2=H+tb 0*(-1) at downY
    linarith only [level,downY,levels,firstB.2.2.2.1]
  have down : LimitingLeg ms C P ⟨(e,H),(-u,-1)⟩ (b 1) (tb 0) := downLeft ▸ firstB
  have firstA : LimitingLeg ms C (ia 1) ⟨(e,H),(-u,1)⟩ (a 1) (ta 0) := by
    simpa only [Nat.zero_add,startA,labelA] using stepsA 0
  rcases chooseFirst firstA with upLeft | upFar
  · have up : LimitingLeg ms C P ⟨(e,H),(-u,1)⟩ (a 1) (ta 0) := upLeft ▸ firstA
    have afterA : LimitingLeg ms P (ia 2) (a 1) (a 2) (ta 1) := by simpa only [upLeft] using stepsA 1
    have afterB : LimitingLeg ms P (ib 2) (b 1) (b 2) (tb 1) := by simpa only [downLeft] using stepsB 1
    have above : 0≤(b 1).origin.2 := by
      have atLeft := sub_eq_zero.mp (side_at_closed_point left down.2.2.1)
      have xNeg : (b 1).origin.1<0 := nextWest tipWest rfl down
      rw [atLeft] at xNeg
      exact (pos_of_mul_neg_right xNeg pNeg.le).le
    obtain ⟨_,_,widthBound,lower,upper⟩ := direct_left_near_branches_force_far_width pNeg qPos obtuse
      high levels tipInside west shallow left right near far complete above (by
        rw [tip,sub_self,mul_zero]
        exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr tipInside)) (sub_pos.mpr shallow))
      up down afterA afterB
    exact .inl ⟨lower,upper,widthBound⟩
  · right
    have up : LimitingLeg ms C D ⟨(e,H),(-u,1)⟩ (a 1) (ta 0) := upFar ▸ firstA
    have afterA : LimitingLeg ms D (ia 2) (a 1) (a 2) (ta 1) := by simpa only [upFar] using stepsA 1
    have atK := level_at_closed_point far up.2.2.1
    have heading : (a 1).direction=(-u,-1) := by
      rw [up.2.2.2.2.1]
      exact reflected_base far (-u) 1
    obtain ⟨farX,farY⟩ := landing_coordinates up
    obtain ⟨nextX,nextY⟩ := landing_coordinates afterA
    rw [heading] at nextX nextY
    change (a 1).origin.1=e+ta 0*(-u) at farX
    change (a 1).origin.2=H+ta 0*1 at farY
    change (a 2).origin.1=(a 1).origin.1+ta 1*(-u) at nextX
    change (a 2).origin.2=(a 1).origin.2+ta 1*(-1) at nextY
    have pastTip : (a 2).origin.1<e := by
      rw [nextX,farX,add_assoc]
      have gap := add_neg (mul_neg_of_pos_of_neg up.2.2.2.1 (neg_neg_of_pos west))
        (mul_neg_of_pos_of_neg afterA.2.2.2.1 (neg_neg_of_pos west))
      linarith only [gap]
    have atLeft : ia 2=P := by
      rcases complete (ia 2) with h | h | h | h
      · exact h
      · exact ((pastTip.trans_le tipWest).not_ge (westOfRight _ (h ▸ afterA.2.2.1))).elim
      · have closed : (a 2).origin∈(ms C).closedSegment := h ▸ afterA.2.2.1
        have atH := level_at_closed_point near closed
        have capBounds := (ObtuseCornerReduction.horizontal_closed near (a 2).origin.1).mp
          (show ((a 2).origin.1,H)∈(ms C).closedSegment from
            (Prod.ext rfl atH : (a 2).origin=((a 2).origin.1,H)) ▸ closed)
        exact (pastTip.not_ge (tip ▸ capBounds.1)).elim
      · exact (afterA.1 h.symm).elim
    have upMember : (a 2).origin∈(ms P).closedSegment := atLeft ▸ afterA.2.2.1
    have onUp := sub_eq_zero.mp (side_at_closed_point left upMember)
    rw [atK] at farY nextY
    have upEq : (a 2).origin.2*(u-p)= -e+(2*K-H)*u := by
      linear_combination -farX-nextX+onUp-u*farY+u*nextY
    obtain ⟨downX,downY⟩ := landing_coordinates down
    change (b 1).origin.1=e+tb 0*(-u) at downX
    change (b 1).origin.2=H+tb 0*(-1) at downY
    have onDown := sub_eq_zero.mp (side_at_closed_point left down.2.2.1)
    have downEq : (b 1).origin.2*(u-p)= -e+H*u := by
      linear_combination -downX+onDown+u*downY
    let L := min (ms P).startPoint.2 (ms P).endPoint.2
    let Z := max (ms P).startPoint.2 (ms P).endPoint.2
    have rate : 0<u-p := sub_pos.mpr (pNeg.trans west)
    have downLow : L*(u-p)≤ -e+H*u := downEq ▸
      mul_le_mul_of_nonneg_right (closed_point_height_bounds down.2.2.1).1 rate.le
    have upHigh : -e+(2*K-H)*u≤Z*(u-p) := upEq ▸
      mul_le_mul_of_nonneg_right (closed_point_height_bounds upMember).2 rate.le
    have gapLow := mul_le_mul_of_nonneg_left downLow (show 0≤e-p*(2*K-H) by
      have gap := mul_neg_of_neg_of_pos pNeg (sub_pos.mpr levels)
      linarith only [gap,tipInside])
    have gapHigh := mul_le_mul_of_nonneg_left upHigh (sub_pos.mpr tipInside).le
    apply le_of_mul_le_mul_right _ rate
    change (2*(K-H)*(e-p*L))*(u-p)≤((e-p*H)*(Z-L))*(u-p)
    have elimAngle : (e-p*(2*K-H))*(-e+H*u)-(e-p*H)*(-e+(2*K-H)*u)=
        -(2*(K-H)*e*(u-p)) := by ring
    nlinarith only [gapLow,gapHigh,elimAngle]

private theorem inward_upward_leg_only_far {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D j : Fin n} {p H t : ℝ} {a b : Ray}
    (left : side (ms P) p 0) (near : base (ms C) H)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (leftOrigin : 0≤sideValue p a.origin) (leftRate : 0<sideValue p a.direction)
    (clearsNear : b.origin.2=H → max (ms C).startPoint.1 (ms C).endPoint.1<b.origin.1)
    (leg : LimitingLeg ms Q j a b t) : j=D := by
  have position : b.origin=advance a.origin a.direction t := congrArg Ray.origin leg.2.2.2.2.1
  have time : 0<t := leg.2.2.2.1
  rcases complete j with rfl | rfl | rfl | atFar
  · have onLine := side_at_closed_point left leg.2.2.1
    rw [position,sideValue_advance] at onLine
    exact ((add_pos_of_nonneg_of_pos leftOrigin (mul_pos time leftRate)).ne' onLine).elim
  · exact (leg.1 rfl).elim
  · have level := level_at_closed_point near leg.2.2.1
    have capBounds := (ObtuseCornerReduction.horizontal_closed near b.origin.1).mp
      (show (b.origin.1,H)∈(ms j).closedSegment from
        (Prod.ext rfl level : b.origin=(b.origin.1,H)) ▸ leg.2.2.1)
    exact ((clearsNear level).not_ge capBounds.2).elim
  · exact atFar

/-- The downward branch from the east near tip clears that tip after
the right reflection as soon as the downward slope ratio exceeds `1/q`. -/
theorem downward_near_right_rebound_only_far_of_product {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D j : Fin n} {p q e H u t s : ℝ} {a b : Ray}
    (pNeg : p<0) (steep : 1<q) (obtuse : 1+p*q≤0) (qu : 1<q*u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (rightAbove : ∀ z∈(ms Q).closedSegment, 0<z.2)
    (tip : max (ms C).startPoint.1 (ms C).endPoint.1=e)
    (first : LimitingLeg ms C Q ⟨(e,H),(u,-1)⟩ a t)
    (second : LimitingLeg ms Q j a b s) : j=D := by
  let den := 1+q*q
  let A := postX q u (-1)
  let B := postY q u (-1)
  have qPos : 0<q := zero_lt_one.trans steep
  have uPos : 0<u := pos_of_mul_pos_right (zero_lt_one.trans qu) qPos.le
  have denPos : 0<den := AcuteCapRates.denom_pos q
  have bPos : 0<B := by
    dsimp only [B,postY]
    nlinarith only [qu,sq_nonneg q]
  have above : 0<a.origin.2 := rightAbove _ first.2.2.1
  have atSupport := side_at_closed_point right first.2.2.1
  have supportX : a.origin.1=q*a.origin.2 := sub_eq_zero.mp atSupport
  have west : 0≤sideValue p a.origin := by
    change 0≤a.origin.1-p*a.origin.2
    rw [supportX,←sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (pNeg.trans qPos).le) above.le
  have wasReflected : a.direction=reflected (ms Q) (u,-1) := congrArg Ray.direction first.2.2.2.2.1
  have heading : a.direction=(A/den,B/den) := wasReflected.trans (reflected_coordinates right u (-1))
  have pRate : 0<sideValue p a.direction := by
    rw [heading]
    change 0<A/den-p*(B/den)
    rw [←mul_div_assoc,←sub_div]
    apply div_pos _ denPos
    apply pos_of_mul_pos_left _ qPos.le
    have balance : q*A+B=den*(q*u-1) := by dsimp [A,B,den,postX,postY]; ring
    have margin := mul_nonneg (show 0≤ - (1+p*q) by linarith only [obtuse]) bPos.le
    nlinarith only [balance,margin,mul_pos denPos (sub_pos.mpr qu)]
  refine inward_upward_leg_only_far left near complete west pRate ?_ second
  intro height
  obtain ⟨firstX,firstY⟩ := landing_coordinates first
  obtain ⟨secondX,secondY⟩ := landing_coordinates second
  rw [heading,height] at secondY
  change a.origin.1=e+t*u at firstX
  change a.origin.2=H+t*(-1) at firstY
  change H=a.origin.2+s*(B/den) at secondY
  have time : s*B=t*den := by
    have difference : s*(B/den)=t := by linarith only [firstY,secondY]
    rw [←difference,mul_assoc,div_mul_cancel₀ _ denPos.ne']
  rw [heading,firstX] at secondX
  change b.origin.1=e+t*u+s*(A/den) at secondX
  have displacement : (b.origin.1-e)*den=t*u*den+s*A := by
    rw [secondX,add_assoc,add_sub_cancel_left,add_mul,mul_assoc s,div_mul_cancel₀ _ denPos.ne']
  have gain : u*B+A=2*(q*u-1)*(u+q) := by dsimp [B,A,postX,postY]; ring
  have gap : (b.origin.1-e)*(den*B)=(t*den)*(u*B+A) := by
    linear_combination B*displacement+A*time
  rw [tip]
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (mul_pos denPos bPos).le
  rw [gap,gain]
  exact mul_pos (mul_pos first.2.2.2.1 denPos)
    (mul_pos (mul_pos (by norm_num) (sub_pos.mpr qu)) (add_pos uPos qPos))

/-- If the upward and downward arms both first meet the right tilt,
the downward arm's rebound can only continue at the far mirror. -/
theorem downward_near_right_rebound_only_far {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D j : Fin n} {p q e H u t s : ℝ} {a b : Ray}
    (pNeg : p<0) (steep : 1<q) (obtuse : 1+p*q≤0) (east : q<u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (rightAbove : ∀ z∈(ms Q).closedSegment, 0<z.2)
    (tip : max (ms C).startPoint.1 (ms C).endPoint.1=e)
    (first : LimitingLeg ms C Q ⟨(e,H),(u,-1)⟩ a t)
    (second : LimitingLeg ms Q j a b s) : j=D := by
  have qPos : 0<q := zero_lt_one.trans steep
  have faster := mul_pos qPos (sub_pos.mpr east)
  have square := mul_pos (sub_pos.mpr steep) (by linarith only [qPos] : 0<q+1)
  have qu : 1<q*u := by nlinarith only [faster,square]
  exact downward_near_right_rebound_only_far_of_product pNeg steep obtuse qu
    left right near complete rightAbove tip first second

private theorem descending_east_near_first_right_and_height {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D j : Fin n} {p q H K e u t s : ℝ} {a b : Ray}
    (pFloor : -1≤p) (pNeg : p<0) (levels : H<K) (eastward : 0≤u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (rightBeyond : ∀ z∈(ms Q).closedSegment, p*z.2<e)
    {i : Fin n} (first : LimitingLeg ms C i ⟨(e,H),(u,-1)⟩ a t)
    (second : LimitingLeg ms i j a b s) :
    i=Q ∧ t*(q+u)=q*H-e ∧ a.origin.2*(q+u)=e+H*u := by
  obtain ⟨x,y⟩ := landing_coordinates first
  change a.origin.1=e+t*u at x
  change a.origin.2=H+t*(-1) at y
  have below : a.origin.2<H := by linarith only [y,first.2.2.2.1]
  have firstRight : i=Q := by
    rcases complete i with hitP | hitQ | hitC | hitD
    · exfalso
      have leftLeg : LimitingLeg ms C P ⟨(e,H),(u,-1)⟩ a t := hitP ▸ first
      have atLeft := sub_eq_zero.mp (side_at_closed_point left leftLeg.2.2.1)
      have heading : a.direction=reflected (ms P) (u,-1) := congrArg Ray.direction leftLeg.2.2.2.2.1
      have square : p*p≤1 := by
        nlinarith only [mul_nonneg (show 0≤1+p by linarith only [pFloor])
          (show 0≤1-p by linarith only [pNeg])]
      have down : postY p u (-1)≤0 := by
        dsimp only [postY]
        nlinarith only [square,mul_nonpos_of_nonpos_of_nonneg pNeg.le eastward]
      have nonrising : a.direction.2≤0 := by
        rw [heading,reflected_coordinates left]
        exact div_nonpos_of_nonpos_of_nonneg down (AcuteCapRates.denom_pos p).le
      have nextLow : b.origin.2≤a.origin.2 := by
        rw [(landing_coordinates second).2]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos second.2.2.2.1.le nonrising)
      rcases complete j with nextP | nextQ | nextC | nextD
      · exact second.1 (hitP.trans nextP.symm)
      · have bLeft := rightBeyond _ (nextQ ▸ second.2.2.1)
        have past := mul_le_mul_of_nonpos_left nextLow pNeg.le
        linarith only [bLeft,past,atLeft,x,mul_nonneg first.2.2.2.1.le eastward]
      · exact (nextLow.trans_lt below).ne (level_at_closed_point near (nextC ▸ second.2.2.1))
      · exact ((nextLow.trans_lt below).trans levels).ne
          (level_at_closed_point far (nextD ▸ second.2.2.1))
    · exact hitQ
    · exact (first.1 hitC.symm).elim
    · exact ((below.trans levels).ne (level_at_closed_point far (hitD ▸ first.2.2.1))).elim
  have onLine := sub_eq_zero.mp (side_at_closed_point right (firstRight ▸ first.2.2.1))
  exact ⟨firstRight,by linear_combination -x+q*y+onLine,
    by linear_combination x+u*y-onLine⟩

private theorem open_tilt_point_above_bottom {m : Mirror} {q : ℝ} {z : Point}
    (right : side m q 0) (contact : z∈m.reflectingSegment) :
    min m.startPoint.2 m.endPoint.2<z.2 := by
  obtain ⟨s,sPos,sLess,point⟩ := contact
  have distinct : m.startPoint.2≠m.endPoint.2 := fun eq =>
    m.nondegenerate (Prod.ext (by rw [right.1,right.2,eq]) eq)
  have position := congrArg Prod.snd point
  dsimp only [advance,Mirror.tangent] at position
  rcases lt_or_gt_of_ne distinct with lower | higher
  · rw [min_eq_left lower.le]
    nlinarith only [position,mul_pos sPos (sub_pos.mpr lower)]
  · rw [min_eq_right higher.le]
    nlinarith only [position,mul_pos (sub_pos.mpr sLess) (sub_pos.mpr higher)]

/-- The backward branch from an upward-westward arrival at the east
near tip has to clear the bottom of the right tilt. If its first
rebound goes to the far mirror, its landing must fit west of the tip.
Together these tests bound its normalized downward slope from both sides. -/
theorem east_near_backward_branch_requires_right_and_far_slope_bounds {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K east e u : ℝ}
    (pFloor : -1≤p) (pNeg : p<0) (steep : 1<q) (wide : 1+p*q≤0)
    (high : 0<H) (levels : H<K) (eastTip : 0≤e) (tipInside : e<q*H)
    (eastward : 0≤u) (eastBound : east≤q*K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (rightAbove : ∀ z∈(ms Q).closedSegment, 0<z.2)
    (tip : max (ms C).startPoint.1 (ms C).endPoint.1=e)
    (short : max (ms D).startPoint.1 (ms D).endPoint.1≤e)
    (backwardPath : AperiodicTipBranch ms (region p east K) C ⟨(e,H),(u,-1)⟩) :
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    let gap := q*H-e
    q*L-e<(H-L)*u ∧ (2*q*gap+(K-H)*(q*q-1))*u<2*gap+2*q*(K-H) := by
  obtain ⟨r,i,t,initial,label,steps,inside,transverse,noTips,_⟩ := backwardPath
  have qPos : 0<q := zero_lt_one.trans steep
  have qSquare : 0<q*q-1 := by nlinarith only [steep,sq_nonneg (q-1)]
  have first : LimitingLeg ms C (i 1) ⟨(e,H),(u,-1)⟩ (r 1) (t 0) := by
    simpa only [initial,label,Nat.zero_add] using steps 0
  have second := steps 1
  have rightBeyond (z : Point) (on : z∈(ms Q).closedSegment) : p*z.2<e :=
    (mul_neg_of_neg_of_pos pNeg (rightAbove z on)).trans_le eastTip
  obtain ⟨atRight,time,height⟩ := descending_east_near_first_right_and_height pFloor pNeg
    levels eastward left right near far complete rightBeyond first second
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let g := q*H-e
  let h := K-H
  have gPos : 0<g := sub_pos.mpr tipInside
  have hPos : 0<h := sub_pos.mpr levels
  have openLanding (k : ℕ) : (r (k+1)).origin∈(ms (i (k+1))).reflectingSegment := by
    have hit := (exact_tip_branch_flights steps transverse noTips k).2
    have land := congrArg Ray.origin (steps k).2.2.2.2.1
    exact land ▸ hit.2.1
  change q*L-e<(H-L)*u ∧ (2*q*g+h*(q*q-1))*u<2*g+2*q*h
  constructor
  · have contact : (r 1).origin∈(ms Q).reflectingSegment := atRight ▸ openLanding 0
    have low : L<(r 1).origin.2 := open_tilt_point_above_bottom right contact
    nlinarith only [height,mul_lt_mul_of_pos_right low (add_pos_of_pos_of_nonneg qPos eastward)]
  · by_cases quickly : 1<q*u
    · have firstQ : LimitingLeg ms C Q ⟨(e,H),(u,-1)⟩ (r 1) (t 0) := atRight ▸ first
      have secondQ : LimitingLeg ms Q (i 2) (r 1) (r 2) (t 1) := by simpa only [atRight] using second
      have atFar := downward_near_right_rebound_only_far_of_product pNeg steep wide quickly
        left right near complete rightAbove tip firstQ secondQ
      let A := postX q u (-1)
      let B := postY q u (-1)
      let d := 1+q*q
      have dPos : 0<d := AcuteCapRates.denom_pos q
      have bPos : 0<B := by dsimp only [B,postY]; nlinarith only [quickly,qSquare]
      have head : (r 1).direction=(A/d,B/d) := by
        rw [firstQ.2.2.2.2.1]
        exact reflected_coordinates right u (-1)
      obtain ⟨firstX,firstY⟩ := landing_coordinates first
      obtain ⟨nextX,nextY⟩ := landing_coordinates second
      have level := level_at_closed_point far (atFar ▸ second.2.2.1)
      change (r 1).origin.1=e+t 0*u at firstX
      change (r 1).origin.2=H+t 0*(-1) at firstY
      rw [head,firstX] at nextX
      rw [head,firstY,level] at nextY
      change (r 2).origin.1=e+t 0*u+t 1*(A/d) at nextX
      change K=H+t 0*(-1)+t 1*(B/d) at nextY
      have xTime : ((r 2).origin.1-e-t 0*u)*d=t 1*A := by
        rw [nextX]
        ring_nf
        field_simp [dPos.ne']
      have yTime : (h+t 0)*d=t 1*B := by
        have rise : h+t 0=t 1*(B/d) := by dsimp [h]; linarith only [nextY]
        rw [rise,mul_assoc,div_mul_cancel₀ _ dPos.ne']
      have changeX : ((r 2).origin.1-e)*B=t 0*(u*B+A)+h*A := by
        apply mul_right_cancel₀ dPos.ne'
        linear_combination B*xTime-A*yTime
      have turn : u*B+A=2*(q*u-1)*(q+u) := by dsimp [A,B,postX,postY]; ring
      have shortLanding : (r 2).origin.1<e := by
        have member : ((r 2).origin.1,K)∈(ms D).reflectingSegment := by
          have hit : (r 2).origin∈(ms D).reflectingSegment := atFar ▸ openLanding 1
          simpa only [←level,Prod.eta] using hit
        exact ((ObtuseFarClip.horizontal_open far _).mp member).2.trans_le short
      rw [turn,show t 0*(2*(q*u-1)*(q+u))=2*(q*u-1)*g by
        calc
          _ = 2*(q*u-1)*(t 0*(q+u)) := by ring
          _ = _ := by rw [time],show A=(q*q-1)*u-2*q by dsimp [A,postX]; ring] at changeX
      nlinarith only [changeX,mul_neg_of_neg_of_pos (sub_neg.mpr shortLanding) bPos]
    · have shallow : q*u≤1 := le_of_not_gt quickly
      have xBound := mul_le_mul_of_nonneg_left shallow (mul_nonneg (by norm_num : (0:ℝ)≤2) gPos.le)
      have yBound := mul_le_mul_of_nonneg_left shallow (mul_nonneg hPos.le qSquare.le)
      have extra := mul_pos hPos (show 0<q*q+1 by positivity)
      apply lt_of_mul_lt_mul_right _ qPos.le
      nlinarith only [xBound,yBound,extra,mul_le_mul_of_nonneg_right xBound qPos.le]

#print axioms downward_near_right_rebound_only_far_of_product
#print axioms east_near_backward_branch_requires_right_and_far_slope_bounds

/-- The east near tip admits no exact triple when reaching the right
mirror above its lower tip requires a greater slope than the reflected
path can use to stay within the far mirror's east extent. -/
theorem short_far_east_near_exact_triple_excluded_by_right_bottom {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K east e : ℝ} {v : Point}
    (pFloor : -1≤p) (pNeg : p<0) (steep : 1<q) (wide : 1+p*q≤0)
    (high : 0<H) (levels : H<K) (eastTip : 0≤e) (tipInside : e<q*H) (eastBound : east≤q*K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (rightAbove : ∀ z∈(ms Q).closedSegment, 0<z.2)
    (nearInside : ∀ y∈(ms C).closedSegment, 0<sideValue p y ∧ sideValue q y<0)
    (tip : max (ms C).startPoint.1 (ms C).endPoint.1=e)
    (short : max (ms D).startPoint.1 (ms D).endPoint.1≤e)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2<H)
    (incompatible :
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      let gap := q*H-e
      (H-L)*(2*gap+2*q*(K-H))≤(2*q*gap+(K-H)*(q*q-1))*(q*L-e))
    (passes : AperiodicTipBranch ms (region p east K) C ⟨(e,H),v⟩)
    (reflects : AperiodicTipBranch ms (region p east K) C ⟨(e,H),reflected (ms C) v⟩)
    (backwards : AperiodicTipBranch ms (region p east K) C ⟨(e,H),(-v.1,-v.2)⟩) : False := by
  obtain ⟨rises,westward⟩ := east_short_far_forces_upward_westward_near_triple pNeg steep.le
    wide high.le left right near far complete nearInside short passes reflects backwards
  let u := -v.1/v.2
  have positive : 0<u := div_pos (neg_pos.mpr westward) rises
  have scaled := scale_aperiodic_tip_branch (one_div_pos.mpr rises) backwards
  have x : (1/v.2)*(-v.1)=u := by dsimp [u]; ring
  have y : (1/v.2)*(-v.2)= -1 := by field_simp [rises.ne']
  have branch : AperiodicTipBranch ms (region p east K) C ⟨(e,H),(u,-1)⟩ := by
    simpa only [ObtuseHorizontalFrequency.rescale,x,y] using scaled
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let g := q*H-e
  let h := K-H
  let A := 2*q*g+h*(q*q-1)
  let B := 2*g+2*q*h
  have cuts : (H-L)*B≤A*(q*L-e) := incompatible
  have constraints : q*L-e<(H-L)*u ∧ A*u<B :=
    east_near_backward_branch_requires_right_and_far_slope_bounds pFloor pNeg steep wide high levels
      eastTip tipInside positive.le eastBound left right near far complete rightAbove tip short branch
  have qPos : 0<q := zero_lt_one.trans steep
  have qSquare : 0<q*q-1 := by nlinarith only [steep,sq_nonneg (q-1)]
  have aPos : 0<A := by dsimp [A,g,h]; positivity
  have upper := mul_lt_mul_of_pos_left constraints.2 (sub_pos.mpr low)
  have lower := mul_lt_mul_of_pos_left constraints.1 aPos
  nlinarith only [cuts,upper,lower]

#print axioms short_far_east_near_exact_triple_excluded_by_right_bottom

/-- The incompatible slope bounds are equivalent to a cutoff on how
far below the near mirror the right mirror's bottom can lie. -/
theorem east_near_slope_bounds_incompatible_iff_right_bottom_high
    {q H K e L : ℝ} (qPos : 0<q) (tipInside : e<q*H) (levels : H<K) :
    let g := q*H-e
    let h := K-H
    (H-L)*(2*g+2*q*h)≤(2*q*g+h*(q*q-1))*(q*L-e) ↔
      H-L≤g*(2*q*g+h*(q*q-1))/((1+q*q)*(2*g+q*h)) := by
  dsimp only
  have gPos : 0<q*H-e := sub_pos.mpr tipInside
  have hPos : 0<K-H := sub_pos.mpr levels
  have denom : 0<(1+q*q)*(2*(q*H-e)+q*(K-H)) := by positivity
  rw [le_div_iff₀ denom]
  constructor <;> intro bound <;> nlinarith only [bound]

#print axioms east_near_slope_bounds_incompatible_iff_right_bottom_high

/-- With the lower-right routes and the east near tip excluded, a
regular hypothetical trap has arbitrarily deep exact first arrivals
at the west near tip in every open launch interval. -/
theorem regular_trap_forces_west_near_tip_under_east_and_lower_right_cutoffs
    {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pFloor : -1≤p) (pNeg : p<0) (qSteep : 1<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (leftOf : p*y<x) (rightOf : x<q*y)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (apex : (0,0)∈(ms P).reflectingSegment)
    (supports : ∀ j k, j≠k → MirrorSeparation.DistinctSupports (ms j) (ms k))
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (regular : MirrorActualTipDirections.RegularFirstTipSource ms (x,y))
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    (Lpos : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2<H)
    (highQ : H<max (ms Q).startPoint.2 (ms Q).endPoint.2)
    (steep : 2*q*(-p)≤q*q-1)
    (cuts : ObtuseBackwardLowerRightReturn.lowerRightRouteCutoffs ms Q C D p q H K)
    (nearInside : ∀ z∈(ms C).closedSegment, 0<sideValue p z ∧ sideValue q z<0)
    (eastTip : 0≤max (ms C).startPoint.1 (ms C).endPoint.1)
    (tipInside : max (ms C).startPoint.1 (ms C).endPoint.1<q*H)
    (short : max (ms D).startPoint.1 (ms D).endPoint.1≤max (ms C).startPoint.1 (ms C).endPoint.1)
    (incompatible :
      let e := max (ms C).startPoint.1 (ms C).endPoint.1
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      let g := q*H-e
      (H-L)*(2*g+2*q*(K-H))≤(2*q*g+(K-H)*(q*q-1))*(q*L-e))
    {lo hi : ℝ} (interval : lo<hi) (horizon : ℕ) :
    let R := region p (q*min K (max (ms Q).startPoint.2 (ms Q).endPoint.2)) K
    ∃ u∈Set.Ioo lo hi, ∃ (word : List (Fin n)) (a : Ray) (t : ℝ),
      horizon<word.length ∧ FirstEndpoint ms ⟨(x,y),(1,u)⟩ word a C t ∧
      advance a.origin a.direction t=(min (ms C).startPoint.1 (ms C).endPoint.1,H) ∧
      AperiodicTipBranch ms R C (along a t) ∧
      AperiodicTipBranch ms R C (afterHit a (ms C) t) ∧
      AperiodicTipBranch ms R C (backward (along a t)) := by
  let e := max (ms C).startPoint.1 (ms C).endPoint.1
  let w := min (ms C).startPoint.1 (ms C).endPoint.1
  let east := q*min K (max (ms Q).startPoint.2 (ms Q).endPoint.2)
  let R := region p east K
  have qPos : 0<q := zero_lt_one.trans qSteep
  obtain ⟨u,angle,word,a,t,deep,event,passes,reflects,reverses⟩ :=
    MirrorActualTipDirections.regular_obtuse_trap_has_late_near_tip_triples_under_route_cutoffs
      ms P Q C D p q H K x y pNeg qPos wide height below levels leftOf rightOf complete
      left right near far apex supports apart regular trapped Lpos low highQ steep cuts interval horizon
  have atEastOrWest : advance a.origin a.direction t=(e,H) ∨
      advance a.origin a.direction t=(w,H) := by
    rcases le_total (ms C).startPoint.1 (ms C).endPoint.1 with ordered | ordered
    · rcases event.endpoint with starts | ends
      · exact .inr (starts.trans (Prod.ext (min_eq_left ordered).symm near.1))
      · exact .inl (ends.trans (Prod.ext (max_eq_right ordered).symm near.2))
    · rcases event.endpoint with starts | ends
      · exact .inl (starts.trans (Prod.ext (max_eq_left ordered).symm near.1))
      · exact .inr (ends.trans (Prod.ext (min_eq_right ordered).symm near.2))
  have west := atEastOrWest.resolve_left (fun lands => by
    have eastBound : east≤q*K := mul_le_mul_of_nonneg_left (min_le_left _ _) qPos.le
    have rightAbove (z : Point) (contact : z∈(ms Q).closedSegment) : 0<z.2 :=
      Lpos.trans_le (closed_point_height_bounds contact).1
    apply short_far_east_near_exact_triple_excluded_by_right_bottom pFloor pNeg qSteep wide
      (height.trans below) levels eastTip tipInside eastBound left right near far complete
      rightAbove nearInside rfl short low incompatible (v := a.direction)
    · simpa only [along,lands] using passes
    · simpa only [afterHit,lands] using reflects
    · simpa [backward,along,lands,ObtuseHorizontalFrequency.rescale] using reverses)
  exact ⟨u,angle,word,a,t,deep,event,west,passes,reflects,reverses⟩

#print axioms regular_trap_forces_west_near_tip_under_east_and_lower_right_cutoffs

/-- The upward-westward branch either meets the far cap directly within
the wedge or reaches it after the left reflection. The two alternatives
give separate upper bounds on the same normalized slope. -/
theorem rising_west_near_needs_direct_or_reflected_far_slope_bound {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K east e u : ℝ}
    (pNeg : p<0) (pShallow : p*p≤1) (qPos : 0<q) (wide : 1+p*q≤0)
    (high : 0<H) (levels : H<K) (west : 0<u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ j, j=P ∨ j=Q ∨ j=C ∨ j=D)
    (nearInside : ∀ z∈(ms C).closedSegment, 0<sideValue p z ∧ sideValue q z<0)
    (short : max (ms D).startPoint.1 (ms D).endPoint.1≤e)
    (passes : ConfinedForward ms (region p east K) C ⟨(e,H),(-u,1)⟩) :
    (K-H)*u≤e-p*K ∨ ((1-p*p)*(K-H)+2*p*(e-p*H))*u≤ -2*p*(K-H)+2*(e-p*H) := by
  obtain ⟨r,i,t,initial,label,legs,inside⟩ := passes
  have first : LimitingLeg ms C (i 1) ⟨(e,H),(-u,1)⟩ (r 1) (t 0) := by
    simpa only [initial,label,Nat.zero_add] using legs 0
  have second := legs 1
  obtain ⟨x₁,y₁⟩ := landing_coordinates first
  change (r 1).origin.1=e+t 0*(-u) at x₁
  change (r 1).origin.2=H+t 0*1 at y₁
  rcases near_upward_limiting_legs_reach_far pNeg qPos wide high.le left right near complete
    nearInside one_pos first second with farFirst | ⟨tiltFirst,farSecond⟩
  · have atK := level_at_closed_point far (farFirst ▸ first.2.2.1)
    have inset : p*(r 1).origin.2≤(r 1).origin.1 := (inside 1).2.2.1
    left
    rw [atK] at y₁ inset
    have time : t 0=K-H := by linarith only [y₁]
    rw [time] at x₁
    linarith only [x₁,inset]
  · right
    have firstLeft : i 1=P := tiltFirst.resolve_right (by
      intro firstRight
      have edge := sub_eq_zero.mp (side_at_closed_point right (firstRight ▸ first.2.2.1))
      have inset : e-q*H<0 := (nearInside _ first.2.1).2
      have decreases := mul_pos first.2.2.2.1 (add_pos west qPos)
      rw [x₁,y₁] at edge
      nlinarith only [edge,inset,decreases])
    have onLeft := sub_eq_zero.mp (side_at_closed_point left (firstLeft ▸ first.2.2.1))
    have firstTime : t 0*(u+p)=e-p*H := by linear_combination x₁-p*y₁-onLeft
    let A := postX p (-u) 1
    let B := postY p (-u) 1
    let d := 1+p*p
    have dPos : 0<d := AcuteCapRates.denom_pos p
    have bPos : 0<B := by
      dsimp [B,postY]
      nlinarith only [pShallow,mul_neg_of_neg_of_pos pNeg west]
    have direction : (r 1).direction=(A/d,B/d) := by
      rw [first.2.2.2.2.1,firstLeft]
      exact reflected_coordinates left (-u) 1
    obtain ⟨x₂,y₂⟩ := landing_coordinates second
    have onFar : (r 2).origin∈(ms D).closedSegment := farSecond ▸ second.2.2.1
    have atK := level_at_closed_point far onFar
    have upper : (r 2).origin.1≤e := by
      have horizontal : ((r 2).origin.1,K)∈(ms D).closedSegment := by
        simpa only [←atK,Prod.eta] using onFar
      exact ((ObtuseCornerReduction.horizontal_closed far _).mp horizontal).2.trans short
    rw [direction,x₁] at x₂
    rw [direction,y₁,atK] at y₂
    change (r 2).origin.1=e+t 0*(-u)+t 1*(A/d) at x₂
    change K=H+t 0*1+t 1*(B/d) at y₂
    have xTime : ((r 2).origin.1-e+t 0*u)*d=t 1*A := by
      rw [x₂]
      ring_nf
      field_simp [dPos.ne']
    have yTime : (K-H-t 0)*d=t 1*B := by
      have rise : K-H-t 0=t 1*(B/d) := by linarith only [y₂]
      rw [rise,mul_assoc,div_mul_cancel₀ _ dPos.ne']
    have projected : ((r 2).origin.1-e)*B=(K-H)*A-t 0*(u*B+A) := by
      apply mul_right_cancel₀ dPos.ne'
      linear_combination B*xTime-A*yTime
    have gain : u*B+A=2*(1-p*u)*(u+p) := by dsimp [A,B,postX,postY]; ring
    rw [gain,show t 0*(2*(1-p*u)*(u+p))=2*(1-p*u)*(e-p*H) by
        calc
          _ = 2*(1-p*u)*(t 0*(u+p)) := by ring
          _ = _ := by rw [firstTime]] at projected
    dsimp only [A,postX] at projected
    nlinarith only [projected,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr upper) bPos.le]

#print axioms rising_west_near_needs_direct_or_reflected_far_slope_bound

/-- In the west-tip layout range, the right mirror imposes a strict
lower bound on the heading ratio. When that bound exceeds both far
route upper bounds, the exact three-way arrival is impossible. -/
theorem short_far_west_near_exact_triple_excluded_by_slope_conflict {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K east e : ℝ} {v : Point}
    (pFloor : -1≤p) (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0)
    (high : 0<H) (levels : H<K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (nearInside : ∀ y∈(ms C).closedSegment, 0<sideValue p y ∧ sideValue q y<0)
    (short : max (ms D).startPoint.1 (ms D).endPoint.1≤e)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2<H)
    (inset : p*min (ms Q).startPoint.2 (ms Q).endPoint.2<e)
    (reflectedRate : 0<(1-p*p)*(K-H)+2*p*(e-p*H))
    (directConflict :
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      (H-L)*(e-p*K)≤(K-H)*(q*L-e))
    (reflectConflict :
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      (H-L)*(-2*p*(K-H)+2*(e-p*H))≤((1-p*p)*(K-H)+2*p*(e-p*H))*(q*L-e))
    (passes : AperiodicTipBranch ms (region p east K) C ⟨(e,H),v⟩)
    (reflects : AperiodicTipBranch ms (region p east K) C ⟨(e,H),reflected (ms C) v⟩)
    (backwards : AperiodicTipBranch ms (region p east K) C ⟨(e,H),(-v.1,-v.2)⟩) : False := by
  obtain ⟨rises,westward⟩ := east_short_far_forces_upward_westward_near_triple pNeg steep wide
    high.le left right near far complete nearInside short passes reflects backwards
  let u := -v.1/v.2
  have positive : 0<u := div_pos (neg_pos.mpr westward) rises
  have speed : 0<1/v.2 := one_div_pos.mpr rises
  have westX : (1/v.2)*v.1= -u := by dsimp [u]; ring
  have eastX : (1/v.2)*(-v.1)=u := by dsimp [u]; ring
  have upY : (1/v.2)*v.2=1 := by field_simp
  have downY : (1/v.2)*(-v.2)= -1 := by field_simp
  have forwardPath : ConfinedForward ms (region p east K) C ⟨(e,H),(-u,1)⟩ := by
    obtain ⟨r,i,t,start,label,legs,inside,_⟩ := scale_aperiodic_tip_branch speed passes
    exact ⟨r,i,t,by simpa only [ObtuseHorizontalFrequency.rescale,westX,upY] using start,
      label,legs,inside⟩
  have backwardPath : AperiodicTipBranch ms (region p east K) C ⟨(e,H),(u,-1)⟩ := by
    simpa only [ObtuseHorizontalFrequency.rescale,eastX,downY] using
      scale_aperiodic_tip_branch speed backwards
  obtain ⟨r,i,t,initial,label,steps,_,transverse,noTips,_⟩ := backwardPath
  have first : LimitingLeg ms C (i 1) ⟨(e,H),(u,-1)⟩ (r 1) (t 0) := by
    simpa only [initial,label,Nat.zero_add] using steps 0
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  have rightBeyond (z : Point) (on : z∈(ms Q).closedSegment) : p*z.2<e :=
    (mul_le_mul_of_nonpos_left (closed_point_height_bounds on).1 pNeg.le).trans_lt inset
  obtain ⟨atRight,_,height⟩ := descending_east_near_first_right_and_height pFloor pNeg levels
    positive.le left right near far complete rightBeyond first (steps 1)
  have rightHit := (exact_tip_branch_flights steps transverse noTips 0).2
  have land := congrArg Ray.origin (steps 0).2.2.2.2.1
  have contact : (r 1).origin∈(ms Q).reflectingSegment := atRight ▸ (land ▸ rightHit.2.1)
  have bottom : L<(r 1).origin.2 := open_tilt_point_above_bottom right contact
  have qPos : 0<q := zero_lt_one.trans_le steep
  have lower : q*L-e<(H-L)*u := by
    nlinarith only [height,mul_lt_mul_of_pos_right bottom (add_pos qPos positive)]
  have pShallow : p*p≤1 := by
    nlinarith only [mul_nonneg (show 0≤1+p by linarith only [pFloor])
      (show 0≤1-p by linarith only [pNeg])]
  rcases rising_west_near_needs_direct_or_reflected_far_slope_bound pNeg pShallow qPos wide high
    levels positive left right near far complete nearInside short forwardPath with direct | reflected
  · have up := mul_le_mul_of_nonneg_left direct (sub_nonneg.mpr low.le)
    have strict := mul_lt_mul_of_pos_left lower (sub_pos.mpr levels)
    nlinarith only [directConflict,up,strict]
  · have up := mul_le_mul_of_nonneg_left reflected (sub_nonneg.mpr low.le)
    have strict := mul_lt_mul_of_pos_left lower reflectedRate
    nlinarith only [reflectConflict,up,strict]

#print axioms short_far_west_near_exact_triple_excluded_by_slope_conflict

/-- The lower-right, east near and west near exclusions together give
an escaping launch at every source satisfying the regularity assumption
in this range of four-mirror layouts. -/
theorem reflecting_escape_under_three_tip_route_cutoffs
    {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (p q H K x y : ℝ) (pFloor : -1≤p) (pNeg : p<0) (qSteep : 1<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (leftOf : p*y<x) (rightOf : x<q*y)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (apex : (0,0)∈(ms P).reflectingSegment)
    (supports : ∀ j k, j≠k → MirrorSeparation.DistinctSupports (ms j) (ms k))
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (regular : MirrorActualTipDirections.RegularFirstTipSource ms (x,y))
    (Lpos : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2<H)
    (highQ : H<max (ms Q).startPoint.2 (ms Q).endPoint.2)
    (steep : 2*q*(-p)≤q*q-1)
    (cuts : ObtuseBackwardLowerRightReturn.lowerRightRouteCutoffs ms Q C D p q H K)
    (nearInside : ∀ z∈(ms C).closedSegment, 0<sideValue p z ∧ sideValue q z<0)
    (eastTip : 0≤max (ms C).startPoint.1 (ms C).endPoint.1)
    (tipInside : max (ms C).startPoint.1 (ms C).endPoint.1<q*H)
    (farWest : max (ms D).startPoint.1 (ms D).endPoint.1≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (eastConflict :
      let e := max (ms C).startPoint.1 (ms C).endPoint.1
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      let g := q*H-e
      (H-L)*(2*g+2*q*(K-H))≤(2*q*g+(K-H)*(q*q-1))*(q*L-e))
    (westInset : p*min (ms Q).startPoint.2 (ms Q).endPoint.2<min (ms C).startPoint.1 (ms C).endPoint.1)
    (westRate :
      let w := min (ms C).startPoint.1 (ms C).endPoint.1
      0<(1-p*p)*(K-H)+2*p*(w-p*H))
    (westDirectConflict :
      let w := min (ms C).startPoint.1 (ms C).endPoint.1
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      (H-L)*(w-p*K)≤(K-H)*(q*L-w))
    (westReflectConflict :
      let w := min (ms C).startPoint.1 (ms C).endPoint.1
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      (H-L)*(-2*p*(K-H)+2*(w-p*H))≤((1-p*p)*(K-H)+2*p*(w-p*H))*(q*L-w)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  have farShort : max (ms D).startPoint.1 (ms D).endPoint.1≤max (ms C).startPoint.1 (ms C).endPoint.1 :=
    farWest.trans min_le_max
  obtain ⟨u,_,word,a,t,_,_,west,passes,reflects,reverses⟩ :=
    regular_trap_forces_west_near_tip_under_east_and_lower_right_cutoffs ms P Q C D p q H K x y
      pFloor pNeg qSteep wide height below levels leftOf rightOf complete left right near far
      apex supports apart regular trapped Lpos low highQ steep cuts nearInside eastTip tipInside
      farShort eastConflict (lo := 0) (hi := 1) zero_lt_one 0
  apply short_far_west_near_exact_triple_excluded_by_slope_conflict pFloor pNeg qSteep.le wide
    (height.trans below) levels left right near far complete nearInside farWest low westInset
    westRate westDirectConflict westReflectConflict (v := a.direction)
  · simpa only [along,west] using passes
  · simpa only [afterHit,west] using reflects
  · simpa [backward,along,west,ObtuseHorizontalFrequency.rescale] using reverses

#print axioms reflecting_escape_under_three_tip_route_cutoffs

/-- If the upward and downward branches from the right end both
visit the right tilt directly, their next mirrors are both far and
that mirror has to span their two separated landing points. -/
theorem direct_right_near_branches_force_far_width {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D j k : Fin n} {p q e H K u t₁ t₂ s₁ s₂ : ℝ} {a b z w : Ray}
    (pNeg : p<0) (steep : 1<q) (obtuse : 1+p*q≤0) (high : 0≤H) (levels : H<K) (inside : e<q*H)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ l, l=P ∨ l=Q ∨ l=C ∨ l=D)
    (rightAbove : ∀ z∈(ms Q).closedSegment, 0<z.2)
    (tip : max (ms C).startPoint.1 (ms C).endPoint.1=e)
    (passes : LimitingLeg ms C Q ⟨(e,H),(u,1)⟩ a t₁)
    (bounces : LimitingLeg ms C Q ⟨(e,H),(u,-1)⟩ b t₂)
    (passesNext : LimitingLeg ms Q j a z s₁) (bouncesNext : LimitingLeg ms Q k b w s₂) :
    let width := max (ms D).startPoint.1 (ms D).endPoint.1 - min (ms D).startPoint.1 (ms D).endPoint.1
    q<u ∧ j=D ∧ k=D ∧ (K-H)*(1+q*q)^2≤2*q*q*u*width ∧
      min (ms D).startPoint.1 (ms D).endPoint.1 < ObtuseWestLaunchEscape.eastLanding q H K ∧
      ObtuseWestLaunchEscape.eastLanding q H K < max (ms D).startPoint.1 (ms D).endPoint.1 := by
  have qPos : 0<q := zero_lt_one.trans steep
  have inset : sideValue q (e,H)<0 := sub_neg.mpr inside
  have pos := passes.2.2.2.1
  have atSupport := side_at_closed_point right passes.2.2.1
  have atLine := congrArg Ray.origin passes.2.2.2.2.1
  change a.origin=advance (e,H) (u,1) t₁ at atLine
  rw [atLine,sideValue_advance] at atSupport
  have rate : 0<sideValue q (u,1) :=
    pos_of_mul_pos_right (show 0<t₁*sideValue q (u,1) by linarith only [atSupport,inset]) pos.le
  have east : q<u := by dsimp [sideValue] at rate; linarith only [rate]
  have hit : ClosedContact ⟨(e,H),(u,1)⟩ (ms Q) t₁ :=
    ⟨pos,atLine ▸ passes.2.2.1,transverse_to_tilt right rate.ne'⟩
  have wedge := rising_right_tilt_enters_wedge (a := ⟨(e,H),(u,1)⟩) pNeg qPos obtuse high right le_rfl inset one_pos hit
  rw [←passes.2.2.2.2.1] at wedge
  have far₁ : j=D := inward_upward_leg_only_far left near complete wedge.2.1 wedge.2.2.2.2.1 (by
      intro height
      have y := (landing_coordinates passesNext).2
      rw [height] at y
      exact ((wedge.1.trans_lt (lt_add_of_pos_right _
        (mul_pos passesNext.2.2.2.1 wedge.2.2.2.1))).ne y).elim) passesNext
  have far₂ : k=D := downward_near_right_rebound_only_far pNeg steep obtuse east left right near complete
    rightAbove tip bounces bouncesNext
  exact ⟨east,far₁,far₂,direct_right_pair_constrains_upper_span steep east levels inside right far
    passes bounces (far₁ ▸ passesNext) (far₂ ▸ bouncesNext)⟩

/-- At the rightmost lower endpoint a pair of confined eastward
continuations requires either coverage of one fixed far coordinate
or a minimum span on the right tilted mirror. Those two restrictions
are independent of the arrival angle. -/
theorem eastward_near_tip_pair_requires_far_coverage_or_right_span {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q e H K east u : ℝ}
    (pFloor : -1≤p) (pNeg : p<0) (steep : 1<q) (obtuse : 1+p*q≤0)
    (high : 0<H) (levels : H<K) (tipEast : 0≤e) (tipInside : e<q*H) (eastward : 0<u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ l, l=P ∨ l=Q ∨ l=C ∨ l=D)
    (rightAbove : ∀ z∈(ms Q).closedSegment, 0<z.2)
    (tip : max (ms C).startPoint.1 (ms C).endPoint.1=e) (eastBound : east≤q*K)
    (passes : ConfinedForward ms (region p east K) C ⟨(e,H),(u,1)⟩)
    (bounces : ConfinedForward ms (region p east K) C ⟨(e,H),(u,-1)⟩) :
    let center := ObtuseWestLaunchEscape.eastLanding q H K
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    let Z := max (ms Q).startPoint.2 (ms Q).endPoint.2
    let width := max (ms D).startPoint.1 (ms D).endPoint.1-min (ms D).startPoint.1 (ms D).endPoint.1
    (min (ms D).startPoint.1 (ms D).endPoint.1<center ∧ center<max (ms D).startPoint.1 (ms D).endPoint.1 ∧
      (K-H)*(1+q*q)^2≤2*q*q*u*width) ∨
      2*(K-H)*(q*L-e)≤(q*H-e)*(Z-L) := by
  have qPos : 0<q := zero_lt_one.trans steep
  have tipLeft : p*H<e := (mul_neg_of_neg_of_pos pNeg high).trans_le tipEast
  have nearInside (z : Point) (on : z∈(ms C).closedSegment) : z.1<q*H := by
    have level := level_at_closed_point near on
    have bound := (ObtuseCornerReduction.horizontal_closed near z.1).mp
      (show (z.1,H)∈(ms C).closedSegment from (Prod.ext rfl level : z=(z.1,H)) ▸ on)
    exact bound.2.trans_lt (tip ▸ tipInside)
  have rightOrFar {v : ℝ} {r : ℕ → Ray} {i : ℕ → Fin n} {t : ℕ → ℝ}
      (start : r 0=⟨(e,H),(u,v)⟩) (label : i 0=C)
      (steps : ∀ j, LimitingLeg ms (i j) (i (j+1)) (r j) (r (j+1)) (t j))
      (inside : ∀ j, (r j).origin∈region p east K) : i 1=Q ∨ (i 1=D ∧ 0<v) := by
    rcases confined_near_first_receiver_meets_tests pNeg qPos high levels eastBound complete
      left right near far rightAbove nearInside tipLeft tipInside start label steps inside
      with ⟨_,leftDep⟩ | ⟨rightHit,_⟩ | ⟨farHit,farDep⟩
    · exact (no_near_left_departure_of_eastward pFloor pNeg high tipEast eastward.le leftDep).elim
    · exact .inl rightHit
    · exact .inr ⟨farHit,farDep.1⟩
  obtain ⟨a,ia,ta,startA,labelA,stepsA,insideA⟩ := passes
  obtain ⟨b,ib,tb,startB,labelB,stepsB,insideB⟩ := bounces
  have firstB : ib 1=Q := (rightOrFar startB labelB stepsB insideB).resolve_right
    (fun alt => (by norm_num : ¬(0:ℝ)< -1) alt.2)
  have down : LimitingLeg ms C Q ⟨(e,H),(u,-1)⟩ (b 1) (tb 0) := by
    simpa only [Nat.zero_add,startB,labelB,firstB] using stepsB 0
  rcases rightOrFar startA labelA stepsA insideA with firstA | ⟨firstA,_⟩
  · have up : LimitingLeg ms C Q ⟨(e,H),(u,1)⟩ (a 1) (ta 0) := by
      simpa only [Nat.zero_add,startA,labelA,firstA] using stepsA 0
    have afterA : LimitingLeg ms Q (ia 2) (a 1) (a 2) (ta 1) := by simpa only [firstA] using stepsA 1
    have afterB : LimitingLeg ms Q (ib 2) (b 1) (b 2) (tb 1) := by simpa only [firstB] using stepsB 1
    obtain ⟨_,_,_,widthBound,west,east⟩ := direct_right_near_branches_force_far_width pNeg steep obtuse high.le
      levels tipInside left right near far complete rightAbove tip up down afterA afterB
    exact .inl ⟨west,east,widthBound⟩
  · right
    have shallow : p*p≤1 := by
      nlinarith only [mul_nonneg (show 0≤1+p by linarith only [pFloor])
        (show 0≤1-p by linarith only [pNeg])]
    have capClear : max (ms C).startPoint.1 (ms C).endPoint.1*(1:ℝ)<e*1+2*(K-H)*u := by
      rw [tip,mul_one]
      exact lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) (sub_pos.mpr levels)) eastward)
    obtain ⟨secondA,reboundHeight,_,upper⟩ := near_far_eastward_return_hits_right pNeg qPos
      high levels eastBound complete left right near far rightAbove nearInside shallow tipEast eastward
      one_pos capClear startA labelA firstA stepsA insideA
    have upEq : (a 2).origin.2*(u+q)=e+(2*K-H)*u := by simpa only [mul_one] using reboundHeight
    have onRight := sub_eq_zero.mp (side_at_closed_point right down.2.2.1)
    obtain ⟨downX,downY⟩ := landing_coordinates down
    change (b 1).origin.1=e+tb 0*u at downX
    change (b 1).origin.2=H+tb 0*(-1) at downY
    have downEq : (b 1).origin.2*(u+q)=e+H*u := by
      linear_combination downX-onRight+u*downY
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    let Z := max (ms Q).startPoint.2 (ms Q).endPoint.2
    have rate : 0<u+q := add_pos eastward qPos
    have low := (closed_point_height_bounds down.2.2.1).1
    have top := (closed_point_height_bounds (secondA ▸ (stepsA 1).2.2.1)).2
    have downLow : L*(u+q)≤e+H*u := downEq ▸ mul_le_mul_of_nonneg_right low rate.le
    have upHigh : e+(2*K-H)*u≤Z*(u+q) := upEq ▸ mul_le_mul_of_nonneg_right top rate.le
    have gapLow := mul_le_mul_of_nonneg_left downLow (show 0<q*(2*K-H)-e by
      have margin := mul_pos qPos (sub_pos.mpr levels)
      linarith only [margin,tipInside]).le
    have gapHigh := mul_le_mul_of_nonneg_left upHigh (sub_pos.mpr tipInside).le
    apply le_of_mul_le_mul_right _ rate
    change (2*(K-H)*(q*L-e))*(u+q)≤((q*H-e)*(Z-L))*(u+q)
    have elimAngle : (q*(2*K-H)-e)*(e+H*u)-(q*H-e)*(e+(2*K-H)*u)=
        2*(K-H)*e*(u+q) := by ring
    nlinarith only [gapLow,gapHigh,elimAngle]

/-- When the right tilt is short enough to exclude near-horizontal
confined departures, the paired far landings require an explicit
minimum far width independent of the arrival angle. -/
theorem short_right_eastward_near_pair_requires_far_width_or_right_span {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q e H K east u : ℝ}
    (pFloor : -1≤p) (pNeg : p<0) (steep : 1<q) (obtuse : 1+p*q≤0)
    (high : 0<H) (levels : H<K) (tipEast : 0≤e) (tipInside : e<q*H) (eastward : 0<u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ l, l=P ∨ l=Q ∨ l=C ∨ l=D)
    (rightAbove : ∀ z∈(ms Q).closedSegment, 0<z.2)
    (tip : max (ms C).startPoint.1 (ms C).endPoint.1=e) (eastBound : east≤q*K)
    (eastTop : east≤q*max (ms Q).startPoint.2 (ms Q).endPoint.2)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2<H)
    (top : H<max (ms Q).startPoint.2 (ms Q).endPoint.2)
    (short : max (ms Q).startPoint.2 (ms Q).endPoint.2<tangentReturnHeight q H K)
    (passes : ConfinedForward ms (region p east K) C ⟨(e,H),(u,1)⟩)
    (bounces : ConfinedForward ms (region p east K) C ⟨(e,H),(u,-1)⟩) :
    let center := ObtuseWestLaunchEscape.eastLanding q H K
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    let Z := max (ms Q).startPoint.2 (ms Q).endPoint.2
    let δ := nearHorizontalSlopeMargin q H K L Z (max (ms C).startPoint.1 (ms C).endPoint.1) e
    let width := max (ms D).startPoint.1 (ms D).endPoint.1-min (ms D).startPoint.1 (ms D).endPoint.1
    (min (ms D).startPoint.1 (ms D).endPoint.1<center ∧ center<max (ms D).startPoint.1 (ms D).endPoint.1 ∧
      δ*(K-H)*(1+q*q)^2<2*q*q*width) ∨ 2*(K-H)*(q*L-e)≤(q*H-e)*(Z-L) := by
  rcases eastward_near_tip_pair_requires_far_coverage_or_right_span pFloor pNeg steep obtuse high levels
    tipEast tipInside eastward left right near far complete rightAbove tip eastBound passes bounces
    with ⟨west,east,wide⟩ | rightSpan
  · left
    let δ := nearHorizontalSlopeMargin q H K
      (min (ms Q).startPoint.2 (ms Q).endPoint.2) (max (ms Q).startPoint.2 (ms Q).endPoint.2)
      (max (ms C).startPoint.1 (ms C).endPoint.1) e
    let width := max (ms D).startPoint.1 (ms D).endPoint.1-min (ms D).startPoint.1 (ms D).endPoint.1
    have tipLeft : p*H<e := (mul_neg_of_neg_of_pos pNeg high).trans_le tipEast
    have span : max (ms C).startPoint.1 (ms C).endPoint.1<q*H := tip ▸ tipInside
    have deltaPos : 0<δ := nearHorizontalSlopeMargin_pos steep high low top levels span tipInside short
    have narrow : δ*u<1 := by
      by_contra! excess
      have small : |(1:ℝ)|≤δ*u := by simpa only [abs_one] using excess
      exact near_eastward_window_excluded pNeg steep high levels tipLeft tipInside eastward
        low top short span eastTop complete left right near far small passes
    have widthPos : 0<width := sub_pos.mpr (west.trans east)
    have qPos : 0<q := zero_lt_one.trans steep
    have scale : 0<2*q*q*width := mul_pos (mul_pos (mul_pos (by norm_num) qPos) qPos) widthPos
    have before := mul_le_mul_of_nonneg_left wide deltaPos.le
    have after := mul_lt_mul_of_pos_left narrow scale
    change δ*((K-H)*(1+q*q)^2)≤δ*(2*q*q*u*width) at before
    exact ⟨west,east,by change δ*(K-H)*(1+q*q)^2<2*q*q*width; nlinarith only [before,after]⟩
  · exact .inr rightSpan

/-- A transverse eastward ray and its near-mirror reflection give
both normalized branches, regardless of the incoming vertical sign. -/
theorem normalize_eastward_horizontal_tip_pair {n : ℕ} {ms : Fin n → Mirror}
    {C : Fin n} {H e : ℝ} {R : Set Point} {v : Point}
    (near : base (ms C) H) (eastward : 0<v.1) (transverse : v.2≠0)
    (passes : ConfinedForward ms R C ⟨(e,H),v⟩)
    (bounces : ConfinedForward ms R C ⟨(e,H),reflected (ms C) v⟩) :
    ∃ u : ℝ, 0<u ∧ ConfinedForward ms R C ⟨(e,H),(u,1)⟩ ∧
      ConfinedForward ms R C ⟨(e,H),(u,-1)⟩ := by
  let k := 1/|v.2|
  let u := k*v.1
  have pos : 0<k := one_div_pos.mpr (abs_pos.mpr transverse)
  have turn : reflected (ms C) v=(v.1,-v.2) := by
    simpa only [Prod.eta] using reflected_base near v.1 v.2
  rw [turn] at bounces
  have p := confined_forward_scale pos passes
  have b := confined_forward_scale pos bounces
  refine ⟨u,mul_pos pos eastward,?_⟩
  rcases lt_or_gt_of_ne transverse with down | up
  · have vY : k*v.2= -1 := by
      dsimp only [k]
      rw [abs_of_neg down,one_div_mul_eq_div,div_neg_eq_neg_div,div_self transverse]
    refine ⟨?_,?_⟩
    · simpa only [ObtuseHorizontalFrequency.rescale,u,mul_neg,vY,neg_neg] using b
    · simpa only [ObtuseHorizontalFrequency.rescale,u,vY] using p
  · have vY : k*v.2=1 := by
      dsimp only [k]
      rw [abs_of_pos up,one_div_mul_eq_div,div_self transverse]
    refine ⟨?_,?_⟩
    · simpa only [ObtuseHorizontalFrequency.rescale,u,vY] using p
    · simpa only [ObtuseHorizontalFrequency.rescale,u,mul_neg,vY] using b

#print axioms normalize_eastward_horizontal_tip_pair
#print axioms short_right_eastward_near_pair_requires_far_width_or_right_span
#print axioms eastward_near_tip_pair_requires_far_coverage_or_right_span
#print axioms downward_near_right_rebound_only_far
#print axioms direct_right_near_branches_force_far_width
#print axioms direct_right_pair_constrains_upper_span
#print axioms direct_left_pair_constrains_upper_span
#print axioms downward_near_left_rebound_only_far
#print axioms direct_left_near_branches_force_far_width
#print axioms westward_near_tip_pair_requires_far_coverage_or_left_span

/-- A concrete layout where all three geometric cutoffs hold. -/
noncomputable def threeTipCutoffMirrors (i : Fin 4) : Mirror := match i.val with
  | 0 => ⟨(1/10,-1/5),(-3/4,3/2),fun h => by have := congrArg Prod.snd h; norm_num at this⟩
  | 1 => ⟨(27/10,9/10),(21/5,7/5),fun h => by have := congrArg Prod.snd h; norm_num at this⟩
  | 2 => ⟨(-1/10,1),(2,1),fun h => by have := congrArg Prod.fst h; norm_num at this⟩
  | _ => ⟨(-9/10,2),(-1/10,2),fun h => by have := congrArg Prod.fst h; norm_num at this⟩

private theorem threeTipCutoffMirrors_index_three : (3 : Fin 4).val=3 := rfl

private theorem threeTipCutoffMirrors_apart (i j : Fin 4) (different : i≠j) :
    Disjoint (threeTipCutoffMirrors i).closedSegment (threeTipCutoffMirrors j).closedSegment := by
  rw [Set.disjoint_left]
  rintro z ⟨a,alo,ahi,rfl⟩ ⟨b,blo,bhi,meet⟩
  have meetX := congrArg Prod.fst meet
  have meetY := congrArg Prod.snd meet
  rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
    rcases MirrorInteriorLeg.index_values j with rfl | rfl | rfl | rfl
  all_goals first
    | exact different rfl
    | norm_num [threeTipCutoffMirrors,Mirror.tangent,advance,Fin.val_ofNat,
        threeTipCutoffMirrors_index_three] at meetX meetY <;>
        linarith only [alo,ahi,blo,bhi,meetX,meetY]

private theorem threeTipCutoffMirrors_distinct_supports (i j : Fin 4) (different : i≠j) :
    MirrorSeparation.DistinctSupports (threeTipCutoffMirrors i) (threeTipCutoffMirrors j) := by
  rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
    rcases MirrorInteriorLeg.index_values j with rfl | rfl | rfl | rfl
  all_goals first
    | exact (different rfl).elim
    | norm_num [MirrorSeparation.DistinctSupports,Mirror.sideRate,Mirror.signedSide,
        Mirror.tangent,threeTipCutoffMirrors,Fin.val_ofNat,threeTipCutoffMirrors_index_three]

private theorem threeTipCutoffMirrors_near_inside :
    ∀ z∈(threeTipCutoffMirrors 2).closedSegment, 0<sideValue (-1/2) z ∧ sideValue 3 z<0 := by
  rintro z ⟨s,nonneg,before,rfl⟩
  norm_num [threeTipCutoffMirrors,sideValue,advance,Mirror.tangent]
  constructor <;> linarith only [nonneg,before]

set_option maxHeartbeats 1500000 in
/-- The three-cutoff proof applies to a concrete four-mirror layout,
for every regular source in its exterior triangle. -/
theorem three_tip_cutoff_example_escapes {x y : ℝ}
    (height : 0<y) (below : y<1) (leftOf : (-1/2)*y<x) (rightOf : x<3*y)
    (regular : MirrorActualTipDirections.RegularFirstTipSource threeTipCutoffMirrors (x,y)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips threeTipCutoffMirrors ⟨(x,y),v⟩ := by
  apply reflecting_escape_under_three_tip_route_cutoffs threeTipCutoffMirrors 0 1 2 3 (-1/2) 3 1 2 x y
  all_goals first
    | assumption
    | exact MirrorInteriorLeg.index_values
    | exact threeTipCutoffMirrors_apart
    | exact threeTipCutoffMirrors_distinct_supports
    | exact threeTipCutoffMirrors_near_inside
    | exact ⟨2/17,by norm_num,by norm_num,by norm_num [threeTipCutoffMirrors,advance,Mirror.tangent]⟩
    | norm_num [threeTipCutoffMirrors,side,base,min_def,max_def,Fin.val_ofNat,
        threeTipCutoffMirrors_index_three,
        ObtuseBackwardLowerRightReturn.lowerRightRouteCutoffs,
        ObtuseBackwardLowerRightReturn.lowerRightSecondHeight,
        ObtuseBackwardLowerRightReturn.lowerRightAfterReturnRatio,
        ObtuseBackwardLowerRightReturn.lowerRightAfterReturnRatioCeiling]

/-- Regular source positions exist for the concrete layout. -/
theorem three_tip_cutoff_example_has_escaping_launch :
    ∃ (source v : Point), 0<source.2 ∧ source.2<1 ∧ (-1/2)*source.2<source.1 ∧
      source.1<3*source.2 ∧ v≠(0,0) ∧ EscapesWithReflectingTips threeTipCutoffMirrors ⟨source,v⟩ := by
  obtain ⟨⟨x,y⟩,xLo,xHi,yLo,yHi,regular⟩ :=
    MirrorActualTipDirections.regular_first_tip_sources_in_every_rectangle threeTipCutoffMirrors
      (left := 0) (right := 1/2) (bottom := 1/2) (top := 3/4) (by norm_num) (by norm_num)
  have height : 0<y := by linarith only [yLo]
  have below : y<1 := by linarith only [yHi]
  have leftOf : (-1/2)*y<x := by linarith only [xLo,yLo]
  have rightOf : x<3*y := by linarith only [xHi,yLo]
  obtain ⟨v,moving,escape⟩ := three_tip_cutoff_example_escapes height below leftOf rightOf regular
  exact ⟨(x,y),v,height,below,leftOf,rightOf,moving,escape⟩

#print axioms three_tip_cutoff_example_escapes
#print axioms three_tip_cutoff_example_has_escaping_launch

private theorem downward_below_right_contacts_only_caps {n : ℕ} {ms : Fin n → Mirror} {P Q C D j : Fin n}
    {p q x y u V t : ℝ} (inward : p*y<x) (leftRate : 0≤u+p*V) (rightRate : 0<q*V+u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (belowRight : V*x+u*y<(q*V+u)*min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (contact : ClosedContact ⟨(x,y),(u,-V)⟩ (ms j) t) : j=C ∨ j=D := by
  let z := advance (x,y) (u,-V) t
  have px : z.1=x+t*u := rfl
  have py : z.2=y+t*(-V) := rfl
  rcases complete j with rfl | rfl | rfl | rfl
  · have onLine : z.1=p*z.2 := sub_eq_zero.mp (side_at_closed_point left contact.2.1)
    rw [px,py] at onLine
    nlinarith only [onLine,inward,mul_nonneg contact.1.le leftRate]
  · have onLine : z.1=q*z.2 := sub_eq_zero.mp (side_at_closed_point right contact.2.1)
    have heightAtRight := (closed_point_height_bounds contact.2.1).1
    have eq : (q*V+u)*z.2=V*x+u*y := by linear_combination V*px+u*py-V*onLine
    exact ((belowRight.trans_le (mul_le_mul_of_nonneg_left heightAtRight rightRate.le)).ne' eq).elim
  · exact .inl rfl
  · exact .inr rfl

/-- A downward ray that stays strictly on the inside of the left
support and crosses the right support below its segment escapes directly.
This criterion also applies to rays departing from the near mirror. -/
theorem downward_escape_below_right_mirror {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n}
    {p q H K x y u V : ℝ} (levels : H≤K) (height : y≤H) (inward : p*y<x)
    (speed : 0<V) (leftRate : 0≤u+p*V) (rightRate : 0<q*V+u)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (belowRight : V*x+u*y<(q*V+u)*min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    EscapesWithReflectingTips ms ⟨(x,y),(u,-V)⟩ := by
  refine ⟨[],_,.nil _,fun zero => (neg_ne_zero.mpr speed.ne') (congrArg Prod.snd zero),?_⟩
  intro j t contact
  have descent : (advance (x,y) (u,-V) t).2<y :=
    add_lt_of_neg_right _ (mul_neg_of_pos_of_neg contact.1 (neg_neg_of_pos speed))
  rcases downward_below_right_contacts_only_caps inward leftRate rightRate left right complete
    belowRight contact with rfl | rfl
  · exact ((descent.trans_le height).ne (level_at_closed_point near contact.2.1))
  · exact ((descent.trans_le (height.trans levels)).ne (level_at_closed_point far contact.2.1))

#print axioms downward_escape_below_right_mirror

/-- If the right segment begins at or above the near mirror, a downward
launch parallel to the left support clears all four mirrors. -/
theorem reflecting_escape_when_right_bottom_above_near
    {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y : ℝ}
    (pNeg : p<0) (qPos : 0<q) (levels : H≤K) (below : y<H)
    (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (bottom : H≤min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    EscapesWithReflectingTips ms ⟨(x,y),(-p,-1)⟩ := by
  have gap : 0<q-p := sub_pos.mpr (pNeg.trans qPos)
  refine downward_escape_below_right_mirror levels below.le leftOf one_pos (by simp)
    (by linarith only [gap]) left right near far complete ?_
  have earlier : x-p*y<(q-p)*y := by linarith only [rightOf]
  have beforeBottom := mul_lt_mul_of_pos_left (below.trans_le bottom) gap
  simpa only [one_mul,mul_one,neg_mul,←sub_eq_add_neg] using earlier.trans beforeBottom

#print axioms reflecting_escape_when_right_bottom_above_near

private theorem rising_inside_tilts_contacts_only_caps {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D j : Fin n} {p q x y u V t : ℝ}
    (inLeft : p*y≤x) (inRight : x<q*y) (leftRate : 0<u-p*V) (rightRate : u-q*V≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (contact : ClosedContact ⟨(x,y),(u,V)⟩ (ms j) t) : j=C ∨ j=D := by
  rcases complete j with rfl | rfl | rfl | rfl
  · have onLine := sub_eq_zero.mp (side_at_closed_point left contact.2.1)
    change x+t*u=p*(y+t*V) at onLine
    nlinarith only [onLine,inLeft,mul_pos contact.1 leftRate]
  · have onLine := sub_eq_zero.mp (side_at_closed_point right contact.2.1)
    change x+t*u=q*(y+t*V) at onLine
    nlinarith only [onLine,inRight,mul_nonpos_of_nonneg_of_nonpos contact.1.le rightRate]
  · exact .inl rfl
  · exact .inr rfl

private theorem eastward_cap_run_escapes_of_right_exit {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K u V x : ℝ}
    (pNeg : p<0) (levels : H<K) (east : 0<u) (speed : 0<V)
    (leftRate : 0≤u+p*V) (rightRate : u≤q*V)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (nearInside : ∀ X t, X≤max (ms D).startPoint.1 (ms D).endPoint.1 →
      ClosedContact ⟨(X,K),(u,-V)⟩ (ms C) t → X+t*u<q*H)
    (rightExit : ∀ X t, p*K<X → X≤max (ms D).startPoint.1 (ms D).endPoint.1 →
      ClosedContact ⟨(X,K),(u,-V)⟩ (ms Q) t →
      EscapesWithReflectingTips ms (afterHit ⟨(X,K),(u,-V)⟩ (ms Q) t))
    (inLeft : p*K<x) (farBound : x≤max (ms D).startPoint.1 (ms D).endPoint.1) :
    EscapesWithReflectingTips ms ⟨(x,K),(u,-V)⟩ := by
  let W := max (ms D).startPoint.1 (ms D).endPoint.1
  let δ := (K-H)/V
  let shift := 2*(δ*u)
  have time : δ*V=K-H := div_mul_cancel₀ _ speed.ne'
  have δPos : 0<δ := div_pos (sub_pos.mpr levels) speed
  have shiftPos : 0<shift := by dsimp [shift]; positivity
  have risingLeft : 0<u-p*V := sub_pos.mpr ((mul_neg_of_neg_of_pos pNeg speed).trans east)
  have run (N : ℕ) (X : ℝ) (leftX : p*K<X) (boundX : X≤W) (budget : W<X+(N:ℝ)*shift) :
      EscapesWithReflectingTips ms ⟨(X,K),(u,-V)⟩ := by
    induction N generalizing X with
    | zero => norm_num at budget; exact (budget.not_ge boundX).elim
    | succ N ih =>
      refine ReflectingBranchCertificate.escape_if_every_first_continuation_escapes
        (fun h => speed.ne' (neg_eq_zero.mp (congrArg Prod.snd h))) ?_
      intro j t first
      have atCap : j=C ∨ j=Q := by
        rcases complete j with atLeft | atRight | atNear | atFar
        · have onLine := sub_eq_zero.mp (side_at_closed_point left (atLeft ▸ first.1.2.1))
          change X+t*u=p*(K+t*(-V)) at onLine
          exfalso
          nlinarith only [onLine,leftX,mul_nonneg first.1.1.le leftRate]
        · exact .inr atRight
        · exact .inl atNear
        · have high := level_at_closed_point far (atFar ▸ first.1.2.1)
          change K+t*(-V)=K at high
          exfalso
          linarith only [high,mul_pos first.1.1 speed]
      rcases atCap with atNear | atRight
      case inr =>
        subst j
        exact rightExit X t leftX boundX first.1
      have nearLevel := level_at_closed_point near (atNear ▸ first.1.2.1)
      change K+t*(-V)=H at nearLevel
      have nearTime : t=δ := mul_right_cancel₀ speed.ne' (by linarith only [time,nearLevel])
      subst j
      let Y := X+δ*u
      have afterNear : afterHit ⟨(X,K),(u,-V)⟩ (ms C) t=⟨(Y,H),(u,V)⟩ := by
        change (⟨advance (X,K) (u,-V) t,reflected (ms C) (u,-V)⟩ : Ray)=_
        rw [reflected_base near,neg_neg]
        exact congrArg (fun origin => Ray.mk origin (u,V)) (Prod.ext
          (by change X+t*u=Y; rw [nearTime]) nearLevel)
      have leftY : p*H<Y := by
        dsimp only [Y]
        nlinarith only [leftX,mul_nonneg δPos.le leftRate,congrArg (fun a : ℝ => p*a) time]
      have rightY : Y<q*H := by simpa only [nearTime] using nearInside X t boundX first.1
      rw [afterNear]
      refine ReflectingBranchCertificate.escape_if_every_first_continuation_escapes
        (fun h => speed.ne' (congrArg Prod.snd h)) ?_
      intro j s next
      have atFar : j=D := (rising_inside_tilts_contacts_only_caps leftY.le rightY risingLeft
        (sub_nonpos.mpr rightRate) left right complete next.1).resolve_left (by
          intro atNear
          have low := level_at_closed_point near (atNear ▸ next.1.2.1)
          change H+s*V=H at low
          linarith only [low,mul_pos next.1.1 speed])
      have onFar : advance (Y,H) (u,V) s∈(ms D).closedSegment := atFar ▸ next.1.2.1
      have farLevel := level_at_closed_point far onFar
      change H+s*V=K at farLevel
      have farTime : s=δ := mul_right_cancel₀ speed.ne' (by linarith only [time,farLevel])
      have farPoint : advance (Y,H) (u,V) s=(X+shift,K) := by
        apply Prod.ext
        · change Y+s*u=X+shift
          rw [farTime]
          dsimp only [Y,shift]
          ring
        · exact farLevel
      have nextBound : X+shift≤W := by
        rw [farPoint] at onFar
        exact ((ObtuseCornerReduction.horizontal_closed far _).mp onFar).2
      subst j
      change EscapesWithReflectingTips ms ⟨advance (Y,H) (u,V) s,reflected (ms D) (u,V)⟩
      rw [farPoint,reflected_base far]
      apply ih (X+shift) (leftX.trans (lt_add_of_pos_right _ shiftPos)) nextBound
      rw [Nat.cast_succ] at budget
      linarith only [budget]
  obtain ⟨N,large⟩ := exists_nat_gt ((W-x)/shift)
  exact run N x inLeft farBound (by linarith only [(div_lt_iff₀ shiftPos).mp large])

/-- A ray leaving the far mirror down and east escapes if all its possible
far reflections clear the right mirror's lower endpoint. -/
theorem eastward_cap_run_escapes_under_far_extent {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K u V x : ℝ}
    (pNeg : p<0) (qPos : 0<q) (levels : H<K) (east : 0<u) (speed : 0<V)
    (leftRate : 0≤u+p*V) (rightRate : u≤q*V)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2≤H)
    (farClear : V*max (ms D).startPoint.1 (ms D).endPoint.1+u*K<
      (q*V+u)*min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (inLeft : p*K<x) (farBound : x≤max (ms D).startPoint.1 (ms D).endPoint.1) :
    EscapesWithReflectingTips ms ⟨(x,K),(u,-V)⟩ := by
  have fallingRight : 0<q*V+u := add_pos (mul_pos qPos speed) east
  have clear (X : ℝ) (boundX : X≤max (ms D).startPoint.1 (ms D).endPoint.1) :
      V*X+u*K<(q*V+u)*min (ms Q).startPoint.2 (ms Q).endPoint.2 :=
    (add_le_add_left (mul_le_mul_of_nonneg_left boundX speed.le) _).trans_lt farClear
  refine eastward_cap_run_escapes_of_right_exit pNeg levels east speed leftRate rightRate left right near far
    complete ?_ ?_ inLeft farBound
  · intro X t boundX nearHit
    have level := level_at_closed_point near nearHit.2.1
    change K+t*(-V)=H at level
    have relation : V*(X+t*u)+u*H=V*X+u*K := by linear_combination -u*level
    apply lt_of_mul_lt_mul_left _ speed.le
    nlinarith only [mul_le_mul_of_nonneg_left low fallingRight.le,relation,clear X boundX]
  · intro X t _ boundX rightHit
    have line := sub_eq_zero.mp (side_at_closed_point right rightHit.2.1)
    change X+t*u=q*(K+t*(-V)) at line
    have bottom := (closed_point_height_bounds rightHit.2.1).1
    change min (ms Q).startPoint.2 (ms Q).endPoint.2≤K+t*(-V) at bottom
    have relation : (q*V+u)*(K+t*(-V))=V*X+u*K := by linear_combination -V*line
    exact ((clear X boundX).trans_le (mul_le_mul_of_nonneg_left bottom fallingRight.le)).ne' relation |>.elim

#print axioms eastward_cap_run_escapes_under_far_extent

private theorem rising_left_ray_escapes_of_horizontal_exits {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K z r V : ℝ}
    (pNeg : p<0) (qPos : 0<q) (zPos : 0<z) (speed : 0<V) (rPos : 0<r) (rLe : r≤q)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (nearExit : ∀ X, p*H<X → X<r*H → EscapesWithReflectingTips ms ⟨(X,H),(r*V,-V)⟩)
    (farExit : ∀ X, p*K<X → (X,K)∈(ms D).closedSegment →
      EscapesWithReflectingTips ms ⟨(X,K),(r*V,-V)⟩) :
    EscapesWithReflectingTips ms ⟨(p*z,z),(r*V,V)⟩ := by
  have movingWest : p<r := pNeg.trans rPos
  have upLeft : 0<r*V-p*V := by nlinarith only [mul_pos (sub_pos.mpr movingWest) speed]
  have upRight : r*V≤q*V := mul_le_mul_of_nonneg_right rLe speed.le
  refine ReflectingBranchCertificate.escape_if_every_first_continuation_escapes
    (fun h => speed.ne' (congrArg Prod.snd h)) ?_
  intro j t first
  let X := p*z+t*(r*V)
  have rightInset : p*z<q*z := mul_lt_mul_of_pos_right (pNeg.trans qPos) zPos
  rcases rising_inside_tilts_contacts_only_caps le_rfl rightInset upLeft
    (sub_nonpos.mpr upRight) left right complete first.1 with atNear | atFar
  · subst j
    have level := level_at_closed_point near first.1.2.1
    change z+t*V=H at level
    have landed : advance (p*z,z) (r*V,V) t=(X,H) := Prod.ext rfl level
    have inset : p*H<X := by
      dsimp only [X]
      nlinarith only [congrArg (fun y : ℝ => p*y) level,mul_pos first.1.1 upLeft]
    have toWest : X<r*H := by
      dsimp only [X]
      nlinarith only [congrArg (fun y : ℝ => r*y) level,mul_pos (sub_pos.mpr movingWest) zPos]
    change EscapesWithReflectingTips ms ⟨advance (p*z,z) (r*V,V) t,reflected (ms C) (r*V,V)⟩
    rw [landed,reflected_base near]
    exact nearExit X inset toWest
  · subst j
    have level := level_at_closed_point far first.1.2.1
    change z+t*V=K at level
    have landed : advance (p*z,z) (r*V,V) t=(X,K) := Prod.ext rfl level
    have farMember : (X,K)∈(ms D).closedSegment := landed ▸ first.1.2.1
    have inset : p*K<X := by
      dsimp only [X]
      nlinarith only [congrArg (fun y : ℝ => p*y) level,mul_pos first.1.1 upLeft]
    change EscapesWithReflectingTips ms ⟨advance (p*z,z) (r*V,V) t,reflected (ms D) (r*V,V)⟩
    rw [landed,reflected_base far]
    exact farExit X inset farMember

/-- A rising ray from the left tilt escapes if a near reflection would
pass below the right bottom and the far east endpoint gives the same
clearance to every possible far reflection. -/
theorem rising_left_ray_escapes_under_far_extent {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K z r V : ℝ}
    (pNeg : p<0) (qPos : 0<q) (levels : H<K) (zPos : 0<z)
    (speed : 0<V) (reboundRate : -p≤r) (rLe : r≤q)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2≤H)
    (nearClear : 2*r*H≤(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (farClear : max (ms D).startPoint.1 (ms D).endPoint.1+r*K<
      (q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    EscapesWithReflectingTips ms ⟨(p*z,z),(r*V,V)⟩ := by
  have rPos : 0<r := (neg_pos.mpr pNeg).trans_le reboundRate
  have downLeft : 0≤r*V+p*V :=
    add_mul r p V ▸ mul_nonneg (by linarith only [reboundRate]) speed.le
  refine rising_left_ray_escapes_of_horizontal_exits pNeg qPos zPos speed rPos rLe
    left right near far complete ?_ ?_
  · intro X inset toWest
    have downRight : 0<q*V+r*V := add_mul q r V ▸ mul_pos (add_pos qPos rPos) speed
    have clears : X+r*H<(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2 := by
      calc
        X+r*H < 2*r*H := by linarith only [toWest]
        _ ≤ _ := nearClear
    apply downward_escape_below_right_mirror levels.le le_rfl inset speed downLeft downRight
      left right near far complete
    nlinarith only [mul_lt_mul_of_pos_left clears speed]
  · intro X inset farMember
    have eastBound := ((ObtuseCornerReduction.horizontal_closed far X).mp farMember).2
    refine eastward_cap_run_escapes_under_far_extent pNeg qPos levels (mul_pos rPos speed)
      speed downLeft (mul_le_mul_of_nonneg_right rLe speed.le) left right near far complete low ?_ inset eastBound
    nlinarith only [mul_lt_mul_of_pos_left farClear speed]

#print axioms rising_left_ray_escapes_under_far_extent

/-- Upward ratio after a downward eastward ray reflects on the right tilt. -/
noncomputable def right_descent_rebound_ratio (q r : ℝ) : ℝ :=
  ((q*q-1)*r-2*q)/(2*q*r+q*q-1)

/-- A continuing right rebound drops the horizontal-to-vertical ratio
by at least a fixed positive amount depending only on the right tilt. -/
theorem right_descent_rebound_ratio_decreases_by {q r : ℝ}
    (steep : 1≤q) (positive : 0<r) (within : r≤q) :
    2*q/(3*q*q-1)≤r-right_descent_rebound_ratio q r := by
  have qPos : 0<q := zero_lt_one.trans_le steep
  have square : 0≤q*q-1 := by nlinarith only [steep,sq_nonneg (q-1)]
  let B := 2*q*r+q*q-1
  let upper := 3*q*q-1
  have denom : 0<B := by dsimp [B]; nlinarith only [square,mul_pos qPos positive]
  have bound : B≤upper := by
    dsimp [B,upper]
    nlinarith only [mul_le_mul_of_nonneg_left within qPos.le]
  have upperPos : 0<upper := denom.trans_le bound
  have difference : r-right_descent_rebound_ratio q r=(2*q*(r*r+1))/B := by
    change r-((q*q-1)*r-2*q)/B=(2*q*(r*r+1))/B
    field_simp [denom.ne'] <;> simp only [B] <;> ring
  change 2*q/upper≤_
  rw [difference]
  apply (div_le_div_iff₀ upperPos denom).mpr
  have room : B≤(r*r+1)*upper := by
    nlinarith only [bound,mul_nonneg (mul_self_nonneg r) upperPos.le]
  nlinarith only [mul_le_mul_of_nonneg_left room (mul_nonneg (by norm_num : (0:ℝ)≤2) qPos.le)]

#print axioms right_descent_rebound_ratio_decreases_by

theorem right_descent_rebound_kinematics {m : Mirror} {p q r V : ℝ}
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (speed : 0<V) (ratio : -p≤r)
    (right : side m q 0) :
    let s := right_descent_rebound_ratio q r;
    p≤s ∧ s<q ∧ ∃ W>0, reflected m (r*V,-V)=(s*W,W) := by
  let s := right_descent_rebound_ratio q r
  let A := (q*q-1)*r-2*q
  let B := 2*q*r+q*q-1
  let d := 1+q*q
  let W := B*V/d
  have dPos : 0<d := AcuteCapRates.denom_pos q
  have rPos : 0<r := (neg_pos.mpr pNeg).trans_le ratio
  have crossing : 1≤q*r := by
    nlinarith only [wide,mul_le_mul_of_nonneg_left ratio qPos.le]
  have BPos : 0<B := by dsimp [B]; nlinarith only [crossing,mul_self_nonneg q]
  have WPos : 0<W := div_pos (mul_pos BPos speed) dPos
  have sRepr : s=A/B := rfl
  have leftRate : p≤s := by
    rw [sRepr,le_div_iff₀ BPos]
    apply le_of_mul_le_mul_left _ qPos
    have balance : q*A+B=d*(q*r-1) := by dsimp [A,B,d]; ring
    nlinarith only [balance,mul_nonneg dPos.le (sub_nonneg.mpr crossing),
      mul_nonneg BPos.le (neg_nonneg.mpr wide)]
  have rightRate : s<q := by
    rw [sRepr,div_lt_iff₀ BPos]
    have balance : q*B-A=d*(r+q) := by dsimp [A,B,d]; ring
    exact sub_pos.mp (balance ▸ mul_pos dPos (add_pos rPos qPos))
  have turn : reflected m (r*V,-V)=(s*W,W) := by
    rw [reflected_coordinates right]
    apply Prod.ext
    · change postX q (r*V) (-V)/d=s*(B*V/d)
      have x : postX q (r*V) (-V)=A*V := by dsimp [postX,A]; ring
      rw [x,sRepr]
      field_simp [BPos.ne',dPos.ne'] <;> ring
    · change postY q (r*V) (-V)/d=B*V/d
      have y : postY q (r*V) (-V)=B*V := by dsimp [postY,B]; ring
      rw [y]
  exact ⟨leftRate,rightRate,W,WPos,turn⟩

#print axioms right_descent_rebound_kinematics

/-- After the right reflection both cap landings lie east of explicit
bounds that depend only on the lowest possible height of the right hit. -/
theorem right_rebound_escapes_past_both_caps {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K r V : ℝ} {z : Point}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (speed : 0<V) (ratio : -p≤r)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (onRight : z∈(ms Q).closedSegment) (high : 0<z.2)
    (nearClear :
      let s := right_descent_rebound_ratio q r;
      max (ms C).startPoint.1 (ms C).endPoint.1<q*z.2+s*(H-z.2))
    (farClear :
      let s := right_descent_rebound_ratio q r
      max (ms D).startPoint.1 (ms D).endPoint.1<q*z.2+s*(K-z.2)) :
    EscapesWithReflectingTips ms ⟨z,reflected (ms Q) (r*V,-V)⟩ := by
  let s := right_descent_rebound_ratio q r
  obtain ⟨leftRate,rightRate,W,WPos,turn⟩ := right_descent_rebound_kinematics pNeg (zero_lt_one.trans_le steep) wide
    speed ratio right
  have qPos : 0<q := zero_lt_one.trans_le steep
  have xOn : z.1=q*z.2 := sub_eq_zero.mp (side_at_closed_point right onRight)
  rw [turn]
  refine ⟨[],_,.nil _,fun eq => WPos.ne' (congrArg Prod.snd eq),?_⟩
  intro j t hit
  have step : 0<t*W := mul_pos hit.1 WPos
  have clearsCap (E : Fin n) {Y : ℝ} (cap : base (ms E) Y)
      (past : max (ms E).startPoint.1 (ms E).endPoint.1<q*z.2+s*(Y-z.2))
      (contact : ClosedContact ⟨z,(s*W,W)⟩ (ms E) t) : False := by
    have level := level_at_closed_point cap contact.2.1
    change z.2+t*W=Y at level
    have landing : advance z (s*W,W) t=(q*z.2+s*(Y-z.2),Y) := by
      apply Prod.ext
      · change z.1+t*(s*W)=q*z.2+s*(Y-z.2)
        linear_combination xOn+s*level
      · exact level
    have member : (q*z.2+s*(Y-z.2),Y)∈(ms E).closedSegment := landing ▸ contact.2.1
    exact past.not_ge ((ObtuseCornerReduction.horizontal_closed cap _).mp member).2
  rcases complete j with rfl | rfl | rfl | rfl
  · have line := sub_eq_zero.mp (side_at_closed_point left hit.2.1)
    change z.1+t*(s*W)=p*(z.2+t*W) at line
    nlinarith only [line,xOn,mul_pos (sub_pos.mpr (pNeg.trans qPos)) high,
      mul_nonneg (sub_nonneg.mpr leftRate) step.le]
  · have line := sub_eq_zero.mp (side_at_closed_point right hit.2.1)
    change z.1+t*(s*W)=q*(z.2+t*W) at line
    nlinarith only [line,xOn,mul_pos (sub_pos.mpr rightRate) step]
  · exact clearsCap _ near nearClear hit
  · exact clearsCap _ far farClear hit

#print axioms right_rebound_escapes_past_both_caps

/-- A bound at the lowest right endpoint is sufficient for the right
reflected exits at all possible right contacts. -/
theorem right_rebound_escapes_under_east_cap_cutoffs {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K r V : ℝ} {z : Point}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (speed : 0<V) (ratio : -p≤r)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (onRight : z∈(ms Q).closedSegment) (bottom : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (nearClear : let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      max (ms C).startPoint.1 (ms C).endPoint.1<q*L+right_descent_rebound_ratio q r*(H-L))
    (farClear : let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      max (ms D).startPoint.1 (ms D).endPoint.1<q*L+right_descent_rebound_ratio q r*(K-L)) :
    EscapesWithReflectingTips ms ⟨z,reflected (ms Q) (r*V,-V)⟩ := by
  let s := right_descent_rebound_ratio q r
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  have low : L≤z.2 := (closed_point_height_bounds onRight).1
  have qPos : 0<q := zero_lt_one.trans_le steep
  have rPos : 0<r := (neg_pos.mpr pNeg).trans_le ratio
  have sLt : s<q := by
    have denom : 0<2*q*r+q*q-1 := by
      nlinarith only [steep,sq_nonneg (q-1),mul_pos qPos rPos]
    apply (div_lt_iff₀ denom).mpr
    nlinarith only [mul_pos (AcuteCapRates.denom_pos q) (add_pos rPos qPos)]
  have bound (Y : ℝ) : q*L+s*(Y-L)≤q*z.2+s*(Y-z.2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr sLt.le) (sub_nonneg.mpr low)]
  exact right_rebound_escapes_past_both_caps pNeg steep wide speed ratio left right near far complete
    onRight (bottom.trans_le low) (nearClear.trans_le (bound H)) (farClear.trans_le (bound K))

#print axioms right_rebound_escapes_under_east_cap_cutoffs

/-- Height of the next right-support crossing after a far reflection. -/
noncomputable def right_far_return_height (q s K z : ℝ) : ℝ :=
  ((q-s)*z+2*s*K)/(q+s)

private theorem right_rebound_escapes_of_far_return_escape {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K L r V : ℝ} {z : Point}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K)
    (speed : 0<V) (ratio : -p≤r)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (onRight : z∈(ms Q).closedSegment) (bottom : 0<L) (low : L≤z.2)
    (downwardLeft : -p≤right_descent_rebound_ratio q r)
    (nearClear : max (ms C).startPoint.1 (ms C).endPoint.1<q*L+right_descent_rebound_ratio q r*(H-L))
    (nextEscape :
      let s := right_descent_rebound_ratio q r
      ∀ (w : Point) (S : ℝ), w∈(ms Q).closedSegment → right_far_return_height q s K L≤w.2 →
        0<S → EscapesWithReflectingTips ms ⟨w,reflected (ms Q) (s*S,-S)⟩) :
    EscapesWithReflectingTips ms ⟨z,reflected (ms Q) (r*V,-V)⟩ := by
  let s := right_descent_rebound_ratio q r
  obtain ⟨leftRate,rightRate,W,WPos,turn⟩ := right_descent_rebound_kinematics pNeg (zero_lt_one.trans_le steep) wide
    speed ratio right
  have qPos : 0<q := zero_lt_one.trans_le steep
  have sPos : 0<s := (neg_pos.mpr pNeg).trans_le downwardLeft
  have high : 0<z.2 := bottom.trans_le low
  have xOn : z.1=q*z.2 := sub_eq_zero.mp (side_at_closed_point right onRight)
  have margin : 0≤(q-s)*(z.2-L) :=
    mul_nonneg (sub_nonneg.mpr rightRate.le) (sub_nonneg.mpr low)
  have nearPast : max (ms C).startPoint.1 (ms C).endPoint.1<q*z.2+s*(H-z.2) :=
    nearClear.trans_le (by nlinarith only [margin])
  rw [turn]
  refine ReflectingBranchCertificate.escape_if_every_first_continuation_escapes
    (fun eq => WPos.ne' (congrArg Prod.snd eq)) ?_
  intro j t first
  have step : 0<t*W := mul_pos first.1.1 WPos
  have atFar : j=D := by
    rcases complete j with atLeft | atRight | atNear | atFar
    · have line := sub_eq_zero.mp (side_at_closed_point left (atLeft ▸ first.1.2.1))
      change z.1+t*(s*W)=p*(z.2+t*W) at line
      exfalso
      nlinarith only [line,xOn,mul_pos (sub_pos.mpr (pNeg.trans qPos)) high,
        mul_nonneg (sub_nonneg.mpr leftRate) step.le]
    · have line := sub_eq_zero.mp (side_at_closed_point right (atRight ▸ first.1.2.1))
      change z.1+t*(s*W)=q*(z.2+t*W) at line
      exfalso
      nlinarith only [line,xOn,mul_pos (sub_pos.mpr rightRate) step]
    · have onNear : advance z (s*W,W) t∈(ms C).closedSegment := atNear ▸ first.1.2.1
      have level := level_at_closed_point near onNear
      change z.2+t*W=H at level
      have land : advance z (s*W,W) t=(q*z.2+s*(H-z.2),H) := by
        apply Prod.ext
        · change z.1+t*(s*W)=q*z.2+s*(H-z.2)
          linear_combination xOn+s*level
        · exact level
      rw [land] at onNear
      exact (nearPast.not_ge ((ObtuseCornerReduction.horizontal_closed near _).mp onNear).2).elim
    · exact atFar
  subst j
  let X := q*z.2+s*(K-z.2)
  have level := level_at_closed_point far first.1.2.1
  change z.2+t*W=K at level
  have land : advance z (s*W,W) t=(X,K) := by
    apply Prod.ext
    · change z.1+t*(s*W)=q*z.2+s*(K-z.2)
      linear_combination xOn+s*level
    · exact level
  have insideLeft : p*K<X := by
    dsimp only [X]
    nlinarith only [mul_pos (sub_pos.mpr (pNeg.trans qPos)) high,
      mul_nonneg (sub_nonneg.mpr leftRate) step.le,congrArg (fun v : ℝ => (s-p)*v) level]
  have pastNear : max (ms C).startPoint.1 (ms C).endPoint.1<X+s*(K-H) := by
    dsimp only [X]
    nlinarith only [nearPast,mul_pos sPos (sub_pos.mpr levels)]
  change EscapesWithReflectingTips ms ⟨advance z (s*W,W) t,reflected (ms D) (s*W,W)⟩
  rw [land,reflected_base far]
  refine ReflectingBranchCertificate.escape_if_every_first_continuation_escapes
    (fun eq => WPos.ne' (neg_eq_zero.mp (congrArg Prod.snd eq))) ?_
  intro j τ first
  have hit := first.1
  have down : 0<τ*W := mul_pos hit.1 WPos
  rcases complete j with rfl | rfl | rfl | rfl
  · have line := sub_eq_zero.mp (side_at_closed_point left hit.2.1)
    change X+τ*(s*W)=p*(K+τ*(-W)) at line
    have rate : 0≤s+p := by linarith only [downwardLeft]
    exfalso
    nlinarith only [line,insideLeft,mul_nonneg rate down.le]
  · have line := sub_eq_zero.mp (side_at_closed_point right hit.2.1)
    change X+τ*(s*W)=q*(K+τ*(-W)) at line
    refine nextEscape _ W hit.2.1 ?_ WPos
    change ((q-s)*L+2*s*K)/(q+s)≤K+τ*(-W)
    apply (div_le_iff₀ (add_pos qPos sPos)).mpr
    dsimp only [X] at line
    nlinarith only [line,margin]
  · have height := level_at_closed_point near hit.2.1
    change K+τ*(-W)=H at height
    have point : advance (X,K) (s*W,-W) τ=(X+s*(K-H),H) := by
      apply Prod.ext
      · change X+τ*(s*W)=X+s*(K-H)
        linear_combination -s*height
      · exact height
    have member := point ▸ hit.2.1
    exact (pastNear.not_ge ((ObtuseCornerReduction.horizontal_closed near _).mp member).2).elim
  · have height := level_at_closed_point far hit.2.1
    change K+τ*(-W)=K at height
    exfalso
    linarith only [height,down]

/-- The right rebound may hit the far mirror. Its return escapes when
it crosses the right support above the segment and still clears the
near east endpoint. Both tests use the lowest possible right hit. -/
theorem right_rebound_escapes_after_far_return {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K r V : ℝ} {z : Point}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K)
    (speed : 0<V) (ratio : -p≤r)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (onRight : z∈(ms Q).closedSegment) (bottom : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (downwardLeft : -p≤right_descent_rebound_ratio q r)
    (nearClear : let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      max (ms C).startPoint.1 (ms C).endPoint.1<q*L+right_descent_rebound_ratio q r*(H-L))
    (aboveRight :
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      let T := max (ms Q).startPoint.2 (ms Q).endPoint.2
      let s := right_descent_rebound_ratio q r
      (q+s)*T<(q-s)*L+2*s*K) :
    EscapesWithReflectingTips ms ⟨z,reflected (ms Q) (r*V,-V)⟩ := by
  refine right_rebound_escapes_of_far_return_escape pNeg steep wide levels speed ratio
    left right near far complete onRight bottom (closed_point_height_bounds onRight).1
    downwardLeft nearClear ?_
  dsimp only
  intro w _ onNext nextHeight _
  have denom := add_pos (zero_lt_one.trans_le steep) ((neg_pos.mpr pNeg).trans_le downwardLeft)
  have above : max (ms Q).startPoint.2 (ms Q).endPoint.2<
      right_far_return_height q (right_descent_rebound_ratio q r) K
        (min (ms Q).startPoint.2 (ms Q).endPoint.2) := by
    apply (lt_div_iff₀ denom).mpr
    rw [mul_comm]
    exact aboveRight
  exact ((above.trans_le nextHeight).not_ge (closed_point_height_bounds onNext).2).elim

#print axioms right_rebound_escapes_after_far_return

/-- Check the horizontal clearance at each of a finite number of round
trips, then apply an exit test to the final slope and height bound. -/
def right_far_round_trip_test (p q H K nearEast : ℝ) (terminal : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → Prop
  | 0, r, L => terminal r L
  | n+1, r, L =>
      let s := right_descent_rebound_ratio q r;
      -p≤r ∧ -p≤s ∧ nearEast<q*L+s*(H-L) ∧
        right_far_round_trip_test p q H K nearEast terminal n s (right_far_return_height q s K L)

/-- The terminal height is higher than the top of the right segment. -/
def right_far_round_trip_cutoffs (p q H K top nearEast : ℝ) : ℕ → ℝ → ℝ → Prop :=
  right_far_round_trip_test p q H K nearEast (fun _ L => top<L)

/-- The terminal rebound's crossings with both horizontal supports lie
east of the corresponding mirror segments. -/
def right_far_round_trip_east_exit_cutoffs (p q H K nearEast farEast : ℝ) : ℕ → ℝ → ℝ → Prop :=
  right_far_round_trip_test p q H K nearEast (fun r L =>
    let s := right_descent_rebound_ratio q r;
    -p≤r ∧ nearEast<q*L+s*(H-L) ∧ farEast<q*L+s*(K-L))

/-- The number of round trips in the continuing slope range is bounded
even before the terminal exit test is used. -/
theorem right_far_round_trip_test_bounds_length {p q H K nearEast : ℝ} {terminal : ℝ → ℝ → Prop}
    (pNeg : p<0) (steep : 1≤q) {rounds : ℕ} {r L : ℝ}
    (leftRate : -p≤r) (rightRate : r≤q)
    (cuts : right_far_round_trip_test p q H K nearEast terminal rounds r L) :
    (rounds:ℝ)*(2*q/(3*q*q-1))≤r+p := by
  have qPos : 0<q := zero_lt_one.trans_le steep
  have denom : 0<3*q*q-1 := by nlinarith only [steep,sq_nonneg (q-1)]
  have drop : 0<2*q/(3*q*q-1) := div_pos (by positivity) denom
  induction rounds generalizing r L with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    linarith only [leftRate]
  | succ rounds ih =>
    obtain ⟨_,nextLeft,_,later⟩ := cuts
    let s := right_descent_rebound_ratio q r
    have changeSlope : 2*q/(3*q*q-1)≤r-s :=
      right_descent_rebound_ratio_decreases_by steep ((neg_pos.mpr pNeg).trans_le leftRate) rightRate
    have nextRight : s≤q := by linarith only [changeSlope,drop,rightRate]
    have prior := ih nextLeft nextRight later
    change (rounds:ℝ)*(2*q/(3*q*q-1))≤s+p at prior
    rw [Nat.cast_succ]
    nlinarith only [prior,changeSlope]

#print axioms right_far_round_trip_test_bounds_length

private theorem right_rebound_escapes_of_round_trip_test {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K : ℝ}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K) (farPos : 0<K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    {terminal : ℝ → ℝ → Prop}
    (finish : ∀ {r L V : ℝ} {z : Point}, terminal r L → 0<L → L≤z.2 → 0<V →
      z∈(ms Q).closedSegment → EscapesWithReflectingTips ms ⟨z,reflected (ms Q) (r*V,-V)⟩)
    (rounds : ℕ) {r L V : ℝ} {z : Point}
    (bottom : 0<L) (low : L≤z.2) (speed : 0<V) (onRight : z∈(ms Q).closedSegment)
    (cuts : right_far_round_trip_test p q H K (max (ms C).startPoint.1 (ms C).endPoint.1)
      terminal rounds r L) :
    EscapesWithReflectingTips ms ⟨z,reflected (ms Q) (r*V,-V)⟩ := by
  induction rounds generalizing r L V z with
  | zero => exact finish cuts bottom low speed onRight
  | succ rounds ih =>
    obtain ⟨ratio,downwardLeft,nearClear,later⟩ := cuts
    let s := right_descent_rebound_ratio q r
    have sPos : 0<s := (neg_pos.mpr pNeg).trans_le downwardLeft
    obtain ⟨_,sLt,_,_,_⟩ := right_descent_rebound_kinematics pNeg (zero_lt_one.trans_le steep) wide speed ratio right
    have nextBottom : 0<right_far_return_height q s K L := by
      unfold right_far_return_height
      exact div_pos (add_pos (mul_pos (sub_pos.mpr sLt) bottom) (by positivity))
        (add_pos (zero_lt_one.trans_le steep) sPos)
    refine right_rebound_escapes_of_far_return_escape pNeg steep wide levels speed ratio
      left right near far complete onRight bottom low downwardLeft nearClear ?_
    dsimp only
    intro w S onNext nextHeight positive
    exact ih nextBottom nextHeight positive onNext later

/-- If every right–far round trip in the finite test clears the near
mirror, the right segment cannot support the full sequence. -/
theorem right_rebound_escapes_of_round_trip_cutoffs {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K : ℝ}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K) (farPos : 0<K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (rounds : ℕ) {r L V : ℝ} {z : Point}
    (bottom : 0<L) (low : L≤z.2) (speed : 0<V) (onRight : z∈(ms Q).closedSegment)
    (cuts : right_far_round_trip_cutoffs p q H K
      (max (ms Q).startPoint.2 (ms Q).endPoint.2) (max (ms C).startPoint.1 (ms C).endPoint.1) rounds r L) :
    EscapesWithReflectingTips ms ⟨z,reflected (ms Q) (r*V,-V)⟩ := by
  refine right_rebound_escapes_of_round_trip_test pNeg steep wide levels farPos left right near far
    complete (terminal := fun _ L => max (ms Q).startPoint.2 (ms Q).endPoint.2<L) ?_
    rounds bottom low speed onRight cuts
  intro r' L' V' z' above _ lower _ onNext
  exact ((above.trans_le lower).not_ge (closed_point_height_bounds onNext).2).elim

#print axioms right_rebound_escapes_of_round_trip_cutoffs

/-- The final reflection may still occur on the right segment. It
escapes when that reflection clears both east endpoints, with no
downward continuation required for the final slope. -/
theorem right_rebound_escapes_of_round_trip_east_exit_cutoffs {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K : ℝ}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K) (farPos : 0<K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (rounds : ℕ) {r L V : ℝ} {z : Point}
    (bottom : 0<L) (low : L≤z.2) (speed : 0<V) (onRight : z∈(ms Q).closedSegment)
    (cuts : right_far_round_trip_east_exit_cutoffs p q H K
      (max (ms C).startPoint.1 (ms C).endPoint.1) (max (ms D).startPoint.1 (ms D).endPoint.1) rounds r L) :
    EscapesWithReflectingTips ms ⟨z,reflected (ms Q) (r*V,-V)⟩ := by
  refine right_rebound_escapes_of_round_trip_test pNeg steep wide levels farPos left right near far
    complete (terminal := fun r L =>
      let s := right_descent_rebound_ratio q r;
      -p≤r ∧ max (ms C).startPoint.1 (ms C).endPoint.1<q*L+s*(H-L) ∧
        max (ms D).startPoint.1 (ms D).endPoint.1<q*L+s*(K-L)) ?_
    rounds bottom low speed onRight cuts
  intro r' L' V' z' terminal positive lower speed' onNext
  obtain ⟨ratio,nearClear,farClear⟩ := terminal
  let s := right_descent_rebound_ratio q r'
  obtain ⟨_,sLt,_,_,_⟩ := right_descent_rebound_kinematics pNeg (zero_lt_one.trans_le steep) wide speed' ratio right
  have margin := mul_nonneg (sub_nonneg.mpr sLt.le) (sub_nonneg.mpr lower)
  have later (Y : ℝ) : q*L'+s*(Y-L')≤q*z'.2+s*(Y-z'.2) := by nlinarith only [margin]
  exact right_rebound_escapes_past_both_caps pNeg steep wide speed' ratio left right near far
    complete onNext (positive.trans_le lower) (nearClear.trans_le (later H)) (farClear.trans_le (later K))

#print axioms right_rebound_escapes_of_round_trip_east_exit_cutoffs

private theorem rising_left_ray_escapes_of_right_exit {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K z r V : ℝ}
    (pNeg : p<0) (qPos : 0<q) (levels : H<K) (zPos : 0<z)
    (speed : 0<V) (ratio : -p≤r) (rLe : r≤q)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (nearEast : max (ms C).startPoint.1 (ms C).endPoint.1<q*H)
    (rightExit : ∀ {e : Point}, e∈(ms Q).closedSegment →
      EscapesWithReflectingTips ms ⟨e,reflected (ms Q) (r*V,-V)⟩) :
    EscapesWithReflectingTips ms ⟨(p*z,z),(r*V,V)⟩ := by
  have rPos : 0<r := (neg_pos.mpr pNeg).trans_le ratio
  have downLeft : 0≤r*V+p*V :=
    add_mul r p V ▸ mul_nonneg (by linarith only [ratio]) speed.le
  refine rising_left_ray_escapes_of_horizontal_exits pNeg qPos zPos speed rPos rLe
    left right near far complete ?_ ?_
  · intro X inset _
    refine ReflectingBranchCertificate.escape_if_every_first_continuation_escapes
      (fun eq => speed.ne' (neg_eq_zero.mp (congrArg Prod.snd eq))) ?_
    intro j t first
    rcases complete j with onLeft | onRight | onNear | onFar
    · have line := sub_eq_zero.mp (side_at_closed_point left (onLeft ▸ first.1.2.1))
      change X+t*(r*V)=p*(H+t*(-V)) at line
      exfalso
      nlinarith only [line,inset,mul_nonneg first.1.1.le downLeft]
    · subst j
      exact rightExit first.1.2.1
    · have level := level_at_closed_point near (onNear ▸ first.1.2.1)
      change H+t*(-V)=H at level
      exfalso
      linarith only [level,mul_pos first.1.1 speed]
    · have level := level_at_closed_point far (onFar ▸ first.1.2.1)
      change H+t*(-V)=K at level
      exfalso
      linarith only [level,levels,mul_pos first.1.1 speed]
  · intro X inset farMember
    have farBound := ((ObtuseCornerReduction.horizontal_closed far X).mp farMember).2
    refine eastward_cap_run_escapes_of_right_exit pNeg levels (mul_pos rPos speed) speed downLeft
      (mul_le_mul_of_nonneg_right rLe speed.le) left right near far complete ?_ ?_ inset farBound
    · intro x t _ contact
      have level := level_at_closed_point near contact.2.1
      have land : (x+t*(r*V),H)∈(ms C).closedSegment := by
        have point : advance (x,K) (r*V,-V) t=(x+t*(r*V),H) := Prod.ext rfl level
        exact point ▸ contact.2.1
      exact ((ObtuseCornerReduction.horizontal_closed near _).mp land).2.trans_lt nearEast
    · intro _ _ _ _ contact
      exact rightExit contact.2.1

/-- A left rebound can keep returning between the horizontal mirrors,
or meet the right tilt and escape above the east ends of both caps. -/
theorem rising_left_ray_escapes_under_east_cap_cutoffs {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K z r V : ℝ}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K) (zPos : 0<z)
    (speed : 0<V) (ratio : -p≤r) (rLe : r≤q)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (bottom : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2≤H)
    (nearClear : let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      max (ms C).startPoint.1 (ms C).endPoint.1<q*L+right_descent_rebound_ratio q r*(H-L))
    (farClear : let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      max (ms D).startPoint.1 (ms D).endPoint.1<q*L+right_descent_rebound_ratio q r*(K-L)) :
    EscapesWithReflectingTips ms ⟨(p*z,z),(r*V,V)⟩ := by
  have qPos : 0<q := zero_lt_one.trans_le steep
  obtain ⟨_,sLt,_,_,_⟩ := right_descent_rebound_kinematics pNeg (zero_lt_one.trans_le steep) wide speed ratio right
  have nearEast : max (ms C).startPoint.1 (ms C).endPoint.1<q*H :=
    nearClear.trans_le (by nlinarith only [mul_nonneg (sub_nonneg.mpr sLt.le) (sub_nonneg.mpr low)])
  exact rising_left_ray_escapes_of_right_exit pNeg qPos levels zPos speed ratio rLe
    left right near far complete nearEast (fun onRight =>
      right_rebound_escapes_under_east_cap_cutoffs pNeg steep wide speed ratio left right near far
        complete onRight bottom nearClear farClear)

#print axioms rising_left_ray_escapes_under_east_cap_cutoffs

/-- Horizontal-to-vertical velocity ratio after a horizontal westward
ray reflects from the left tilt. -/
noncomputable def horizontal_west_rebound_ratio (p : ℝ) : ℝ := (1-p*p)/(-2*p)

/-- If the left tilt is sufficiently shallow, the same horizontal
westward direction escapes from every interior source under these
near and far clearance bounds. -/
theorem horizontal_west_escape_under_far_extent {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y : ℝ}
    (pNeg : p<0) (pShallow : 3*p*p≤1) (qPos : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (height : 0<y) (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2≤H)
    (nearClear :
      let r := horizontal_west_rebound_ratio p
      2*r*H≤(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (farClear :
      let r := horizontal_west_rebound_ratio p
      max (ms D).startPoint.1 (ms D).endPoint.1+r*K<
        (q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,0)⟩ := by
  let a : Ray := ⟨(x,y),(-1,0)⟩
  let t := x-p*y
  have tPos : 0<t := sub_pos.mpr leftOf
  have landed : advance a.origin a.direction t=(p*y,y) := by
    apply Prod.ext <;> dsimp [a,t,advance] <;> ring
  have leftOnly (j : Fin n) (s : ℝ) (hit : ClosedContact a (ms j) s) : j=P := by
    rcases complete j with rfl | rfl | rfl | rfl
    · rfl
    · have atLine := sub_eq_zero.mp (side_at_closed_point right hit.2.1)
      change x+s*(-1)=q*(y+s*0) at atLine
      linarith only [atLine,rightOf,hit.1]
    · have level := level_at_closed_point near hit.2.1
      change y+s*0=H at level
      linarith only [level,below]
    · have level := level_at_closed_point far hit.2.1
      change y+s*0=K at level
      linarith only [level,below,levels]
  by_cases member : (p*y,y)∈(ms P).closedSegment
  case neg =>
    refine ⟨[],a,.nil _,by simp [a],?_⟩
    intro j s contact
    have label := leftOnly j s contact
    subst j
    have atLine := sub_eq_zero.mp (side_at_closed_point left contact.2.1)
    change x+s*(-1)=p*(y+s*0) at atLine
    have same : s=t := by dsimp only [t]; linarith only [atLine]
    exact member (by simpa only [same,landed] using contact.2.1)
  have transverse : (ms P).sideRate a.direction≠0 := by
    apply transverse_to_tilt left
    norm_num [a,sideValue]
  have hitP : ClosedContact a (ms P) t := ⟨tPos,landed.symm ▸ member,transverse⟩
  have firstP : ClosedFirst ms a P t := by
    refine ⟨hitP,?_⟩
    intro j s early contact
    have label := leftOnly j s contact
    subst j
    exact early.ne (closed_contact_time_unique contact hitP)
  let V := (-2*p)/(1+p*p)
  let r := horizontal_west_rebound_ratio p
  have denom : 0< -2*p := by linarith only [pNeg]
  have denom' : 0<1+p*p := AcuteCapRates.denom_pos p
  have speed : 0<V := div_pos denom denom'
  have rLower : -p≤r := by
    apply (le_div_iff₀ denom).mpr
    nlinarith only [pShallow]
  have rUpper : r≤q := by
    apply (div_le_iff₀ denom).mpr
    nlinarith only [wide,mul_self_nonneg p]
  apply ObtuseDirectTipEscape.reflect_and_escape firstP
  change EscapesWithReflectingTips ms ⟨advance a.origin a.direction t,reflected (ms P) (-1,0)⟩
  rw [landed]
  have turn : reflected (ms P) (-1,0)=(r*V,V) := by
    rw [reflected_coordinates left]
    apply Prod.ext
    · change postX p (-1) 0/(1+p*p)=((1-p*p)/(-2*p))*((-2*p)/(1+p*p))
      dsimp only [postX]
      field_simp [denom.ne',denom'.ne',pNeg.ne] <;> ring
    · change postY p (-1) 0/(1+p*p)=(-2*p)/(1+p*p)
      dsimp only [postY]
      ring
  rw [turn]
  exact rising_left_ray_escapes_under_far_extent pNeg qPos levels height speed rLower rUpper
    left right near far complete low nearClear farClear

#print axioms horizontal_west_escape_under_far_extent

/-- Horizontal velocity divided by vertical velocity after the left
mirror reflects a downward launch parallel to the right support. -/
noncomputable def right_parallel_descent_rebound_ratio (p q : ℝ) : ℝ :=
  ((1-p*p)*q-2*p)/(p*p-1-2*p*q)

/-- The horizontal west probe has a strictly smaller upward slope ratio
than the downward probe parallel to the right support. -/
theorem horizontal_west_rebound_ratio_lt_parallel_descent {p q : ℝ}
    (pNeg : p<0) (wide : 1+p*q≤0) :
    horizontal_west_rebound_ratio p<right_parallel_descent_rebound_ratio p q := by
  have leftPos : 0< -2*p := by linarith only [pNeg]
  have rightPos : 0<p*p-1-2*p*q := by nlinarith only [wide,sq_nonneg p]
  unfold horizontal_west_rebound_ratio right_parallel_descent_rebound_ratio
  apply (div_lt_div_iff₀ leftPos rightPos).mpr
  have square := sq_pos_of_pos (AcuteCapRates.denom_pos p)
  nlinarith only [square]

#print axioms horizontal_west_rebound_ratio_lt_parallel_descent

private theorem right_parallel_descent_rebound_ratio_le_right {p q : ℝ}
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) :
    right_parallel_descent_rebound_ratio p q≤q := by
  have denom : 0<p*p-1-2*p*q := by nlinarith only [wide,sq_nonneg p]
  apply (div_le_iff₀ denom).mpr
  have nonneg := mul_nonneg (sub_nonneg.mpr (pNeg.trans qPos).le) (neg_nonneg.mpr wide)
  nlinarith only [nonneg]

private theorem aimed_left_escape_of_rebound_escape {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y r : ℝ}
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (parallelLeft : -p≤r) (horizontalWest : horizontal_west_rebound_ratio p≤r)
    (parallelRight : r≤right_parallel_descent_rebound_ratio p q)
    (reboundEscape : ∀ z>0, EscapesWithReflectingTips ms ⟨(p*z,z),(r,1)⟩) :
    EscapesWithReflectingTips ms ⟨(x,y),reflected (ms P) (r,1)⟩ := by
  let a : Ray := ⟨(x,y),reflected (ms P) (r,1)⟩
  have rPos : 0<r := (neg_pos.mpr pNeg).trans_le parallelLeft
  have gap : 0<r-p := sub_pos.mpr (pNeg.trans rPos)
  have dPos := AcuteCapRates.denom_pos p
  have vertical : a.direction.2≤0 := by
    have denom : 0< -2*p := by linarith only [pNeg]
    have rate := (div_le_iff₀ denom).mp horizontalWest
    change (reflected (ms P) (r,1)).2≤0
    rw [reflected_coordinates left]
    apply div_nonpos_of_nonpos_of_nonneg _ dPos.le
    dsimp only [postY]
    nlinarith only [rate]
  have rightRate : sideValue q a.direction≤0 := by
    have slopeDenom : 0<p*p-1-2*p*q := by nlinarith only [wide,sq_nonneg p]
    have rate := (le_div_iff₀ slopeDenom).mp parallelRight
    change sideValue q (reflected (ms P) (r,1))≤0
    rw [reflected_coordinates left]
    change postX p r 1/(1+p*p)-q*(postY p r 1/(1+p*p))≤0
    rw [←mul_div_assoc,←sub_div]
    apply div_nonpos_of_nonpos_of_nonneg _ dPos.le
    dsimp only [postX,postY]
    nlinarith only [rate]
  have leftRate : sideValue p a.direction=p-r := by
    change sideValue p (reflected (ms P) (r,1))=p-r
    rw [own_turn left]
    dsimp [sideValue]
    ring
  let t := (x-p*y)/(r-p)
  let z := y+t*a.direction.2
  have tPos : 0<t := div_pos (sub_pos.mpr leftOf) gap
  have time : t*(r-p)=x-p*y := div_mul_cancel₀ _ gap.ne'
  have atLeft : sideValue p (advance a.origin a.direction t)=0 := by
    rw [sideValue_advance,leftRate]
    change x-p*y+t*(p-r)=0
    nlinarith only [time]
  have landed : advance a.origin a.direction t=(p*z,z) :=
    Prod.ext (sub_eq_zero.mp atLeft) rfl
  have leftOfRight (s : ℝ) (positive : 0≤s) : sideValue q (advance a.origin a.direction s)<0 := by
    rw [sideValue_advance]
    exact add_neg_of_neg_of_nonpos (sub_neg.mpr rightOf) (mul_nonpos_of_nonneg_of_nonpos positive rightRate)
  have zPos : 0<z := by
    have inset := leftOfRight t tPos.le
    rw [landed] at inset
    have product : (p-q)*z<0 := by dsimp [sideValue] at inset; nlinarith only [inset]
    exact pos_of_mul_neg_right product (sub_nonpos.mpr (pNeg.trans qPos).le)
  have leftOnly (j : Fin n) (s : ℝ) (hit : ClosedContact a (ms j) s) : j=P := by
    have lower : (advance a.origin a.direction s).2<H := by
      change y+s*a.direction.2<H
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hit.1.le vertical)).trans_lt below
    rcases complete j with rfl | rfl | rfl | rfl
    · rfl
    · exact ((leftOfRight s hit.1.le).ne (side_at_closed_point right hit.2.1)).elim
    · exact (lower.ne (level_at_closed_point near hit.2.1)).elim
    · exact ((lower.trans levels).ne (level_at_closed_point far hit.2.1)).elim
  have transverse : sideValue p a.direction≠0 := leftRate ▸ (sub_ne_zero.mpr (pNeg.trans rPos).ne)
  have moving : a.direction≠(0,0) := fun zero => transverse (by simp [zero,sideValue])
  by_cases member : (p*z,z)∈(ms P).closedSegment
  case neg =>
    refine ⟨[],a,.nil _,moving,?_⟩
    intro j s contact
    have label := leftOnly j s contact
    subst j
    have onLine := side_at_closed_point left contact.2.1
    rw [sideValue_advance] at onLine atLeft
    have same : s=t := mul_right_cancel₀ transverse (by linarith only [onLine,atLeft])
    exact member (by simpa only [same,landed] using contact.2.1)
  have hitP : ClosedContact a (ms P) t :=
    ⟨tPos,landed.symm ▸ member,transverse_to_tilt left transverse⟩
  have firstP : ClosedFirst ms a P t := by
    refine ⟨hitP,?_⟩
    intro j s early contact
    have label := leftOnly j s contact
    subst j
    exact early.ne (closed_contact_time_unique contact hitP)
  apply ObtuseDirectTipEscape.reflect_and_escape firstP
  change EscapesWithReflectingTips ms
    ⟨advance a.origin a.direction t,reflected (ms P) (reflected (ms P) (r,1))⟩
  rw [landed,MirrorWordUnfold.mirror_involution]
  exact reboundEscape z zPos

/-- Aim the launch by reflecting the desired upward direction in the
left support. The allowable ratios make the incoming ray nonrising and
keep it inside the right support until it meets or misses the left mirror. -/
theorem aimed_left_escape_under_far_extent {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y r : ℝ}
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2≤H)
    (parallelLeft : -p≤r) (horizontalWest : horizontal_west_rebound_ratio p≤r)
    (parallelRight : r≤right_parallel_descent_rebound_ratio p q)
    (nearClear : 2*r*H≤(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (farClear : max (ms D).startPoint.1 (ms D).endPoint.1+r*K<
      (q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    EscapesWithReflectingTips ms ⟨(x,y),reflected (ms P) (r,1)⟩ := by
  refine aimed_left_escape_of_rebound_escape pNeg qPos wide levels below leftOf rightOf left right
    near far complete parallelLeft horizontalWest parallelRight ?_
  intro z zPos
  have rUpper := parallelRight.trans (right_parallel_descent_rebound_ratio_le_right pNeg qPos wide)
  have escape := rising_left_ray_escapes_under_far_extent pNeg qPos levels zPos one_pos parallelLeft
    rUpper left right near far complete low nearClear farClear
  simpa only [mul_one] using escape

#print axioms aimed_left_escape_under_far_extent

/-- Use the smallest slope that makes the initial ray nonrising and each
downward rebound stay inside the left support. The interval test checks
that the initial ray also stays inside the right support. -/
theorem minimal_aimed_left_escape_under_far_extent {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y : ℝ}
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2≤H)
    (parallelRight : -p≤right_parallel_descent_rebound_ratio p q)
    (nearClear :
      let r := max (-p) (horizontal_west_rebound_ratio p)
      2*r*H≤(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (farClear :
      let r := max (-p) (horizontal_west_rebound_ratio p)
      max (ms D).startPoint.1 (ms D).endPoint.1+r*K<
        (q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    EscapesWithReflectingTips ms ⟨(x,y),reflected (ms P) (max (-p) (horizontal_west_rebound_ratio p),1)⟩ :=
  aimed_left_escape_under_far_extent pNeg qPos wide levels below leftOf rightOf left right near far
    complete low (le_max_left _ _) (le_max_right _ _)
    (max_le parallelRight (horizontal_west_rebound_ratio_lt_parallel_descent pNeg wide).le)
    nearClear farClear

#print axioms minimal_aimed_left_escape_under_far_extent

/-- In this layout family the aimed ray escapes even if its descent
does hit the right tilt. That reflection passes east of both caps. -/
theorem aimed_left_escape_via_right_rebound {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y r : ℝ}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (bottom : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2≤H)
    (parallelLeft : -p≤r) (horizontalWest : horizontal_west_rebound_ratio p≤r)
    (parallelRight : r≤right_parallel_descent_rebound_ratio p q)
    (nearClear : let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      max (ms C).startPoint.1 (ms C).endPoint.1<q*L+right_descent_rebound_ratio q r*(H-L))
    (farClear : let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      max (ms D).startPoint.1 (ms D).endPoint.1<q*L+right_descent_rebound_ratio q r*(K-L)) :
    EscapesWithReflectingTips ms ⟨(x,y),reflected (ms P) (r,1)⟩ := by
  have qPos : 0<q := zero_lt_one.trans_le steep
  refine aimed_left_escape_of_rebound_escape pNeg qPos wide levels below leftOf rightOf left right
    near far complete parallelLeft horizontalWest parallelRight ?_
  intro z zPos
  have rUpper := parallelRight.trans (right_parallel_descent_rebound_ratio_le_right pNeg qPos wide)
  have escape := rising_left_ray_escapes_under_east_cap_cutoffs pNeg steep wide levels zPos one_pos
    parallelLeft rUpper left right near far complete bottom low nearClear farClear
  simpa only [mul_one] using escape

#print axioms aimed_left_escape_via_right_rebound

/-- The aimed launch still escapes when a right reflection reaches the
far mirror, provided the subsequent right-support crossing lies above
the right segment and the near crossing stays beyond the near east tip. -/
theorem aimed_left_escape_via_right_and_far_rebounds {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y r : ℝ}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (bottom : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (low : min (ms Q).startPoint.2 (ms Q).endPoint.2≤H)
    (parallelLeft : -p≤r) (horizontalWest : horizontal_west_rebound_ratio p≤r)
    (parallelRight : r≤right_parallel_descent_rebound_ratio p q)
    (downwardLeft : -p≤right_descent_rebound_ratio q r)
    (nearClear : let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      max (ms C).startPoint.1 (ms C).endPoint.1<q*L+right_descent_rebound_ratio q r*(H-L))
    (aboveRight :
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      let T := max (ms Q).startPoint.2 (ms Q).endPoint.2
      let s := right_descent_rebound_ratio q r
      (q+s)*T<(q-s)*L+2*s*K) :
    EscapesWithReflectingTips ms ⟨(x,y),reflected (ms P) (r,1)⟩ := by
  have qPos : 0<q := zero_lt_one.trans_le steep
  refine aimed_left_escape_of_rebound_escape pNeg qPos wide levels below leftOf rightOf left right
    near far complete parallelLeft horizontalWest parallelRight ?_
  intro z zPos
  have rUpper := parallelRight.trans (right_parallel_descent_rebound_ratio_le_right pNeg qPos wide)
  obtain ⟨_,sLt,_,_,_⟩ := right_descent_rebound_kinematics pNeg (zero_lt_one.trans_le steep) wide one_pos parallelLeft right
  have nearEast : max (ms C).startPoint.1 (ms C).endPoint.1<q*H :=
    nearClear.trans_le (by nlinarith only [mul_nonneg (sub_nonneg.mpr sLt.le) (sub_nonneg.mpr low)])
  have escape := rising_left_ray_escapes_of_right_exit pNeg qPos levels zPos one_pos parallelLeft
    rUpper left right near far complete nearEast (fun onRight =>
      right_rebound_escapes_after_far_return pNeg steep wide levels one_pos parallelLeft
        left right near far complete onRight bottom downwardLeft nearClear aboveRight)
  simpa only [mul_one] using escape

#print axioms aimed_left_escape_via_right_and_far_rebounds

private theorem aimed_left_escape_of_right_rebound_exit {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y r : ℝ}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (nearInside : max (ms C).startPoint.1 (ms C).endPoint.1<q*H)
    (parallelLeft : -p≤r) (horizontalWest : horizontal_west_rebound_ratio p≤r)
    (parallelRight : r≤right_parallel_descent_rebound_ratio p q)
    (rightExit : ∀ {z : Point}, z∈(ms Q).closedSegment →
      EscapesWithReflectingTips ms ⟨z,reflected (ms Q) (r*1,-1)⟩) :
    EscapesWithReflectingTips ms ⟨(x,y),reflected (ms P) (r,1)⟩ := by
  have qPos : 0<q := zero_lt_one.trans_le steep
  refine aimed_left_escape_of_rebound_escape pNeg qPos wide levels below leftOf rightOf left right
    near far complete parallelLeft horizontalWest parallelRight ?_
  intro z zPos
  have rUpper := parallelRight.trans (right_parallel_descent_rebound_ratio_le_right pNeg qPos wide)
  have escape := rising_left_ray_escapes_of_right_exit pNeg qPos levels zPos one_pos parallelLeft
    rUpper left right near far complete nearInside rightExit
  simpa only [mul_one] using escape

/-- One aimed direction escapes from every interior source if a finite
right–far return test forces the next right height above the mirror. -/
theorem aimed_left_escape_via_bounded_right_far_run {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y r : ℝ}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K) (farPos : 0<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (bottom : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (nearInside : max (ms C).startPoint.1 (ms C).endPoint.1<q*H)
    (parallelLeft : -p≤r) (horizontalWest : horizontal_west_rebound_ratio p≤r)
    (parallelRight : r≤right_parallel_descent_rebound_ratio p q)
    (rounds : ℕ) (cuts : right_far_round_trip_cutoffs p q H K
      (max (ms Q).startPoint.2 (ms Q).endPoint.2) (max (ms C).startPoint.1 (ms C).endPoint.1)
      rounds r (min (ms Q).startPoint.2 (ms Q).endPoint.2)) :
    EscapesWithReflectingTips ms ⟨(x,y),reflected (ms P) (r,1)⟩ := by
  exact aimed_left_escape_of_right_rebound_exit pNeg steep wide levels below leftOf rightOf
    left right near far complete nearInside parallelLeft horizontalWest parallelRight (fun onRight =>
      right_rebound_escapes_of_round_trip_cutoffs pNeg steep wide levels farPos left right near far
        complete rounds bottom (closed_point_height_bounds onRight).1 one_pos onRight cuts)

#print axioms aimed_left_escape_via_bounded_right_far_run

/-- The last right reflection can escape east of both horizontal mirrors
even if it is still inside the height range of the right mirror. -/
theorem aimed_left_escape_via_bounded_right_far_run_and_east_exit {n : ℕ}
    {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y r : ℝ}
    (pNeg : p<0) (steep : 1≤q) (wide : 1+p*q≤0) (levels : H<K) (farPos : 0<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (bottom : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (nearInside : max (ms C).startPoint.1 (ms C).endPoint.1<q*H)
    (parallelLeft : -p≤r) (horizontalWest : horizontal_west_rebound_ratio p≤r)
    (parallelRight : r≤right_parallel_descent_rebound_ratio p q)
    (rounds : ℕ) (cuts : right_far_round_trip_east_exit_cutoffs p q H K
      (max (ms C).startPoint.1 (ms C).endPoint.1) (max (ms D).startPoint.1 (ms D).endPoint.1)
      rounds r (min (ms Q).startPoint.2 (ms Q).endPoint.2)) :
    EscapesWithReflectingTips ms ⟨(x,y),reflected (ms P) (r,1)⟩ :=
  aimed_left_escape_of_right_rebound_exit pNeg steep wide levels below leftOf rightOf
    left right near far complete nearInside parallelLeft horizontalWest parallelRight (fun onRight =>
      right_rebound_escapes_of_round_trip_east_exit_cutoffs pNeg steep wide levels farPos
        left right near far complete rounds bottom (closed_point_height_bounds onRight).1 one_pos onRight cuts)

#print axioms aimed_left_escape_via_bounded_right_far_run_and_east_exit

private theorem reflecting_escape_by_parallel_descents_or_far_rebound
    {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y split : ℝ}
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (directClear : split-p*H≤(q-p)*min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (reboundRate : -p≤right_parallel_descent_rebound_ratio p q)
    (capClearance :
      let r := right_parallel_descent_rebound_ratio p q
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      (min (ms C).startPoint.1 (ms C).endPoint.1≤r*H+(p-r)*((q*H-split)/(q-p)) ∧
        r*H≤max (ms C).startPoint.1 (ms C).endPoint.1) ∨
      (L≤H ∧ max (ms D).startPoint.1 (ms D).endPoint.1+r*K<(q+r)*L))
    (reboundClear :
      let r := right_parallel_descent_rebound_ratio p q
      2*r*H≤(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have gapPos : 0<q-p := sub_pos.mpr (pNeg.trans qPos)
  by_cases west : x≤split
  · refine ⟨(-p,-1),by simp,?_⟩
    apply downward_escape_below_right_mirror levels.le below.le leftOf one_pos
      (by simp) (by linarith only [gapPos]) left right near far complete
    nlinarith only [directClear,west,mul_lt_mul_of_neg_left below pNeg]
  let z := (q*y-x)/(q-p)
  let t := y-z
  let r := right_parallel_descent_rebound_ratio p q
  let B := p*p-1-2*p*q
  let d := 1+p*p
  let V := B/d
  let U := r*V
  let X := p*z+r*(H-z)
  let s := (H-z)/V
  let a : Ray := ⟨(x,y),(-q,-1)⟩
  let b : Ray := ⟨(p*z,z),(U,V)⟩
  let c : Ray := ⟨(X,H),(U,-V)⟩
  have BPos : 0<B := by dsimp [B]; nlinarith only [wide,sq_nonneg p]
  have dPos : 0<d := AcuteCapRates.denom_pos p
  have speed : 0<V := div_pos BPos dPos
  have rPos : 0<r := (neg_pos.mpr pNeg).trans_le reboundRate
  have rLe : r≤q := by
    change ((1-p*p)*q-2*p)/B≤q
    apply (div_le_iff₀ BPos).mpr
    dsimp only [B]
    nlinarith only [mul_nonneg gapPos.le (neg_nonneg.mpr wide)]
  have zPos : 0<z := div_pos (sub_pos.mpr rightOf) gapPos
  have zBelow : z<y := by
    apply (div_lt_iff₀ gapPos).mpr
    nlinarith only [leftOf]
  have zHigh : z<(q*H-split)/(q-p) := by
    apply div_lt_div_of_pos_right _ gapPos
    linarith only [mul_lt_mul_of_pos_left below qPos,lt_of_not_ge west]
  have zNear : z<H := zBelow.trans below
  have tPos : 0<t := sub_pos.mpr zBelow
  have sPos : 0<s := div_pos (sub_pos.mpr zNear) speed
  have sTime : s*V=H-z := div_mul_cancel₀ _ speed.ne'
  have landingP : advance a.origin a.direction t=(p*z,z) := by
    have crossing : z*(q-p)=q*y-x := div_mul_cancel₀ _ gapPos.ne'
    apply Prod.ext
    · change x+(y-z)*(-q)=p*z
      linear_combination crossing
    · change y+(y-z)*(-1)=z
      ring
  have transverse : sideValue p a.direction≠0 := by
    change -q-p*(-1)≠0
    linarith only [gapPos]
  have leftOnly (j : Fin n) (τ : ℝ) (hit : ClosedContact a (ms j) τ) : j=P := by
    rcases complete j with rfl | rfl | rfl | rfl
    · rfl
    · have onLine := sub_eq_zero.mp (side_at_closed_point right hit.2.1)
      change x+τ*(-q)=q*(y+τ*(-1)) at onLine
      linarith only [onLine,rightOf]
    · have atH := level_at_closed_point near hit.2.1
      change y+τ*(-1)=H at atH
      linarith only [atH,below,hit.1]
    · have atK := level_at_closed_point far hit.2.1
      change y+τ*(-1)=K at atK
      linarith only [atK,below,levels,hit.1]
  by_cases member : (p*z,z)∈(ms P).closedSegment
  case neg =>
    refine ⟨(-q,-1),by simp,[],a,.nil _,by simp [a],?_⟩
    intro j τ contact
    have only := leftOnly j τ contact
    subst j
    have onLine := side_at_closed_point left contact.2.1
    have onLanding : sideValue p (advance a.origin a.direction t)=0 := by
      rw [landingP]
      simp [sideValue]
    rw [sideValue_advance] at onLine onLanding
    have sameTime : τ=t := mul_right_cancel₀ transverse (by linarith only [onLine,onLanding])
    exact member (by simpa only [sameTime,landingP] using contact.2.1)
  have hitP : ClosedContact a (ms P) t :=
    ⟨tPos,landingP.symm ▸ member,transverse_to_tilt left transverse⟩
  have firstP : ClosedFirst ms a P t := by
    refine ⟨hitP,?_⟩
    intro j τ early hit
    have only := leftOnly j τ hit
    subst j
    exact early.ne (closed_contact_time_unique hit hitP)
  have reboundP : afterHit a (ms P) t=b := by
    change (⟨advance a.origin a.direction t,reflected (ms P) (-q,-1)⟩ : Ray)=b
    rw [landingP,reflected_coordinates left]
    congr 1
    apply Prod.ext
    · change postX p (-q) (-1)/d=r*(B/d)
      have numerator : postX p (-q) (-1)=(1-p*p)*q-2*p := by dsimp [postX]; ring
      rw [numerator]
      change ((1-p*p)*q-2*p)/d=(((1-p*p)*q-2*p)/B)*(B/d)
      field_simp [BPos.ne',dPos.ne']
    · show postY p (-q) (-1)/d=B/d
      dsimp only [postY,B]
      ring
  rcases capClearance with ⟨nearWest,nearEast⟩ | ⟨low,farClear⟩
  case inr =>
    refine ⟨(-q,-1),by simp,?_⟩
    apply ObtuseDirectTipEscape.reflect_and_escape firstP
    rw [reboundP]
    exact rising_left_ray_escapes_under_far_extent pNeg qPos levels zPos speed
      reboundRate rLe left right near far complete low reboundClear farClear
  have landingC : advance b.origin b.direction s=(X,H) := by
    apply Prod.ext
    · change p*z+s*(r*V)=p*z+r*(H-z)
      rw [mul_left_comm,sTime]
    · change z+s*V=H
      rw [sTime,add_sub_cancel]
  have movingWest : p<r := pNeg.trans rPos
  have landingLeft : p*H<X := by
    dsimp only [X]
    nlinarith only [mul_pos (sub_pos.mpr movingWest) (sub_pos.mpr zNear)]
  have beforeEast : X<r*H := by
    dsimp only [X]
    nlinarith only [mul_neg_of_neg_of_pos (sub_neg.mpr movingWest) zPos]
  have nearLo : min (ms C).startPoint.1 (ms C).endPoint.1<X := by
    have lower := mul_lt_mul_of_neg_left zHigh (sub_neg.mpr movingWest)
    dsimp only [X]
    nlinarith only [nearWest,lower]
  have hitC : ClosedContact b (ms C) s := by
    have member := (ObtuseCornerReduction.horizontal_closed near X).mpr
      ⟨nearLo.le,beforeEast.le.trans nearEast⟩
    exact ⟨sPos,landingC.symm ▸ member,
      ObtuseNearTangencyRemoval.horizontal_side_rate_ne_of_vertical_ne near speed.ne'⟩
  have firstC : ClosedFirst ms b C s := by
    refine ⟨hitC,?_⟩
    intro j τ early hit
    rcases complete j with rfl | rfl | rfl | rfl
    · have onLine := sub_eq_zero.mp (side_at_closed_point left hit.2.1)
      change p*z+τ*(r*V)=p*(z+τ*V) at onLine
      have runs := mul_pos hit.1 (mul_pos (sub_pos.mpr movingWest) speed)
      nlinarith only [onLine,runs]
    · have onLine := sub_eq_zero.mp (side_at_closed_point right hit.2.1)
      change p*z+τ*(r*V)=q*(z+τ*V) at onLine
      have inset := mul_pos gapPos zPos
      have runs := mul_nonneg hit.1.le (mul_nonneg (sub_nonneg.mpr rLe) speed.le)
      nlinarith only [onLine,inset,runs]
    · exact early.ne (closed_contact_time_unique hit hitC)
    · have atK := level_at_closed_point far hit.2.1
      change z+τ*V=K at atK
      have before := mul_lt_mul_of_pos_right early speed
      linarith only [before,sTime,atK,levels]
  have reboundC : afterHit b (ms C) s=c := by
    change (⟨advance b.origin b.direction s,reflected (ms C) (U,V)⟩ : Ray)=c
    rw [landingC,reflected_base near]
  have exit : EscapesWithReflectingTips ms c := by
    refine downward_escape_below_right_mirror levels.le le_rfl landingLeft speed ?_ ?_
      left right near far complete ?_
    · change 0≤r*V+p*V
      exact add_mul r p V ▸ mul_nonneg (by linarith only [reboundRate]) speed.le
    · change 0<q*V+r*V
      exact add_mul q r V ▸ mul_pos (add_pos qPos rPos) speed
    · have small : X+r*H<(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2 := by
        calc
          X+r*H < r*H+r*H := by linarith only [beforeEast]
          _ = 2*r*H := by ring
          _ ≤ _ := reboundClear
      change V*X+(r*V)*H<(q*V+r*V)*min (ms Q).startPoint.2 (ms Q).endPoint.2
      nlinarith only [mul_lt_mul_of_pos_left small speed]
  refine ⟨(-q,-1),by simp,?_⟩
  apply ObtuseDirectTipEscape.reflect_and_escape firstP
  rw [reboundP]
  apply ObtuseDirectTipEscape.reflect_and_escape firstC
  rwa [reboundC]

/-- Two explicit launches cover every interior source when the right
bottom is high enough and the near segment covers the rebound range.
The source coordinate `split` chooses the launch. -/
theorem reflecting_escape_from_every_source_by_parallel_descents
    {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y split : ℝ}
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (directClear : split-p*H≤(q-p)*min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (reboundRate : -p≤right_parallel_descent_rebound_ratio p q)
    (nearWest :
      let r := right_parallel_descent_rebound_ratio p q
      min (ms C).startPoint.1 (ms C).endPoint.1≤r*H+(p-r)*((q*H-split)/(q-p)))
    (nearEast : right_parallel_descent_rebound_ratio p q*H≤max (ms C).startPoint.1 (ms C).endPoint.1)
    (reboundClear :
      let r := right_parallel_descent_rebound_ratio p q
      2*r*H≤(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ :=
  reflecting_escape_by_parallel_descents_or_far_rebound pNeg qPos wide levels below leftOf
    rightOf left right near far complete directClear reboundRate (.inl ⟨nearWest,nearEast⟩) reboundClear

#print axioms reflecting_escape_from_every_source_by_parallel_descents

/-- Choose the source split so that the first launch would reach the
right bottom at height `H`. The reachable left heights are then bounded
by `H-L`, where `L` is the height of the right bottom. -/
theorem reflecting_escape_under_parallel_descent_cutoffs
    {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y : ℝ}
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (reboundRate : -p≤right_parallel_descent_rebound_ratio p q)
    (nearWest :
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      min (ms C).startPoint.1 (ms C).endPoint.1≤p*(H-L)+right_parallel_descent_rebound_ratio p q*L)
    (nearEast : right_parallel_descent_rebound_ratio p q*H≤max (ms C).startPoint.1 (ms C).endPoint.1)
    (reboundClear :
      let r := right_parallel_descent_rebound_ratio p q
      2*r*H≤(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  let split := p*H+(q-p)*L
  have gap : q-p≠0 := (sub_pos.mpr (pNeg.trans qPos)).ne'
  have maxHeight : (q*H-split)/(q-p)=H-L := by
    apply (div_eq_iff gap).mpr
    dsimp only [split]
    ring
  refine reflecting_escape_from_every_source_by_parallel_descents (split := split) pNeg qPos wide
    levels below leftOf rightOf left right near far complete ?_ reboundRate ?_
    nearEast reboundClear
  · change split-p*H≤(q-p)*L
    dsimp only [split]
    linarith
  · let r := right_parallel_descent_rebound_ratio p q
    change min (ms C).startPoint.1 (ms C).endPoint.1≤r*H+(p-r)*((q*H-split)/(q-p))
    rw [maxHeight,show r*H+(p-r)*(H-L)=p*(H-L)+r*L by ring]
    exact nearWest

#print axioms reflecting_escape_under_parallel_descent_cutoffs

/-- A bound on the far segment's east endpoint can replace coverage of
the near mirror. Rays that rise past the near mirror either escape
immediately or leave after a finite run between the two horizontal mirrors. -/
theorem reflecting_escape_under_far_descent_cutoffs
    {n : ℕ} {ms : Fin n → Mirror} {P Q C D : Fin n} {p q H K x y : ℝ}
    (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (below : y<H) (leftOf : p*y<x) (rightOf : x<q*y)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ k, k=P ∨ k=Q ∨ k=C ∨ k=D)
    (reboundRate : -p≤right_parallel_descent_rebound_ratio p q)
    (reboundClear :
      let r := right_parallel_descent_rebound_ratio p q
      2*r*H≤(q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (farClear :
      let r := right_parallel_descent_rebound_ratio p q
      max (ms D).startPoint.1 (ms D).endPoint.1+r*K<
        (q+r)*min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
  by_cases low : L≤H
  · let split := p*H+(q-p)*L
    refine reflecting_escape_by_parallel_descents_or_far_rebound (split := split) pNeg qPos wide
      levels below leftOf rightOf left right near far complete ?_ reboundRate
      (.inr ⟨low,farClear⟩) reboundClear
    change split-p*H≤(q-p)*L
    dsimp only [split]
    linarith
  · exact ⟨(-p,-1),by simp,reflecting_escape_when_right_bottom_above_near pNeg qPos levels.le
      below leftOf rightOf left right near far complete (le_of_not_ge low)⟩

#print axioms reflecting_escape_under_far_descent_cutoffs

/-- In the concrete example a direct launch or a two-reflection launch
escapes from every source strictly inside the exterior triangle. -/
theorem three_tip_cutoff_example_escapes_from_every_source {x y : ℝ}
    (below : y<1) (leftOf : (-1/2)*y<x) (rightOf : x<3*y) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips threeTipCutoffMirrors ⟨(x,y),v⟩ := by
  apply reflecting_escape_from_every_source_by_parallel_descents
    (P := 0) (Q := 1) (C := 2) (D := 3) (p := -1/2) (q := 3) (H := 1) (K := 2) (split := 5/2)
  all_goals first
    | assumption
    | exact MirrorInteriorLeg.index_values
    | norm_num [threeTipCutoffMirrors,side,base,min_def,max_def,Fin.val_ofNat,
        threeTipCutoffMirrors_index_three,right_parallel_descent_rebound_ratio]

#print axioms three_tip_cutoff_example_escapes_from_every_source

private noncomputable def cutoffExampleTurn (v : Point) : Point :=
  reflected (threeTipCutoffMirrors 0) (reflected (threeTipCutoffMirrors 2) v)

private def cutoffExampleNumerators : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | k+1 =>
      let w := cutoffExampleNumerators k
      (-3*w.1+4*w.2,-4*w.1-3*w.2)

private theorem cutoffExampleTurn_coordinates (v : Point) :
    cutoffExampleTurn v=((-3*v.1+4*v.2)/5,(-4*v.1-3*v.2)/5) := by
  have left : side (threeTipCutoffMirrors 0) (-1/2) 0 := by norm_num [side,threeTipCutoffMirrors]
  have near : base (threeTipCutoffMirrors 2) 1 := by norm_num [base,threeTipCutoffMirrors]
  rw [cutoffExampleTurn,←Prod.eta (p := v),reflected_base near,reflected_coordinates left]
  apply Prod.ext <;> norm_num [postX,postY] <;> ring

private theorem cutoffExampleTurn_iterate (k : ℕ) :
    cutoffExampleTurn^[k] (1,0)=
      (((cutoffExampleNumerators k).1:ℝ)/5^k,((cutoffExampleNumerators k).2:ℝ)/5^k) := by
  induction k with
  | zero => norm_num [cutoffExampleNumerators]
  | succ k ih =>
      rw [Function.iterate_succ_apply',ih,cutoffExampleTurn_coordinates,cutoffExampleNumerators,pow_succ]
      apply Prod.ext <;> push_cast <;> field_simp

private theorem cutoffExampleNumerators_residues (k : ℕ) :
    let w := cutoffExampleNumerators (k+1)
    (w.1%5=2 ∧ w.2%5=1) ∨ (w.1%5=3 ∧ w.2%5=4) := by
  induction k with
  | zero => norm_num [cutoffExampleNumerators]
  | succ k ih =>
      change ((cutoffExampleNumerators (k+1)).1%5=2 ∧ (cutoffExampleNumerators (k+1)).2%5=1) ∨
        ((cutoffExampleNumerators (k+1)).1%5=3 ∧ (cutoffExampleNumerators (k+1)).2%5=4) at ih
      let w := cutoffExampleNumerators (k+1)
      change ((-3*w.1+4*w.2)%5=2 ∧ (-4*w.1-3*w.2)%5=1) ∨
        ((-3*w.1+4*w.2)%5=3 ∧ (-4*w.1-3*w.2)%5=4)
      rcases ih with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · right
        change w.1%5=2 at hx
        change w.2%5=1 at hy
        omega
      · left
        change w.1%5=3 at hx
        change w.2%5=4 at hy
        omega

/-- Repeating the reflection sequence near, left from the direction
`(1,0)` gives pairwise different directions in the concrete layout. -/
theorem three_tip_cutoff_example_has_infinite_reflected_directions :
    Function.Injective (fun k : ℕ =>
      (reflected (threeTipCutoffMirrors 0) ∘ reflected (threeTipCutoffMirrors 2))^[k] (1,0)) := by
  change Function.Injective (fun k : ℕ => cutoffExampleTurn^[k] (1,0))
  have different {i j : ℕ} (ordered : i<j)
      (same : cutoffExampleTurn^[i] (1,0)=cutoffExampleTurn^[j] (1,0)) : False := by
    have first := congrArg Prod.fst same
    rw [cutoffExampleTurn_iterate,cutoffExampleTurn_iterate] at first
    let m := (cutoffExampleNumerators i).1
    let n := (cutoffExampleNumerators j).1
    let k := j-i-1
    change (m:ℝ)/5^i=(n:ℝ)/5^j at first
    have cleared := (div_eq_div_iff (by positivity) (by positivity)).mp first
    have exponent : j=i+(k+1) := by dsimp [k]; omega
    have factor : (5:ℝ)^j=5^i*5^(k+1) := by rw [←pow_add,←exponent]
    rw [factor] at cleared
    have rat : (n:ℝ)=5^(k+1)*(m:ℝ) := by
      apply mul_right_cancel₀ (show (5:ℝ)^i≠0 by positivity)
      linear_combination -cleared
    have integer : n=(5:ℤ)^(k+1)*m := by exact_mod_cast rat
    have multiple : 5∣n := ⟨5^k*m,by rw [integer,pow_succ]; ring⟩
    have zero : n%5=0 := Int.emod_eq_zero_of_dvd multiple
    have jPos : 0<j := (Nat.zero_le i).trans_lt ordered
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jPos.ne'
    have residues := cutoffExampleNumerators_residues l
    change (cutoffExampleNumerators (l+1)).1%5=0 at zero
    omega
  intro i j same
  rcases lt_trichotomy i j with small | equal | large
  · exact (different small same).elim
  · exact equal
  · exact (different large same.symm).elim

#print axioms three_tip_cutoff_example_has_infinite_reflected_directions

/-- A layout with a near segment east of the rising landing range, so
the new far-endpoint condition can be used in place of near coverage. -/
noncomputable def farDescentMirrors (i : Fin 4) : Mirror := match i.val with
  | 2 => ⟨(17/10,1),(19/10,1),fun h => by have := congrArg Prod.fst h; norm_num at this⟩
  | 3 => ⟨(3/2,6/5),(11/5,6/5),fun h => by have := congrArg Prod.fst h; norm_num at this⟩
  | _ => threeTipCutoffMirrors i

theorem far_descent_example_mirrors_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (farDescentMirrors i).closedSegment (farDescentMirrors j).closedSegment := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,alo,ahi,rfl⟩ ⟨b,blo,bhi,meet⟩
  have meetX := congrArg Prod.fst meet
  have meetY := congrArg Prod.snd meet
  rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
    rcases MirrorInteriorLeg.index_values j with rfl | rfl | rfl | rfl
  all_goals first
    | exact different rfl
    | norm_num [farDescentMirrors,threeTipCutoffMirrors,Mirror.tangent,advance,Fin.val_ofNat,
        threeTipCutoffMirrors_index_three] at meetX meetY <;>
        linarith only [alo,ahi,blo,bhi,meetX,meetY]

theorem far_descent_example_escapes_without_near_coverage {x y : ℝ}
    (below : y<1) (leftOf : (-1/2)*y<x) (rightOf : x<3*y) :
    right_parallel_descent_rebound_ratio (-1/2) 3<
      min (farDescentMirrors 2).startPoint.1 (farDescentMirrors 2).endPoint.1 ∧
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips farDescentMirrors ⟨(x,y),v⟩ := by
  constructor
  · norm_num [right_parallel_descent_rebound_ratio,farDescentMirrors,min_def]
  · apply reflecting_escape_under_far_descent_cutoffs
      (P := 0) (Q := 1) (C := 2) (D := 3) (p := -1/2) (q := 3) (H := 1) (K := 6/5)
    all_goals first
      | assumption
      | exact MirrorInteriorLeg.index_values
      | norm_num [farDescentMirrors,threeTipCutoffMirrors,side,base,min_def,max_def,
          Fin.val_ofNat,threeTipCutoffMirrors_index_three,right_parallel_descent_rebound_ratio]

#print axioms far_descent_example_mirrors_disjoint
#print axioms far_descent_example_escapes_without_near_coverage

/-- The horizontal west probe works for this layout even though the
far mirror extends beyond the earlier right-parallel clearance bound. -/
noncomputable def horizontalWestMirrors (i : Fin 4) : Mirror :=
  if i.val=3 then ⟨(3/5,2),(8/5,2),fun h => by have := congrArg Prod.fst h; norm_num at this⟩
  else farDescentMirrors i

theorem horizontal_west_example_mirrors_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (horizontalWestMirrors i).closedSegment (horizontalWestMirrors j).closedSegment := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,alo,ahi,rfl⟩ ⟨b,blo,bhi,meet⟩
  have meetX := congrArg Prod.fst meet
  have meetY := congrArg Prod.snd meet
  rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
    rcases MirrorInteriorLeg.index_values j with rfl | rfl | rfl | rfl
  all_goals first
    | exact different rfl
    | norm_num [horizontalWestMirrors,farDescentMirrors,threeTipCutoffMirrors,Mirror.tangent,advance,
        Fin.val_ofNat,threeTipCutoffMirrors_index_three] at meetX meetY <;>
        linarith only [alo,ahi,blo,bhi,meetX,meetY]

theorem horizontal_west_example_escapes_outside_parallel_far_cutoff {x y : ℝ}
    (height : 0<y) (below : y<1) (leftOf : (-1/2)*y<x) (rightOf : x<3*y) :
    (let r := right_parallel_descent_rebound_ratio (-1/2) 3
     (3+r)*min (horizontalWestMirrors 1).startPoint.2 (horizontalWestMirrors 1).endPoint.2≤
       max (horizontalWestMirrors 3).startPoint.1 (horizontalWestMirrors 3).endPoint.1+r*2) ∧
    EscapesWithReflectingTips horizontalWestMirrors ⟨(x,y),(-1,0)⟩ := by
  constructor
  · norm_num [right_parallel_descent_rebound_ratio,horizontalWestMirrors,farDescentMirrors,
      threeTipCutoffMirrors,min_def,max_def,Fin.val_ofNat,threeTipCutoffMirrors_index_three]
  · apply horizontal_west_escape_under_far_extent
      (P := 0) (Q := 1) (C := 2) (D := 3) (p := -1/2) (q := 3) (H := 1) (K := 2)
    all_goals first
      | assumption
      | exact MirrorInteriorLeg.index_values
      | norm_num [horizontalWestMirrors,farDescentMirrors,threeTipCutoffMirrors,side,base,min_def,
          max_def,Fin.val_ofNat,threeTipCutoffMirrors_index_three,horizontal_west_rebound_ratio]

#print axioms horizontal_west_example_mirrors_disjoint
#print axioms horizontal_west_example_escapes_outside_parallel_far_cutoff

/-- A moderately sloped left tilt where the minimal aimed ratio is
the one whose downward continuation is parallel to that tilt. -/
noncomputable def aimedLeftMirrors (i : Fin 4) : Mirror := match i.val with
  | 0 => ⟨(4/25,-1/5),(-6/5,3/2),fun h => by have := congrArg Prod.snd h; norm_num at this⟩
  | 1 => ⟨(27/20,9/10),(21/10,7/5),fun h => by have := congrArg Prod.snd h; norm_num at this⟩
  | 2 => ⟨(11/10,1),(6/5,1),fun h => by have := congrArg Prod.fst h; norm_num at this⟩
  | _ => ⟨(-1/10,2),(3/10,2),fun h => by have := congrArg Prod.fst h; norm_num at this⟩

theorem aimed_left_example_mirrors_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (aimedLeftMirrors i).closedSegment (aimedLeftMirrors j).closedSegment := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,alo,ahi,rfl⟩ ⟨b,blo,bhi,meet⟩
  have meetX := congrArg Prod.fst meet
  have meetY := congrArg Prod.snd meet
  rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
    rcases MirrorInteriorLeg.index_values j with rfl | rfl | rfl | rfl
  all_goals first
    | exact different rfl
    | norm_num [aimedLeftMirrors,Mirror.tangent,advance,Fin.val_ofNat,threeTipCutoffMirrors_index_three]
        at meetX meetY <;> linarith only [alo,ahi,blo,bhi,meetX,meetY]

theorem aimed_left_example_escapes_outside_earlier_cutoffs {x y : ℝ}
    (below : y<1) (leftOf : (-4/5)*y<x) (rightOf : x<(3/2)*y) :
    1<3*((-4/5:ℝ)^2) ∧
    (let r := right_parallel_descent_rebound_ratio (-4/5) (3/2)
     (3/2+r)*min (aimedLeftMirrors 1).startPoint.2 (aimedLeftMirrors 1).endPoint.2≤
       max (aimedLeftMirrors 3).startPoint.1 (aimedLeftMirrors 3).endPoint.1+r*2) ∧
    EscapesWithReflectingTips aimedLeftMirrors ⟨(x,y),(-236/205,-23/41)⟩ := by
  have left : side (aimedLeftMirrors 0) (-4/5) 0 := by norm_num [aimedLeftMirrors,side]
  have turn : reflected (aimedLeftMirrors 0) (max (-(-4/5)) (horizontal_west_rebound_ratio (-4/5)),1)=
      (-236/205,-23/41) := by
    rw [reflected_coordinates left]
    norm_num [postX,postY,max_def,horizontal_west_rebound_ratio]
  refine ⟨by norm_num,?_,?_⟩
  · norm_num [right_parallel_descent_rebound_ratio,aimedLeftMirrors,min_def,max_def,
      Fin.val_ofNat,threeTipCutoffMirrors_index_three]
  · rw [←turn]
    apply minimal_aimed_left_escape_under_far_extent
      (P := 0) (Q := 1) (C := 2) (D := 3) (p := -4/5) (q := 3/2) (H := 1) (K := 2)
    all_goals first
      | assumption
      | exact MirrorInteriorLeg.index_values
      | norm_num [aimedLeftMirrors,side,base,min_def,max_def,Fin.val_ofNat,
          threeTipCutoffMirrors_index_three,horizontal_west_rebound_ratio,right_parallel_descent_rebound_ratio]

#print axioms aimed_left_example_mirrors_disjoint
#print axioms aimed_left_example_escapes_outside_earlier_cutoffs

open ObtuseRationalEscapeChecks (QMirror)
open ReflectingBranchCertificate (QRay point)

def rightExitExampleEndpoints (i : Fin 4) : QMirror := match i.val with
  | 0 => ⟨(4/25,-1/5),(-6/5,3/2),by decide +kernel⟩
  | 1 => ⟨(39/40,13/20),(21/10,7/5),by decide +kernel⟩
  | 2 => ⟨(-1/10,1),(7/10,1),by decide +kernel⟩
  | _ => ⟨(-1/5,2),(1/5,2),by decide +kernel⟩

noncomputable def rightExitExampleMirrors (i : Fin 4) : Mirror := (rightExitExampleEndpoints i).real

theorem right_exit_example_mirrors_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (rightExitExampleMirrors i).closedSegment (rightExitExampleMirrors j).closedSegment := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,alo,ahi,rfl⟩ ⟨b,blo,bhi,meet⟩
  have meetX := congrArg Prod.fst meet
  have meetY := congrArg Prod.snd meet
  rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
    rcases MirrorInteriorLeg.index_values j with rfl | rfl | rfl | rfl
  all_goals first
    | exact different rfl
    | norm_num [rightExitExampleMirrors,rightExitExampleEndpoints,QMirror.real,point,Mirror.tangent,advance,
        Fin.val_ofNat,threeTipCutoffMirrors_index_three] at meetX meetY <;>
        linarith only [alo,ahi,blo,bhi,meetX,meetY]

theorem right_exit_example_escapes_at_every_source {x y : ℝ}
    (below : y<1) (leftOf : (-4/5)*y<x) (rightOf : x<(3/2)*y) :
    EscapesWithReflectingTips rightExitExampleMirrors ⟨(x,y),(-236/205,-23/41)⟩ := by
  have left : side (rightExitExampleMirrors 0) (-4/5) 0 := by
    norm_num [rightExitExampleMirrors,rightExitExampleEndpoints,QMirror.real,point,side]
  have turn : reflected (rightExitExampleMirrors 0) (4/5,1)=(-236/205,-23/41) := by
    rw [reflected_coordinates left]
    norm_num [postX,postY]
  rw [←turn]
  apply aimed_left_escape_via_right_rebound
    (P := 0) (Q := 1) (C := 2) (D := 3) (p := -4/5) (q := 3/2) (H := 1) (K := 2)
  all_goals first
    | assumption
    | exact MirrorInteriorLeg.index_values
    | norm_num [rightExitExampleMirrors,rightExitExampleEndpoints,QMirror.real,point,
        side,base,min_def,max_def,Fin.val_ofNat,threeTipCutoffMirrors_index_three,
        horizontal_west_rebound_ratio,right_parallel_descent_rebound_ratio,right_descent_rebound_ratio]

private def rightExitExampleLaunch : QRay := ⟨(0,9/100),(-236/205,-23/41)⟩

/-- The right-exit example has a source whose aimed launch needs three
reflections. Its finite path also checks under the regular interior rule. -/
theorem right_exit_example_checked_three_reflection_trace :
    RationalTransparentTrace.RegularEscapeTrace rightExitExampleMirrors rightExitExampleLaunch.real 3 :=
  RationalTransparentTrace.regular_escape_length_trace rightExitExampleEndpoints (fuel := 3) (by decide +kernel)

theorem right_exit_example_exceeds_below_right_clearance_bounds :
    let L := min (rightExitExampleMirrors 1).startPoint.2 (rightExitExampleMirrors 1).endPoint.2
    (3/2+4/5)*L<2*(4/5) ∧ (3/2+4/5)*L<
      max (rightExitExampleMirrors 3).startPoint.1 (rightExitExampleMirrors 3).endPoint.1+(4/5)*2 := by
  norm_num [rightExitExampleMirrors,rightExitExampleEndpoints,QMirror.real,point,min_def,max_def,
    Fin.val_ofNat,threeTipCutoffMirrors_index_three]

#print axioms right_exit_example_mirrors_disjoint
#print axioms right_exit_example_escapes_at_every_source
#print axioms right_exit_example_checked_three_reflection_trace
#print axioms right_exit_example_exceeds_below_right_clearance_bounds

def farReturnExampleEndpoints (i : Fin 4) : QMirror := match i.val with
  | 0 => ⟨(2/25,-1/5),(-3/5,3/2),by decide +kernel⟩
  | 1 => ⟨(2,1/2),(102/25,51/50),by decide +kernel⟩
  | 2 => ⟨(-1/10,1),(11/5,1),by decide +kernel⟩
  | _ => ⟨(16/5,5/2),(19/5,5/2),by decide +kernel⟩

noncomputable def farReturnExampleMirrors (i : Fin 4) : Mirror := (farReturnExampleEndpoints i).real

theorem far_return_example_mirrors_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (farReturnExampleMirrors i).closedSegment (farReturnExampleMirrors j).closedSegment := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,alo,ahi,rfl⟩ ⟨b,blo,bhi,meet⟩
  have meetX := congrArg Prod.fst meet
  have meetY := congrArg Prod.snd meet
  rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
    rcases MirrorInteriorLeg.index_values j with rfl | rfl | rfl | rfl
  all_goals first
    | exact different rfl
    | norm_num [farReturnExampleMirrors,farReturnExampleEndpoints,QMirror.real,point,Mirror.tangent,advance,
        Fin.val_ofNat,threeTipCutoffMirrors_index_three] at meetX meetY <;>
        linarith only [alo,ahi,blo,bhi,meetX,meetY]

theorem far_return_example_escapes_at_every_source {x y : ℝ}
    (below : y<1) (leftOf : (-2/5)*y<x) (rightOf : x<4*y) :
    EscapesWithReflectingTips farReturnExampleMirrors ⟨(x,y),(-227/116,-14/29)⟩ := by
  have left : side (farReturnExampleMirrors 0) (-2/5) 0 := by
    norm_num [farReturnExampleMirrors,farReturnExampleEndpoints,QMirror.real,point,side]
  have turn : reflected (farReturnExampleMirrors 0) (7/4,1)=(-227/116,-14/29) := by
    rw [reflected_coordinates left]
    norm_num [postX,postY]
  rw [←turn]
  apply aimed_left_escape_via_right_and_far_rebounds
    (P := 0) (Q := 1) (C := 2) (D := 3) (p := -2/5) (q := 4) (H := 1) (K := 5/2)
  all_goals first
    | assumption
    | exact MirrorInteriorLeg.index_values
    | norm_num [farReturnExampleMirrors,farReturnExampleEndpoints,QMirror.real,point,
        side,base,min_def,max_def,Fin.val_ofNat,threeTipCutoffMirrors_index_three,
        horizontal_west_rebound_ratio,right_parallel_descent_rebound_ratio,right_descent_rebound_ratio]

private def farReturnExampleLaunch : QRay := ⟨(19/5,99/100),(-227/116,-14/29)⟩

/-- At this source the fixed aimed launch escapes with four transverse
interior reflections. -/
theorem far_return_example_checked_four_reflection_trace :
    RationalTransparentTrace.RegularEscapeTrace farReturnExampleMirrors farReturnExampleLaunch.real 4 :=
  RationalTransparentTrace.regular_escape_length_trace farReturnExampleEndpoints (fuel := 4) (by decide +kernel)

theorem far_return_example_exceeds_east_far_cutoff :
    let L := min (farReturnExampleMirrors 1).startPoint.2 (farReturnExampleMirrors 1).endPoint.2
    4*L+right_descent_rebound_ratio 4 (7/4)*(5/2-L)≤
      max (farReturnExampleMirrors 3).startPoint.1 (farReturnExampleMirrors 3).endPoint.1 := by
  norm_num [right_descent_rebound_ratio,farReturnExampleMirrors,farReturnExampleEndpoints,QMirror.real,point,
    min_def,max_def,Fin.val_ofNat,threeTipCutoffMirrors_index_three]

#print axioms far_return_example_mirrors_disjoint
#print axioms far_return_example_escapes_at_every_source
#print axioms far_return_example_checked_four_reflection_trace
#print axioms far_return_example_exceeds_east_far_cutoff

def repeatedFarReturnExampleEndpoints (i : Fin 4) : QMirror := match i.val with
  | 0 => ⟨(1/25,-1/5),(-3/10,3/2),by decide +kernel⟩
  | 1 => ⟨(22/5,11/20),(246/25,123/100),by decide +kernel⟩
  | 2 => ⟨(-1/10,1),(9/2,1),by decide +kernel⟩
  | _ => ⟨(69/10,2),(21/2,2),by decide +kernel⟩

noncomputable def repeatedFarReturnExampleMirrors (i : Fin 4) : Mirror :=
  (repeatedFarReturnExampleEndpoints i).real

theorem repeated_far_return_example_mirrors_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (repeatedFarReturnExampleMirrors i).closedSegment
      (repeatedFarReturnExampleMirrors j).closedSegment := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,alo,ahi,rfl⟩ ⟨b,blo,bhi,meet⟩
  have meetX := congrArg Prod.fst meet
  have meetY := congrArg Prod.snd meet
  rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
    rcases MirrorInteriorLeg.index_values j with rfl | rfl | rfl | rfl
  all_goals first
    | exact different rfl
    | norm_num [repeatedFarReturnExampleMirrors,repeatedFarReturnExampleEndpoints,QMirror.real,
        point,Mirror.tangent,advance,Fin.val_ofNat,threeTipCutoffMirrors_index_three] at meetX meetY <;>
        linarith only [alo,ahi,blo,bhi,meetX,meetY]

theorem repeated_far_return_example_escapes_at_every_source {x y : ℝ}
    (below : y<1) (leftOf : (-1/5)*y<x) (rightOf : x<8*y) :
    EscapesWithReflectingTips repeatedFarReturnExampleMirrors ⟨(x,y),(-47/13,-11/26)⟩ := by
  have left : side (repeatedFarReturnExampleMirrors 0) (-1/5) 0 := by
    norm_num [repeatedFarReturnExampleMirrors,repeatedFarReturnExampleEndpoints,QMirror.real,point,side]
  have turn : reflected (repeatedFarReturnExampleMirrors 0) (7/2,1)=(-47/13,-11/26) := by
    rw [reflected_coordinates left]
    norm_num [postX,postY]
  rw [←turn]
  apply aimed_left_escape_via_bounded_right_far_run
    (P := 0) (Q := 1) (C := 2) (D := 3) (p := -1/5) (q := 8) (H := 1) (K := 2) (rounds := 2)
  all_goals first
    | assumption
    | exact MirrorInteriorLeg.index_values
    | norm_num [repeatedFarReturnExampleMirrors,repeatedFarReturnExampleEndpoints,QMirror.real,point,
        side,base,min_def,max_def,Fin.val_ofNat,threeTipCutoffMirrors_index_three,
        horizontal_west_rebound_ratio,right_parallel_descent_rebound_ratio,right_descent_rebound_ratio,
        right_far_round_trip_cutoffs,right_far_round_trip_test,right_far_return_height]

private def repeatedFarReturnExampleLaunch : QRay := ⟨(77/10,99/100),(-47/13,-11/26)⟩

/-- The exact rational certificate takes six transverse interior
reflections before this launch escapes. -/
theorem repeated_far_return_example_checked_six_reflection_trace :
    RationalTransparentTrace.RegularEscapeTrace repeatedFarReturnExampleMirrors
      repeatedFarReturnExampleLaunch.real 6 :=
  RationalTransparentTrace.regular_escape_length_trace repeatedFarReturnExampleEndpoints
    (fuel := 6) (by decide +kernel)

theorem repeated_far_return_example_needs_more_than_one_cutoff_step :
    let L := min (repeatedFarReturnExampleMirrors 1).startPoint.2 (repeatedFarReturnExampleMirrors 1).endPoint.2
    let T := max (repeatedFarReturnExampleMirrors 1).startPoint.2 (repeatedFarReturnExampleMirrors 1).endPoint.2
    right_far_return_height 8 (right_descent_rebound_ratio 8 (7/2)) 2 L<T := by
  norm_num [right_far_return_height,right_descent_rebound_ratio,repeatedFarReturnExampleMirrors,
    repeatedFarReturnExampleEndpoints,QMirror.real,point,min_def,max_def,Fin.val_ofNat,
    threeTipCutoffMirrors_index_three]

#print axioms repeated_far_return_example_mirrors_disjoint
#print axioms repeated_far_return_example_escapes_at_every_source
#print axioms repeated_far_return_example_checked_six_reflection_trace
#print axioms repeated_far_return_example_needs_more_than_one_cutoff_step

def farThenEastExampleEndpoints (i : Fin 4) : QMirror := match i.val with
  | 1 => ⟨(2,1/2),(24/5,6/5),by decide +kernel⟩
  | 3 => ⟨(16/5,5/2),(41/10,5/2),by decide +kernel⟩
  | _ => farReturnExampleEndpoints i

noncomputable def farThenEastExampleMirrors (i : Fin 4) : Mirror := (farThenEastExampleEndpoints i).real

theorem far_then_east_example_mirrors_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (farThenEastExampleMirrors i).closedSegment (farThenEastExampleMirrors j).closedSegment := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,alo,ahi,rfl⟩ ⟨b,blo,bhi,meet⟩
  have meetX := congrArg Prod.fst meet
  have meetY := congrArg Prod.snd meet
  rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
    rcases MirrorInteriorLeg.index_values j with rfl | rfl | rfl | rfl
  all_goals first
    | exact different rfl
    | norm_num [farThenEastExampleMirrors,farThenEastExampleEndpoints,farReturnExampleEndpoints,
        QMirror.real,point,Mirror.tangent,advance,Fin.val_ofNat,threeTipCutoffMirrors_index_three]
        at meetX meetY <;> linarith only [alo,ahi,blo,bhi,meetX,meetY]

theorem far_then_east_example_escapes_at_every_source {x y : ℝ}
    (below : y<1) (leftOf : (-2/5)*y<x) (rightOf : x<4*y) :
    EscapesWithReflectingTips farThenEastExampleMirrors ⟨(x,y),(-227/116,-14/29)⟩ := by
  have left : side (farThenEastExampleMirrors 0) (-2/5) 0 := by
    norm_num [farThenEastExampleMirrors,farThenEastExampleEndpoints,farReturnExampleEndpoints,
      QMirror.real,point,side]
  have turn : reflected (farThenEastExampleMirrors 0) (7/4,1)=(-227/116,-14/29) := by
    rw [reflected_coordinates left]
    norm_num [postX,postY]
  rw [←turn]
  apply aimed_left_escape_via_bounded_right_far_run_and_east_exit
    (P := 0) (Q := 1) (C := 2) (D := 3) (p := -2/5) (q := 4) (H := 1) (K := 5/2) (rounds := 1)
  all_goals first
    | assumption
    | exact MirrorInteriorLeg.index_values
    | norm_num [farThenEastExampleMirrors,farThenEastExampleEndpoints,farReturnExampleEndpoints,
        QMirror.real,point,side,base,min_def,max_def,Fin.val_ofNat,threeTipCutoffMirrors_index_three,
        horizontal_west_rebound_ratio,right_parallel_descent_rebound_ratio,right_descent_rebound_ratio,
        right_far_round_trip_east_exit_cutoffs,right_far_round_trip_test,right_far_return_height]

theorem far_then_east_example_fails_all_height_exit_round_trip_tests (rounds : ℕ) :
    ¬right_far_round_trip_cutoffs (-2/5) 4 1 (5/2)
      (max (farThenEastExampleMirrors 1).startPoint.2 (farThenEastExampleMirrors 1).endPoint.2)
      (max (farThenEastExampleMirrors 2).startPoint.1 (farThenEastExampleMirrors 2).endPoint.1) rounds (7/4)
      (min (farThenEastExampleMirrors 1).startPoint.2 (farThenEastExampleMirrors 1).endPoint.2) := by
  cases rounds with
  | zero =>
    norm_num [farThenEastExampleMirrors,farThenEastExampleEndpoints,farReturnExampleEndpoints,
      QMirror.real,point,min_def,max_def,right_far_round_trip_cutoffs,right_far_round_trip_test]
  | succ rounds =>
    cases rounds <;>
      norm_num [farThenEastExampleMirrors,farThenEastExampleEndpoints,farReturnExampleEndpoints,
        QMirror.real,point,min_def,max_def,right_far_round_trip_cutoffs,right_far_round_trip_test,
        right_descent_rebound_ratio,right_far_return_height]

/-- At the same source as the far-return example, extending the right
mirror gives an escape after five interior reflections. -/
theorem far_then_east_example_checked_five_reflection_trace :
    RationalTransparentTrace.RegularEscapeTrace farThenEastExampleMirrors farReturnExampleLaunch.real 5 :=
  RationalTransparentTrace.regular_escape_length_trace farThenEastExampleEndpoints (fuel := 5) (by decide +kernel)

#print axioms far_then_east_example_mirrors_disjoint
#print axioms far_then_east_example_escapes_at_every_source
#print axioms far_then_east_example_fails_all_height_exit_round_trip_tests
#print axioms far_then_east_example_checked_five_reflection_trace

end OMA.S_mo_286155.ObtuseNearDirectRightPair
