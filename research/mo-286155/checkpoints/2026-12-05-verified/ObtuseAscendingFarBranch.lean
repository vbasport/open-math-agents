import ObtuseHorizontalProbe

namespace OMA.S_mo_286155.ObtuseAscendingFarBranch

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorInteriorLeg MirrorTipConventions
open ObtuseDirectTipAim ObtuseDirectTipEscape ReflectingBranchCertificate

/-- The coordinate of a rising ray's crossing of a horizontal level. -/
noncomputable def horizontalProjection (r : Ray) (level : ℝ) : ℝ :=
  r.origin.1+((level-r.origin.2)/r.direction.2)*r.direction.1

theorem horizontal_projection_at_level {r : Ray} {t level : ℝ}
    (rising : 0<r.direction.2) (on : (advance r.origin r.direction t).2=level) :
    advance r.origin r.direction t=(horizontalProjection r level,level) := by
  have time : t=(level-r.origin.2)/r.direction.2 := by
    apply (eq_div_iff rising.ne').mpr
    change r.origin.2+t*r.direction.2=level at on
    linarith only [on]
  apply Prod.ext
  · change r.origin.1+t*r.direction.1=horizontalProjection r level
    rw [time]
    rfl
  · exact on

private theorem first_contact_of_trapped_ray {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    (moving : r.direction≠(0,0)) (trap : ¬EscapesWithReflectingTips ms r) :
    ∃ i t, ClosedFirst ms r i t := by
  apply exists_first_of_contact
  by_contra none
  exact trap ⟨[],r,.nil _,moving,fun i t hit => none ⟨i,t,hit⟩⟩

/-- A rising ray from the interior of the wedge keeps rising after
an opposing left reflection. It can then only reach the far mirror. -/
theorem upward_left_reflection_clears_except_far {ms : Fin 4 → Mirror} {k q H K t : ℝ}
    {r : Ray} (geo : Layout ms (-k) q H K) (kPos : 0<k) (wide : 1≤k*q)
    (above : H<r.origin.2) (rise : 0<r.direction.2)
    (leftOfRight : sideValue q r.origin≤0) (rightRate : sideValue q r.direction<0)
    (rightOfLeft : 0<sideValue (-k) r.origin) (hit : ClosedContact r (ms 0) t) :
    let a := afterHit r (ms 0) t
    0<a.direction.2 ∧ ∀ i, i≠3 → ∀ s, ¬ClosedContact a (ms i) s := by
  let a := afterHit r (ms 0) t
  let X := r.direction.1
  let B := r.direction.2
  let j := AcuteCapRates.kick (-k) X B
  have onLeft : sideValue (-k) a.origin=0 := side_at_closed_point geo.left hit.2.1
  have incoming : sideValue (-k) r.direction<0 := by
    by_contra! nonnegative
    have on := onLeft
    change sideValue (-k) (advance r.origin r.direction t)=0 at on
    rw [sideValue_advance] at on
    exact (add_pos_of_pos_of_nonneg rightOfLeft (mul_nonneg hit.1.le nonnegative)).ne' on
  have inward : 0<j := by
    change X-(-k)*B<0 at incoming
    apply div_pos _ (AcuteCapRates.denom_pos (-k))
    linarith only [incoming]
  have law : j*(1+k*k)=2*((-k)*B-X) := by
    have xy := AcuteCapRates.kick_eq (-k) X B
    change j*(1+(-k)*(-k))=2*((-k)*B-X) at xy
    simpa only [neg_mul_neg] using xy
  have vel : a.direction=(X+j,B+k*j) := by
    change reflected (ms 0) r.direction=_
    have parts : r.direction=(X,B) := rfl
    rw [parts,AcuteCapRates.reflection geo.left]
    apply Prod.ext
    · rfl
    · dsimp [AcuteCapRates.turn,j]
      ring
  have rising : 0<a.direction.2 := by
    rw [vel]
    exact add_pos rise (mul_pos kPos inward)
  have leftRate : 0<sideValue (-k) a.direction := by
    change X-(-k)*B<0 at incoming
    rw [vel]
    change 0<X+j-(-k)*(B+k*j)
    linarith only [law,incoming]
  have rightOut : sideValue q a.direction<0 := by
    change X-q*B<0 at rightRate
    rw [vel]
    change X+j-q*(B+k*j)<0
    have changeRate := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr wide) inward.le
    nlinarith only [rightRate,changeRate]
  have startSide : sideValue q a.origin<0 := by
    change sideValue q (advance r.origin r.direction t)<0
    rw [sideValue_advance]
    exact add_neg_of_nonpos_of_neg leftOfRight (mul_neg_of_pos_of_neg hit.1 rightRate)
  have newAbove : H<a.origin.2 := by
    change H<r.origin.2+t*r.direction.2
    exact above.trans (lt_add_of_pos_right _ (mul_pos hit.1 rise))
  refine ⟨rising,?_⟩
  intro i h s next
  rcases index_values i with rfl | rfl | rfl | rfl
  · have on := side_at_closed_point geo.left next.2.1
    rw [sideValue_advance,onLeft,zero_add] at on
    exact (mul_pos next.1 leftRate).ne' on
  · have on := side_at_closed_point geo.right next.2.1
    rw [sideValue_advance] at on
    exact (add_neg startSide (mul_neg_of_pos_of_neg next.1 rightOut)).ne on
  · have on := level_at_closed_point geo.near next.2.1
    change a.origin.2+s*a.direction.2=H at on
    exact (newAbove.trans (lt_add_of_pos_right _ (mul_pos next.1 rising))).ne' on
  · exact h rfl

/-- A trapped ascending ray above the near level must either hit
the far mirror directly or reach it after one reflection on the
opposing tilt. Both alternatives retain the exact first contacts. -/
theorem trapped_ascending_ray_forces_far {ms : Fin 4 → Mirror} {k q H K : ℝ} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (wide : 1≤k*q)
    (above : H<r.origin.2) (rise : 0<r.direction.2)
    (leftOfRight : sideValue q r.origin≤0) (rightRate : sideValue q r.direction<0)
    (rightOfLeft : 0<sideValue (-k) r.origin)
    (trap : ¬EscapesWithReflectingTips ms r) :
    (∃ t, ClosedFirst ms r 3 t ∧ (horizontalProjection r K,K)∈(ms 3).closedSegment) ∨
    ∃ t s, ClosedFirst ms r 0 t ∧
      ClosedFirst ms (afterHit r (ms 0) t) 3 s ∧
      (horizontalProjection (afterHit r (ms 0) t) K,K)∈(ms 3).closedSegment := by
  obtain ⟨i,t,first⟩ :=
    first_contact_of_trapped_ray (fun zero => rise.ne' (congrArg Prod.snd zero)) trap
  rcases index_values i with rfl | rfl | rfl | rfl
  · let a := afterHit r (ms 0) t
    have nonescape : ¬EscapesWithReflectingTips ms a := fun leaves => trap (reflect_and_escape first leaves)
    obtain ⟨rising,clear⟩ := upward_left_reflection_clears_except_far geo kPos wide
      above rise leftOfRight rightRate rightOfLeft first.1
    obtain ⟨j,s,next⟩ := first_contact_of_trapped_ray
      (fun zero => rising.ne' (congrArg Prod.snd zero)) nonescape
    have far : j=3 := by
      by_contra other
      exact clear j other s next.1
    subst j
    have atFar := horizontal_projection_at_level rising (level_at_closed_point geo.far next.1.2.1)
    exact .inr ⟨t,s,first,next,atFar ▸ next.1.2.1⟩
  · have on := side_at_closed_point geo.right first.1.2.1
    rw [sideValue_advance] at on
    exact (add_neg_of_nonpos_of_neg leftOfRight (mul_neg_of_pos_of_neg first.1.1 rightRate)).ne on |>.elim
  · have on := level_at_closed_point geo.near first.1.2.1
    change r.origin.2+t*r.direction.2=H at on
    exact (above.trans (lt_add_of_pos_right _ (mul_pos first.1.1 rise))).ne' on |>.elim
  · have atFar := horizontal_projection_at_level rise (level_at_closed_point geo.far first.1.2.1)
    exact .inl ⟨t,first,atFar ▸ first.1.2.1⟩

#print axioms trapped_ascending_ray_forces_far

/-- The ray obtained by reflecting at the intersection with the left
support. The contact identity below fixes the actual physical domain. -/
noncomputable def projectedLeftRebound (k : ℝ) (r : Ray) : Ray :=
  let time := -sideValue (-k) r.origin / sideValue (-k) r.direction
  ⟨advance r.origin r.direction time,AcuteCapRates.turn (-k) r.direction.1 r.direction.2⟩

theorem after_hit_eq_projected_left_rebound {m : Mirror} {k t : ℝ} {r : Ray}
    (line : side m (-k) 0) (inside : 0<sideValue (-k) r.origin)
    (hit : ClosedContact r m t) : afterHit r m t=projectedLeftRebound k r := by
  have eq := side_at_closed_point line hit.2.1
  rw [sideValue_advance] at eq
  have rate : sideValue (-k) r.direction≠0 := by
    intro zero
    rw [zero,mul_zero,add_zero] at eq
    exact inside.ne' eq
  have time : t=-sideValue (-k) r.origin/sideValue (-k) r.direction :=
    (eq_div_iff rate).mpr (by linarith only [eq])
  apply AdaptiveApex.ray_eq
  · change advance r.origin r.direction t=
      advance r.origin r.direction (-sideValue (-k) r.origin/sideValue (-k) r.direction)
    rw [←time]
  · change reflected m r.direction=AcuteCapRates.turn (-k) r.direction.1 r.direction.2
    have pair : (r.direction.1,r.direction.2)=r.direction := Prod.eta _
    exact pair ▸ AcuteCapRates.reflection line r.direction.1 r.direction.2

noncomputable def afterProjectedHorizontal (r : Ray) (level : ℝ) : Ray :=
  ⟨(horizontalProjection r level,level),(r.direction.1,-r.direction.2)⟩

theorem after_hit_eq_projected_horizontal {m : Mirror} {level t : ℝ} {r : Ray}
    (line : base m level) (rise : 0<r.direction.2) (hit : ClosedContact r m t) :
    afterHit r m t=afterProjectedHorizontal r level := by
  apply AdaptiveApex.ray_eq
  · exact horizontal_projection_at_level rise (level_at_closed_point line hit.2.1)
  · change reflected m r.direction=(r.direction.1,-r.direction.2)
    have pair : (r.direction.1,r.direction.2)=r.direction := Prod.eta _
    exact pair ▸ reflected_base line r.direction.1 r.direction.2

#print axioms after_hit_eq_projected_left_rebound
#print axioms after_hit_eq_projected_horizontal

/-- A horizontal segment containing two landings is at least as
long as the distance between their horizontal coordinates. -/
theorem horizontal_length_covers_distance {m : Mirror} {h a b : ℝ}
    (flat : base m h) (first : (a,h)∈m.closedSegment) (second : (b,h)∈m.closedSegment) :
    |a-b|≤|m.endPoint.1-m.startPoint.1| := by
  have aBound := (ObtuseCornerReduction.horizontal_closed flat _).mp first
  have bBound := (ObtuseCornerReduction.horizontal_closed flat _).mp second
  have lengthEq : max m.startPoint.1 m.endPoint.1 - min m.startPoint.1 m.endPoint.1 =
      |m.endPoint.1-m.startPoint.1| := by
    rcases le_total m.startPoint.1 m.endPoint.1 with rising | falling
    · rw [max_eq_right rising,min_eq_left rising,abs_of_nonneg (sub_nonneg.mpr rising)]
    · rw [max_eq_left falling,min_eq_right falling,abs_of_nonpos (sub_nonpos.mpr falling)]
      ring
  rw [←lengthEq,abs_le]
  exact ⟨by linarith only [aBound.1,bBound.2],by linarith only [aBound.2,bBound.1]⟩

#print axioms horizontal_length_covers_distance

end OMA.S_mo_286155.ObtuseAscendingFarBranch
