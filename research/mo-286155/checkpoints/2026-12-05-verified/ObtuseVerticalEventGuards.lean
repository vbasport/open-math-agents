import MirrorAffineItinerary
import ObtuseVerticalPressure

namespace OMA.S_mo_286155.ObtuseVerticalEventGuards

open MirrorTipConventions MirrorEndpointEvents MirrorEndpointFrame MirrorFrame MirrorWordUnfold MirrorSlopePaths
open MirrorSlopeSigns MirrorSlopeCells MirrorAffineContactOrder MirrorAffineVisibility MirrorAffineItinerary
open ObtuseReflectingEndpointNeighborhood ObtuseVerticalPressure
open ObtuseRightTipAngleIntervals (AffineDirection)

/-- Apply a sign to the physical height before testing it. The unfolded
mirror keeps the original labels on its endpoints. -/
noncomputable def signedHeightGuard {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (prior : List (Fin n)) (i : Fin n) (sign h : ℝ) : AngleConstraint :=
  ⟨contactBelowForm e v (copy ms prior i) (sign*(ms i).startPoint.2)
    (sign*(ms i).endPoint.2) (sign*h),true⟩

theorem signed_height_guard_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {u T t h sign : ℝ} {prior : List (Fin n)} {a : Ray} {i : Fin n}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T)
    (hit : ClosedContact a (ms i) t) :
    (signedHeightGuard ms e v prior i sign h).holds u ↔
      sign*(advance a.origin a.direction t).2<sign*h := by
  obtain ⟨s,_,_,position⟩ := hit.2.1
  have chart := (closed_chart_contact state hit.1 i).mp hit
  rw [Prod.eta] at chart
  have parameter : advance e (v.eval u) (T+t) =
      advance (copy ms prior i).startPoint (copy ms prior i).tangent s := by
    have time := (closed_chart_point state t).symm
    rw [Prod.eta,position,map_advance] at time
    simp only [copy]
    rw [map_tangent]
    exact time
  have height := congrArg Prod.snd position
  change (advance a.origin a.direction t).2 =
    (ms i).startPoint.2+s*((ms i).endPoint.2-(ms i).startPoint.2) at height
  rw [height]
  change 0<(contactBelowForm e v (copy ms prior i) (sign*(ms i).startPoint.2)
    (sign*(ms i).endPoint.2) (sign*h)).eval u ↔ _
  rw [contact_below_form_iff chart parameter,show
    sign*(ms i).startPoint.2+s*(sign*(ms i).endPoint.2-sign*(ms i).startPoint.2) =
    sign*((ms i).startPoint.2+s*((ms i).endPoint.2-(ms i).startPoint.2)) by ring]

noncomputable def lowContactGuard {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (prior : List (Fin n)) (i : Fin n) (h : ℝ) : AngleConstraint :=
  signedHeightGuard ms e v prior i 1 h

theorem low_contact_guard_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {u T t h : ℝ} {prior : List (Fin n)} {a : Ray} {i : Fin n}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T)
    (hit : ClosedContact a (ms i) t) :
    (lowContactGuard ms e v prior i h).holds u ↔ (advance a.origin a.direction t).2<h := by
  simpa only [lowContactGuard,one_mul] using signed_height_guard_iff (sign := 1) (h := h) state hit

/-- Test a component of physical velocity in the unfolded chart. -/
noncomputable def velocityProjectionGuard {n : ℕ} (ms : Fin n → Mirror)
    (v : AffineDirection) (prior : List (Fin n)) (axis : Point) (threshold : ℝ) : AngleConstraint :=
  let F := frame (prior.map ms)
  let normal := F.vector axis
  ⟨⟨dot v.offset normal-F.scaleSq*threshold,dot v.rate normal⟩,true⟩

theorem velocity_projection_guard_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {u T threshold : ℝ} {prior : List (Fin n)} {a : Ray} {axis : Point}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T) :
    (velocityProjectionGuard ms v prior axis threshold).holds u ↔ threshold<dot a.direction axis := by
  let F := frame (prior.map ms)
  have move : F.vector a.direction=v.eval u := (congrArg Ray.direction state.ray_eq).trans (Prod.eta _)
  have dotEq : dot (v.eval u) (F.vector axis)=F.scaleSq*dot a.direction axis := by
    rw [←move,vector_dot]
  have expand : (velocityProjectionGuard ms v prior axis threshold).form.eval u =
      dot (v.eval u) (F.vector axis)-F.scaleSq*threshold := by
    dsimp [velocityProjectionGuard,Affine.eval,AffineDirection.eval,dot,F]
    ring
  change 0<(velocityProjectionGuard ms v prior axis threshold).form.eval u ↔ _
  rw [expand,dotEq,←mul_sub,mul_pos_iff_of_pos_left (scale_pos F),sub_pos]

noncomputable def upwardVelocityGuard {n : ℕ} (ms : Fin n → Mirror)
    (v : AffineDirection) (prior : List (Fin n)) (threshold : ℝ) : AngleConstraint :=
  velocityProjectionGuard ms v prior (0,1) threshold

theorem upward_velocity_guard_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {u T threshold : ℝ} {prior : List (Fin n)} {a : Ray}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T) :
    (upwardVelocityGuard ms v prior threshold).holds u ↔ threshold<a.direction.2 := by
  simpa [upwardVelocityGuard,dot] using
    velocity_projection_guard_iff (axis := (0,1)) (threshold := threshold) state

/-- Add a geometric event to the exact first-contact test. -/
noncomputable def nextWithGuard {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (v : AffineDirection) (prior : List (Fin n)) (i : Fin n) (guard : AngleConstraint) :
    VisibilityChecks :=
  (nextChecks ms e v prior i).combined ⟨[guard],[]⟩

private theorem next_with_guard_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {u T : ℝ} {prior : List (Fin n)} {a : Ray} {i : Fin n}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T)
    (guard : AngleConstraint) :
    (nextWithGuard ms e v prior i guard).holds u ↔
      (∃ t, ClosedFirst ms a i t) ∧ guard.holds u := by
  rw [nextWithGuard,combined_visibility_iff,next_checks_iff state]
  simp [VisibilityChecks.holds,Satisfies]

theorem next_low_contact_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {u T h : ℝ} {prior : List (Fin n)} {a : Ray} {i : Fin n}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T) :
    (nextWithGuard ms e v prior i (lowContactGuard ms e v prior i h)).holds u ↔
      ∃ t, ClosedFirst ms a i t ∧ (advance a.origin a.direction t).2<h := by
  rw [next_with_guard_iff state]
  exact ⟨fun ⟨⟨t,hit⟩,valid⟩ => ⟨t,hit,(low_contact_guard_iff state hit.1).mp valid⟩,
    fun ⟨t,hit,low⟩ => ⟨⟨t,hit⟩,(low_contact_guard_iff state hit.1).mpr low⟩⟩

theorem next_upward_contact_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {v : AffineDirection} {u T threshold : ℝ} {prior : List (Fin n)} {a : Ray} {i : Fin n}
    (state : ClosedCheckpoint ms prior e (v.eval u).1 (v.eval u).2 a T) :
    (nextWithGuard ms e v prior i (upwardVelocityGuard ms v prior threshold)).holds u ↔
      ∃ t, ClosedFirst ms a i t ∧ threshold<a.direction.2 := by
  rw [next_with_guard_iff state,upward_velocity_guard_iff state]
  exact ⟨fun ⟨⟨t,hit⟩,upward⟩ => ⟨t,hit,upward⟩,fun ⟨t,hit,upward⟩ => ⟨⟨t,hit⟩,upward⟩⟩

#print axioms signed_height_guard_iff
#print axioms velocity_projection_guard_iff
#print axioms low_contact_guard_iff
#print axioms upward_velocity_guard_iff
#print axioms next_low_contact_iff
#print axioms next_upward_contact_iff

end OMA.S_mo_286155.ObtuseVerticalEventGuards
