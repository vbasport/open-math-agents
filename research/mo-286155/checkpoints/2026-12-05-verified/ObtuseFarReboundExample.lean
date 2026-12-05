import ObtuseFarReboundShadows
import ObtusePairedTipDepthExample

namespace OMA.S_mo_286155.ObtuseFarReboundExample

open TrapezoidBase MirrorTipConventions MirrorSeparation MirrorInteriorLeg
open MirrorDoubleTip ObtuseFarTargetSource ObtuseExactTipBranches ObtuseFarReboundShadows ObtuseWedgePhase

open ObtusePairedTipDepthExample

private theorem leftStart : (scene 0).startPoint=(-3,3/2) := rfl
private theorem leftEnd : (scene 0).endPoint=(2,-1) := rfl
private theorem rightStart : (scene 1).startPoint=(1/2,1/2) := rfl
private theorem rightEnd : (scene 1).endPoint=(3/2,3/2) := rfl
private theorem nearStart : (scene 2).startPoint=(0,2) := rfl
private theorem nearEnd : (scene 2).endPoint=(1/2,2) := rfl
private theorem farStart : (scene 3).startPoint=(3/2,3) := rfl
private theorem farEnd : (scene 3).endPoint=(5/2,3) := rfl

theorem example_near_far_rebound_clearance : NearFarReboundClearance scene 2 3 := by
  have nearMax : max (scene 2).startPoint.1 (scene 2).endPoint.1=1/2 := by
    norm_num [nearStart,nearEnd,max_def]
  have farMin : min (scene 3).startPoint.1 (scene 3).endPoint.1=3/2 := by
    norm_num [farStart,farEnd,min_def]
  constructor
  · intro j different
    rcases index_values j with rfl | rfl | rfl | rfl
    · norm_num [leftStart,leftEnd,max_def]
    · norm_num [rightStart,rightEnd,max_def]
    · norm_num [nearStart,nearEnd,max_def]
    · exact (different rfl).elim
  · intro j different
    dsimp only
    rw [nearMax,farMin]
    rcases index_values j with rfl | rfl | rfl | rfl
    · norm_num [leftStart,leftEnd,reboundProjection,max_def]
    · norm_num [rightStart,rightEnd,reboundProjection,max_def]
    · norm_num [nearStart,nearEnd,reboundProjection,max_def]
    · exact (different rfl).elim

private theorem example_near_x_bounds {z : Point} (onMirror : z∈(scene 2).reflectingSegment) :
    0≤z.1 ∧ z.1≤1/2 := by
  have level := ObtuseDirectTipAim.level_at_closed_point obtuse_example_layout.near (reflecting_closed onMirror)
  have position : z=(z.1,2) := Prod.ext rfl level
  have closed : (z.1,2)∈(scene 2).closedSegment := position ▸ reflecting_closed onMirror
  have bounds := (ObtuseCornerReduction.horizontal_closed obtuse_example_layout.near z.1).mp closed
  norm_num [nearStart,nearEnd,min_def,max_def] at bounds
  exact bounds

private theorem example_far_x_bounds {z : Point} (onMirror : z∈(scene 3).reflectingSegment) :
    3/2≤z.1 ∧ z.1≤5/2 := by
  have level := ObtuseDirectTipAim.level_at_closed_point obtuse_example_layout.far (reflecting_closed onMirror)
  have position : z=(z.1,3) := Prod.ext rfl level
  have closed : (z.1,3)∈(scene 3).closedSegment := position ▸ reflecting_closed onMirror
  have bounds := (ObtuseCornerReduction.horizontal_closed obtuse_example_layout.far z.1).mp closed
  norm_num [farStart,farEnd,min_def,max_def] at bounds
  exact bounds

private theorem example_right_reflection (X Y : ℝ) :
    reflected (scene 1) (X,Y)=(Y,X) := by
  rw [AcuteCapRates.reflection obtuse_example_layout.right]
  apply Prod.ext <;> norm_num [AcuteCapRates.turn,AcuteCapRates.kick]

private theorem example_left_reflection (X Y : ℝ) :
    reflected (scene 0) (X,Y)=((3*X-4*Y)/5,(-4*X-3*Y)/5) := by
  rw [AcuteCapRates.reflection obtuse_example_layout.left]
  apply Prod.ext <;> norm_num [AcuteCapRates.turn,AcuteCapRates.kick] <;> ring

private theorem example_right_has_no_return {a : Ray} {before : Fin 4}
    (label : before=2 ∨ before=3) (arrival : a.origin∈(scene before).reflectingSegment)
    (down : a.direction.2<0) (rhoLo : 1/2<a.direction.1/a.direction.2)
    (comesFrom : a.origin.1=1/2+(a.origin.2-1/2)*(a.direction.1/a.direction.2)) :
    let b : Ray := ⟨(1/2,1/2),reflected (scene 1) a.direction⟩
    ¬((ProjectedLanding b (scene 2) 2 ∨ ProjectedLanding (virtualRay b (scene 0)) (scene 2) 2) ∨
      (ProjectedLanding b (scene 3) 3 ∨ ProjectedLanding (virtualRay b (scene 0)) (scene 3) 3)) := by
  let ρ := a.direction.1/a.direction.2
  change 1/2<ρ at rhoLo
  change a.origin.1=1/2+(a.origin.2-1/2)*ρ at comesFrom
  have rhoHi : ρ≤4/5 := by
    rcases label with rfl | rfl
    · have h := ObtuseDirectTipAim.level_at_closed_point obtuse_example_layout.near (reflecting_closed arrival)
      have x := (example_near_x_bounds arrival).2
      rw [h] at comesFrom
      linarith only [x,comesFrom,rhoLo]
    · have h := ObtuseDirectTipAim.level_at_closed_point obtuse_example_layout.far (reflecting_closed arrival)
      have x := (example_far_x_bounds arrival).2
      rw [h] at comesFrom
      linarith only [x,comesFrom]
  have xRate : a.direction.1=ρ*a.direction.2 := (div_mul_cancel₀ _ down.ne).symm
  have positive := neg_pos.mpr down
  have xDown : a.direction.1<0 := by
    rw [xRate]
    exact mul_neg_of_pos_of_neg (by linarith only [rhoLo]) down
  let b : Ray := ⟨(1/2,1/2),reflected (scene 1) a.direction⟩
  let c := virtualRay b (scene 0)
  have bDir : b.direction=(a.direction.2,a.direction.1) := by
    have reflect := example_right_reflection a.direction.1 a.direction.2
    rw [Prod.eta] at reflect
    exact reflect
  have bDown : b.direction.2<0 := by rw [bDir]; exact xDown
  have cOrigin : c.origin=(-1/10,-7/10) := by
    change ObtuseTwoGlue.image (scene 0) (1/2,1/2)=_
    rw [ObtuseTipProjectionPair.image_eq_reflected_of_support obtuse_example_layout.left,
      example_left_reflection]
    norm_num
  have cDir : c.direction=((3*a.direction.2-4*a.direction.1)/5,
      (-4*a.direction.2-3*a.direction.1)/5) := by
    change reflected (scene 0) b.direction=_
    rw [bDir,example_left_reflection]
  have cUp : 0<c.direction.2 := by
    rw [cDir,xRate]
    change 0<(-4*a.direction.2-3*(ρ*a.direction.2))/5
    have h := mul_pos (show 0<4+3*ρ by linarith only [rhoLo]) positive
    linarith only [h]
  have shallow : c.direction.1/c.direction.2≤1/32 := by
    apply (div_le_iff₀ cUp).mpr
    rw [cDir,xRate]
    have bound := mul_nonneg (show 0≤100-125*ρ by linarith only [rhoHi]) positive.le
    dsimp
    linarith only [bound]
  have direct {m : Mirror} {Y : ℝ} (above : 1/2<Y) : ¬ProjectedLanding b m Y := by
    intro landing
    exact (div_neg_of_pos_of_neg (sub_pos.mpr above) bDown).not_gt landing.2.1
  have viaLeft {m : Mirror} {Y zlo : ℝ}
      (above : -(7/10)<Y) (margin : -(1/10)+(Y+7/10)*(1/32)<zlo)
      (bound : ∀ z∈m.reflectingSegment, zlo≤z.1) : ¬ProjectedLanding c m Y := by
    rintro ⟨_,_,landing⟩
    have x := bound _ landing
    change zlo≤c.origin.1+((Y-c.origin.2)/c.direction.2)*c.direction.1 at x
    rw [cOrigin] at x
    change zlo≤ -1/10+((Y-(-7/10))/c.direction.2)*c.direction.1 at x
    have products : ((Y-(-7/10))/c.direction.2)*c.direction.1 =
        (Y+7/10)*(c.direction.1/c.direction.2) := by ring
    rw [products] at x
    have limit := mul_le_mul_of_nonneg_left shallow (by linarith only [above] : 0≤Y+7/10)
    linarith only [x,limit,margin]
  change ¬((ProjectedLanding b (scene 2) 2 ∨ ProjectedLanding c (scene 2) 2) ∨
    (ProjectedLanding b (scene 3) 3 ∨ ProjectedLanding c (scene 3) 3))
  intro reaches
  rcases reaches with (hit | hit) | (hit | hit)
  · exact direct (by norm_num) hit
  · exact viaLeft (zlo := 0) (by norm_num) (by norm_num)
      (fun _ onMirror => (example_near_x_bounds onMirror).1) hit
  · exact direct (by norm_num) hit
  · exact viaLeft (zlo := 3/2) (by norm_num) (by norm_num)
      (fun _ onMirror => (example_far_x_bounds onMirror).1) hit

/-- The disjoint example has an escaping ray at every generic source
inside its obtuse triangle. Both possible tip locations are excluded. -/
theorem example_escapes_for_generic_sources {x y : ℝ}
    (yPos : 0<y) (under : y<2) (west : -2*y<x) (east : x<y)
    (generic : ∀ B, ∀ pair∈doubleTipRays scene B, ¬OnSourceRay (x,y) pair) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips scene ⟨(x,y),v⟩ := by
  have outside (i : Fin 4) : (x,y)∉(scene i).closedSegment := by
    intro hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have onLine := ObtuseDirectTipAim.side_at_closed_point obtuse_example_layout.left hit
      exact (sub_pos.mpr west).ne' onLine
    · have onLine := ObtuseDirectTipAim.side_at_closed_point obtuse_example_layout.right hit
      exact (by simpa [sideValue] using (sub_neg.mpr east).ne : sideValue 1 (x,y)≠0) onLine
    · exact under.ne (ObtuseDirectTipAim.level_at_closed_point obtuse_example_layout.near hit)
    · exact (under.trans (by norm_num : (2:ℝ)<3)).ne
        (ObtuseDirectTipAim.level_at_closed_point obtuse_example_layout.far hit)
  by_contra trapped
  obtain ⟨before,a,label,onMirror,down,ratioLo,_,arrival,projection⟩ :=
    trapped_needs_right_tip_projection obtuse_example_layout example_near_far_rebound_clearance
      (by norm_num) (by norm_num) (by norm_num) yPos under west (by simpa using east)
      obtuse_example_apex outside obtuse_example_disjoint generic trapped
  have L : min (scene 1).startPoint.2 (scene 1).endPoint.2=1/2 := by
    norm_num [rightStart,rightEnd,min_def]
  rw [L,one_mul] at arrival projection
  apply example_right_has_no_return label onMirror down ?_ arrival projection
  norm_num at ratioLo
  exact ratioLo

#print axioms example_near_far_rebound_clearance
#print axioms example_escapes_for_generic_sources

end OMA.S_mo_286155.ObtuseFarReboundExample
