import ObtuseTiltedReboundClearance

namespace OMA.S_mo_286155.ObtuseTiltedReboundExample

open TrapezoidBase MirrorInteriorLeg MirrorTipConventions MirrorSeparation
open MirrorDoubleTip ObtuseFarTargetSource ObtuseWedgePhase RaySegmentTest
open ObtusePairedTipContinuations ObtusePairedTipSlopeCells ObtuseRightTipAngleIntervals ObtuseTiltedReboundClearance

private noncomputable def tallLeft : Mirror :=
  ⟨(-5,5/2),(2,-1),by
    intro same
    have x := congrArg Prod.fst same
    norm_num at x⟩

/-- The left tilt extends above the lower horizontal mirror. -/
noncomputable def tallScene (i : Fin 4) : Mirror :=
  if i=0 then tallLeft else steepScene i

private theorem leftStart : (tallScene 0).startPoint=(-5,5/2) := rfl
private theorem leftEnd : (tallScene 0).endPoint=(2,-1) := rfl
private theorem rightStart : (tallScene 1).startPoint=(1,1/2) := rfl
private theorem rightEnd : (tallScene 1).endPoint=(3,3/2) := rfl
private theorem nearStart : (tallScene 2).startPoint=(0,2) := rfl
private theorem nearEnd : (tallScene 2).endPoint=(1/2,2) := rfl
private theorem farStart : (tallScene 3).startPoint=(2,3) := rfl
private theorem farEnd : (tallScene 3).endPoint=(13/5,3) := rfl

theorem tall_example_layout : Layout tallScene (-2) 2 2 3 := by
  constructor <;> norm_num [side,base,leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd,
    farStart,farEnd]

theorem tall_example_tilt_above_near : 2<(tallScene 0).startPoint.2 := by norm_num [leftStart]

theorem tall_example_apex : (0,0)∈(tallScene 0).reflectingSegment := by
  refine ⟨5/7,by norm_num,by norm_num,?_⟩
  norm_num [advance,Mirror.tangent,leftStart,leftEnd]

theorem tall_example_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (tallScene i).closedSegment (tallScene j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro z onI onJ
  obtain ⟨a,aLo,aHi,atA⟩ := onI
  obtain ⟨b,bLo,bHi,atB⟩ := onJ
  have X := congrArg Prod.fst (atA.symm.trans atB)
  have Y := congrArg Prod.snd (atA.symm.trans atB)
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact different rfl
  all_goals
    norm_num [leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd,farStart,farEnd,
      advance,Mirror.tangent] at X Y <;> linarith only [aLo,aHi,bLo,bHi,X,Y]

/-- An explicit upward departure first reflects inside the tilted
segment beyond the lower horizontal line. -/
theorem tall_example_upward_can_hit_tilt :
    InteriorFirst tallScene ⟨(0,2),(-18,1)⟩ 0 := by
  have hit : Hit ⟨(0,2),(-18,1)⟩ (tallScene 0) (1/4) := by
    refine ⟨by norm_num,⟨1/14,by norm_num,by norm_num,?_⟩,?_⟩
    · norm_num [advance,Mirror.tangent,leftStart,leftEnd]
    · norm_num [Mirror.tangent,leftStart,leftEnd]
  refine ⟨1/4,⟨closed_contact_of_hit hit,?_⟩,hit⟩
  intro j s early contact
  have positive := contact.1
  obtain ⟨a,lo,hi,point⟩ := contact.2.1
  have X := congrArg Prod.fst point
  have Y := congrArg Prod.snd point
  rcases index_values j with rfl | rfl | rfl | rfl <;>
    norm_num [advance,Mirror.tangent,leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd,
      farStart,farEnd] at X Y <;> linarith only [positive,early,lo,hi,X,Y]

theorem tall_example_clear_upward_at_both_tips (tip : Bool) :
    ClearTipReboundsOnSide tallScene (if tip then (tallScene 2).endPoint else (tallScene 2).startPoint)
      2 true := by
  intro i possible
  rcases index_values i with rfl | rfl | rfl | rfl
  · refine ⟨(-4,2),(-5,5/2),?_,?_⟩
    · intro z onTilt above
      have bounds := (closed_point_height_bounds onTilt).2
      have high : z.2≤5/2 := by
        norm_num [leftStart,leftEnd,max_def] at bounds
        exact bounds
      have low : 2≤z.2 := (show 2<z.2 from above).le
      have within := inclined_height_endpoint_range tall_example_layout.left onTilt low high
      norm_num at within
      exact within
    · intro j other
      cases tip <;> rcases index_values j with rfl | rfl | rfl | rfl <;> try exact (other rfl).elim
      all_goals
        apply Or.inl
        refine ⟨-1,?_,?_,?_,?_⟩ <;>
          norm_num [orient,ObtuseTwoGlue.image,toward,reflected,dot,advance,Mirror.tangent,
            leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd,farStart,farEnd]
  · change 2<max (tallScene 1).startPoint.2 (tallScene 1).endPoint.2 at possible
    norm_num [rightStart,rightEnd,max_def] at possible
  · change 2<max (tallScene 2).startPoint.2 (tallScene 2).endPoint.2 at possible
    norm_num [nearStart,nearEnd,max_def] at possible
  · refine ⟨(tallScene 3).startPoint,(tallScene 3).endPoint,?_,?_⟩
    · exact fun _ onFar _ => in_endpoint_range_of_closed onFar
    · intro j other
      cases tip <;> rcases index_values j with rfl | rfl | rfl | rfl <;> try exact (other rfl).elim
      all_goals
        apply Or.inl
        refine ⟨-1,?_,?_,?_,?_⟩ <;>
          norm_num [orient,ObtuseTwoGlue.image,toward,reflected,dot,advance,Mirror.tangent,
            leftStart,leftEnd,rightStart,rightEnd,nearStart,nearEnd,farStart,farEnd]

theorem tall_example_right_intervals_empty (viaLeft prior pass bounce : Bool) :
    (rightTipRouteAngles tallScene (-2) 2 2 3 viaLeft prior pass bounce).2≤
      (rightTipRouteAngles tallScene (-2) 2 2 3 viaLeft prior pass bounce).1 := by
  rw [right_tip_routes_unchanged_on_left_support tall_example_layout steep_example_layout
    (fun j notLeft => if_neg notLeft) viaLeft prior pass bounce]
  exact steep_example_route_intervals_empty viaLeft prior pass bounce

/-- Varying the left segment inside the taller example preserves
escape, provided it remains on the same support and contains the apex
in its reflecting interior. -/
theorem tall_left_trims_escape {trimmed : Fin 4 → Mirror} {x y : ℝ}
    (geo : Layout trimmed (-2) 2 2 3)
    (leftInside : (trimmed 0).closedSegment⊆(tallScene 0).closedSegment)
    (unchanged : ∀ j, j≠0 → trimmed j=tallScene j)
    (apex : (0,0)∈(trimmed 0).reflectingSegment)
    (yPos : 0<y) (under : y<2) (west : -2*y<x) (east : x<2*y)
    (generic : ∀ B, ∀ pair∈doubleTipRays trimmed B, ¬OnSourceRay (x,y) pair) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips trimmed ⟨(x,y),v⟩ := by
  have outside (i : Fin 4) : (x,y)∉(trimmed i).closedSegment := by
    intro onMirror
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact (sub_pos.mpr west).ne' (ObtuseDirectTipAim.side_at_closed_point geo.left onMirror)
    · exact (sub_neg.mpr east).ne (ObtuseDirectTipAim.side_at_closed_point geo.right onMirror)
    · exact under.ne (ObtuseDirectTipAim.level_at_closed_point geo.near onMirror)
    · exact (under.trans (by norm_num : (2:ℝ)<3)).ne
        (ObtuseDirectTipAim.level_at_closed_point geo.far onMirror)
  have inside (i : Fin 4) : (trimmed i).closedSegment⊆(tallScene i).closedSegment := by
    by_cases left : i=0
    · subst i; exact leftInside
    · rw [unchanged i left]
  have apart (i j : Fin 4) (different : i≠j) : Disjoint (trimmed i).closedSegment (trimmed j).closedSegment :=
    (tall_example_disjoint i j different).mono (inside i) (inside j)
  have clearNear (tip : Bool) : ClearTipReboundsOnSide trimmed
      (if tip then (trimmed 2).endPoint else (trimmed 2).startPoint) 2 true := by
    rw [unchanged 2 (by decide)]
    exact rebound_clearance_of_left_trim tall_example_layout geo leftInside unchanged
      (tall_example_clear_upward_at_both_tips tip)
  have empty (viaLeft prior pass bounce : Bool) :
      (rightTipRouteAngles trimmed (-2) 2 2 3 viaLeft prior pass bounce).2≤
        (rightTipRouteAngles trimmed (-2) 2 2 3 viaLeft prior pass bounce).1 := by
    rw [right_tip_routes_unchanged_on_left_support geo tall_example_layout unchanged viaLeft prior pass bounce]
    exact tall_example_right_intervals_empty viaLeft prior pass bounce
  exact escape_of_tip_rebound_and_route_exclusions geo
    (by norm_num) (by norm_num) (by norm_num) yPos under west east apex outside
    apart generic (fun tip => ⟨true,clearNear tip⟩) empty

/-- The two lower tips and every right-tip route are excluded,
including when the upward branch can hit the left tilt first. -/
theorem tall_example_escapes {x y : ℝ}
    (yPos : 0<y) (under : y<2) (west : -2*y<x) (east : x<2*y)
    (generic : ∀ B, ∀ pair∈doubleTipRays tallScene B, ¬OnSourceRay (x,y) pair) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips tallScene ⟨(x,y),v⟩ :=
  tall_left_trims_escape tall_example_layout (fun _ h => h) (fun _ _ => rfl)
    tall_example_apex yPos under west east generic

#print axioms tall_example_tilt_above_near
#print axioms tall_example_upward_can_hit_tilt
#print axioms tall_example_clear_upward_at_both_tips
#print axioms tall_example_right_intervals_empty
#print axioms tall_left_trims_escape
#print axioms tall_example_escapes

end OMA.S_mo_286155.ObtuseTiltedReboundExample
