import ObtuseNearVisibleContacts
import ObtuseTiltedReboundExample

namespace OMA.S_mo_286155.ObtuseNearVisibilityExample

open TrapezoidBase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions MirrorSeparation
open ObtuseWedgePhase ObtuseTiltedReboundExample ObtusePairedTipSlopeCells
open MirrorAffineContactOrder MirrorAffineVisibility ObtuseNearCoupledContacts ObtuseNearVisibleContacts
open ObtuseRightTipAngleIntervals

private noncomputable def longerNear : Mirror :=
  ⟨(0,2),(3/2,2),by
    intro same
    have x := congrArg Prod.fst same
    norm_num at x⟩

private noncomputable def narrowFar : Mirror :=
  ⟨(13/20,3),(7/10,3),by
    intro same
    have x := congrArg Prod.fst same
    norm_num at x⟩

noncomputable def scene (i : Fin 4) : Mirror :=
  if i=2 then longerNear else if i=3 then narrowFar else tallScene i

theorem leftStart : (scene 0).startPoint=(-5,5/2) := rfl
theorem leftEnd : (scene 0).endPoint=(2,-1) := rfl
theorem rightStart : (scene 1).startPoint=(1,1/2) := rfl
theorem rightEnd : (scene 1).endPoint= (3,3/2) := rfl
theorem nearStart : (scene 2).startPoint=(0,2) := rfl
theorem nearEnd : (scene 2).endPoint= (3/2,2) := rfl
theorem farStart : (scene 3).startPoint= (13/20,3) := rfl
theorem farEnd : (scene 3).endPoint= (7/10,3) := rfl

theorem visibility_example_layout : Layout scene (-2) 2 2 3 := by
  constructor <;> norm_num [side,base,leftStart,leftEnd,rightStart,rightEnd,
    nearStart,nearEnd,farStart,farEnd]

theorem visibility_example_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (scene i).closedSegment (scene j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro z onI onJ
  obtain ⟨a,loA,hiA,atA⟩ := onI
  obtain ⟨b,loB,hiB,atB⟩ := onJ
  have X := congrArg Prod.fst (atA.symm.trans atB)
  have Y := congrArg Prod.snd (atA.symm.trans atB)
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact different rfl
  all_goals
    norm_num [advance,Mirror.tangent,leftStart,leftEnd,rightStart,rightEnd,
      nearStart,nearEnd,farStart,farEnd] at X Y <;> linarith only [loA,hiA,loB,hiB,X,Y]

/-- All five geometric contacts exist at one slope. -/
theorem example_geometric_contacts :
    Satisfies (coupledNearConstraints scene (0,2) true 0 1 3 2 1) (27/40) := by
  apply (coupled_near_constraints_iff true (27/40)).mpr
  change (∃ t, Hit ⟨(0,2),(-(27/40),-1)⟩ (scene 0) t) ∧
    OrderedReflectedContacts ⟨(0,2),(27/40,-1)⟩ (scene 1) (scene 2) ∧
    OrderedReflectedContacts ⟨(0,2),(27/40,1)⟩ (scene 3) (scene 1)
  refine ⟨⟨160/107,by norm_num,⟨61/107,by norm_num,by norm_num,?_⟩,?_⟩,?_,?_⟩
  · norm_num [advance,Mirror.tangent,leftStart,leftEnd]
  · norm_num [Mirror.tangent,leftStart,leftEnd]
  · refine ⟨160/107,8000/6099,⟨by norm_num,⟨1/214,by norm_num,by norm_num,?_⟩,?_⟩,
      ⟨by norm_num,⟨5992/18297,by norm_num,by norm_num,?_⟩,?_⟩⟩
    · norm_num [advance,Mirror.tangent,rightStart,rightEnd]
    · norm_num [Mirror.tangent,rightStart,rightEnd]
    · norm_num [afterHit,reflected,dot,advance,Mirror.tangent,rightStart,rightEnd,nearStart,nearEnd]
    · norm_num [afterHit,reflected,dot,Mirror.sideRate,Mirror.tangent,rightStart,rightEnd,nearStart,nearEnd]
  · refine ⟨1,213/107,⟨by norm_num,⟨1/2,by norm_num,by norm_num,?_⟩,?_⟩,
      ⟨by norm_num,⟨109/214,by norm_num,by norm_num,?_⟩,?_⟩⟩
    · norm_num [advance,Mirror.tangent,farStart,farEnd]
    · norm_num [Mirror.tangent,farStart,farEnd]
    · unfold afterHit
      rw [reflected_base visibility_example_layout.far]
      norm_num [advance,Mirror.tangent,rightStart,rightEnd]
    · unfold afterHit
      rw [reflected_base visibility_example_layout.far]
      norm_num [Mirror.sideRate,Mirror.tangent,rightStart,rightEnd]

/-- At every eligible slope the near mirror blocks the intended
return from the far mirror directly to the right tilt. -/
theorem example_visibility_excluded (u : ℝ) :
    ¬(coupledVisibleChecks scene (0,2) true 0 1 3 2 1).holds u := by
  intro visible
  obtain ⟨_,_,t,s,_,farHit,next⟩ := (coupled_visible_iff true u).mp visible
  change Hit ⟨(0,2),(u,1)⟩ (scene 3) t at farHit
  have height := base_hit visibility_example_layout.far farHit
  change 2+t*1=3 at height
  have time : t=1 := by linarith only [height]
  rw [time] at farHit next
  have slopes : 13/20<u ∧ u<7/10 := by
    obtain ⟨a,lo,hi,position⟩ := farHit.2.1
    have X := congrArg Prod.fst position
    norm_num [advance,Mirror.tangent,farStart,farEnd] at X
    constructor <;> linarith only [lo,hi,X]
  have outgoing : afterHit ⟨(0,2),(u,verticalSign true)⟩ (scene 3) 1=⟨(u,3),(u,-1)⟩ := by
    change afterHit ⟨(0,2),(u,1)⟩ (scene 3) 1=_
    unfold afterHit
    rw [reflected_base visibility_example_layout.far]
    norm_num [advance]
  rw [outgoing] at next
  have late : 1<s := by
    obtain ⟨a,_,hi,position⟩ := next.1.2.1
    have Y := congrArg Prod.snd position
    norm_num [advance,Mirror.tangent,rightStart,rightEnd] at Y
    linarith only [hi,Y]
  have blocked : Hit ⟨(u,3),(u,-1)⟩ (scene 2) 1 := by
    refine ⟨by norm_num,⟨4*u/3,by linarith only [slopes.1],by linarith only [slopes.2],?_⟩,?_⟩
    · apply Prod.ext
      · norm_num [advance,Mirror.tangent,nearStart,nearEnd]
        ring
      · norm_num [advance,Mirror.tangent,nearStart,nearEnd]
    · norm_num [Mirror.tangent,nearStart,nearEnd]
  exact next.2 2 1 late (closed_contact_of_hit blocked)

#print axioms visibility_example_disjoint
#print axioms example_geometric_contacts
#print axioms example_visibility_excluded

end OMA.S_mo_286155.ObtuseNearVisibilityExample
