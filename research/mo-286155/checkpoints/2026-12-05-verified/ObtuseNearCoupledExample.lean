import ObtuseNearCoupledContacts
import ObtuseTiltedReboundExample

namespace OMA.S_mo_286155.ObtuseNearCoupledExample

open TrapezoidBase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions MirrorSeparation
open ObtuseWedgePhase ObtuseTiltedReboundExample ObtusePairedTipSlopeCells
open MirrorAffineContactOrder ObtuseNearCoupledContacts

private noncomputable def shortRight : Mirror :=
  ⟨(1,1/2),(6/5,3/5),by
    intro same
    have x := congrArg Prod.fst same
    norm_num at x⟩

private noncomputable def narrowFar : Mirror :=
  ⟨(1/10,3),(1,3),by
    intro same
    have x := congrArg Prod.fst same
    norm_num at x⟩

noncomputable def scene (i : Fin 4) : Mirror :=
  if i=1 then shortRight else if i=3 then narrowFar else tallScene i

private theorem leftStart : (scene 0).startPoint=(-5,5/2) := rfl
private theorem leftEnd : (scene 0).endPoint=(2,-1) := rfl
private theorem rightStart : (scene 1).startPoint=(1,1/2) := rfl
private theorem rightEnd : (scene 1).endPoint=(6/5,3/5) := rfl
private theorem nearStart : (scene 2).startPoint=(0,2) := rfl
private theorem nearEnd : (scene 2).endPoint=(1/2,2) := rfl
private theorem farStart : (scene 3).startPoint=(1/10,3) := rfl
private theorem farEnd : (scene 3).endPoint=(1,3) := rfl

theorem coupled_example_layout : Layout scene (-2) 2 2 3 := by
  constructor <;> norm_num [side,base,leftStart,leftEnd,rightStart,rightEnd,
    nearStart,nearEnd,farStart,farEnd]

theorem coupled_example_disjoint (i j : Fin 4) (different : i≠j) :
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

/-- An upward ray reaches the far mirror and then the near mirror. -/
theorem example_upward_two_contacts :
    OrderedReflectedContacts ⟨(0,2),(3/20,1)⟩ (scene 3) (scene 2) := by
  refine ⟨1,1,⟨by norm_num,⟨1/18,by norm_num,by norm_num,?_⟩,?_⟩,
    ⟨by norm_num,⟨3/5,by norm_num,by norm_num,?_⟩,?_⟩⟩
  · norm_num [advance,Mirror.tangent,farStart,farEnd]
  · norm_num [Mirror.tangent,farStart,farEnd]
  · unfold afterHit
    rw [reflected_base coupled_example_layout.far]
    norm_num [advance,Mirror.tangent,nearStart,nearEnd]
  · unfold afterHit
    rw [reflected_base coupled_example_layout.far]
    norm_num [Mirror.sideRate,Mirror.tangent,nearStart,nearEnd]

/-- At another slope the downward ray reaches the right tilt and
then the near mirror. -/
theorem example_downward_two_contacts :
    OrderedReflectedContacts ⟨(0,2),(27/40,-1)⟩ (scene 1) (scene 2) := by
  refine ⟨160/107,8000/6099,⟨by norm_num,⟨5/107,by norm_num,by norm_num,?_⟩,?_⟩,
    ⟨by norm_num,⟨5992/6099,by norm_num,by norm_num,?_⟩,?_⟩⟩
  · norm_num [advance,Mirror.tangent,rightStart,rightEnd]
  · norm_num [Mirror.tangent,rightStart,rightEnd]
  · norm_num [afterHit,reflected,dot,advance,Mirror.tangent,rightStart,rightEnd,nearStart,nearEnd]
  · norm_num [afterHit,reflected,dot,Mirror.sideRate,Mirror.tangent,rightStart,rightEnd,nearStart,nearEnd]

/-- The three initial flights are physically feasible at a common slope. -/
theorem example_joint_initial_contacts :
    ThreeTipFlights scene 0 1 3 (0,2) 1 (3/4) := by
  have back : Hit ⟨(0,2),(-(3/4),-1)⟩ (scene 0) (16/11) := by
    refine ⟨by norm_num,⟨43/77,by norm_num,by norm_num,?_⟩,?_⟩
    · norm_num [advance,Mirror.tangent,leftStart,leftEnd]
    · norm_num [Mirror.tangent,leftStart,leftEnd]
  have down : Hit ⟨(0,2),(3/4,-1)⟩ (scene 1) (16/11) := by
    refine ⟨by norm_num,⟨5/11,by norm_num,by norm_num,?_⟩,?_⟩
    · norm_num [advance,Mirror.tangent,rightStart,rightEnd]
    · norm_num [Mirror.tangent,rightStart,rightEnd]
  have up : Hit ⟨(0,2),(3/4,1)⟩ (scene 3) 1 := by
    refine ⟨by norm_num,⟨13/18,by norm_num,by norm_num,?_⟩,?_⟩
    · norm_num [advance,Mirror.tangent,farStart,farEnd]
    · norm_num [Mirror.tangent,farStart,farEnd]
  refine ⟨⟨16/11,⟨closed_contact_of_hit back,?_⟩,back⟩,
    ⟨16/11,⟨closed_contact_of_hit down,?_⟩,down⟩,
    ⟨1,⟨closed_contact_of_hit up,?_⟩,up⟩⟩
  all_goals
    intro j t early contact
    have positive := contact.1
    obtain ⟨a,lo,hi,position⟩ := contact.2.1
    have X := congrArg Prod.fst position
    have Y := congrArg Prod.snd position
    rcases index_values j with rfl | rfl | rfl | rfl <;>
      norm_num [advance,Mirror.tangent,leftStart,leftEnd,rightStart,rightEnd,
        nearStart,nearEnd,farStart,farEnd] at X Y <;> linarith only [lo,hi,positive,early,X,Y]

private theorem slope_from_right_hit {u t : ℝ}
    (down : Hit ⟨(0,2),(u,-1)⟩ (scene 1) t) : 2/3≤u := by
  obtain ⟨a,lo,hi,position⟩ := down.2.1
  have X := congrArg Prod.fst position
  have Y := congrArg Prod.snd position
  norm_num [advance,Mirror.tangent,rightStart,rightEnd] at X Y
  by_contra! smaller
  have upper := mul_lt_mul_of_pos_left smaller down.1
  linarith only [lo,upper,X,Y]

private theorem clear_after_far {u : ℝ} (slope : 2/3≤u) :
    ∀ j s, ¬ClosedContact ⟨(u,3),(u,-1)⟩ (scene j) s := by
  intro j s contact
  have positive := contact.1
  obtain ⟨a,lo,hi,point⟩ := contact.2.1
  have X := congrArg Prod.fst point
  have Y := congrArg Prod.snd point
  have product := mul_le_mul_of_nonneg_left slope positive.le
  rcases index_values j with rfl | rfl | rfl | rfl <;>
    norm_num [advance,Mirror.tangent,leftStart,leftEnd,rightStart,rightEnd,
      nearStart,nearEnd,farStart,farEnd] at X Y <;>
    linarith only [lo,hi,positive,slope,product,X,Y]

/-- Each outgoing path can have a second contact on its own, but no
shared angle with these first receivers gives both second contacts. -/
theorem example_coupled_constraints_excluded (up : Bool) (j k : Fin 4) (u : ℝ) :
    ¬Satisfies (coupledNearConstraints scene (0,2) up 0 1 3 j k) u := by
  intro data
  obtain ⟨_,⟨t,s,right,_⟩,⟨v,w,far,next⟩⟩ := (coupled_near_constraints_iff up u).mp data
  cases up
  · have position := base_hit coupled_example_layout.far far
    change 2+v*(-1)=3 at position
    linarith only [position,far.1]
  · have slope := slope_from_right_hit right
    have position := base_hit coupled_example_layout.far far
    change 2+v*1=3 at position
    have atOne : v=1 := by linarith only [position]
    rw [atOne] at next far
    have outgoing : afterHit ⟨(0,2),(u,verticalSign true)⟩ (scene 3) 1=⟨(u,3),(u,-1)⟩ := by
      change afterHit ⟨(0,2),(u,1)⟩ (scene 3) 1=_
      unfold afterHit
      rw [reflected_base coupled_example_layout.far]
      norm_num [advance]
    by_cases sameTilt : k=1
    · subst k
      apply narrow_tilt_excludes_same_receiver coupled_example_layout.right coupled_example_layout.far
        (by norm_num) (by norm_num) (by norm_num) ?_ (closed_contact_of_hit right) (closed_contact_of_hit far) next
      norm_num [rightStart,rightEnd,min_def,max_def]
    · rw [outgoing] at next
      exact clear_after_far slope k w next

#print axioms coupled_example_disjoint
#print axioms example_upward_two_contacts
#print axioms example_downward_two_contacts
#print axioms example_joint_initial_contacts
#print axioms example_coupled_constraints_excluded

end OMA.S_mo_286155.ObtuseNearCoupledExample
