import ObtusePairedTipSlopeCells

namespace OMA.S_mo_286155.ObtusePairedTipDepthExample

open TrapezoidBase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions
open ObtusePairedTipSlopeCells

private noncomputable def leftMirror : Mirror :=
  ⟨(-3,3/2),(2,-1),by
    intro same
    have h := congrArg Prod.fst same
    norm_num at h⟩

private noncomputable def rightMirror : Mirror :=
  ⟨(1/2,1/2),(3/2,3/2),by
    intro same
    have h := congrArg Prod.fst same
    norm_num at h⟩

private noncomputable def nearMirror : Mirror :=
  ⟨(0,2),(1/2,2),by
    intro same
    have h := congrArg Prod.fst same
    norm_num at h⟩

private noncomputable def farMirror : Mirror :=
  ⟨(3/2,3),(5/2,3),by
    intro same
    have h := congrArg Prod.fst same
    norm_num at h⟩

/-- A four-segment example in the normalized obtuse configuration. -/
noncomputable def scene (i : Fin 4) : Mirror :=
  if i=0 then leftMirror else if i=1 then rightMirror else if i=2 then nearMirror else farMirror

abbrev tip : Point := (0,2)

private theorem left_at : scene (0:Fin 4)=leftMirror := by simp [scene]
private theorem right_at : scene (1:Fin 4)=rightMirror := by simp [scene,show (1:Fin 4)≠0 by decide]
private theorem near_at : scene (2:Fin 4)=nearMirror := by
  simp [scene,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide]
private theorem far_at : scene (3:Fin 4)=farMirror := by
  simp [scene,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]

theorem obtuse_example_layout : Layout scene (-2) 1 2 3 := by
  constructor <;> norm_num [side,base,left_at,right_at,near_at,far_at,
    leftMirror,rightMirror,nearMirror,farMirror]

theorem obtuse_example_apex : (0,0)∈(scene 0).reflectingSegment := by
  refine ⟨3/5,by norm_num,by norm_num,?_⟩
  norm_num [left_at,leftMirror,advance,Mirror.tangent]

theorem obtuse_example_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (scene i).closedSegment (scene j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro z insideI insideJ
  obtain ⟨a,a0,a1,atA⟩ := insideI
  obtain ⟨b,b0,b1,atB⟩ := insideJ
  have X := congrArg Prod.fst (atA.symm.trans atB)
  have Y := congrArg Prod.snd (atA.symm.trans atB)
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact different rfl
  all_goals
    norm_num [left_at,right_at,near_at,far_at,leftMirror,rightMirror,nearMirror,farMirror,
      advance,Mirror.tangent] at X Y <;> linarith only [a0,a1,b0,b1,X,Y]

theorem example_three_tip_flights : ThreeTipFlights scene 0 1 3 tip 1 2 := by
  have back : Hit ⟨tip,(-2,-1)⟩ (scene 0) 1 := by
    refine ⟨by norm_num,⟨1/5,by norm_num,by norm_num,?_⟩,?_⟩
    · norm_num [left_at,leftMirror,advance,Mirror.tangent]
    · norm_num [left_at,leftMirror,Mirror.tangent]
  have bounced : Hit ⟨tip,(2,-1)⟩ (scene 1) (2/3) := by
    refine ⟨by norm_num,⟨5/6,by norm_num,by norm_num,?_⟩,?_⟩
    · norm_num [right_at,rightMirror,advance,Mirror.tangent]
    · norm_num [right_at,rightMirror,Mirror.tangent]
  have passed : Hit ⟨tip,(2,1)⟩ (scene 3) 1 := by
    refine ⟨by norm_num,⟨1/2,by norm_num,by norm_num,?_⟩,?_⟩
    · norm_num [far_at,farMirror,advance,Mirror.tangent]
    · norm_num [far_at,farMirror,Mirror.tangent]
  refine ⟨⟨1,⟨closed_contact_of_hit back,?_⟩,back⟩,
    ⟨2/3,⟨closed_contact_of_hit bounced,?_⟩,bounced⟩,
    ⟨1,⟨closed_contact_of_hit passed,?_⟩,passed⟩⟩
  all_goals
    intro j s early contact
    have positive := contact.1
    obtain ⟨k,lo,hi,position⟩ := contact.2.1
    have X := congrArg Prod.fst position
    have Y := congrArg Prod.snd position
    rcases index_values j with rfl | rfl | rfl | rfl <;>
      norm_num [left_at,right_at,near_at,far_at,leftMirror,rightMirror,nearMirror,farMirror,
        advance,Mirror.tangent] at X Y <;> linarith only [positive,early,lo,hi,X,Y]

private theorem far_outgoing_clear {u : ℝ} (low : 3/2<u) :
    ∀ j s, ¬ClosedContact ⟨(u,3),(u,-1)⟩ (scene j) s := by
  intro j s contact
  have positive := contact.1
  obtain ⟨k,lo,hi,position⟩ := contact.2.1
  have X := congrArg Prod.fst position
  have Y := congrArg Prod.snd position
  have product := mul_lt_mul_of_pos_left low positive
  rcases index_values j with rfl | rfl | rfl | rfl <;>
    norm_num [left_at,right_at,near_at,far_at,leftMirror,rightMirror,nearMirror,farMirror,
      advance,Mirror.tangent] at X Y <;> linarith only [low,positive,lo,hi,X,Y,product]

/-- This candidate has all three initial hits, but it cannot survive
one additional contact on the straight-through path at any angle. -/
theorem example_fails_deeper_check {d u : ℝ} (unit : d=1 ∨ d= -1) :
    ¬ThreeTipFlightsThrough scene 1 0 1 3 tip d u := by
  intro flights
  obtain ⟨t,first,hit⟩ := flights.1.2.2
  have flat : base (scene 3) 3 := obtuse_example_layout.far
  have height := base_hit flat hit
  have normal : d=1 := by
    rcases unit with rfl | rfl
    · rfl
    · exact (by
        simp [advance] at height
        linarith only [height,hit.1] : False).elim
  subst d
  have when : t=1 := by
    simp [advance] at height
    linarith only [height]
  subst t
  obtain ⟨k,lo,hi,position⟩ := hit.2.1
  have X := congrArg Prod.fst position
  norm_num [far_at,farMirror,advance,Mirror.tangent] at X
  have low : 3/2<u := by linarith only [lo,X]
  obtain ⟨word,z,length,walk⟩ := flights.2.2
  cases walk with
  | hit farFirst tail =>
    have same := closed_contact_time_unique farFirst.1 first.1
    rw [same] at tail
    have departure : afterHit ⟨tip,(u,1)⟩ (scene 3) 1=⟨(u,3),(u,-1)⟩ := by
      unfold afterHit
      rw [reflected_base flat]
      norm_num [advance]
    rw [departure] at tail
    cases word with
    | nil => simp at length
    | cons j rest =>
      cases tail with
      | hit later _ => exact far_outgoing_clear low j _ later.1

#print axioms obtuse_example_layout
#print axioms obtuse_example_apex
#print axioms obtuse_example_disjoint
#print axioms example_three_tip_flights
#print axioms example_fails_deeper_check

end OMA.S_mo_286155.ObtusePairedTipDepthExample
