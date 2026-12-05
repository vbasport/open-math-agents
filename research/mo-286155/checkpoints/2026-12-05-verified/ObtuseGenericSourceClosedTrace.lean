import ObtuseReflectingEndpointNeighborhood

namespace OMA.S_mo_286155.ObtuseGenericSourceClosedTrace

open MirrorWordUnfold MirrorTipConventions MirrorEndpointEvents MirrorEndpointPerturbation
open MirrorDoubleTip ObtuseFarTargetSource ObtuseUnfoldedTarget MirrorClearPath
open ObtuseReflectingEndpointNeighborhood ObtuseWedgePhase

private theorem unfolded_impact {n : ℕ} {ms : Fin n → Mirror}
    {r a : Ray} {word : List (Fin n)} {i : Fin n} {T t : ℝ}
    (path : ClosedFollows ms word r a)
    (position : wordPoint (word.map ms) a.origin=advance r.origin r.direction T)
    (contact : ClosedContact a (ms i) t) :
    wordPoint ((word++[i]).map ms) (afterHit a (ms i) t).origin =
        advance r.origin r.direction (T+t) ∧
      wordPoint (word.map ms) (advance a.origin a.direction t) =
        advance r.origin r.direction (T+t) := by
  have unfolded : wordPoint (word.map ms) (advance a.origin a.direction t) =
      advance r.origin r.direction (T+t) := by
    rw [word_advance,position,(closed_unfolded path).1]
    apply Prod.ext <;> dsimp [advance] <;> ring
  refine ⟨?_,unfolded⟩
  rw [List.map_append,wordPoint_append]
  change wordPoint (word.map ms) (ObtuseTwoGlue.image (ms i) (advance a.origin a.direction t))=_
  rw [ObtuseTwoGlue.image_fixes_closed _ _ contact.2.1]
  exact unfolded

/-- Two physical reflecting-tip contacts force the same unfolded
source alignment already known for two skipped transparent tips. -/
theorem reflecting_prefix_has_at_most_one_tip {n : ℕ} {ms : Fin n → Mirror}
    {r a : Ray} {word : List (Fin n)} {count : ℕ}
    (moving : r.direction≠(0,0))
    (generic : ∀ pair∈doubleTipRays ms word.length, ¬OnSourceRay r.origin pair)
    (path : CountedTipPrefix ms r word a count) : count≤1 := by
  have auxiliary {word : List (Fin n)} {a : Ray} {count : ℕ}
      (path : CountedTipPrefix ms r word a count) (B : ℕ) (length : word.length≤B)
      (outside : ∀ pair∈doubleTipRays ms B, ¬OnSourceRay r.origin pair) :
      ∃ T≥0, wordPoint (word.map ms) a.origin=advance r.origin r.direction T ∧
        count≤1 ∧ (0<count → ∃ t, 0<t ∧ t≤T ∧
          advance r.origin r.direction t∈endpointImages ms B) := by
    induction path with
    | nil =>
      exact ⟨0,le_rfl,by simp [wordPoint,advance],by omega,fun no => (Nat.not_lt_zero _ no).elim⟩
    | @interior word a i t count past first inside ih =>
      have priorLength : word.length≤B := by simp at length; omega
      obtain ⟨T,elapsed,position,atMost,earlier⟩ := ih priorLength
      have new := (unfolded_impact past.follows position first.1).1
      refine ⟨T+t,add_nonneg elapsed first.1.1.le,new,atMost,?_⟩
      intro used
      obtain ⟨time,pos,within,listed⟩ := earlier used
      exact ⟨time,pos,within.trans (le_add_of_nonneg_right first.1.1.le),listed⟩
    | @tip word a i t count past first tip ih =>
      have priorLength : word.length≤B := by simp at length; omega
      obtain ⟨T,elapsed,position,atMost,earlier⟩ := ih priorLength
      obtain ⟨new,last⟩ := unfolded_impact past.follows position first.1
      have tipPos : 0<T+t := add_pos_of_nonneg_of_pos elapsed first.1.1
      have newTip : advance r.origin r.direction (T+t)∈endpointImages ms B := by
        rw [←last]
        exact endpoint_image_mem priorLength (reaches_endpoint_if_skipped first.1 tip)
      have none : count=0 := by
        by_contra nonzero
        obtain ⟨time,pos,within,listed⟩ := earlier (Nat.pos_of_ne_zero nonzero)
        let E := advance r.origin r.direction (T+t)
        let A := advance r.origin r.direction time
        have pair : (E,A)∈doubleTipRays ms B :=
          List.mem_flatMap.mpr ⟨E,newTip,List.mem_map.mpr ⟨A,listed,rfl⟩⟩
        exact outside (E,A) pair (source_ray_of_ordered_times moving pos
          (within.trans_lt (lt_add_of_pos_right _ first.1.1)))
      exact ⟨T+t,tipPos.le,new,by omega,fun _ => ⟨T+t,tipPos,le_rfl,newTip⟩⟩
  obtain ⟨_,_,_,atMost,_⟩ := auxiliary path word.length le_rfl generic
  exact atMost

/-- A particular itinerary with two tip reflections identifies an
exceptional source ray using only words up to its own length. -/
theorem two_reflected_tips_locate_source {n : ℕ} {ms : Fin n → Mirror}
    {r a : Ray} {word : List (Fin n)} {count : ℕ} (moving : r.direction≠(0,0))
    (path : CountedTipPrefix ms r word a count) (two : 2≤count) :
    ∃ pair∈doubleTipRays ms word.length, OnSourceRay r.origin pair := by
  by_contra! absent
  have atMost := reflecting_prefix_has_at_most_one_tip moving absent path
  omega

/-- The source of an isolated reflecting-tip escape lies on an
unfolded endpoint-pair ray from a finite list at the escape depth. -/
theorem isolated_closed_escape_locates_source {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u ε : ℝ} {a : Ray} {word : List (Fin n)} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClosedFollows ms word ⟨o,(h,u)⟩ a)
    (clear : ∀ j t, ¬ClosedContact a (ms j) t) (pos : 0<ε)
    (isolated : ∀ v, |v-u|<ε → v≠u → ¬EscapesWithReflectingTips ms ⟨o,(h,v)⟩) :
    ∃ pair∈doubleTipRays ms word.length, OnSourceRay o pair := by
  obtain ⟨count,counted⟩ := closed_prefix_has_tip_count path
  have two := isolated_escape_requires_two_tip_hits axis outside disjoint counted clear pos isolated
  exact two_reflected_tips_locate_source (fun eq => axis (congrArg Prod.fst eq)) counted two

/-- At a source off the unfolded endpoint-pair rays, any exact
reflecting-tip word in a chart persists on at least one side. -/
theorem generic_closed_prefix_persists {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {a : Ray} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (path : ClosedFollows ms word ⟨o,(h,u)⟩ a) :
    ∃ σ≠0, HoldsNear u (fun v => 0<σ*(v-u) →
      ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b) := by
  obtain ⟨count,counted⟩ := closed_prefix_has_tip_count path
  exact one_tip_prefix_persists axis outside disjoint counted
    (reflecting_prefix_has_at_most_one_tip (fun eq => axis (congrArg Prod.fst eq)) (generic word.length) counted)

/-- A reflecting-tip escape from a generic source gives common
escaping directions arbitrarily close in the same launch chart. -/
theorem generic_closed_escape_in_chart {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (escape : EscapesWithReflectingTips ms ⟨o,(h,u)⟩) :
    ∀ ε>0, ∃ v, |v-u|<ε ∧ EscapesWithReflectingTips ms ⟨o,(h,v)⟩ ∧ Escapes ms ⟨o,(h,v)⟩ := by
  obtain ⟨word,a,path,_,clear⟩ := escape
  obtain ⟨count,counted⟩ := closed_prefix_has_tip_count path
  have atMost := reflecting_prefix_has_at_most_one_tip
    (fun eq => axis (congrArg Prod.fst eq)) (generic word.length) counted
  obtain ⟨σ,nz,δ,dPos,near⟩ := escape_with_one_tip_has_open_interval axis outside disjoint counted atMost clear
  intro ε pos
  obtain ⟨v,close,side⟩ := choose_on_side (u := u) (lt_min pos dPos) nz
  obtain ⟨_,_,_,closed,ordinary⟩ := near v (close.trans_le (min_le_right _ _)) side
  exact ⟨v,close.trans_le (min_le_left _ _),closed,ordinary⟩

/-- Reflecting-tip words are preserved when changing frame. -/
theorem reflecting_path_in_frame {n : ℕ} (F : MirrorFrame.Frame)
    {ms : Fin n → Mirror} {word : List (Fin n)} {r a : Ray}
    (path : ClosedFollows ms word r a) :
    ClosedFollows (fun j => F.mirror (ms j)) word (F.ray r) (F.ray a) := by
  induction path with
  | nil => exact .nil _
  | @hit i t rest r a first tail ih =>
    rw [MirrorEndpointFrame.map_after_hit] at ih
    exact .hit ⟨(MirrorEndpointFrame.map_closed_contact F (ms i) r t).mpr first.1,
      fun j s early hit => first.2 j s early ((MirrorEndpointFrame.map_closed_contact F (ms j) r s).mp hit)⟩ ih

/-- Interchange the two coordinate axes. -/
def swapAxes : MirrorFrame.Frame :=
  ⟨(0,0),(0,0),(0,1),by norm_num,-1,by norm_num⟩

theorem swap_vector (v : Point) : swapAxes.vector v=(v.2,v.1) := by
  apply Prod.ext <;> simp [swapAxes,MirrorFrame.Frame.vector]

/-- At a generic source, every finite reflecting-tip word is
realized with interior reflections by arbitrarily close directions,
including near a vertical launch. -/
theorem generic_closed_word_realized_near {n : ℕ} {ms : Fin n → Mirror}
    {o v : Point} {word : List (Fin n)} {a : Ray} (moving : v≠(0,0))
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (path : ClosedFollows ms word ⟨o,v⟩ a) :
    ∀ ε>0, ∃ w : Point, |w.1-v.1|+|w.2-v.2|<ε ∧
      w≠(0,0) ∧ ∃ b, Follows ms word ⟨o,w⟩ b := by
  have inChart {ms : Fin n → Mirror} {s : Point} {h u : ℝ} {stop : Ray}
      (axis : h≠0)
      (outside : ∀ j, s∉(ms j).closedSegment)
      (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
      (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay s pair)
      (path : ClosedFollows ms word ⟨s,(h,u)⟩ stop) (ε : ℝ) (pos : 0<ε) :
      ∃ w, |w-u|<ε ∧ ∃ b, Follows ms word ⟨s,(h,w)⟩ b := by
    obtain ⟨σ,nz,δ,dPos,near⟩ := generic_closed_prefix_persists axis outside disjoint generic path
    obtain ⟨w,close,side⟩ := choose_on_side (u := u) (lt_min pos dPos) nz
    obtain ⟨b,path⟩ := near w (close.trans_le (min_le_right _ _)) side
    exact ⟨w,close.trans_le (min_le_left _ _),b,path.follows⟩
  intro ε pos
  by_cases horizontal : v.1=0
  · let F := swapAxes
    let scene (j : Fin n) := F.mirror (ms j)
    have vertical : v.2≠0 := fun zero => moving (Prod.ext horizontal zero)
    have launch : F.ray ⟨o,v⟩=(⟨F.point o,(v.2,v.1)⟩ : Ray) := by
      change Ray.mk (F.point o) (swapAxes.vector v)=_
      rw [swap_vector]
    have mapped := reflecting_path_in_frame F path
    rw [launch] at mapped
    have mappedOutside (j : Fin n) : F.point o∉(scene j).closedSegment :=
      fun member => outside j ((MirrorFrame.map_closedSegment F o (ms j)).mp member)
    have mappedDisjoint (i j : Fin n) (ne : i≠j) :
        Disjoint (scene i).closedSegment (scene j).closedSegment :=
      (MirrorFrame.map_disjoint F (ms i) (ms j)).mpr (disjoint i j ne)
    obtain ⟨s,near,b,ordinary⟩ := inChart vertical mappedOutside mappedDisjoint
      (MirrorTipFrame.generic_source_under_frame F ms o generic) mapped ε pos
    let w : Point := (s,v.2)
    have movingW : w≠(0,0) := fun zero => vertical (congrArg Prod.snd zero)
    have rayMap : F.ray ⟨o,w⟩=⟨F.point o,(v.2,s)⟩ := by
      change Ray.mk (F.point o) (swapAxes.vector w)=_
      rw [swap_vector]
    rw [←rayMap] at ordinary
    obtain ⟨z,_,ordinary⟩ := MirrorEndpointFrame.unmap_follows F ordinary
    exact ⟨w,by simpa [w] using near,movingW,z,ordinary⟩
  · have original : ClosedFollows ms word ⟨o,(v.1,v.2)⟩ a := by simpa only [Prod.eta] using path
    obtain ⟨s,near,z,ordinary⟩ := inChart horizontal outside disjoint generic original ε pos
    exact ⟨(v.1,s),by simpa using near,fun zero => horizontal (congrArg Prod.fst zero),z,ordinary⟩

private theorem closed_escape_moves {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    (escape : EscapesWithReflectingTips ms r) : r.direction≠(0,0) := by
  obtain ⟨word,a,path,moving,_⟩ := escape
  cases path with
  | nil => exact moving
  | hit first _ =>
    intro still
    exact first.1.2.2 (by simp [Mirror.sideRate,still])

/-- From a generic source any reflecting-tip escape, including a
vertical one, is approached by escapes under both tip conventions. -/
theorem generic_closed_escape_in_any_direction {n : ℕ} (ms : Fin n → Mirror) (o v : Point)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (escape : EscapesWithReflectingTips ms ⟨o,v⟩) :
    ∀ ε>0, ∃ w : Point, |w.1-v.1|+|w.2-v.2|<ε ∧
      EscapesWithReflectingTips ms ⟨o,w⟩ ∧ Escapes ms ⟨o,w⟩ := by
  intro ε positive
  by_cases horizontal : v.1=0
  · let F := swapAxes
    let scene (j : Fin n) := F.mirror (ms j)
    have vertical : v.2≠0 := fun zero => closed_escape_moves escape (Prod.ext horizontal zero)
    have mappedEscape : EscapesWithReflectingTips scene ⟨F.point o,(v.2,v.1)⟩ := by
      have mapped := (MirrorTipFrame.map_tip_escape_iff F ms ⟨o,v⟩).mpr escape
      change EscapesWithReflectingTips scene ⟨F.point o,swapAxes.vector v⟩ at mapped
      simpa only [swap_vector] using mapped
    have mappedOutside (j : Fin n) : F.point o∉(scene j).closedSegment :=
      fun member => outside j ((MirrorFrame.map_closedSegment F o (ms j)).mp member)
    have mappedDisjoint (i j : Fin n) (ne : i≠j) :
        Disjoint (scene i).closedSegment (scene j).closedSegment :=
      (MirrorFrame.map_disjoint F (ms i) (ms j)).mpr (disjoint i j ne)
    obtain ⟨u,near,closed,ordinary⟩ := generic_closed_escape_in_chart vertical
      mappedOutside mappedDisjoint (MirrorTipFrame.generic_source_under_frame F ms o generic)
      mappedEscape ε positive
    let w : Point := (u,v.2)
    have rayMap : F.ray ⟨o,w⟩=⟨F.point o,(v.2,u)⟩ := by
      change Ray.mk (F.point o) (swapAxes.vector w)=_
      rw [swap_vector]
    exact ⟨w,by simpa [w] using near,
      (MirrorTipFrame.map_tip_escape_iff F ms _).mp (rayMap.symm ▸ closed),
      (MirrorFrame.map_escapes_iff F ms _).mp (rayMap.symm ▸ ordinary)⟩
  · have initial : EscapesWithReflectingTips ms ⟨o,(v.1,v.2)⟩ := by
      simpa only [Prod.eta] using escape
    obtain ⟨u,near,closed,ordinary⟩ := generic_closed_escape_in_chart horizontal
      outside disjoint generic initial ε positive
    exact ⟨(v.1,u),by simpa using near,closed,ordinary⟩

/-- At a generic source, the two tip conventions agree on whether
any launch direction escapes. -/
theorem generic_source_escape_existence_agrees {n : ℕ} (ms : Fin n → Mirror) (anyMirror : Fin n)
    (o : Point) (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair) :
    (∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨o,v⟩) ↔
      (∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨o,v⟩) := by
  constructor
  · rintro ⟨v,_,closed⟩
    obtain ⟨w,_,tips,ordinary⟩ := generic_closed_escape_in_any_direction ms o v
      outside disjoint generic closed 1 zero_lt_one
    exact ⟨w,closed_escape_moves tips,ordinary⟩
  · rintro ⟨v,_,ordinary⟩
    obtain ⟨w,_,tips,_⟩ := MirrorTipFrame.generic_source_common_escape_in_any_direction
      ms anyMirror o v outside disjoint generic ordinary 1 zero_lt_one
    exact ⟨w,closed_escape_moves tips,tips⟩

/-- Every open rectangle of allowed sources contains a point
where the existence of escape is the same for both tip rules. -/
theorem generic_escape_agreement_in_rectangle {n : ℕ} (ms : Fin n → Mirror) (anyMirror : Fin n)
    {xmin xmax ymin ymax : ℝ} (width : xmin<xmax) (height : ymin<ymax)
    (outside : ∀ o : Point, xmin<o.1 → o.1<xmax → ymin<o.2 → o.2<ymax →
      ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ o : Point, xmin<o.1 ∧ o.1<xmax ∧ ymin<o.2 ∧ o.2<ymax ∧
      (∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair) ∧
      ((∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨o,v⟩) ↔
        (∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨o,v⟩)) := by
  obtain ⟨o,xl,xr,yb,yt,generic⟩ := exists_source_off_ray_lists (doubleTipRays ms)
    xmin xmax ymin ymax width height
  exact ⟨o,xl,xr,yb,yt,generic,
    generic_source_escape_existence_agrees ms anyMirror o (outside o xl xr yb yt) disjoint generic⟩

open TrapezoidBase

/-- At a generic source in the normalized remaining case, a
reflecting-tip trap must exhibit any prescribed number of tilted
mirror switches within a uniform finite depth. The statement also
covers the paths that reflect at the one possible tip. -/
theorem generic_reflecting_trap_uniform_switch_depth {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) (p q H K x y : ℝ)
    (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0)∈(ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ∀ S : ℕ, ∃ B : ℕ, ∀ {v : Point} (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      r 0=⟨(x,y),v⟩ →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∃ switches : ℕ → ℕ,
        (∀ j≤S, switches j≤B ∧ (i (switches j)=P ∨ i (switches j)=Q)) ∧
        ∀ j<S, switches j<switches (j+1) ∧ i (switches (j+1))≠i (switches j) := by
  have outside (j : Fin n) : (x,y)∉(ms j).closedSegment := by
    intro member
    rcases complete j with rfl | rfl | rfl | rfl
    · exact left.ne (sub_eq_zero.mp (ObtuseDirectTipAim.side_at_closed_point pLine member)).symm
    · exact right.ne (sub_eq_zero.mp (ObtuseDirectTipAim.side_at_closed_point qLine member))
    · exact below.ne (ObtuseDirectTipAim.level_at_closed_point nearLine member)
    · exact (below.trans levels).ne (ObtuseDirectTipAim.level_at_closed_point farLine member)
  have noOrdinary : ¬∃ v : Point, v≠(0,0) ∧ Escapes ms ⟨(x,y),v⟩ :=
    fun openEscape => trapped ((generic_source_escape_existence_agrees ms P (x,y)
      outside disjoint generic).mpr openEscape)
  intro S
  obtain ⟨B,uniform⟩ := ObtuseUniformTiltSwitch.trapped_uniform_switch_depth ms P Q C D
    p q H K x y pneg qpos wide height below levels left right complete pLine qLine nearLine farLine
    apex disjoint noOrdinary S
  refine ⟨B,?_⟩
  intro v r i t initial steps
  have moving : v≠(0,0) := by
    intro zero
    have cross := (steps 0).1.1.2.2
    rw [initial] at cross
    exact cross (by simp [Mirror.sideRate,zero])
  let word := (List.range (B+1)).map i
  have path : ClosedFollows ms word ⟨(x,y),v⟩ (r (B+1)) := by
    simpa only [word,initial,Nat.zero_add,List.range_eq_range'] using
      ObtuseReflectingTiltRuns.indexed_closed_block r i t steps 0 (B+1)
  obtain ⟨w,_,movingW,a,ordinary⟩ := generic_closed_word_realized_near moving outside disjoint generic
    path 1 zero_lt_one
  obtain ⟨u,j,s,start,trace⟩ := MirrorWordAvoidance.infinite_path ms ⟨(x,y),w⟩ movingW
    (fun escape => noOrdinary ⟨w,movingW,escape⟩)
  have actual : Follows ms ((List.range (B+1)).map j) ⟨(x,y),w⟩ (u (B+1)) := by
    simpa only [start] using ObtuseUniformTiltSwitch.indexed_initial_word u j s trace (B+1)
  have identical : word=(List.range (B+1)).map j :=
    follows_word_unique disjoint ordinary actual (by simp [word])
  have sameAt (k : ℕ) (inside : k≤B) : i k=j k := by
    have eq := congrArg (fun hits : List (Fin n) => hits[k]?) identical
    have inWord : k<B+1 := Nat.lt_succ_of_le inside
    have eqSome : some (i k)=some (j k) := by simpa [word,inWord] using eq
    exact Option.some.inj eqSome
  obtain ⟨switches,arrivals,alternating⟩ := uniform u j s start trace
  refine ⟨switches,?_,?_⟩
  · intro k before
    obtain ⟨within,which⟩ := arrivals k before
    exact ⟨within,(sameAt _ within).symm ▸ which⟩
  · intro k before
    obtain ⟨ordered,changed⟩ := alternating k before
    rw [sameAt _ (arrivals (k+1) before).1,sameAt _ (arrivals k before.le).1]
    exact ⟨ordered,changed⟩

#print axioms generic_escape_agreement_in_rectangle
#print axioms two_reflected_tips_locate_source
#print axioms isolated_closed_escape_locates_source
#print axioms generic_reflecting_trap_uniform_switch_depth
#print axioms reflecting_prefix_has_at_most_one_tip
#print axioms generic_closed_prefix_persists
#print axioms generic_closed_word_realized_near
#print axioms generic_closed_escape_in_any_direction
#print axioms generic_source_escape_existence_agrees

end OMA.S_mo_286155.ObtuseGenericSourceClosedTrace
