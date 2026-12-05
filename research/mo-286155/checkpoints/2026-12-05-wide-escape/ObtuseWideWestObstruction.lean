import ObtuseWideGateGeometry
import ObtuseWideEastObstruction

namespace OMA.S_mo_286155.ObtuseWideWestObstruction

open MirrorTipConventions MirrorInteriorLeg TrapezoidBase MirrorEndpointEvents
open ReflectingBranchCertificate (point)
open ObtuseRationalWideFamily (layout source layout_geometry layout_disjoint)
open MirrorFrame MirrorEndpointFrame
open ObtuseDirectTipAim (side_at_closed_point level_at_closed_point)
open ObtuseWideGateGeometry (GateSetup escape_obstructed)
open ObtuseWideUpperGeometry (UpperSetup)
open ObtuseWideUpperRight (right_height lower_ends upper_ends)
open ObtuseWideSteepPrefix ObtuseWideHorizontalDrift ObtuseWideEastObstruction

private abbrev mirrors (s : ℚ) (wide : 1≤s) : Fin 4 → Mirror := fun i => (layout s wide i).real

private def flip : Frame :=
  ⟨(0,0),(0,0),(-1,0),by norm_num,-1,by norm_num⟩

private theorem flip_vector (u : Point) : flip.vector u=(-u.1,u.2) := by
  simp [flip,Frame.vector]

private theorem flip_point (u : Point) : flip.point u=(-u.1,u.2) := by
  simp [flip,Frame.point,Frame.vector]

private def swapTilt (i : Fin 4) : Fin 4 :=
  if i=0 then 1 else if i=1 then 0 else i

@[simp] private theorem swap_zero : swapTilt 0=1 := rfl
@[simp] private theorem swap_one : swapTilt 1=0 := rfl
@[simp] private theorem swap_two : swapTilt 2=2 := rfl
@[simp] private theorem swap_three : swapTilt 3=3 := rfl

@[simp] private theorem swapTwice (i : Fin 4) : swapTilt (swapTilt i)=i := by
  rcases index_values i with rfl | rfl | rfl | rfl <;> rfl

private theorem swap_injective : Function.Injective swapTilt := by
  intro i j equal
  have twice := congrArg swapTilt equal
  simpa only [swapTwice] using twice

private noncomputable def reoriented (s : ℚ) (wide : 1≤s) (i : Fin 4) : Mirror :=
  flip.mirror (mirrors s wide (swapTilt i))

private theorem flip_start (m : Mirror) :
    (flip.mirror m).startPoint=(-m.startPoint.1,m.startPoint.2) :=
  flip_point _

private theorem flip_end (m : Mirror) :
    (flip.mirror m).endPoint=(-m.endPoint.1,m.endPoint.2) :=
  flip_point _

private theorem flip_side {m : Mirror} {k : ℝ} (line : side m k 0) :
    side (flip.mirror m) (-k) 0 := by
  simp only [side,flip_start,flip_end,neg_mul,add_zero]
  have a := line.1
  have b := line.2
  simp only [add_zero] at a b
  exact ⟨congrArg Neg.neg a,congrArg Neg.neg b⟩

private theorem flip_base {m : Mirror} {y : ℝ} (line : base m y) :
    base (flip.mirror m) y := by
  simpa only [base,flip_start,flip_end] using line

private theorem reoriented_layout (s : ℚ) (wide : 1≤s) :
    Layout (reoriented s wide) (-8*(s:ℝ)) (9*(s:ℝ)) 1 7 := by
  have g := layout_geometry s wide
  constructor
  · simpa only [reoriented,swap_zero,neg_mul] using flip_side g.right
  · simpa only [reoriented,swap_one,neg_mul,neg_neg] using flip_side g.left
  · simpa only [reoriented,swap_two] using flip_base g.near
  · simpa only [reoriented,swap_three] using flip_base g.far
  · exact g.heights

private theorem reoriented_disjoint (s : ℚ) (wide : 1≤s) (i j : Fin 4) (distinct : i≠j) :
    Disjoint (reoriented s wide i).closedSegment (reoriented s wide j).closedSegment :=
  (map_disjoint flip _ _).mpr (layout_disjoint s wide _ _ (fun eq => distinct (swap_injective eq)))

private theorem reoriented_near_ends (s : ℚ) (wide : 1≤s) :
    (reoriented s wide 2).startPoint.1=9*(s:ℝ)-1/100 ∧
      (reoriented s wide 2).endPoint.1= -8*(s:ℝ)+1/100 := by
  have ends := lower_ends s wide
  simp only [reoriented,swap_two,flip_start,flip_end,ends.1,ends.2]
  exact ⟨by ring,by ring⟩

private theorem reoriented_far_ends (s : ℚ) (wide : 1≤s) :
    (reoriented s wide 3).startPoint.1=63*(s:ℝ)-1/100 ∧
      (reoriented s wide 3).endPoint.1= -56*(s:ℝ)+1/100 := by
  have ends := upper_ends s wide
  simp only [reoriented,swap_three,flip_start,flip_end,ends.1,ends.2]
  exact ⟨by ring,by ring⟩

private theorem reoriented_right_ends (s : ℚ) (wide : 1≤s) :
    (reoriented s wide 1).startPoint.2= -1 ∧ (reoriented s wide 1).endPoint.2=8 := by
  simp only [reoriented,swap_one,flip_start,flip_end]
  change ((-1:ℚ):ℝ)= -1 ∧ ((8:ℚ):ℝ)=8
  norm_num

private theorem reoriented_left_ends (s : ℚ) (wide : 1≤s) :
    (reoriented s wide 0).startPoint.2=(1/40:ℝ) ∧ (reoriented s wide 0).endPoint.2=8 := by
  simpa only [reoriented,swap_zero,flip_start,flip_end] using right_height s wide

private theorem west_setup (s : ℚ) (wide : 1≤s) :
    GateSetup (reoriented s wide) (-8*(s:ℝ)) (9*(s:ℝ)) s (-(686/125)*(s:ℝ)) := by
  have hs : 1≤(s:ℝ) := by exact_mod_cast wide
  have geo := reoriented_layout s wide
  obtain ⟨nl,nr⟩ := reoriented_near_ends s wide
  obtain ⟨fl,fr⟩ := reoriented_far_ends s wide
  obtain ⟨rl,rh⟩ := reoriented_right_ends s wide
  obtain ⟨ll,lh⟩ := reoriented_left_ends s wide
  refine ⟨⟨by linarith only [hs],by linarith only [hs],geo,reoriented_disjoint s wide,?_,?_,?_,?_,?_⟩,
    hs,by linarith only [hs],le_rfl,le_rfl,by linarith only [hs],by linarith only [hs],?_,?_,?_,?_⟩
  · rw [nl,nr,max_eq_left (by linarith only [hs])]
    linarith
  · rw [fl,fr,min_eq_right (by linarith only [hs])]
    linarith only [hs]
  · rw [fl,fr,max_eq_left (by linarith only [hs])]
    ring
  · rw [rl,rh,min_eq_left (by norm_num)]
    norm_num
  · rw [rl,rh,max_eq_right (by norm_num)]
    norm_num
  · rw [nl,nr,min_eq_right (by linarith only [hs])]
    linarith only [hs]
  · rw [nl,nr,max_eq_left (by linarith only [hs])]
  · rw [rl,rh,min_eq_left (by norm_num)]
    linarith only [hs]
  · intro z hit left _
    have lo := (ObtuseBelowTipMargin.closed_height_bounds hit).1
    rw [ll,lh,min_eq_left (by norm_num)] at lo
    have line := side_at_closed_point geo.left hit
    unfold ObtuseWedgePhase.sideValue at line
    refine ⟨lo,?_⟩
    by_contra! high
    have scaled := mul_lt_mul_of_neg_left high (show -8*(s:ℝ)<0 by linarith only [hs])
    linarith only [line,left,scaled,hs]

private theorem frame_contact_iff (F : Frame) {m : Mirror} {r : Ray} {t : ℝ} :
    ClosedContact (F.ray r) (F.mirror m) t ↔ ClosedContact r m t := by
  unfold ClosedContact
  simp only [Frame.ray]
  rw [←map_advance, map_closedSegment]
  unfold Mirror.sideRate
  rw [map_tangent, vector_det]
  have factor : F.sign*F.scaleSq≠0 := by
    apply mul_ne_zero _ (scale_pos F).ne'
    intro zero
    have equal := F.sign_sq
    rw [zero,zero_mul] at equal
    exact zero_ne_one equal
  simp [factor]

private theorem frame_first_iff {n : ℕ} (F : Frame) (ms : Fin n → Mirror) {r : Ray} {i : Fin n}
    {t : ℝ} :
    ClosedFirst (fun j => F.mirror (ms j)) (F.ray r) i t ↔ ClosedFirst ms r i t := by
  constructor
  · intro first
    exact ⟨frame_contact_iff F |>.mp first.1,fun j t before hit =>
      first.2 j t before ((frame_contact_iff F).mpr hit)⟩
  · intro first
    exact ⟨frame_contact_iff F |>.mpr first.1,fun j t before hit =>
      first.2 j t before ((frame_contact_iff F).mp hit)⟩

private theorem frame_path {n : ℕ} (F : Frame) {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} (path : ClosedFollows ms word r a) :
    ClosedFollows (fun j => F.mirror (ms j)) word (F.ray r) (F.ray a) := by
  induction path with
  | nil => exact .nil _
  | hit first _ ih =>
    rw [map_after_hit] at ih
    exact .hit ((frame_first_iff F ms).mpr first) ih

private theorem unframe_path {n : ℕ} (F : Frame) {ms : Fin n → Mirror}
    {word : List (Fin n)} {r b : Ray}
    (path : ClosedFollows (fun j => F.mirror (ms j)) word (F.ray r) b) :
    ∃ a, b=F.ray a ∧ ClosedFollows ms word r a := by
  induction word generalizing r b with
  | nil => cases path; exact ⟨r,rfl,.nil _⟩
  | cons i word ih =>
    cases path with
    | hit first tail =>
      rw [←map_after_hit] at tail
      obtain ⟨a,whereAt,walk⟩ := ih tail
      exact ⟨a,whereAt,.hit ((frame_first_iff F ms).mp first) walk⟩

private theorem rename_path {ms : Fin 4 → Mirror} {word : List (Fin 4)} {r a : Ray}
    (path : ClosedFollows ms word r a) :
    ClosedFollows (fun j => ms (swapTilt j)) (word.map swapTilt) r a := by
  induction path with
  | nil => exact .nil _
  | @hit i t word r a first tail ih =>
    have first' : ClosedFirst (fun j => ms (swapTilt j)) r (swapTilt i) t := by
      refine ⟨?_,fun j u early hit => first.2 (swapTilt j) u early hit⟩
      simpa only [swapTwice] using first.1
    exact .hit first' (by simpa only [swapTwice] using ih)

private theorem unrename_path {ms : Fin 4 → Mirror} {word : List (Fin 4)} {r a : Ray}
    (path : ClosedFollows (fun j => ms (swapTilt j)) word r a) :
    ClosedFollows ms (word.map swapTilt) r a := by
  simpa only [swapTwice] using rename_path path

/-- Westward launches of the widened layout satisfy the same
lower bound on escape length as eastward launches. -/
theorem westward_escape_requires_bounces (s : ℚ) (wide : 1≤s) (v : Point)
    (unit : dot v v=1) (west : v.1<0) {word a}
    (path : ClosedFollows (mirrors s wide) word ⟨point (source s),v⟩ a)
    (clear : ∀ i t, ¬ClosedContact a (mirrors s wide i) t) :
    (s:ℝ)<4*((word.length:ℝ)+1) := by
  by_contra! scale
  have hs : 1≤(s:ℝ) := by exact_mod_cast wide
  let start : Ray := ⟨point (source s),v⟩
  let X : ℝ := -(686/125)*(s:ℝ)
  have startFlipped : flip.ray start=⟨(X,49/50),flip.vector v⟩ := by
    change Ray.mk (flip.point (point (source s))) (flip.vector v)=_
    rw [flip_point]
    norm_num [X,point,source]
  have mapped : ClosedFollows (reoriented s wide) (word.map swapTilt)
      (flip.ray start) (flip.ray a) := rename_path (frame_path flip path)
  have clearMapped (i : Fin 4) (t : ℝ) : ¬ClosedContact (flip.ray a) (reoriented s wide i) t :=
    fun hit => clear (swapTilt i) t ((frame_contact_iff flip).mp hit)
  have heading (pre : List (Fin 4)) (b : Ray)
      (walk : ClosedFollows (reoriented s wide) pre (flip.ray start) b) :
      (1/2:ℝ)≤b.direction.1 ∧ |b.direction.2|≤1 := by
    obtain ⟨c,rfl,original⟩ := unframe_path flip (unrename_path walk)
    have sign := wide_short_escape_no_reversal s wide v unit path clear scale original
    have negative : c.direction.1<0 :=
      (mul_pos_iff.mp sign).elim (fun h => (west.not_gt h.1).elim) (fun h => h.2)
    obtain ⟨horizontal,vertical⟩ := short_escape_prefix_components s wide v unit path clear scale original
    change (1/2:ℝ)≤(flip.vector c.direction).1 ∧ |(flip.vector c.direction).2|≤1
    rw [flip_vector]
    exact ⟨by simpa only [abs_of_neg negative] using horizontal,vertical⟩
  rw [startFlipped] at mapped heading
  exact escape_obstructed (west_setup s wide) (flip.vector v) mapped clearMapped heading

/-- No direction in the widened family can escape in k reflections
when the widening factor is at least 4(k+1). -/
theorem escape_requires_bounces (s : ℚ) (wide : 1≤s) (v : Point)
    (unit : dot v v=1) {word a}
    (path : ClosedFollows (mirrors s wide) word ⟨point (source s),v⟩ a)
    (clear : ∀ i t, ¬ClosedContact a (mirrors s wide i) t) :
    (s:ℝ)<4*((word.length:ℝ)+1) := by
  rcases lt_or_ge v.1 0 with west | nonwest
  · exact westward_escape_requires_bounces s wide v unit west path clear
  · exact nonwestward_escape_requires_bounces s wide v unit nonwest path clear

/-- No finite reflection budget suffices uniformly over the admissible
widened family, even with exactly one parallel pair. -/
theorem any_budget_can_fail (budget : ℕ) :
    ∃ s : ℚ, ∃ wide : 1≤s, ∀ v : Point, dot v v=1 →
      ∀ word a, ClosedFollows (mirrors s wide) word ⟨point (source s),v⟩ a →
        (∀ i t, ¬ClosedContact a (mirrors s wide i) t) → budget<word.length := by
  let s : ℚ := (4*(budget+1):ℕ)
  have wide : 1≤s := by dsimp [s]; push_cast; linarith only [show 0≤(budget:ℚ) by positivity]
  refine ⟨s,wide,fun v unit word a path clear => ?_⟩
  have lower := escape_requires_bounces s wide v unit path clear
  by_contra! tooShort
  have cast : (word.length:ℝ)≤(budget:ℝ) := Nat.cast_le.mpr tooShort
  dsimp [s] at lower
  push_cast at lower
  linarith only [lower,cast]

theorem source_off_mirrors (s : ℚ) (wide : 1≤s) (i : Fin 4) :
    point (source s)∉(mirrors s wide i).closedSegment := by
  have shape := layout_geometry s wide
  obtain ⟨_,height,left,right,_⟩ := ObtuseRationalWideFamily.source_in_triangle s wide
  intro hit
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact left.ne (sub_eq_zero.mp (side_at_closed_point shape.left hit)).symm
  · exact right.ne (sub_eq_zero.mp (side_at_closed_point shape.right hit))
  · exact height.ne (level_at_closed_point shape.near hit)
  · have level := level_at_closed_point shape.far hit
    linarith only [height,level]

private abbrev tangentDet (a b : Point) : ℝ := a.1*b.2-b.1*a.2

private def supportVector (s : ℝ) (i : Fin 4) : Point :=
  if i=0 then (-9*s,1) else if i=1 then (8*s,1) else (1,0)

private theorem parallel_tangent_form (s : ℚ) (wide : 1≤s) (i : Fin 4) :
    ∃ t : ℝ, t≠0 ∧ (mirrors s wide i).tangent =
      (t*(supportVector s i).1,t*(supportVector s i).2) := by
  have geo := layout_geometry s wide
  have nonzero (j : Fin 4) : (mirrors s wide j).tangent≠(0,0) := by
    intro z
    exact (mirrors s wide j).nondegenerate
      (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst z)).symm (sub_eq_zero.mp (congrArg Prod.snd z)).symm)
  have tilt (j : Fin 4) (k : ℝ) (line : side (mirrors s wide j) k 0) :
      ∃ t : ℝ, t≠0 ∧ (mirrors s wide j).tangent=(t*k,t*1) := by
    have x : (mirrors s wide j).tangent.1=k*(mirrors s wide j).tangent.2 := by
      simp only [Mirror.tangent,line.1,line.2,add_zero]
      ring
    refine ⟨(mirrors s wide j).tangent.2,?_,Prod.ext (by rw [x,mul_comm]) (by simp)⟩
    intro y
    apply nonzero j
    exact Prod.ext (by rw [x,y,mul_zero]) y
  have cap (j : Fin 4) (H : ℝ) (line : base (mirrors s wide j) H) :
      ∃ t : ℝ, t≠0 ∧ (mirrors s wide j).tangent=(t*1,t*0) := by
    have y : (mirrors s wide j).tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
    refine ⟨(mirrors s wide j).tangent.1,?_,Prod.ext (by simp) (by simpa using y)⟩
    intro x
    exact nonzero j (Prod.ext x y)
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact tilt 0 _ geo.left
  · exact tilt 1 _ geo.right
  · exact cap 2 1 geo.near
  · exact cap 3 7 geo.far

theorem exactly_one_parallel_pair (s : ℚ) (wide : 1≤s) (i j : Fin 4) (different : i≠j) :
    tangentDet (mirrors s wide i).tangent (mirrors s wide j).tangent=0 ↔
      (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) := by
  have hs : 1≤(s:ℝ) := by exact_mod_cast wide
  obtain ⟨a,an,ax⟩ := parallel_tangent_form s wide i
  obtain ⟨b,bn,bx⟩ := parallel_tangent_form s wide j
  have form : tangentDet (mirrors s wide i).tangent (mirrors s wide j).tangent =
      (a*b)*tangentDet (supportVector s i) (supportVector s j) := by
    rw [ax,bx]
    dsimp only [tangentDet]
    ring
  rw [form,mul_eq_zero]
  simp only [mul_ne_zero an bn,false_or]
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact (different rfl).elim
  all_goals norm_num [supportVector,tangentDet,Fin.ext_iff] <;> linarith only [hs]

/-- A finite cutoff fails for some obtuse four-mirror layout with one
parallel pair, with the source away from every mirror. -/
theorem no_uniform_reflection_budget (budget : ℕ) :
    ∃ (ms : Fin 4 → Mirror) (o : Point),
      (∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) ∧
      (∀ i, o∉(ms i).closedSegment) ∧
      (∀ i j, i≠j → (tangentDet (ms i).tangent (ms j).tangent=0 ↔
        (i=2 ∧ j=3) ∨ (i=3 ∧ j=2))) ∧
      (∃ p q : ℝ, Layout ms p q 1 7 ∧ 0<o.2 ∧ o.2<1 ∧ p*o.2<o.1 ∧ o.1<q*o.2 ∧
        dot (p,1) (q,1)<0) ∧
      (∀ v : Point, dot v v=1 → ∀ word a, ClosedFollows ms word ⟨o,v⟩ a →
        (∀ i t, ¬ClosedContact a (ms i) t) → budget<word.length) := by
  obtain ⟨s,wide,obstruction⟩ := any_budget_can_fail budget
  exact ⟨mirrors s wide,point (source s),layout_disjoint s wide,source_off_mirrors s wide,
    exactly_one_parallel_pair s wide,⟨-9*(s:ℝ),8*(s:ℝ),layout_geometry s wide,
      ObtuseRationalWideFamily.source_in_triangle s wide⟩,obstruction⟩

#print axioms westward_escape_requires_bounces
#print axioms escape_requires_bounces
#print axioms any_budget_can_fail
#print axioms no_uniform_reflection_budget

end OMA.S_mo_286155.ObtuseWideWestObstruction
