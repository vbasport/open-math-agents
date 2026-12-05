import ObtusePairedTipContinuations
import ObtuseEndpointOnlyCells
import ObtuseNearApexOutwardFan

namespace OMA.S_mo_286155.ObtusePairedTipSlopeCells

open TrapezoidBase MirrorEndpointFrame MirrorFrame MirrorTipConventions MirrorEndpointEvents
open MirrorWordUnfold MirrorSlopePaths
open MirrorSlopeSigns MirrorSlopeCells ObtusePrefixSlopeCells ObtuseEndpointOnlyCells
open ObtusePairedTipContinuations
open ObtuseHorizontalFrequency (rescale)
open ObtuseNearApexEscape (rescale_tip_follows)
open MirrorInteriorLeg MirrorDoubleTip ObtuseFarTargetSource
open ObtuseTrappedTipDensity ObtuseTipTransitionLimit ObtuseRightTipCandidates ObtuseNearTipCandidates

/-- A transverse first contact, strictly inside its receiving mirror. -/
def InteriorFirst {n : ℕ} (ms : Fin n → Mirror) (r : Ray) (i : Fin n) : Prop :=
  ∃ t, ClosedFirst ms r i t ∧ Hit r (ms i) t

private theorem map_closed_first_iff {n : ℕ} (F : Frame) (ms : Fin n → Mirror)
    (r : Ray) (i : Fin n) (t : ℝ) :
    ClosedFirst (fun j => F.mirror (ms j)) (F.ray r) i t ↔ ClosedFirst ms r i t := by
  constructor
  · intro first
    exact ⟨(map_closed_contact F (ms i) r t).mp first.1,
      fun j s early contact => first.2 j s early ((map_closed_contact F (ms j) r s).mpr contact)⟩
  · intro first
    exact ⟨(map_closed_contact F (ms i) r t).mpr first.1,
      fun j s early contact => first.2 j s early ((map_closed_contact F (ms j) r s).mp contact)⟩

private theorem map_closed_path {n : ℕ} {ms : Fin n → Mirror} (F : Frame)
    {word : List (Fin n)} {a b : Ray} (path : ClosedFollows ms word a b) :
    ClosedFollows (fun j => F.mirror (ms j)) word (F.ray a) (F.ray b) := by
  induction path with
  | nil => exact .nil _
  | hit first _ ih =>
    exact .hit ((map_closed_first_iff F ms _ _ _).mpr first) (map_after_hit F _ _ _ ▸ ih)

private theorem unmap_closed_path {n : ℕ} {ms : Fin n → Mirror} (F : Frame)
    {word : List (Fin n)} {a b : Ray} (path : ClosedFollows (fun j => F.mirror (ms j)) word a b)
    {r : Ray} (start : a=F.ray r) :
    ∃ endRay, ClosedFollows ms word r endRay := by
  induction path generalizing r with
  | nil => exact ⟨r,.nil _⟩
  | hit first _ ih =>
    rw [start] at first
    have physical := (map_closed_first_iff F ms _ _ _).mp first
    obtain ⟨endRay,tail⟩ := ih (by rw [map_after_hit,start])
    exact ⟨endRay,.hit physical tail⟩

private theorem map_interior_first_iff {n : ℕ} (F : Frame) (ms : Fin n → Mirror)
    (r : Ray) (i : Fin n) :
    InteriorFirst (fun j => F.mirror (ms j)) (F.ray r) i ↔ InteriorFirst ms r i := by
  simp only [InteriorFirst,map_closed_first_iff,map_hit_iff]

private theorem scaled_contact_iff {n : ℕ} (ms : Fin n → Mirror) (i : Fin n) {e v : Point}
    {c t : ℝ} (positive : 0<c) :
    ClosedContact ⟨e,(c*v.1,c*v.2)⟩ (ms i) t ↔ ClosedContact ⟨e,v⟩ (ms i) (t*c) := by
  have point : advance e (c*v.1,c*v.2) t=advance e v (t*c) := by
    apply Prod.ext <;> dsimp [advance] <;> ring
  have rate : (ms i).sideRate (c*v.1,c*v.2)=c*(ms i).sideRate v := by
    dsimp [Mirror.sideRate]
    ring
  constructor
  · rintro ⟨pos,onLine,transverse⟩
    change advance e (c*v.1,c*v.2) t∈(ms i).closedSegment at onLine
    change (ms i).sideRate (c*v.1,c*v.2)≠0 at transverse
    rw [point] at onLine
    rw [rate] at transverse
    exact ⟨mul_pos pos positive,onLine,right_ne_zero_of_mul transverse⟩
  · rintro ⟨pos,onLine,transverse⟩
    refine ⟨pos_of_mul_pos_left pos positive.le,?_,?_⟩
    · change advance e (c*v.1,c*v.2) t∈(ms i).closedSegment
      exact point.symm ▸ onLine
    · change (ms i).sideRate (c*v.1,c*v.2)≠0
      rw [rate]
      exact mul_ne_zero positive.ne' transverse

private theorem scaled_hit_iff {n : ℕ} (ms : Fin n → Mirror) (i : Fin n) {e v : Point}
    {c t : ℝ} (positive : 0<c) :
    Hit ⟨e,(c*v.1,c*v.2)⟩ (ms i) t ↔ Hit ⟨e,v⟩ (ms i) (t*c) := by
  have point : advance e (c*v.1,c*v.2) t=advance e v (t*c) := by
    apply Prod.ext <;> dsimp [advance] <;> ring
  constructor
  · intro hit
    have contact := (scaled_contact_iff ms i positive).mp (closed_contact_of_hit hit)
    exact ⟨contact.1,point ▸ hit.2.1,sub_ne_zero.mp contact.2.2⟩
  · intro hit
    have contact := (scaled_contact_iff ms i positive).mpr (closed_contact_of_hit hit)
    exact ⟨contact.1,point.symm ▸ hit.2.1,sub_ne_zero.mp contact.2.2⟩

private theorem scaled_interior_first_iff {n : ℕ} (ms : Fin n → Mirror) (i : Fin n)
    {e v : Point} {c : ℝ} (positive : 0<c) :
    InteriorFirst ms ⟨e,(c*v.1,c*v.2)⟩ i ↔ InteriorFirst ms ⟨e,v⟩ i := by
  constructor
  · rintro ⟨t,first,hit⟩
    have inside := (scaled_hit_iff ms i positive).mp hit
    refine ⟨t*c,⟨closed_contact_of_hit inside,?_⟩,inside⟩
    intro j s early contact
    have elapsed : s/c*c=s := div_mul_cancel₀ _ positive.ne'
    apply first.2 j (s/c) ((div_lt_iff₀ positive).mpr early)
    exact (scaled_contact_iff ms j positive).mpr (elapsed.symm ▸ contact)
  · rintro ⟨t,first,hit⟩
    have elapsed : t/c*c=t := div_mul_cancel₀ _ positive.ne'
    have inside := (scaled_hit_iff ms i positive (t := t/c)).mpr (elapsed.symm ▸ hit)
    refine ⟨t/c,⟨closed_contact_of_hit inside,?_⟩,inside⟩
    intro j s early contact
    exact first.2 j (s*c) ((lt_div_iff₀ positive).mp early)
      ((scaled_contact_iff ms j positive).mp contact)

/-- The coordinates of the three checked rays use one shared slope.
The incoming leg is tested backward from the tip. -/
def ThreeTipFlights {n : ℕ} (ms : Fin n → Mirror) (before after pass : Fin n)
    (e : Point) (direction slope : ℝ) : Prop :=
  InteriorFirst ms ⟨e,(-slope,-direction)⟩ before ∧
    InteriorFirst ms ⟨e,(slope,-direction)⟩ after ∧
    InteriorFirst ms ⟨e,(slope,direction)⟩ pass

private theorem reverse_arrival {n : ℕ} {ms : Fin n → Mirror} {a : Ray}
    {before i : Fin n} {t : ℝ} {e : Point}
    (onBefore : a.origin∈(ms before).reflectingSegment)
    (transverse : (ms before).sideRate a.direction≠0)
    (first : ClosedFirst ms a i t) (atTip : advance a.origin a.direction t=e) :
    InteriorFirst ms ⟨e,(-a.direction.1,-a.direction.2)⟩ before := by
  let r : Ray := ⟨e,(-a.direction.1,-a.direction.2)⟩
  have reverseAt (s : ℝ) :
      advance r.origin r.direction s=advance a.origin a.direction (t-s) := by
    dsimp only [r]
    rw [←atTip]
    apply Prod.ext <;> dsimp [advance] <;> ring
  have flip (j : Fin n) : (ms j).sideRate r.direction= -(ms j).sideRate a.direction := by
    dsimp [r,Mirror.sideRate]
    ring
  have inside : Hit r (ms before) t := by
    refine ⟨first.1.1,?_,sub_ne_zero.mp ((flip before).trans_ne (neg_ne_zero.mpr transverse))⟩
    rw [reverseAt,sub_self]
    simpa [advance] using onBefore
  refine ⟨t,⟨closed_contact_of_hit inside,?_⟩,inside⟩
  intro j s earlier other
  apply first.2 j (t-s) (by linarith only [other.1])
  refine ⟨sub_pos.mpr earlier,reverseAt s ▸ other.2.1,?_⟩
  have notParallel := other.2.2
  rw [flip] at notParallel
  exact neg_ne_zero.mp notParallel

theorem normalize_tip_flights {n : ℕ} {ms : Fin n → Mirror}
    {before i after pass : Fin n} {H : ℝ} {e : Point} {a : Ray} {t τ s : ℝ}
    (flat : base (ms i) H) (flights : TipFlights ms before i after pass e a t τ s) :
    ∃ d slope c : ℝ, 0<c ∧ (d=1 ∨ d= -1) ∧ ThreeTipFlights ms before after pass e d slope ∧
      afterHit a (ms i) t=rescale c ⟨e,(slope,-d)⟩ ∧
      (⟨e,a.direction⟩ : Ray)=rescale c ⟨e,(slope,d)⟩ := by
  obtain ⟨beforeOn,first,atTip,reflectFirst,reflectHit,passFirst,passHit,beforeTransverse⟩ :=
    flights
  have vertical : a.direction.2≠0 := by
    intro zero
    have flatTangent : (ms i).tangent.2=0 := by simp [Mirror.tangent,flat.1,flat.2]
    exact first.1.2.2 (by simp [Mirror.sideRate,flatTangent,zero])
  let c := |a.direction.2|
  let u := a.direction.1/c
  let d := a.direction.2/c
  have positive : 0<c := abs_pos.mpr vertical
  have uScaled : c*u=a.direction.1 := by dsimp [u]; rw [mul_comm,div_mul_cancel₀ _ positive.ne']
  have dScaled : c*d=a.direction.2 := by dsimp [d]; rw [mul_comm,div_mul_cancel₀ _ positive.ne']
  have unit : d=1 ∨ d= -1 := by
    rcases lt_or_gt_of_ne vertical with down | up
    · right
      dsimp [d,c]
      rw [abs_of_neg down,div_neg,div_self vertical]
    · left
      dsimp [d,c]
      rw [abs_of_pos up,div_self vertical]
  have reflectedRay : afterHit a (ms i) t=⟨e,(a.direction.1,-a.direction.2)⟩ := by
    have reflectedDirection := reflected_base flat a.direction.1 a.direction.2
    rw [Prod.eta] at reflectedDirection
    simp only [afterHit,atTip,reflectedDirection]
  refine ⟨d,u,c,positive,unit,⟨?_,?_,?_⟩,?_,?_⟩
  · apply (scaled_interior_first_iff ms before positive).mp
    rw [mul_neg,mul_neg,uScaled,dScaled]
    exact reverse_arrival beforeOn beforeTransverse first atTip
  · apply (scaled_interior_first_iff ms after positive).mp
    rw [mul_neg,uScaled,dScaled,←reflectedRay]
    exact ⟨τ,reflectFirst,reflectHit⟩
  · apply (scaled_interior_first_iff ms pass positive).mp
    rw [uScaled,dScaled,Prod.eta]
    exact ⟨s,passFirst,passHit⟩

  · rw [reflectedRay]
    simp [rescale,uScaled,dScaled]
  · simp [rescale,uScaled,dScaled]

theorem paired_horizontal_tip_has_three_flights {n : ℕ} {ms : Fin n → Mirror}
    {before i after pass : Fin n} {H : ℝ} {e : Point}
    (flat : base (ms i) H) (paired : PairedTipContinuations ms before i after pass e) :
    ∃ d slope : ℝ, (d=1 ∨ d= -1) ∧ ThreeTipFlights ms before after pass e d slope := by
  obtain ⟨a,t,τ,s,flights⟩ := paired
  obtain ⟨d,u,_,_,unit,three,_,_⟩ := normalize_tip_flights flat flights
  exact ⟨d,u,unit,three⟩

/-- A first reflection on the specified mirror and a finite continuing word. -/
def HasClosedPrefixAfter {n : ℕ} (ms : Fin n → Mirror) (depth : ℕ) (i : Fin n) (r : Ray) : Prop :=
  ∃ word endRay, word.length=depth ∧ ClosedFollows ms (i::word) r endRay

/-- All three initial flights are valid and both outgoing rays sustain
the requested number of first contacts after their first reflection. -/
def ThreeTipFlightsThrough {n : ℕ} (ms : Fin n → Mirror) (depth : ℕ) (before after pass : Fin n)
    (e : Point) (direction slope : ℝ) : Prop :=
  ThreeTipFlights ms before after pass e direction slope ∧
    HasClosedPrefixAfter ms depth after ⟨e,(slope,-direction)⟩ ∧
    HasClosedPrefixAfter ms depth pass ⟨e,(slope,direction)⟩

private theorem unscale_closed_prefix {n : ℕ} {ms : Fin n → Mirror} {depth : ℕ}
    {a r : Ray} {i : Fin n} {c : ℝ} (positive : 0<c) (same : a=rescale c r)
    (path : HasClosedPrefixAfter ms depth i a) : HasClosedPrefixAfter ms depth i r := by
  obtain ⟨word,b,length,followed⟩ := path
  have normalize : rescale c⁻¹ a=r := by
    rw [same]
    cases r
    simp [rescale,←mul_assoc,inv_mul_cancel₀ positive.ne']
  have scaled := rescale_tip_follows (inv_pos.mpr positive) followed
  rw [normalize] at scaled
  exact ⟨word,_,length,scaled⟩

theorem paired_horizontal_tip_has_deeper_flights {n : ℕ} {ms : Fin n → Mirror}
    {depth : ℕ} {before i after pass : Fin n} {H : ℝ} {e : Point} (flat : base (ms i) H)
    (paired : PairedTipTails ms depth before i after pass e) :
    ∃ d slope : ℝ, (d=1 ∨ d= -1) ∧ ThreeTipFlightsThrough ms depth before after pass e d slope := by
  obtain ⟨a,t,τ,s,flights,reflectTail,passTail⟩ := paired
  obtain ⟨d,u,c,positive,unit,three,reflectScale,passScale⟩ := normalize_tip_flights flat flights
  obtain ⟨_,_,_,reflectFirst,_,passFirst,_,_⟩ := flights
  obtain ⟨reflectedWord,rb,rlen,rpath⟩ := reflectTail
  obtain ⟨pw,pb,plen,ppath⟩ := passTail
  refine ⟨d,u,unit,three,unscale_closed_prefix positive reflectScale ?_,
    unscale_closed_prefix positive passScale ?_⟩
  · exact ⟨reflectedWord,rb,rlen,.hit reflectFirst rpath⟩
  · exact ⟨pw,pb,plen,.hit passFirst ppath⟩

private theorem chart_first_iff {n : ℕ} (M : Fin n → Mirror) (o : Point) (u : ℝ)
    (i : Fin n) :
    InteriorFirst M ⟨o,(1,u)⟩ i ↔
      (∃ t, Hit ⟨o,(1,u)⟩ (M i) t) ∧
      ∀ j, ClosedContact ⟨o,(1,u)⟩ (M j) (time o (M j) u) →
        time o (M i) u≤time o (M j) u := by
  constructor
  · rintro ⟨t,first,hit⟩
    refine ⟨⟨t,hit⟩,fun j other => ?_⟩
    rw [←time_of_hit o (M i) u t hit]
    exact le_of_not_gt (fun early => first.2 j _ early other)
  · rintro ⟨⟨t,hit⟩,closest⟩
    refine ⟨t,⟨closed_contact_of_hit hit,?_⟩,hit⟩
    intro j s early other
    have atTime := (closed_chart_test.mp other).2.1
    have atOwn := time_of_hit o (M i) u t hit
    rw [atTime,atOwn] at early
    rw [atTime] at other
    exact early.not_ge (closest j other)

private theorem interior_first_of_no_tip_cut {n : ℕ} (M : Fin n → Mirror)
    (o : Point) (apart : ∀ j k, j≠k → Disjoint (M j).closedSegment (M k).closedSegment)
    {u v : ℝ} (order : u≤v) (clear : ∀ x∈sceneTipCuts o M, x<u ∨ v<x)
    (i : Fin n) : InteriorFirst M ⟨o,(1,u)⟩ i ↔ InteriorFirst M ⟨o,(1,v)⟩ i := by
  let form (p : Point) : Affine := ⟨p.2-o.2,o.1-p.1⟩
  have signs (p : Point) (listed : p=(M i).startPoint ∨ p=(M i).endPoint) :
      SameSign ((form p).eval u) ((form p).eval v) := by
    apply sign_between _ _ _ _ order
    intro x member
    apply clear x
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange i,?_⟩
    rcases listed with rfl | rfl
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
  have l : SameSign (left o (M i) u) (left o (M i) v) := by
    have eq (x : ℝ) : (form (M i).startPoint).eval x=left o (M i) x := by
      dsimp [form,Affine.eval,left]
      ring
    simpa only [eq] using signs (M i).startPoint (.inl rfl)
  have r : SameSign (right o (M i) u) (right o (M i) v) := by
    have eq (x : ℝ) : (form (M i).endPoint).eval x=right o (M i) x := by
      dsimp [form,Affine.eval,right]
      ring
    simpa only [eq] using signs (M i).endPoint (.inr rfl)
  have inside :
      (∃ t, Hit ⟨o,(1,u)⟩ (M i) t) ↔ (∃ t, Hit ⟨o,(1,v)⟩ (M i) t) := by
    rw [possible,possible]
    exact and_congr (sign_mul l r).1 (sign_mul ⟨Iff.rfl,Iff.rfl⟩ r).2
  have data := disjoint_scene_contacts_of_no_tip_cut o M apart order clear
  rw [chart_first_iff,chart_first_iff]
  refine ⟨?_,?_⟩
  · rintro ⟨⟨t,hit⟩,closest⟩
    have here := closed_contact_of_hit hit
    rw [time_of_hit o (M i) u t hit] at here
    refine ⟨inside.mp ⟨t,hit⟩,fun j contact => le_of_not_gt (fun early => ?_)⟩
    have old := (data.present j).mpr contact
    exact ((data.before j i old here).mpr early).not_ge (closest j old)
  · rintro ⟨⟨t,hit⟩,closest⟩
    have here := closed_contact_of_hit hit
    rw [time_of_hit o (M i) v t hit] at here
    refine ⟨inside.mpr ⟨t,hit⟩,fun j contact => le_of_not_gt (fun early => ?_)⟩
    have old := (data.symm.present j).mpr contact
    exact ((data.symm.before j i old here).mpr early).not_ge (closest j old)

/-- The vertical component of a normalized incoming ray. -/
def verticalSign (up : Bool) : ℝ := if up then 1 else -1

private noncomputable def flightFrame (e : Point) (east north : Bool) : Frame where
  origin := e
  target := (0,0)
  axis := (0,verticalSign north)
  axis_ne := by cases north <;> simp [verticalSign]
  sign := -(verticalSign east*verticalSign north)
  sign_sq := by cases east <;> cases north <;> norm_num [verticalSign]

private noncomputable def flightScene {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (east north : Bool) (i : Fin n) : Mirror :=
  (flightFrame e east north).mirror (ms i)

private theorem ray_in_flight_frame (e : Point) (east north : Bool) (u : ℝ) :
    (flightFrame e east north).ray ⟨e,(verticalSign east*u,verticalSign north)⟩=
      ⟨(0,0),(1,u)⟩ := by
  have origin := map_origin (flightFrame e east north)
  cases east <;> cases north <;> simp [Frame.ray,flightFrame,Frame.point,Frame.vector,verticalSign]

private theorem flight_cell_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    (east north : Bool)
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    {u v : ℝ} (order : u≤v)
    (clear : ∀ x∈sceneTipCuts (0,0) (flightScene ms e east north), x<u ∨ v<x) (i : Fin n) :
    InteriorFirst ms ⟨e,(verticalSign east*u,verticalSign north)⟩ i ↔
      InteriorFirst ms ⟨e,(verticalSign east*v,verticalSign north)⟩ i := by
  let F := flightFrame e east north
  have transport (x : ℝ) :
      InteriorFirst (flightScene ms e east north) ⟨(0,0),(1,x)⟩ i ↔
        InteriorFirst ms ⟨e,(verticalSign east*x,verticalSign north)⟩ i := by
    rw [←ray_in_flight_frame e east north x]
    exact map_interior_first_iff F ms _ i
  rw [←transport u,←transport v]
  exact interior_first_of_no_tip_cut _ _
    (fun j k different => (map_disjoint F (ms j) (ms k)).mpr (apart j k different))
    order clear i

private theorem opposite_endpoint_cuts (q : Point) :
    (Affine.mk (-q.2-0) (0-(-q.1))).cuts=(Affine.mk (q.2-0) (0-q.1)).cuts := by
  simp only [Affine.cuts,sub_zero,zero_sub,neg_neg]
  by_cases zero : q.1=0
  · simp [zero]
  · simp [zero,div_neg,neg_div]

private theorem backward_cuts_eq_passed {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool) :
    sceneTipCuts (0,0) (flightScene ms e false (!up))=
      sceneTipCuts (0,0) (flightScene ms e true up) := by
  have opposite (p : Point) :
      (flightFrame e false (!up)).point p=
        (-((flightFrame e true up).point p).1,-((flightFrame e true up).point p).2) := by
    cases up <;> apply Prod.ext <;> dsimp [flightFrame,Frame.point,Frame.vector,verticalSign] <;> ring
  unfold sceneTipCuts
  congr 1
  funext j
  let F := flightFrame e true up
  let G := flightFrame e false (!up)
  change (Affine.mk ((G.point (ms j).startPoint).2-0) (0-(G.point (ms j).startPoint).1)).cuts ++
      (Affine.mk ((G.point (ms j).endPoint).2-0) (0-(G.point (ms j).endPoint).1)).cuts =
    (Affine.mk ((F.point (ms j).startPoint).2-0) (0-(F.point (ms j).startPoint).1)).cuts ++
      (Affine.mk ((F.point (ms j).endPoint).2-0) (0-(F.point (ms j).endPoint).1)).cuts
  rw [show G.point (ms j).startPoint=_ from opposite (ms j).startPoint,
    show G.point (ms j).endPoint=_ from opposite (ms j).endPoint]
  exact congrArg₂ List.append (opposite_endpoint_cuts (F.point (ms j).startPoint))
    (opposite_endpoint_cuts (F.point (ms j).endPoint))

/-- Endpoint cuts for the three flights from the same horizontal
tip. The backward and straight-through flights share the same
cuts. True denotes upward arrival. -/
noncomputable def pairedTipCuts {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool) : List ℝ :=
  sceneTipCuts (0,0) (flightScene ms e true (!up)) ++
  sceneTipCuts (0,0) (flightScene ms e true up)

theorem paired_tip_cuts_length {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool) :
    (pairedTipCuts ms e up).length≤4*n := by
  have reflected := scene_tip_cuts_length (0,0) (flightScene ms e true (!up))
  have passed := scene_tip_cuts_length (0,0) (flightScene ms e true up)
  simp only [pairedTipCuts,List.length_append]
  omega

private theorem contact_cuts_count_with_empty_row {α : Type*} (row : α → List ℝ)
    (small : ∀ j, (row j).length≤2) {skipped : α} (empty : row skipped=[])
    (indices : List α) (listed : skipped∈indices) :
    (indices.flatMap row).length≤2*(indices.length-1) := by
  have count (js : List α) : (js.flatMap row).length≤2*js.length := by
    induction js with
    | nil => simp
    | cons j rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have one := small j
      omega
  induction indices with
  | nil => exact (List.not_mem_nil listed).elim
  | cons j rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_sub_cancel]
    rcases List.mem_cons.mp listed with rfl | inRest
    · simpa [empty] using count rest
    · have positive : 0<rest.length := List.length_pos_of_mem inRest
      have tail := ih inRest
      have head := small j
      omega

private theorem flight_cuts_length_off_issuing_mirror {n : ℕ} {ms : Fin n → Mirror}
    {e : Point} {i : Fin n} {H : ℝ} (flat : base (ms i) H) (atHeight : e.2=H)
    (east north : Bool) : (sceneTipCuts (0,0) (flightScene ms e east north)).length≤2*(n-1) := by
  let M := flightScene ms e east north
  let cut (p : Point) := (Affine.mk (p.2-0) (0-p.1)).cuts
  let row (j : Fin n) := cut (M j).startPoint ++ cut (M j).endPoint
  have endpointCount (p : Point) : (cut p).length≤1 := by
    unfold cut Affine.cuts
    split <;> simp
  have small (j : Fin n) : (row j).length≤2 := by
    simp only [row,List.length_append]
    exact Nat.add_le_add (endpointCount _) (endpointCount _)
  have atAxis (p : Point) (same : p.2=H) :
      ((flightFrame e east north).point p).1=0 := by
    simp [flightFrame,Frame.point,Frame.vector,same,atHeight]
  have onAxis (p : Point) (zero : p.1=0) : cut p=[] := by
    simp [cut,Affine.cuts,zero]
  have empty : row i=[] := by
    have start : (M i).startPoint.1=0 := atAxis (ms i).startPoint flat.1
    have stop : (M i).endPoint.1=0 := atAxis (ms i).endPoint flat.2
    rw [show row i=cut (M i).startPoint++cut (M i).endPoint from rfl,onAxis _ start,onAxis _ stop]
    rfl
  change ((List.finRange n).flatMap row).length≤2*(n-1)
  simpa only [List.length_finRange] using
    contact_cuts_count_with_empty_row row small empty (List.finRange n) (List.mem_finRange i)

/-- The three strict first-hit tests are constant throughout an open
cell cut out by the mirror endpoints in the three flight directions. -/
theorem paired_tip_cell_iff {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {before after pass : Fin n} (up : Bool)
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    {u v : ℝ} (order : u≤v) (clear : ∀ x∈pairedTipCuts ms e up, x<u ∨ v<x) :
    ThreeTipFlights ms before after pass e (verticalSign up) u ↔
      ThreeTipFlights ms before after pass e (verticalSign up) v := by
  have opposite : verticalSign (!up)= -verticalSign up := by cases up <;> norm_num [verticalSign]
  have back := flight_cell_iff false (!up) apart order
    (fun x inCuts => clear x (List.mem_append_right _ ((backward_cuts_eq_passed ms e up) ▸ inCuts)))
    before
  have reflect := flight_cell_iff true (!up) apart order
    (fun x inCuts => clear x (List.mem_append_left _ inCuts)) after
  have passThrough := flight_cell_iff true up apart order
    (fun x inCuts => clear x (List.mem_append_right _ inCuts)) pass
  rw [opposite] at back reflect
  simpa only [ThreeTipFlights,show verticalSign true=1 from rfl,
    show verticalSign false= -1 from rfl,one_mul,neg_one_mul] using
    (and_congr back (and_congr reflect passThrough))

/-- After the first known reflection, only unfolded endpoint cuts of
words beginning on that mirror can affect the outgoing prefix. -/
private noncomputable def tailCuts {n : ℕ} (o : Point) (M : Fin n → Mirror)
    (first : Fin n) (depth : ℕ) : List ℝ :=
  match depth with
  | 0 => []
  | D+1 => (words n D).flatMap fun w => sceneTipCuts o (copy M (first::w))

private theorem tail_cut_mem {n : ℕ} {o : Point} {M : Fin n → Mirror}
    {first : Fin n} {depth : ℕ} {w : List (Fin n)} (prior : w.length<depth)
    {x : ℝ} (member : x∈sceneTipCuts o (copy M (first::w))) :
    x∈tailCuts o M first depth := by
  cases depth with
  | zero => omega
  | succ D =>
    exact List.mem_flatMap.mpr ⟨w,mem_words D _ (by omega),member⟩

private theorem transfer_closed_tail {n : ℕ} {M : Fin n → Mirror} {o : Point}
    (apart : ∀ j k, j≠k → Disjoint (M j).closedSegment (M k).closedSegment)
    {u v : ℝ} {prior word : List (Fin n)} {a b z : Ray}
    (pathU : ClosedFollows M prior ⟨o,(1,u)⟩ a)
    (pathV : ClosedFollows M prior ⟨o,(1,v)⟩ b)
    (tail : ClosedFollows M word a z)
    (clear : ∀ w : List (Fin n), w.length<word.length →
      ∀ x∈sceneTipCuts o (copy M (prior++w)), (x<u ∧ x<v) ∨ (u<x ∧ v<x)) :
    ∃ endRay, ClosedFollows M word b endRay := by
  induction tail generalizing prior b with
  | nil => exact ⟨b,.nil _⟩
  | @hit i t rest a z first tail ih =>
    have disjoint (j k : Fin n) (ne : j≠k) :
        Disjoint (copy M prior j).closedSegment (copy M prior k).closedSegment :=
      (map_disjoint (frame (prior.map M)) (M j) (M k)).mpr (apart j k ne)
    have regular : ∀ x∈sceneTipCuts o (copy M prior), (x<u ∧ x<v) ∨ (u<x ∧ v<x) := by
      simpa only [List.append_nil] using clear [] (by simp)
    have contacts : SameContacts o (copy M prior) u v := by
      rcases le_total u v with order | order
      · exact disjoint_scene_contacts_of_no_tip_cut o (copy M prior) disjoint order
          (fun x member => (regular x member).imp And.left And.right)
      · exact (disjoint_scene_contacts_of_no_tip_cut o (copy M prior) disjoint order
          (fun x member => (regular x member).imp And.right And.left)).symm
    obtain ⟨s,next⟩ := ((closed_next_step_same_contacts pathU pathV contacts).1 i).mp ⟨t,first⟩
    have cuts (w : List (Fin n)) (size : w.length<rest.length)
        (x : ℝ) (member : x∈sceneTipCuts o (copy M ((prior++[i])++w))) : (x<u ∧ x<v) ∨ (u<x ∧ v<x) := by
      apply clear (i::w) (by simp; omega) x
      simpa only [List.append_assoc,List.singleton_append] using member
    obtain ⟨endRay,follow⟩ := ih
      (ObtuseReflectingEndpointNeighborhood.append_first pathU first)
      (ObtuseReflectingEndpointNeighborhood.append_first pathV next) cuts
    exact ⟨endRay,.hit next follow⟩

private theorem transfer_chart_prefix {n : ℕ} {M : Fin n → Mirror} {o : Point}
    (apart : ∀ j k, j≠k → Disjoint (M j).closedSegment (M k).closedSegment)
    {depth : ℕ} {i : Fin n} {u v : ℝ}
    (clear : ∀ x∈tailCuts o M i depth, (x<u ∧ x<v) ∨ (u<x ∧ v<x))
    (startV : InteriorFirst M ⟨o,(1,v)⟩ i)
    (walk : HasClosedPrefixAfter M depth i ⟨o,(1,u)⟩) :
    HasClosedPrefixAfter M depth i ⟨o,(1,v)⟩ := by
  obtain ⟨word,z,length,walk⟩ := walk
  obtain ⟨s,next,_⟩ := startV
  cases walk with
  | hit first tail =>
    have cuts (w : List (Fin n)) (size : w.length<word.length)
        (x : ℝ) (member : x∈sceneTipCuts o (copy M ([i]++w))) : (x<u ∧ x<v) ∨ (u<x ∧ v<x) :=
      clear x (tail_cut_mem (length ▸ size) member)
    obtain ⟨endRay,follow⟩ := transfer_closed_tail apart
      (.hit first (.nil _)) (.hit next (.nil _)) tail cuts
    exact ⟨word,endRay,length,.hit next follow⟩

private theorem transfer_flight_prefix {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    (north : Bool) (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    {depth : ℕ} {i : Fin n} {u v : ℝ}
    (clear : ∀ x∈tailCuts (0,0) (flightScene ms e true north) i depth, (x<u ∧ x<v) ∨ (u<x ∧ v<x))
    (startV : InteriorFirst ms ⟨e,(v,verticalSign north)⟩ i)
    (walk : HasClosedPrefixAfter ms depth i ⟨e,(u,verticalSign north)⟩) :
    HasClosedPrefixAfter ms depth i ⟨e,(v,verticalSign north)⟩ := by
  let F := flightFrame e true north
  let M := flightScene ms e true north
  have coordinates (w : ℝ) :
      F.ray ⟨e,(w,verticalSign north)⟩=⟨(0,0),(1,w)⟩ := by
    simpa only [show verticalSign true=1 from rfl,one_mul] using ray_in_flight_frame e true north w
  obtain ⟨word,endRay,length,follow⟩ := walk
  have transformed := map_closed_path F follow
  rw [coordinates] at transformed
  have beginV := (map_interior_first_iff F ms _ _).mpr startV
  rw [coordinates] at beginV
  have shifted := transfer_chart_prefix
    (fun j k different => (map_disjoint F (ms j) (ms k)).mpr (apart j k different))
    clear beginV ⟨word,F.ray endRay,length,transformed⟩
  obtain ⟨w,z,len,followed⟩ := shifted
  obtain ⟨final,physical⟩ := unmap_closed_path F followed (coordinates v).symm
  exact ⟨w,final,len,physical⟩

/-- Cut slopes for two specified first receivers and an extra depth. -/
noncomputable def pairedTipDepthCuts {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (up : Bool) (after pass : Fin n) (depth : ℕ) : List ℝ :=
  pairedTipCuts ms e up ++
    tailCuts (0,0) (flightScene ms e true (!up)) after depth ++
    tailCuts (0,0) (flightScene ms e true up) pass depth

private theorem transfer_deeper_flights {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {before after pass : Fin n} {depth : ℕ} (up : Bool)
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    {u v : ℝ} (clear : ∀ x∈pairedTipDepthCuts ms e up after pass depth, (x<u ∧ x<v) ∨ (u<x ∧ v<x))
    (flights : ThreeTipFlightsThrough ms depth before after pass e (verticalSign up) u) :
    ThreeTipFlightsThrough ms depth before after pass e (verticalSign up) v := by
  have restricted (x : ℝ) (member : x∈pairedTipCuts ms e up) :=
    clear x (List.mem_append_left _ (List.mem_append_left _ member))
  have three : ThreeTipFlights ms before after pass e (verticalSign up) v := by
    rcases le_total u v with order | order
    · exact (paired_tip_cell_iff up apart order
        (fun x member => (restricted x member).imp And.left And.right)).mp flights.1
    · exact (paired_tip_cell_iff up apart order
        (fun x member => (restricted x member).imp And.right And.left)).mpr flights.1
  have opposite : verticalSign (!up)= -verticalSign up := by cases up <;> norm_num [verticalSign]
  have reflected := transfer_flight_prefix (!up) apart
    (fun x member => clear x (List.mem_append_left _ (List.mem_append_right _ member)))
    (by rw [opposite]; exact three.2.1)
    (by rw [opposite]; exact flights.2.1)
  have passed := transfer_flight_prefix up apart
    (fun x member => clear x (List.mem_append_right _ member)) three.2.2 flights.2.2
  exact ⟨three,by rwa [opposite] at reflected,passed⟩

private noncomputable def sampleTail (lower : ℝ) : List ℝ → List ℝ
  | [] => [lower+1]
  | upper::rest => upper::((lower+upper)/2)::sampleTail upper rest

private noncomputable def sampleSorted : List ℝ → List ℝ
  | [] => [0]
  | first::rest => (first-1)::first::sampleTail first rest

private def SameCutCell (cuts : List ℝ) (u v : ℝ) : Prop :=
  u=v ∨ ∀ x∈cuts, (x<u ∧ x<v) ∨ (u<x ∧ v<x)

private theorem sample_tail_covers {lower u : ℝ} (cuts : List ℝ)
    (ordered : (lower::cuts).Pairwise (·≤·)) (above : lower<u) :
    ∃ v∈sampleTail lower cuts, SameCutCell (lower::cuts) u v := by
  induction cuts generalizing lower with
  | nil =>
    refine ⟨lower+1,by simp [sampleTail],.inr ?_⟩
    intro x member
    simp only [List.mem_singleton] at member
    rw [member]
    exact .inl ⟨above,by linarith⟩
  | cons upper rest ih =>
    obtain ⟨below,orderedRest⟩ := List.pairwise_cons.mp ordered
    rcases lt_trichotomy u upper with low | rfl | high
    · let v := (lower+upper)/2
      have left : lower<v := by dsimp [v]; linarith only [above,low]
      have right : v<upper := by dsimp [v]; linarith only [above,low]
      refine ⟨v,by simp [sampleTail,v],.inr ?_⟩
      intro x member
      rcases List.mem_cons.mp member with rfl | later
      · exact .inl ⟨above,left⟩
      · have upperLe : upper≤x := by
          rcases List.mem_cons.mp later with rfl | listed
          · exact le_rfl
          · exact (List.pairwise_cons.mp orderedRest).1 x listed
        exact .inr ⟨low.trans_le upperLe,right.trans_le upperLe⟩
    · exact ⟨u,by simp [sampleTail],.inl rfl⟩
    · obtain ⟨v,listed,cell⟩ := ih orderedRest high
      refine ⟨v,by simp [sampleTail,listed],?_⟩
      rcases cell with eq | safe
      · exact .inl eq
      · refine .inr fun x mem => ?_
        rcases List.mem_cons.mp mem with rfl | later
        · have upperBelow : upper<v := by
            rcases safe upper List.mem_cons_self with below | opposite
            · exact below.2
            · exact (high.not_gt opposite.1).elim
          exact .inl ⟨above,(below upper List.mem_cons_self).trans_lt upperBelow⟩
        · exact safe x later

private theorem samples_cover {u : ℝ} (cuts : List ℝ) (ordered : cuts.Pairwise (·≤·)) :
    ∃ v∈sampleSorted cuts, SameCutCell cuts u v := by
  cases cuts with
  | nil => exact ⟨0,by simp [sampleSorted],.inr (by simp)⟩
  | cons first rest =>
    rcases lt_trichotomy u first with below | rfl | above
    · refine ⟨first-1,by simp [sampleSorted],.inr ?_⟩
      intro x member
      have afterFirst : first≤x := by
        rcases List.mem_cons.mp member with rfl | later
        · exact le_rfl
        · exact (List.pairwise_cons.mp ordered).1 x later
      exact .inr ⟨below.trans_le afterFirst,(by linarith : first-1<first).trans_le afterFirst⟩
    · exact ⟨u,by simp [sampleSorted],.inl rfl⟩
    · obtain ⟨v,listed,same⟩ := sample_tail_covers rest ordered above
      exact ⟨v,by simp [sampleSorted,listed],same⟩

private theorem sample_sorted_count (cuts : List ℝ) :
    (sampleSorted cuts).length=2*cuts.length+1 := by
  have tailCount (lo : ℝ) (tail : List ℝ) : (sampleTail lo tail).length=2*tail.length+1 := by
    induction tail generalizing lo with
    | nil => simp [sampleTail]
    | cons upper rest ih =>
      simp [sampleTail,ih]
      omega
  cases cuts with
  | nil => simp [sampleSorted]
  | cons first rest => simp [sampleSorted,tailCount]; omega

private noncomputable def sortedCuts (cuts : List ℝ) : List ℝ :=
  cuts.mergeSort (fun x y => decide (x≤y))

private theorem sorted_cuts_ordered (cuts : List ℝ) : (sortedCuts cuts).Pairwise (·≤·) := by
  have trans (a b c : ℝ) (ab : decide (a≤b)) (bc : decide (b≤c)) : decide (a≤c) := by
    simp only [decide_eq_true_eq] at ab bc ⊢
    exact ab.trans bc
  have total (a b : ℝ) : decide (a≤b) || decide (b≤a) := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  simpa only [sortedCuts,decide_eq_true_eq] using List.pairwise_mergeSort trans total cuts

/-- Representatives for any finite set of real cut slopes. Each
exact cut and each interval between cuts is tested. -/
noncomputable def slopeSamples (cuts : List ℝ) : List ℝ :=
  sampleSorted (sortedCuts cuts)

theorem slope_samples_count (cuts : List ℝ) : (slopeSamples cuts).length=2*cuts.length+1 := by
  unfold slopeSamples
  rw [sample_sorted_count]
  have sameLength : (sortedCuts cuts).length=cuts.length := by
    unfold sortedCuts
    exact (List.mergeSort_perm _ _).length_eq
  rw [sameLength]

theorem slope_samples_meet_each_cell (cuts : List ℝ) (u : ℝ) :
    ∃ v∈slopeSamples cuts, u=v ∨ ∀ x∈cuts, (x<u ∧ x<v) ∨ (u<x ∧ v<x) := by
  obtain ⟨v,listed,same⟩ := samples_cover (u := u) (sortedCuts cuts) (sorted_cuts_ordered cuts)
  refine ⟨v,listed,?_⟩
  rcases same with eq | clear
  · exact .inl eq
  · exact .inr fun x member => clear x (List.mem_mergeSort.mpr member)

/-- One representative per open cell, including the unbounded cells,
together with the exact endpoint slopes. Repeated cuts are harmless. -/
noncomputable def pairedTipSamples {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool) : List ℝ :=
  sampleSorted (sortedCuts (pairedTipCuts ms e up))

theorem paired_tip_samples_length {n : ℕ} (ms : Fin n → Mirror) (e : Point) (up : Bool) :
    (pairedTipSamples ms e up).length≤8*n+1 := by
  unfold pairedTipSamples
  rw [sample_sorted_count]
  have equal : (sortedCuts (pairedTipCuts ms e up)).length=(pairedTipCuts ms e up).length := by
    unfold sortedCuts
    exact (List.mergeSort_perm _ _).length_eq
  rw [equal]
  have count := paired_tip_cuts_length ms e up
  omega

/-- The issuing horizontal mirror contributes no endpoint cuts. -/
theorem horizontal_tip_samples_length {n : ℕ} {ms : Fin n → Mirror}
    {e : Point} {i : Fin n} {H : ℝ} (flat : base (ms i) H) (atHeight : e.2=H)
    (up : Bool) : (pairedTipSamples ms e up).length≤8*(n-1)+1 := by
  unfold pairedTipSamples
  rw [sample_sorted_count]
  have equal : (sortedCuts (pairedTipCuts ms e up)).length=(pairedTipCuts ms e up).length := by
    unfold sortedCuts
    exact (List.mergeSort_perm _ _).length_eq
  rw [equal]
  have reflected := flight_cuts_length_off_issuing_mirror flat atHeight true (!up)
  have passed := flight_cuts_length_off_issuing_mirror flat atHeight true up
  simp only [pairedTipCuts,List.length_append]
  omega

/-- If a triple of first hits occurs at any slope, it occurs at
a representative of the finite endpoint partition with that sign. -/
theorem three_tip_flights_iff_sample {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {before after pass : Fin n} (up : Bool)
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment) :
    (∃ u, ThreeTipFlights ms before after pass e (verticalSign up) u) ↔
      ∃ u∈pairedTipSamples ms e up, ThreeTipFlights ms before after pass e (verticalSign up) u := by
  refine ⟨?_,fun ⟨u,_,flights⟩ => ⟨u,flights⟩⟩
  rintro ⟨u,flights⟩
  let cuts := pairedTipCuts ms e up
  obtain ⟨v,listed,same⟩ := samples_cover (u := u) (sortedCuts cuts) (sorted_cuts_ordered cuts)
  refine ⟨v,listed,?_⟩
  rcases same with rfl | safe
  · exact flights
  · have fromCut (x : ℝ) (mem : x∈cuts) : (x<u ∧ x<v) ∨ (u<x ∧ v<x) :=
      safe x (by exact List.mem_mergeSort.mpr mem)
    rcases le_total u v with order | order
    · exact (paired_tip_cell_iff up apart order (fun x mem => (fromCut x mem).imp And.left And.right)).mp
        flights
    · exact (paired_tip_cell_iff up apart order (fun x mem => (fromCut x mem).imp And.right And.left)).mpr
        flights

theorem paired_horizontal_tip_has_sample {n : ℕ} {ms : Fin n → Mirror}
    {before i after pass : Fin n} {H : ℝ} {e : Point} (flat : base (ms i) H)
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (paired : PairedTipContinuations ms before i after pass e) :
    ∃ up : Bool, ∃ u∈pairedTipSamples ms e up,
      ThreeTipFlights ms before after pass e (verticalSign up) u := by
  obtain ⟨d,u,rfl | rfl,flights⟩ := paired_horizontal_tip_has_three_flights flat paired
  · exact ⟨true,(three_tip_flights_iff_sample true apart).mp ⟨u,flights⟩⟩
  · exact ⟨false,(three_tip_flights_iff_sample false apart).mp ⟨u,flights⟩⟩

/-- A finite local obstruction usable in the paired-tip escape criterion. -/
theorem exclude_horizontal_tip_by_samples {n : ℕ} {ms : Fin n → Mirror}
    {before i after pass : Fin n} {H : ℝ} {e : Point} (flat : base (ms i) H)
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (excluded : ∀ up : Bool, ∀ u∈pairedTipSamples ms e up,
      ¬ThreeTipFlights ms before after pass e (verticalSign up) u) :
    ¬PairedTipContinuations ms before i after pass e := by
  intro paired
  obtain ⟨up,u,listed,flights⟩ := paired_horizontal_tip_has_sample flat apart paired
  exact excluded up u listed flights

/-- Finite representatives for the two fixed first receivers and any
requested number of further reflections. -/
noncomputable def pairedTipDepthSamples {n : ℕ} (ms : Fin n → Mirror) (e : Point)
    (up : Bool) (after pass : Fin n) (depth : ℕ) : List ℝ :=
  sampleSorted (sortedCuts (pairedTipDepthCuts ms e up after pass depth))

/-- The angle test at any finite depth is complete for the three
initial flights and the two prescribed outgoing prefix lengths. -/
theorem deeper_tip_flights_iff_sample {n : ℕ} {ms : Fin n → Mirror} {e : Point}
    {before after pass : Fin n} {depth : ℕ} (up : Bool)
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment) :
    (∃ u, ThreeTipFlightsThrough ms depth before after pass e (verticalSign up) u) ↔
      ∃ u∈pairedTipDepthSamples ms e up after pass depth,
        ThreeTipFlightsThrough ms depth before after pass e (verticalSign up) u := by
  refine ⟨?_,fun ⟨u,_,flights⟩ => ⟨u,flights⟩⟩
  rintro ⟨u,flights⟩
  let cuts := pairedTipDepthCuts ms e up after pass depth
  obtain ⟨v,listed,same⟩ := samples_cover (u := u) (sortedCuts cuts) (sorted_cuts_ordered cuts)
  refine ⟨v,listed,?_⟩
  rcases same with rfl | safe
  · exact flights
  · exact transfer_deeper_flights up apart
      (fun x member => safe x (List.mem_mergeSort.mpr member)) flights

/-- The first additional reflection adds at most two endpoint lists
of the mirrors, one for each of the two fixed first receptions. -/
theorem horizontal_tip_one_more_sample_count {n : ℕ} {ms : Fin n → Mirror}
    {e : Point} {i : Fin n} {H : ℝ} (flat : base (ms i) H) (atHeight : e.2=H)
    (up : Bool) (after pass : Fin n) :
    (pairedTipDepthSamples ms e up after pass 1).length≤8*(n-1)+8*n+1 := by
  unfold pairedTipDepthSamples
  rw [sample_sorted_count]
  have equal : (sortedCuts (pairedTipDepthCuts ms e up after pass 1)).length =
      (pairedTipDepthCuts ms e up after pass 1).length := by
    unfold sortedCuts
    exact (List.mergeSort_perm _ _).length_eq
  rw [equal]
  have reflect := flight_cuts_length_off_issuing_mirror flat atHeight true (!up)
  have through := flight_cuts_length_off_issuing_mirror flat atHeight true up
  have afterReflect := scene_tip_cuts_length (0,0) (copy (flightScene ms e true (!up)) [after])
  have afterPass := scene_tip_cuts_length (0,0) (copy (flightScene ms e true up) [pass])
  simp only [pairedTipDepthCuts,pairedTipCuts,tailCuts,words,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.length_append]
  omega

private theorem map_tip_flights {n : ℕ} {ms : Fin n → Mirror}
    {before i after pass : Fin n} {e : Point} {a : Ray} {t τ s : ℝ} (F : Frame)
    (flights : TipFlights ms before i after pass e a t τ s) :
    TipFlights (fun j => F.mirror (ms j)) before i after pass (F.point e) (F.ray a) t τ s := by
  obtain ⟨beforeOn,first,atTip,reflectFirst,reflectHit,passFirst,passHit,transverse⟩ := flights
  refine ⟨(map_reflectingSegment F a.origin (ms before)).mpr beforeOn,
    (map_closed_first_iff F ms a i t).mpr first,?_,?_,?_,?_,?_,?_⟩
  · exact (map_advance F a.origin a.direction t).symm.trans (congrArg F.point atTip)
  · rw [←map_after_hit]
    exact (map_closed_first_iff F ms _ after τ).mpr reflectFirst
  · rw [←map_after_hit]
    exact (map_hit_iff F _ (ms after) τ).mpr reflectHit
  · exact (map_closed_first_iff F ms ⟨e,a.direction⟩ pass s).mpr passFirst
  · exact (map_hit_iff F ⟨e,a.direction⟩ (ms pass) s).mpr passHit
  · change (F.mirror (ms before)).sideRate (F.vector a.direction)≠0
    unfold Mirror.sideRate at transverse ⊢
    rw [map_tangent,sub_ne_zero,map_transverse]
    exact sub_ne_zero.mp transverse

private theorem map_paired {n : ℕ} {ms : Fin n → Mirror}
    {before i after pass : Fin n} {e : Point} (F : Frame)
    (paired : PairedTipContinuations ms before i after pass e) :
    PairedTipContinuations (fun j => F.mirror (ms j)) before i after pass (F.point e) := by
  obtain ⟨a,t,τ,s,flights⟩ := paired
  exact ⟨F.ray a,t,τ,s,map_tip_flights F flights⟩

private theorem map_paired_tails {n : ℕ} {ms : Fin n → Mirror}
    {before i after pass : Fin n} {e : Point} {depth : ℕ} (F : Frame)
    (paired : PairedTipTails ms depth before i after pass e) :
    PairedTipTails (fun j => F.mirror (ms j)) depth before i after pass (F.point e) := by
  obtain ⟨a,t,τ,s,flights,⟨rWord,rEnd,rLength,rTail⟩,⟨pWord,pEnd,pLength,pTail⟩⟩ := paired
  refine ⟨F.ray a,t,τ,s,map_tip_flights F flights,⟨rWord,F.ray rEnd,rLength,?_⟩,
    ⟨pWord,F.ray pEnd,pLength,?_⟩⟩
  · simpa only [map_after_hit] using map_closed_path F rTail
  · have mapped := map_closed_path F pTail
    rw [map_after_hit] at mapped
    exact mapped

/-- The frame puts a chosen mirror along the horizontal axis. -/
noncomputable def alignedTipFrame (m : Mirror) : Frame :=
  aligned m.startPoint m.tangent (by
    intro zero
    apply m.nondegenerate
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst zero)).symm
      (sub_eq_zero.mp (congrArg Prod.snd zero)).symm)

private theorem aligned_tip_frame_flattens (m : Mirror) :
    base ((alignedTipFrame m).mirror m) 0 := by
  let F := alignedTipFrame m
  have start : F.point m.startPoint=(0,0) := map_origin F
  have axis : F.vector m.tangent=(F.scaleSq,0) := map_axis F
  have endpoint : m.endPoint=advance m.startPoint m.tangent 1 := by
    apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring
  refine ⟨congrArg Prod.snd start,?_⟩
  change (F.point m.endPoint).2=0
  rw [endpoint,map_advance,start,axis]
  simp [advance]

/-- At any tip, rotate the coordinates to make the issuing mirror
horizontal and then check the finite list of shared flight slopes. -/
def PassesAlignedTipSamples {n : ℕ} (ms : Fin n → Mirror)
    (before i after pass : Fin n) (e : Point) : Prop :=
  let F := alignedTipFrame (ms i)
  let mapped := fun j => F.mirror (ms j)
  ∃ up : Bool, ∃ u∈pairedTipSamples mapped (F.point e) up,
    ThreeTipFlights mapped before after pass (F.point e) (verticalSign up) u

theorem paired_tip_passes_aligned_samples {n : ℕ} {ms : Fin n → Mirror}
    {before i after pass : Fin n} {e : Point}
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (paired : PairedTipContinuations ms before i after pass e) :
    PassesAlignedTipSamples ms before i after pass e := by
  let F := alignedTipFrame (ms i)
  exact paired_horizontal_tip_has_sample (aligned_tip_frame_flattens (ms i))
    (fun j k different => (map_disjoint F (ms j) (ms k)).mpr (apart j k different))
    (map_paired F paired)

theorem aligned_tip_samples_length {n : ℕ} {ms : Fin n → Mirror} {i : Fin n} {e : Point}
    (onMirror : e∈(ms i).closedSegment) (up : Bool) :
    let F := alignedTipFrame (ms i)
    (pairedTipSamples (fun j => F.mirror (ms j)) (F.point e) up).length≤8*(n-1)+1 := by
  let F := alignedTipFrame (ms i)
  have flat := aligned_tip_frame_flattens (ms i)
  have atHeight := ObtuseDirectTipAim.level_at_closed_point flat
    ((map_closedSegment F e (ms i)).mpr onMirror)
  exact horizontal_tip_samples_length (i := i) flat atHeight up

/-- A finite test for both outgoing paths through the requested
depth, after putting the issuing mirror along the horizontal axis. -/
def PassesAlignedTipDepthSamples {n : ℕ} (ms : Fin n → Mirror) (depth : ℕ)
    (before i after pass : Fin n) (e : Point) : Prop :=
  let F := alignedTipFrame (ms i)
  let mapped := fun j => F.mirror (ms j)
  ∃ up : Bool, ∃ u∈pairedTipDepthSamples mapped (F.point e) up after pass depth,
    ThreeTipFlightsThrough mapped depth before after pass (F.point e) (verticalSign up) u

theorem paired_tails_pass_aligned_depth_samples {n : ℕ} {ms : Fin n → Mirror}
    {depth : ℕ} {before i after pass : Fin n} {e : Point}
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (tails : PairedTipTails ms depth before i after pass e) :
    PassesAlignedTipDepthSamples ms depth before i after pass e := by
  let F := alignedTipFrame (ms i)
  have disjoint (j k : Fin n) (ne : j≠k) :
      Disjoint (F.mirror (ms j)).closedSegment (F.mirror (ms k)).closedSegment :=
    (map_disjoint F _ _).mpr (apart j k ne)
  obtain ⟨d,u,rfl | rfl,flights⟩ := paired_horizontal_tip_has_deeper_flights
    (aligned_tip_frame_flattens (ms i)) (map_paired_tails F tails)
  · exact ⟨true,(deeper_tip_flights_iff_sample true disjoint).mp ⟨u,flights⟩⟩
  · exact ⟨false,(deeper_tip_flights_iff_sample false disjoint).mp ⟨u,flights⟩⟩

theorem aligned_tip_one_more_sample_count {n : ℕ} {ms : Fin n → Mirror} {i : Fin n} {e : Point}
    (onMirror : e∈(ms i).closedSegment) (up : Bool) (after pass : Fin n) :
    let F := alignedTipFrame (ms i)
    (pairedTipDepthSamples (fun j => F.mirror (ms j)) (F.point e) up after pass 1).length≤
      8*(n-1)+8*n+1 := by
  let F := alignedTipFrame (ms i)
  have flat := aligned_tip_frame_flattens (ms i)
  have atHeight := ObtuseDirectTipAim.level_at_closed_point flat
    ((map_closedSegment F e (ms i)).mpr onMirror)
  exact horizontal_tip_one_more_sample_count (i := i) flat atHeight up after pass

/-- To prove escape, each retained transition may be excluded by
testing the aligned samples for every allowable straight-through
receiver. The finite-depth and visibility exclusions still apply. -/
theorem escape_of_excluding_aligned_tip_samples {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (width : lo<hi)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (excluded : ∀ (before i : Fin 4) (tip : Bool) (after : Fin 4),
      (before,i,tip,after)∈refinedTipCandidates ms p q →
      (i=2 → NearTipNeighborHeights (ms before) (ms after) H) →
      (i=1 → RightTipArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) →
      (i=1 → (after=2 ∨ after=3) → RightTipCapArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) →
      (∀ pass, pass≠before → pass≠i →
        (i=2 → ((before=0 ∨ before=1) ∧ (after=0 ∨ after=1)) ∨ (pass=0 ∨ pass=1)) →
        (i=2 → pass=after → min (ms after).startPoint.2 (ms after).endPoint.2<H ∧
          H<max (ms after).startPoint.2 (ms after).endPoint.2) →
        ¬PassesAlignedTipSamples ms before i after pass
          (if tip then (ms i).endPoint else (ms i).startPoint)) ∨
      (∃ depth, ∀ u, lo<u → u<hi → ¬FirstTipTransitionAfter ms (x,y) before i tip after depth u) ∨
      ¬TransverseVisibleTipTransition ms (ms before) (ms i) (ms after)
        (if tip then (ms i).endPoint else (ms i).startPoint)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_excluding_paired_tip_candidates geo width pNeg qPos obtuse
    yPos under west east apex outside apart generic
  intro before i tip after listed heights window capWindow
  rcases excluded before i tip after listed heights window capWindow with samples | other
  · exact .inl fun pass prevDistinct midDistinct tilted spans paired =>
      samples pass prevDistinct midDistinct tilted spans (paired_tip_passes_aligned_samples apart paired)
  · exact .inr other

/-- The same escape criterion with a user-specified depth on both
outgoing branches. A candidate can fail any of the three tests. -/
theorem escape_of_excluding_aligned_tip_depth_samples {ms : Fin 4 → Mirror}
    {p q H K x y lo hi : ℝ} (geo : Layout ms p q H K) (width : lo<hi) (extra : ℕ)
    (pNeg : p<0) (qPos : 0<q) (obtuse : 1+p*q≤0)
    (yPos : 0<y) (under : y<H) (west : p*y<x) (east : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (excluded : ∀ (before i : Fin 4) (tip : Bool) (after : Fin 4),
      (before,i,tip,after)∈refinedTipCandidates ms p q →
      (i=2 → NearTipNeighborHeights (ms before) (ms after) H) →
      (i=1 → RightTipArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) →
      (i=1 → (after=2 ∨ after=3) → RightTipCapArrivalWindow (ms before) p q
        (min (ms 1).startPoint.2 (ms 1).endPoint.2)) →
      (∀ pass, pass≠before → pass≠i →
        (i=2 → ((before=0 ∨ before=1) ∧ (after=0 ∨ after=1)) ∨ (pass=0 ∨ pass=1)) →
        (i=2 → pass=after → min (ms after).startPoint.2 (ms after).endPoint.2<H ∧
          H<max (ms after).startPoint.2 (ms after).endPoint.2) →
        ¬PassesAlignedTipDepthSamples ms extra before i after pass
          (if tip then (ms i).endPoint else (ms i).startPoint)) ∨
      (∃ depth, ∀ u, lo<u → u<hi → ¬FirstTipTransitionAfter ms (x,y) before i tip after depth u) ∨
      ¬TransverseVisibleTipTransition ms (ms before) (ms i) (ms after)
        (if tip then (ms i).endPoint else (ms i).startPoint)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trapped
  obtain ⟨before,i,tip,after,listed,neighbors,window,capWindow,visits,visible⟩ :=
    obtuse_trap_requires_refined_tip_candidate geo width pNeg qPos obtuse yPos under west east
      apex outside apart generic trapped
  rcases excluded before i tip after listed neighbors window capWindow with
    samples | ⟨depth,cutoff⟩ | impossible
  · obtain ⟨_,_,_,visit⟩ := visits 0
    obtain ⟨pass,tails⟩ := first_tip_has_paired_tails apart outside generic trapped visit extra
    have paired := tails.paired
    obtain ⟨newReceiver,notMiddle⟩ := passed_tip_hits_different_mirror paired
    have tilted (atNear : i=2) :
        ((before=0 ∨ before=1) ∧ (after=0 ∨ after=1)) ∨ (pass=0 ∨ pass=1) := by
      subst i
      exact paired_near_tip_uses_tilt_below geo paired
    have spans (atNear : i=2) (same : pass=after) :
        min (ms after).startPoint.2 (ms after).endPoint.2<H ∧
          H<max (ms after).startPoint.2 (ms after).endPoint.2 := by
      subst i
      subst pass
      exact same_receiver_straddles_horizontal_tip geo.near paired
    exact samples pass newReceiver notMiddle tilted spans (paired_tails_pass_aligned_depth_samples apart tails)
  · obtain ⟨u,left,right,visit⟩ := visits depth
    exact cutoff u left right visit
  · exact impossible visible

#print axioms normalize_tip_flights
#print axioms paired_horizontal_tip_has_deeper_flights
#print axioms paired_horizontal_tip_has_three_flights
#print axioms paired_tip_cuts_length
#print axioms paired_tip_cell_iff
#print axioms slope_samples_count
#print axioms slope_samples_meet_each_cell
#print axioms paired_tip_samples_length
#print axioms horizontal_tip_samples_length
#print axioms three_tip_flights_iff_sample
#print axioms paired_horizontal_tip_has_sample
#print axioms exclude_horizontal_tip_by_samples
#print axioms paired_tip_passes_aligned_samples
#print axioms aligned_tip_samples_length
#print axioms deeper_tip_flights_iff_sample
#print axioms paired_tails_pass_aligned_depth_samples
#print axioms aligned_tip_one_more_sample_count
#print axioms escape_of_excluding_aligned_tip_samples
#print axioms escape_of_excluding_aligned_tip_depth_samples

end OMA.S_mo_286155.ObtusePairedTipSlopeCells
