import ObtuseFiniteAngularSurvival
import ObtuseUpwardCapFrequency
import ObtuseReturnBranchDomain

namespace OMA.S_mo_286155.ObtuseSteepCapCharts

open MirrorBoundaryChartLimits MirrorDenseBoundaryChart MirrorEnclosingSquare
open ObtuseFiniteAngularSurvival
open MirrorArenaSection MirrorArenaOrbits MirrorRegularArenaRays MirrorLoopFreeHeading
open MirrorWordUnfold MirrorTipConventions MirrorEndpointEvents MirrorFixedDirectionCells
open TrapezoidBase MirrorInteriorLeg ObtuseUpwardCapFrequency ObtuseRotatingRepeatBound
open ObtuseWedgePhase ObtuseReflectingSwitchDepth ObtuseReflectingTiltRuns
open ObtuseReturnBranchDomain ObtuseLowerGapMap ObtuseReflectingEndpointNeighborhood ObtuseDirectTipAim
open ObtuseHorizontalFrequency (rescale)

private def capHeight (H K : ℝ) (i : Fin 4) : Option ℝ :=
  if i=2 then some H else if i=3 then some K else none

private theorem capHeight_shape {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (lower : 0≤H) :
    ∀ i, match capHeight H K i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ k, side (ms i) k 0 := by
  intro i
  rcases index_values i with atP | atQ | atH | atK
  · subst i
    simpa [capHeight] using (show ∃ k, side (ms 0) k 0 from ⟨p,geo.left⟩)
  · subst i
    simpa [capHeight] using (show ∃ k, side (ms 1) k 0 from ⟨q,geo.right⟩)
  · subst i
    simpa [capHeight] using ⟨geo.near,lower,geo.heights.le⟩
  · subst i
    simpa [capHeight] using (show base (ms 3) K ∧ 0≤K ∧ K≤K from ⟨geo.far,lower.trans geo.heights.le,le_rfl⟩)

private theorem indexed_physical_collisions {n : ℕ} {ms : Fin n → Mirror} {R : ℝ}
    (positive : 0<R) (orbit : ℕ → CollisionStation (n+4))
    (walk : ∀ k, SectionStep (enclosedMirrors ms R positive) (orbit k) (orbit (k+1)) ∧ (orbit k).1.val<n) :
    ∃ (label : ℕ → Fin n) (t : ℕ → ℝ), (∀ k, (orbit (k+1)).1=Fin.castAdd 4 (label k)) ∧
      ∀ k, ClosedFirst ms (orbit k).2 (label k) (t k) ∧
        (orbit (k+1)).2=afterHit (orbit k).2 (ms (label k)) (t k) := by
  let label (k : ℕ) : Fin n := ⟨(orbit (k+1)).1.val,(walk (k+1)).2⟩
  have matchLabel (k : ℕ) : (orbit (k+1)).1=Fin.castAdd 4 (label k) := Fin.ext rfl
  have step (k : ℕ) : ∃ t, ClosedFirst ms (orbit k).2 (label k) t ∧
      (orbit (k+1)).2=afterHit (orbit k).2 (ms (label k)) t := by
    obtain ⟨t,first,_,output⟩ := (walk k).1
    rw [matchLabel k] at first output
    rw [enclosed_physical] at output
    refine ⟨t,⟨by simpa only [enclosed_physical] using first.1,?_⟩,output⟩
    intro j s early hit
    exact first.2 (Fin.castAdd 4 j) s early (by simpa only [enclosed_physical] using hit)
  choose t steps using step
  exact ⟨label,t,matchLabel,steps⟩

private theorem chartDirection_continuous {n : ℕ} (arena : Fin n → Mirror)
    (rev : Bool) (prior : List (Fin n)) : Continuous (chartDirection arena rev prior) := by
  have line : Continuous (fun u : ℝ => signedHeading rev u) := by
    cases rev
    · exact continuous_const.prodMk continuous_id
    · exact continuous_const.prodMk continuous_id.neg
  let A := wordLinear (prior.map arena).reverse
  change Continuous (fun u : ℝ => A.apply (signedHeading rev u))
  exact ((continuous_const.mul line.fst).sub (continuous_const.mul line.snd)).prodMk
    ((continuous_const.mul line.fst).add (continuous_const.mul line.snd))

private theorem trapped_source_forces_steep_cap_chart {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (lower : 0≤H)
    {R : ℝ} (positive : 0<R)
    (contained : ∀ i p, p∈(ms i).closedSegment → InsideSquare R p)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {source : Point} (inside : InsideSquare R source) (outside : ∀ i, source∉(ms i).closedSegment)
    (trapped : ∀ v : Point, v≠(0,0) → ¬(EscapesWithReflectingTips ms ⟨source,v⟩ ∧ Escapes ms ⟨source,v⟩))
    {lo hi : ℝ} (wide : lo<hi) :
    ∃ (η : ℝ), 0<η ∧ ∃ (cap : Fin 4) (rev : Bool) (prior : List (Fin (4+4))) (a b : ℝ),
      (cap=2 ∨ cap=3) ∧ lo≤a ∧ a<b ∧ b≤hi ∧
      Set.Ioo a b ⊆ closure (boundaryChartSlopes ms positive source rev (Fin.castAdd 4 cap) prior lo hi ∩
        {u | (chartDirection (enclosedMirrors ms R positive) rev prior u).2≤ -η}) := by
  let arena := enclosedMirrors ms R positive
  let allowed (k : Fin (4+4)) := k=Fin.castAdd 4 (2:Fin 4) ∨ k=Fin.castAdd 4 (3:Fin 4)
  let height := capHeight H K
  have different := ObtuseFourReturns.distinct_layout ms 0 1 2 3 p q H K geo.heights ordered
    index_values geo.left geo.right geo.near geo.far
  obtain ⟨η,ηpos,_,returnSoon⟩ := uniform_steep_upward_caps ms height
    (lower.trans_lt geo.heights) (capHeight_shape geo lower) different apart
  have reach {v : Point} (unfoldedX : |v.1|=1)
      (orbit : ℕ → CollisionStation (4+4))
      (walk : ∀ k, InHeadingSection arena R v (orbit k) ∧
        SectionStep arena (orbit k) (orbit (k+1)) ∧ (orbit k).1.val<4) :
      ∃ k, allowed (orbit k).1 ∧ (orbit k).2.direction.2≤ -η := by
    obtain ⟨prior,heading⟩ := (walk 0).1.2.2
    have speed : 1≤length₁ (orbit 0).2.direction := by
      have bound := (ObtuseSourceWordSpread.unfolded_linear_component_bounds
        (prior.map arena) (orbit 0).2.direction).1
      rwa [heading,unfoldedX] at bound
    have moving : (orbit 0).2.direction≠(0,0) := by
      intro zero
      norm_num [zero,length₁] at speed
    obtain ⟨label,t,names,steps⟩ := indexed_physical_collisions positive orbit (fun k => (walk k).2)
    obtain ⟨j,_,_,horizontal,steep⟩ := returnSoon (fun k => (orbit k).2) label t moving steps 0
    have cap : label j=2 ∨ label j=3 := by
      rcases index_values (label j) with left | right | near | far
      · simp [height,capHeight,left] at horizontal
      · simp [height,capHeight,right] at horizontal
      · exact .inl near
      · exact .inr far
    have flat : ∃ h, base (ms (label j)) h := by
      rcases cap with near | far
      · exact ⟨H,near.symm ▸ geo.near⟩
      · exact ⟨K,far.symm ▸ geo.far⟩
    obtain ⟨h,flat⟩ := flat
    have after : (orbit (j+1)).2.direction.2 = -(orbit j).2.direction.2 := by
      rw [(steps j).2]
      change (reflected (ms (label j)) (orbit j).2.direction).2=_
      simpa only [Prod.eta] using congrArg Prod.snd
        (reflected_base flat (orbit j).2.direction.1 (orbit j).2.direction.2)
    have fast : η<(orbit j).2.direction.2 :=
      (by simpa using mul_le_mul_of_nonneg_left speed ηpos.le : η≤η*length₁ (orbit 0).2.direction).trans_lt steep
    refine ⟨j+1,?_,by linarith only [after,fast]⟩
    rw [names j]
    exact cap.elim (fun near => .inl (congrArg (Fin.castAdd 4) near)) (fun far => .inr (congrArg (Fin.castAdd 4) far))
  have selected : ∃ rev label prior a b, allowed label ∧ lo≤a ∧ a<b ∧ b≤hi ∧
      Set.Ioo a b ⊆ closure (boundaryChartSlopes ms positive source rev label prior lo hi ∩
        {u | (chartDirection arena rev prior u).2≤ -η}) := by
    obtain ⟨rev,label,prior,a,b,onCap,aLo,span,bHi,_,dense⟩ :=
      trapped_source_forces_dense_boundary_chart_with_heading positive contained apart inside outside trapped
        allowed (fun d => d.2≤ -η) (fun _ normalized => reach normalized) wide
    exact ⟨rev,label,prior,a,b,onCap,aLo,span,bHi,dense⟩
  obtain ⟨rev,label,prior,a,b,name,aLo,span,bHi,dense⟩ := selected
  have belongs : ∃ cap : Fin 4, (cap=2 ∨ cap=3) ∧ label=Fin.castAdd 4 cap :=
    name.elim (fun h => ⟨2,.inl rfl,h⟩) (fun h => ⟨3,.inr rfl,h⟩)
  obtain ⟨cap,onCap,rfl⟩ := belongs
  exact ⟨η,ηpos,cap,rev,prior,a,b,onCap,aLo,span,bHi,dense⟩

/-- An all-direction trap would force a full interval of generic
exact trapped departures from one horizontal mirror, with a uniform
downward speed margin in one fixed unfolding chart. In these layouts
each infinite interior orbit also reaches a steep upward horizontal
arrival in a uniformly bounded number of further reflections. -/
theorem trapped_source_forces_steep_cap_departures {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (lower : 0≤H)
    {R : ℝ} (positive : 0<R)
    (contained : ∀ i p, p∈(ms i).closedSegment → InsideSquare R p)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {source : Point} (inside : InsideSquare R source) (outside : ∀ i, source∉(ms i).closedSegment)
    (trapped : ∀ v : Point, v≠(0,0) → ¬(EscapesWithReflectingTips ms ⟨source,v⟩ ∧ Escapes ms ⟨source,v⟩))
    {lo hi : ℝ} (wide : lo<hi) :
    ∃ (η : ℝ), 0<η ∧ ∃ (cap : Fin 4) (rev : Bool) (prior : List (Fin (4+4))) (a b : ℝ),
      (cap=2 ∨ cap=3) ∧ lo≤a ∧ a<b ∧ b≤hi ∧
      ∀ u ∈ Set.Ioo a b, (∀ k, u∉genericLineExceptions ms (enclosedMirrors ms R positive) source k) →
        let v := chartDirection (enclosedMirrors ms R positive) rev prior u
        v.2≤ -η ∧
        ∃ z ∈ (ms cap).closedSegment, ¬EscapesWithReflectingTips ms ⟨z,v⟩ ∨ ¬Escapes ms ⟨z,v⟩ := by
  let arena := enclosedMirrors ms R positive
  obtain ⟨η,ηpos,cap,rev,prior,a,b,onCap,aLo,span,bHi,dense⟩ :=
    trapped_source_forces_steep_cap_chart geo ordered lower positive contained apart inside outside trapped wide
  refine ⟨η,ηpos,cap,rev,prior,a,b,onCap,aLo,span,bHi,?_⟩
  intro u inBand avoids
  have speed : IsClosed {u | (chartDirection (enclosedMirrors ms R positive) rev prior u).2≤ -η} :=
    isClosed_le (chartDirection_continuous (enclosedMirrors ms R positive) rev prior).snd continuous_const
  have limit := dense inBand
  have atSpeed := closure_minimal Set.inter_subset_right speed limit
  have onChart := closure_mono Set.inter_subset_left limit
  have regular := generic_line_of_avoids ms arena source avoids
  have vertexFree : VertexFreeDirection arena source (signedHeading rev u) := by
    cases rev
    · exact regular.1
    · exact regular.2.1
  obtain ⟨z,onCap,_,survives⟩ := generic_slope_in_chart_closure_has_trapped_departure
    positive apart source cap rev prior vertexFree onChart
  exact ⟨atSpeed,z,onCap,survives⟩

/-- To prove escape, it suffices to find a finite-depth gap in each
open angular subinterval of each horizontal chart. The depth can
depend on the chart and the subinterval. -/
theorem escape_of_finite_angular_gaps_on_caps {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (lower : 0≤H)
    {R : ℝ} (positive : 0<R)
    (contained : ∀ i p, p∈(ms i).closedSegment → InsideSquare R p)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {source : Point} (inside : InsideSquare R source) (outside : ∀ i, source∉(ms i).closedSegment)
    {lo hi : ℝ} (wide : lo<hi)
    (gaps : ∀ (cap : Fin 4), (cap=2 ∨ cap=3) → ∀ (rev : Bool) (prior : List (Fin (4+4))) (a b : ℝ),
      lo≤a → a<b → b≤hi →
      ∃ (depth : ℕ) (u : ℝ), u∈Set.Ioo a b ∧
        u∉closure (finiteChartSurvivalSlopes ms positive cap rev prior depth)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨source,v⟩ ∧ Escapes ms ⟨source,v⟩ := by
  by_contra missing
  have trapped (v : Point) (moving : v≠(0,0)) :
      ¬(EscapesWithReflectingTips ms ⟨source,v⟩ ∧ Escapes ms ⟨source,v⟩) :=
    fun both => missing ⟨v,moving,both⟩
  obtain ⟨_,_,cap,rev,prior,a,b,onCap,aLo,span,bHi,dense⟩ :=
    trapped_source_forces_steep_cap_chart geo ordered lower positive contained apart inside outside trapped wide
  obtain ⟨d,u,interval,absent⟩ := gaps cap onCap rev prior a b aLo span bHi
  exact absent (closure_mono
    (Set.inter_subset_left.trans (boundary_slopes_subset_finite_survival positive source cap rev prior lo hi d))
    (dense interval))

/-- The finite-horizon test can be done in just the two physical
horizontal charts. At each level it suffices to find, in every open
slope interval, a gap at some finite reflection depth. -/
theorem escape_of_finite_gaps_on_physical_caps {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (lower : 0≤H)
    {R : ℝ} (positive : 0<R)
    (contained : ∀ i p, p∈(ms i).closedSegment → InsideSquare R p)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {source : Point} (inside : InsideSquare R source) (outside : ∀ i, source∉(ms i).closedSegment)
    (gaps : ∀ (cap : Fin 4) (h : ℝ), ((cap=2 ∧ h=H) ∨ (cap=3 ∧ h=K)) →
      ∀ a b : ℝ, a<b → ∃ (depth : ℕ) (u : ℝ), u∈Set.Ioo a b ∧
        u∉closure (downwardPrefixSlopes ms (ms cap) h depth)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨source,v⟩ ∧ Escapes ms ⟨source,v⟩ := by
  by_contra missing
  have trapped (v : Point) (moving : v≠(0,0)) :
      ¬(EscapesWithReflectingTips ms ⟨source,v⟩ ∧ Escapes ms ⟨source,v⟩) :=
    fun both => missing ⟨v,moving,both⟩
  obtain ⟨η,pos,cap,rev,prior,a,b,onCap,_,span,_,dense⟩ :=
    trapped_source_forces_steep_cap_chart geo ordered lower positive contained apart inside outside trapped
      (show (0:ℝ)<1 by norm_num)
  let arena := enclosedMirrors ms R positive
  let direction := chartDirection arena rev prior
  have speedClosed : IsClosed {u | (direction u).2≤ -η} :=
    isClosed_le (chartDirection_continuous arena rev prior).snd continuous_const
  have down (u : ℝ) (member : u∈Set.Ioo a b) : (direction u).2<0 :=
    (show (direction u).2≤ -η from closure_minimal Set.inter_subset_right speedClosed (dense member)).trans_lt
      (neg_lt_zero.mpr pos)
  obtain ⟨c,d,width,normalized⟩ := chart_downward_slopes_contain_interval arena rev prior span down
  have levels : ∃ h, ((cap=2 ∧ h=H) ∨ (cap=3 ∧ h=K)) ∧ base (ms cap) h := by
    rcases onCap with rfl | rfl
    · exact ⟨H,.inl ⟨rfl,rfl⟩,geo.near⟩
    · exact ⟨K,.inr ⟨rfl,rfl⟩,geo.far⟩
  obtain ⟨h,which,flat⟩ := levels
  obtain ⟨depth,w,inBand,absent⟩ := gaps cap h which c d width
  obtain ⟨u,within,rfl⟩ := normalized inBand
  have survives := closure_mono
    (Set.inter_subset_left.trans (boundary_slopes_subset_finite_survival positive source cap rev prior 0 1 depth))
    (dense within)
  exact absent (normalized_prefix_closure_of_chart_closure positive cap flat rev prior (down u within) survives)

theorem transparent_infinite_path {n : ℕ} {ms : Fin n → Mirror} {start : Ray}
    (moving : start.direction≠(0,0)) (trapped : ¬Escapes ms start) :
    ∃ (r : ℕ → Ray) (label : ℕ → Fin n) (t : ℕ → ℝ), r 0=start ∧
      ∀ k, First ms (r k) (label k) (t k) ∧ r (k+1)=afterHit (r k) (ms (label k)) (t k) := by
  classical
  let State := {r : Ray // r.direction≠(0,0) ∧ ¬Escapes ms r}
  have first (s : State) : ∃ i t, First ms s.val i t := by
    by_contra noFirst
    apply s.property.2
    apply Escapes.free s.val s.property.1
    intro i t hit
    obtain ⟨j,u,prior,_,earliest⟩ := ObtuseTwoCross.first_of_hit ms s.val hit
    exact noFirst ⟨j,u,prior,earliest⟩
  choose i t contact using first
  let next (s : State) : State := ⟨afterHit s.val (ms (i s)) (t s),by
    constructor
    · intro zero
      have energy := ObtuseReturnPressure.conserve_motion (ms (i s)) s.val.direction
      change reflected (ms (i s)) s.val.direction=(0,0) at zero
      rw [zero] at energy
      have pos := ObtusePhaseTermination.energy_positive s.property.1
      simp [dot] at energy
      exact pos.ne energy
    · intro tail
      exact s.property.2 (.bounce _ _ _ (contact s).1 (contact s).2 tail)⟩
  let path : ℕ → State := Nat.rec ⟨start,moving,trapped⟩ (fun _ s => next s)
  exact ⟨fun k => (path k).val,fun k => i (path k),fun k => t (path k),rfl,
    fun k => ⟨contact (path k),rfl⟩⟩

theorem indexed_transparent_prefix {n : ℕ} {ms : Fin n → Mirror}
    (r : ℕ → Ray) (label : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ k, First ms (r k) (label k) (t k) ∧ r (k+1)=afterHit (r k) (ms (label k)) (t k))
    (a count : ℕ) :
    Follows ms ((List.range' a count).map label) (r a) (r (a+count)) := by
  induction count generalizing a with
  | zero => simpa using Follows.nil (ms := ms) (r a)
  | succ count ih =>
    rw [List.range'_succ,List.map_cons]
    have path := ih (a+1)
    rw [show a+1+count=a+(count+1) by omega,(steps a).2] at path
    exact .hit (steps a).1 path

/-- The two cap levels, plus a lower bound on the magnitude of the
outgoing vertical component at a steep return. -/
def IsSteepCapDeparture {ms : Fin 4 → Mirror} (η : ℝ) (start finish : Ray) : Prop :=
  (finish.origin∈(ms 2).closedSegment ∨ finish.origin∈(ms 3).closedSegment) ∧
    finish.direction.2 < -(η*length₁ start.direction)

/-- Every trapped launch returns to a non-grazing horizontal departure
through a finite list of words. The itinerary obeys the launch's own
tip convention. The list and incidence margin depend only on the layout. -/
theorem finite_steep_cap_return_words_both_rules {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (lower : 0≤H)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ η>0, ∃ B : ℕ, ∀ start : Ray, start.direction≠(0,0) →
      ((¬EscapesWithReflectingTips ms start) →
        ∃ (word : List (Fin 4)) (finish : Ray), 0<word.length ∧ word.length≤B ∧
          ClosedFollows ms word start finish ∧ IsSteepCapDeparture (ms := ms) η start finish) ∧
      ((¬Escapes ms start) →
        ∃ (word : List (Fin 4)) (finish : Ray), 0<word.length ∧ word.length≤B ∧
          Follows ms word start finish ∧ IsSteepCapDeparture (ms := ms) η start finish) := by
  let height := capHeight H K
  have different := ObtuseFourReturns.distinct_layout ms 0 1 2 3 p q H K geo.heights ordered
    index_values geo.left geo.right geo.near geo.far
  obtain ⟨η,pos,B,returns⟩ := uniform_steep_upward_caps_of_contacts ms height
    (lower.trans_lt geo.heights) (capHeight_shape geo lower) different apart
  refine ⟨η,pos,B+1,?_⟩
  intro start moving
  have good (r : ℕ → Ray) (label : ℕ → Fin 4) (t : ℕ → ℝ) (initial : r 0=start)
      (steps : ∀ k, ClosedContact (r k) (ms (label k)) (t k) ∧ r (k+1)=afterHit (r k) (ms (label k)) (t k)) :
      ∃ j≤B, IsSteepCapDeparture (ms := ms) η start (r (j+1)) := by
    obtain ⟨j,_,within,cap,fast⟩ := returns r label t (by rwa [initial]) steps 0
    have name : label j=2 ∨ label j=3 := by
      rcases index_values (label j) with left | right | near | far
      · simp [height,capHeight,left] at cap
      · simp [height,capHeight,right] at cap
      · exact .inl near
      · exact .inr far
    have flat : ∃ h, base (ms (label j)) h := by
      rcases name with near | far
      · exact ⟨H,near.symm ▸ geo.near⟩
      · exact ⟨K,far.symm ▸ geo.far⟩
    obtain ⟨h,flat⟩ := flat
    have onCap : (r (j+1)).origin∈(ms (label j)).closedSegment := by
      rw [(steps j).2]
      exact (steps j).1.2.1
    refine ⟨j,by simpa using within,name.elim (fun near => .inl (near ▸ onCap))
      (fun far => .inr (far ▸ onCap)),?_⟩
    rw [(steps j).2]
    have turn := reflected_base flat (r j).direction.1 (r j).direction.2
    rw [Prod.eta] at turn
    change (reflected (ms (label j)) (r j).direction).2 < _
    rw [turn]
    exact neg_lt_neg (by simpa only [initial] using fast)
  constructor
  · intro trapped
    obtain ⟨r,label,t,initial,steps⟩ := closed_infinite_path moving trapped
    obtain ⟨j,within,land⟩ := good r label t initial (fun k => ⟨(steps k).1.1,(steps k).2⟩)
    have route := indexed_closed_block r label t steps 0 (j+1)
    rw [initial,Nat.zero_add] at route
    exact ⟨_,_,by simp,by simpa using Nat.succ_le_succ within,route,land⟩
  · intro trapped
    obtain ⟨r,label,t,initial,steps⟩ := transparent_infinite_path moving trapped
    obtain ⟨j,within,land⟩ := good r label t initial (fun k => ⟨closed_contact_of_hit (steps k).1.1,(steps k).2⟩)
    have route := indexed_transparent_prefix r label t steps 0 (j+1)
    rw [initial,Nat.zero_add] at route
    exact ⟨_,_,by simp,by simpa using Nat.succ_le_succ within,route,land⟩

/-- In coordinates normalized to downward speed one, a fixed cap
return word gives a fractional-linear slope update and an affine
moment update at each slope. The formula holds for both tip rules. -/
theorem steep_cap_word_normal_coordinates {n : ℕ} {ms : Fin n → Mirror}
    {H L u J : ℝ} {word : List (Fin n)} {finish : Ray}
    (path : ClosedFollows ms word (downwardRay H u J) finish ∨ Follows ms word (downwardRay H u J) finish)
    (height : finish.origin.2=L) (down : finish.direction.2<0) :
    let A := wordLinear (word.map ms)
    let offset := wordPoint (word.map ms) (0,0)
    let v := (wordLinear (word.map ms).reverse).apply (u,-1)
    let speed := -v.2
    0<speed ∧ rescale speed⁻¹ finish =
      downwardRay L (v.1/speed) (A.sign*(J-moment offset (u,-1))/speed) := by
  have unfolds : (wordLinear (word.map ms)).apply finish.direction=(u,-1) ∧
      ∃ t, wordPoint (word.map ms) finish.origin=advance (downwardRay H u J).origin (u,-1) t := by
    rcases path with closed | ordinary
    · obtain ⟨d,t,_,_,point⟩ := closed_unfolded closed
      exact ⟨d,t,point⟩
    · obtain ⟨d,t,_,_,point⟩ := unfolded ordinary
      exact ⟨d,t,point⟩
  obtain ⟨transport,t,point⟩ := unfolds
  let A := wordLinear (word.map ms)
  let offset := wordPoint (word.map ms) (0,0)
  let v := (wordLinear (word.map ms).reverse).apply (u,-1)
  let speed := -v.2
  have velocity : finish.direction=v := by
    change finish.direction=(wordLinear (word.map ms).reverse).apply (u,-1)
    rw [←transport,reversed_word_cancels_linear]
  have positive : 0<speed := by dsimp [speed]; rw [←velocity]; exact neg_pos.mpr down
  have launchMoment : moment (downwardRay H u J).origin (u,-1)=J := by
    dsimp [moment,downwardRay]
    ring
  have arrived := unfolded_moment_transport (a := downwardRay H u J) transport point
  change moment finish.origin finish.direction=A.sign*(moment (downwardRay H u J).origin (u,-1)-moment offset (u,-1)) at arrived
  rw [velocity,launchMoment] at arrived
  refine ⟨positive,?_⟩
  have x : finish.origin.1=A.sign*(J-moment offset (u,-1))/speed-L*(v.1/speed) := by
    unfold moment at arrived ⊢
    rw [height] at arrived
    field_simp [positive.ne']
    dsimp only [speed]
    linarith only [arrived]
  have nonzero : v.2≠0 := by
    intro zero
    have speedPositive : 0 < -v.2 := positive
    simp [zero] at speedPositive
  have y : speed⁻¹*v.2= -1 := by
    change (-v.2)⁻¹*v.2 = -1
    rw [inv_neg,neg_mul,inv_mul_cancel₀ nonzero]
  change rescale speed⁻¹ finish =
    downwardRay L (v.1/speed) (A.sign*(J-moment offset (u,-1))/speed)
  change (⟨finish.origin,(speed⁻¹*finish.direction.1,speed⁻¹*finish.direction.2)⟩ : Ray)=_
  rw [velocity,y]
  have sameOrigin : finish.origin=(A.sign*(J-moment offset (u,-1))/speed-L*(v.1/speed),L) := Prod.ext x height
  rw [sameOrigin]
  simp only [downwardRay,div_eq_mul_inv,mul_comm speed⁻¹ v.1]

/-- The steep-return condition confines the normalized slope and
moment to a fixed rectangle. This holds for either tip convention
and every nonzero launch speed. -/
theorem steep_return_coordinates_bounded {ms : Fin 4 → Mirror} {p q H K M η : ℝ}
    (geo : Layout ms p q H K) (lower : 0≤H) (margin : 0<η)
    (box : ∀ i z, z∈(ms i).closedSegment → |z.1|≤M)
    {start finish : Ray} {word : List (Fin 4)}
    (path : ClosedFollows ms word start finish ∨ Follows ms word start finish)
    (arrived : IsSteepCapDeparture (ms := ms) η start finish) :
    ∃ L u J : ℝ, (L=H ∨ L=K) ∧
      rescale (-finish.direction.2)⁻¹ finish=downwardRay L u J ∧
      |u|≤η⁻¹ ∧ |J|≤M+K*η⁻¹ := by
  obtain ⟨onCap,fast⟩ := arrived
  obtain ⟨L,level,height,xBound⟩ : ∃ L, (L=H ∨ L=K) ∧ finish.origin.2=L ∧ |finish.origin.1|≤M := by
    rcases onCap with near | far
    · exact ⟨H,.inl rfl,level_at_closed_point geo.near near,box 2 _ near⟩
    · exact ⟨K,.inr rfl,level_at_closed_point geo.far far,box 3 _ far⟩
  let S := length₁ start.direction
  let speed := -finish.direction.2
  let u := finish.direction.1/speed
  let J := finish.origin.1+L*u
  have normNonneg : 0≤S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have fastEnough : η*S<speed := by dsimp [S,speed]; linarith only [fast]
  have speedPositive := (mul_nonneg margin.le normNonneg).trans_lt fastEnough
  have energy : dot finish.direction finish.direction=dot start.direction start.direction := by
    have heading : (wordLinear (word.map ms)).apply finish.direction=start.direction := by
      rcases path with closed | ordinary
      · exact (closed_unfolded closed).1
      · exact (unfolded ordinary).1
    rw [←heading,MirrorReflectingWordSpread.word_preserves_energy]
  have xSquared : finish.direction.1^2≤S^2 := by
    have squareSum : dot start.direction start.direction≤S^2 := by
      change start.direction.1*start.direction.1+start.direction.2*start.direction.2 ≤
        (|start.direction.1|+|start.direction.2|)^2
      nlinarith only [sq_abs start.direction.1,sq_abs start.direction.2,
        mul_nonneg (abs_nonneg start.direction.1) (abs_nonneg start.direction.2)]
    apply le_trans _ (energy.symm ▸ squareSum)
    change finish.direction.1^2≤finish.direction.1*finish.direction.1+finish.direction.2*finish.direction.2
    nlinarith only [sq_nonneg finish.direction.2]
  have uBound : |u|≤η⁻¹ := by
    have one : η⁻¹ * η=1 := inv_mul_cancel₀ margin.ne'
    have scale := mul_le_mul_of_nonneg_left fastEnough.le (inv_nonneg.mpr margin.le)
    rw [←mul_assoc,one,one_mul] at scale
    dsimp [u]
    rw [abs_div,abs_of_pos speedPositive]
    exact (div_le_iff₀ speedPositive).mpr ((abs_le_of_sq_le_sq xSquared normNonneg).trans scale)
  have L0 : 0≤L := level.elim (fun h => h ▸ lower) (fun h => h ▸ lower.trans geo.heights.le)
  have LK : L≤K := level.elim (fun h => h ▸ geo.heights.le) (fun h => h ▸ le_rfl)
  have JBound : |J|≤M+K*η⁻¹ := by
    change |finish.origin.1+L*u|≤_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg L0]
    exact add_le_add xBound (mul_le_mul LK uBound (abs_nonneg _) (lower.trans geo.heights.le))
  refine ⟨L,u,J,level,?_,uBound,JBound⟩
  have y : speed⁻¹*finish.direction.2= -1 := by
    change (-finish.direction.2)⁻¹*finish.direction.2= -1
    have ne : finish.direction.2≠0 := by
      intro zero
      have pos : 0< -finish.direction.2 := speedPositive
      simp [zero] at pos
    rw [inv_neg,neg_mul,inv_mul_cancel₀ ne]
  change (⟨finish.origin,(speed⁻¹*finish.direction.1,speed⁻¹*finish.direction.2)⟩ : Ray)=_
  rw [y]
  have sameOrigin : finish.origin=(J-L*u,L) := Prod.ext (by dsimp [J]; ring) height
  rw [sameOrigin]
  simp [downwardRay,u,div_eq_mul_inv,mul_comm]

#print axioms trapped_source_forces_steep_cap_departures
#print axioms escape_of_finite_angular_gaps_on_caps
#print axioms escape_of_finite_gaps_on_physical_caps
#print axioms transparent_infinite_path
#print axioms indexed_transparent_prefix
#print axioms finite_steep_cap_return_words_both_rules
#print axioms steep_cap_word_normal_coordinates
#print axioms steep_return_coordinates_bounded

end OMA.S_mo_286155.ObtuseSteepCapCharts
