import ObtuseNearTipCandidates
import ObtuseCapTipHandoff

namespace OMA.S_mo_286155.ObtusePairedTipContinuations

open TrapezoidBase MirrorInteriorLeg MirrorDoubleTip ObtuseFarTargetSource MirrorWordUnfold
open MirrorTipConventions MirrorEndpointEvents ObtuseWedgePhase MirrorSeparation
open ObtuseTrappedTipDensity ObtuseTipTransitionLimit ObtuseRightTipCandidates ObtuseNearTipCandidates

/-- The first three interior flights associated with one transverse
tip arrival. Both outgoing first hits use the same incoming direction. -/
def TipFlights {n : ℕ} (ms : Fin n → Mirror)
    (before middle reflectedIndex passedIndex : Fin n) (e : Point) (a : Ray) (t τ s : ℝ) : Prop :=
  a.origin∈(ms before).reflectingSegment ∧
  ClosedFirst ms a middle t ∧ advance a.origin a.direction t=e ∧
  ClosedFirst ms (afterHit a (ms middle) t) reflectedIndex τ ∧
  Hit (afterHit a (ms middle) t) (ms reflectedIndex) τ ∧
  ClosedFirst ms ⟨e,a.direction⟩ passedIndex s ∧ Hit ⟨e,a.direction⟩ (ms passedIndex) s ∧
  (ms before).sideRate a.direction≠0

def PairedTipContinuations {n : ℕ} (ms : Fin n → Mirror)
    (before middle reflectedIndex passedIndex : Fin n) (e : Point) : Prop :=
  ∃ (a : Ray) (t τ s : ℝ), TipFlights ms before middle reflectedIndex passedIndex e a t τ s

/-- At least this many actual reflections from a specified ray. -/
def HasClosedPrefix {n : ℕ} (ms : Fin n → Mirror) (depth : ℕ) (start : Ray) : Prop :=
  ∃ word endRay, word.length=depth ∧ ClosedFollows ms word start endRay

/-- The initial three flights and both outgoing continuations, through
the requested depth after their first contact. -/
def PairedTipTails {n : ℕ} (ms : Fin n → Mirror) (depth : ℕ)
    (before middle reflectedIndex passedIndex : Fin n) (e : Point) : Prop :=
  ∃ (a : Ray) (t τ s : ℝ), TipFlights ms before middle reflectedIndex passedIndex e a t τ s ∧
    HasClosedPrefix ms depth (afterHit (afterHit a (ms middle) t) (ms reflectedIndex) τ) ∧
    HasClosedPrefix ms depth (afterHit ⟨e,a.direction⟩ (ms passedIndex) s)

theorem PairedTipTails.paired {n : ℕ} {ms : Fin n → Mirror} {depth : ℕ}
    {before i after pass : Fin n} {e : Point}
    (tails : PairedTipTails ms depth before i after pass e) :
    PairedTipContinuations ms before i after pass e := by
  obtain ⟨a,t,τ,s,flights,_,_⟩ := tails
  exact ⟨a,t,τ,s,flights⟩

/-- After a transparent tip passage, the current flight still has a
first interior hit, with no further tip before that hit. -/
private theorem first_hit_after_passing_tip {n : ℕ} {ms : Fin n → Mirror} {r a : Ray}
    {word : List (Fin n)} {i : Fin n} {t : ℝ}
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (moving : r.direction≠(0,0)) (noEscape : ¬Escapes ms r)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay r.origin pair)
    (event : FirstEndpoint ms r word a i t) :
    let pass : Ray := ⟨advance a.origin a.direction t,a.direction⟩
    ∃ j s, ClosedFirst ms pass j s ∧ Hit pass (ms j) s ∧
      ∀ N, HasClosedPrefix ms N (afterHit pass (ms j) s) := by
  obtain ⟨trace,idx,time,initial,steps⟩ := MirrorWordAvoidance.infinite_path ms r moving noEscape
  let k := word.length
  let pass : Ray := ⟨advance a.origin a.direction t,a.direction⟩
  have state : trace k=a :=
    MirrorWordAvoidance.agrees_with_trace event.path.follows apart trace idx time initial steps
  have next := (steps k).1
  rw [state] at next
  have clear : ∀ j u, u<t → ¬Hit a (ms j) u := fun j u early hit =>
    event.first j u early (closed_contact_of_hit hit)
  have earlier : t<time k :=
    ObtuseExteriorCertificate.endpoint_before_hit apart event.endpoint clear next.1
  have position (u : ℝ) :
      advance pass.origin pass.direction u=advance a.origin a.direction (t+u) := by
    apply Prod.ext <;> dsimp [pass,advance] <;> ring
  have inside : Hit pass (ms (idx k)) (time k-t) := by
    refine ⟨sub_pos.mpr earlier,?_,next.1.2.2⟩
    rw [position,show t+(time k-t)=time k by ring]
    exact next.1.2.1
  have firstPass : TipPassage ms (trace k) (time k) t := by
    rw [state]
    exact ⟨event.positive,earlier,i,event.endpoint⟩
  have unique {l : ℕ} {s : ℝ} (other : TipPassage ms (trace l) (time l) s) :
      k=l ∧ t=s := by
    let N := max k l+1
    have kBound : k<N := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have lBound : l<N := Nat.lt_succ_of_le (Nat.le_max_right _ _)
    exact at_most_one_tip_passage ms trace idx time N (fun m _ => steps m)
      (by simpa only [initial] using moving) (by simpa only [initial] using generic N)
      kBound lBound firstPass other
  have shiftedFirst : ClosedFirst ms pass (idx k) (time k-t) := by
    refine ⟨closed_contact_of_hit inside,?_⟩
    intro j u early contact
    have later : t+u<time k := by linarith only [early]
    have reached : ClosedContact a (ms j) (t+u) := by
      refine ⟨add_pos event.positive contact.1,?_,contact.2.2⟩
      rw [←position]
      exact contact.2.1
    have skipped : ¬Hit a (ms j) (t+u) := next.2 j (t+u) later
    have secondPass : TipPassage ms (trace k) (time k) (t+u) := by
      rw [state]
      exact ⟨reached.1,later,j,reaches_endpoint_if_skipped reached skipped⟩
    exact contact.1.ne' (by linarith only [(unique secondPass).2])
  have laterFirst (l : ℕ) (past : k<l) : ClosedFirst ms (trace l) (idx l) (time l) := by
    refine ⟨closed_contact_of_hit (steps l).1.1,?_⟩
    intro j s early contact
    have skipped : ¬Hit (trace l) (ms j) s := (steps l).1.2 j s early
    have other : TipPassage ms (trace l) (time l) s :=
      ⟨contact.1,early,j,reaches_endpoint_if_skipped contact skipped⟩
    exact past.ne (unique other).1
  have atNext : trace (k+1)=afterHit pass (ms (idx k)) (time k-t) := by
    rw [(steps k).2,state]
    unfold afterHit
    rw [position,show t+(time k-t)=time k by ring]
  refine ⟨idx k,time k-t,shiftedFirst,inside,fun L => ?_⟩
  let shiftedTrace (m : ℕ) := trace (k+1+m)
  let shiftedIdx (m : ℕ) := idx (k+1+m)
  let shiftedTime (m : ℕ) := time (k+1+m)
  have shiftedSteps (m : ℕ) :
      ClosedFirst ms (shiftedTrace m) (shiftedIdx m) (shiftedTime m) ∧
        shiftedTrace (m+1)=afterHit (shiftedTrace m) (ms (shiftedIdx m)) (shiftedTime m) :=
    ⟨laterFirst (k+1+m) (by omega),(steps (k+1+m)).2⟩
  have block := ObtuseReflectingTiltRuns.indexed_closed_block
    shiftedTrace shiftedIdx shiftedTime shiftedSteps 0 L
  have start : shiftedTrace 0=afterHit pass (ms (idx k)) (time k-t) := atNext
  rw [start] at block
  exact ⟨_,_,by simp,block⟩

theorem first_tip_has_paired_unbounded_tails {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {before i after : Fin n} {tip : Bool} {depth : ℕ} {u : ℝ}
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨o,v⟩)
    (visit : FirstTipTransitionAfter ms o before i tip after depth u) :
    let e := if tip then (ms i).endPoint else (ms i).startPoint
    ∃ pass a t τ s, TipFlights ms before i after pass e a t τ s ∧
      ∀ more, HasClosedPrefix ms more (afterHit (afterHit a (ms i) t) (ms after) τ) ∧
        HasClosedPrefix ms more (afterHit ⟨e,a.direction⟩ (ms pass) s) := by
  obtain ⟨word,a,t,τ,_,last,event,atTip,next⟩ := visit
  have moving : (1,u)≠((0,0):Point) := fun same => one_ne_zero (congrArg Prod.fst same)
  have ordinary := MirrorTipFrame.reflecting_tip_trap_implies_transparent_trap ms i o
    outside apart generic trapped
  obtain ⟨pass,s,passFirst,passHit,passTail⟩ := first_hit_after_passing_tip apart moving
    (fun escaped => ordinary ⟨(1,u),moving,escaped⟩) generic event
  have reflectedHit := (MirrorAfterTipReflection.contact_after_first_tip_iff moving generic
    event (Follows.nil (afterHit a (ms i) t))).mp next.1
  obtain ⟨past,shape⟩ := List.getLast?_eq_some_iff.mp last
  have prefixPath := event.path.follows
  rw [shape] at prefixPath
  obtain ⟨r,v,_,prior,aEq⟩ := MirrorSlopePaths.split_last prefixPath
  have beforeOn : a.origin∈(ms before).reflectingSegment := by
    rw [aEq]
    exact prior.1.2.1
  have middleOn : advance a.origin a.direction t∈(ms i).closedSegment := by
    rcases event.endpoint with start | stop
    · exact ⟨0,le_rfl,zero_le_one,by rw [start]; simp [advance]⟩
    · refine ⟨1,zero_le_one,le_rfl,?_⟩
      rw [stop]
      apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring
  have first : ClosedFirst ms a i t := ⟨⟨event.positive,middleOn,event.transverse⟩,event.first⟩
  change ClosedFirst ms ⟨advance a.origin a.direction t,a.direction⟩ pass s at passFirst
  change Hit ⟨advance a.origin a.direction t,a.direction⟩ (ms pass) s at passHit
  change ∀ N, HasClosedPrefix ms N
    (afterHit ⟨advance a.origin a.direction t,a.direction⟩ (ms pass) s) at passTail
  rw [atTip] at passFirst passHit passTail
  have beforeTransverse : (ms before).sideRate a.direction≠0 := by
    rw [aEq]
    have flips : (ms before).sideRate (afterHit r (ms before) v).direction =
        -(ms before).sideRate r.direction := by
      dsimp [afterHit,Mirror.sideRate,reflected]
      ring
    rw [flips,neg_ne_zero]
    exact sub_ne_zero.mpr prior.1.2.2
  let reflectedStart := afterHit (afterHit a (ms i) t) (ms after) τ
  have reflectedMoves : reflectedStart.direction≠(0,0) := by
    intro zero
    have energy := ObtuseReturnPressure.conserve_motion (ms after) (afterHit a (ms i) t).direction
    change reflected (ms after) (afterHit a (ms i) t).direction=(0,0) at zero
    rw [zero] at energy
    have rayMoves : (afterHit a (ms i) t).direction≠(0,0) := by
      intro still
      apply reflectedHit.2.2
      rw [still]
      simp
    have pos := ObtusePhaseTermination.energy_positive rayMoves
    simp [dot] at energy
    exact pos.ne energy
  have noEscape : ¬EscapesWithReflectingTips ms reflectedStart := by
    intro escape
    have reached := ObtuseReflectingEndpointNeighborhood.append_first
      (first_endpoint_reflects_with_tips event) next
    exact trapped ⟨(1,u),moving,ObtuseCapTipHandoff.prepend_closed_prefix reached escape⟩
  obtain ⟨path,indices,times,initial,steps⟩ :=
    ObtuseReflectingSwitchDepth.closed_infinite_path reflectedMoves noEscape
  refine ⟨pass,a,t,τ,s,⟨beforeOn,first,atTip,next,reflectedHit,passFirst,passHit,beforeTransverse⟩,
    fun more => ⟨?_,passTail more⟩⟩
  have block := ObtuseReflectingTiltRuns.indexed_closed_block path indices times steps 0 more
  rw [initial] at block
  exact ⟨_,_,by simp,block⟩

theorem first_tip_has_paired_tails {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {before i after : Fin n} {tip : Bool} {depth : ℕ} {u : ℝ}
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨o,v⟩)
    (visit : FirstTipTransitionAfter ms o before i tip after depth u) (more : ℕ) :
    ∃ pass, PairedTipTails ms more before i after pass
      (if tip then (ms i).endPoint else (ms i).startPoint) := by
  obtain ⟨pass,a,t,τ,s,flights,tails⟩ :=
    first_tip_has_paired_unbounded_tails apart outside generic trapped visit
  exact ⟨pass,a,t,τ,s,flights,tails more⟩

theorem first_tip_has_paired_continuations {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {before i after : Fin n} {tip : Bool} {depth : ℕ} {u : ℝ}
    (apart : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨o,v⟩)
    (visit : FirstTipTransitionAfter ms o before i tip after depth u) :
    ∃ pass, PairedTipContinuations ms before i after pass
      (if tip then (ms i).endPoint else (ms i).startPoint) := by
  obtain ⟨pass,tails⟩ := first_tip_has_paired_tails apart outside generic trapped visit 0
  exact ⟨pass,tails.paired⟩

/-- At a horizontal tip the arriving and reflected flights lie on
one side of its level. The transmitted flight lies on the other. -/
theorem paired_horizontal_tip_heights {n : ℕ} {ms : Fin n → Mirror}
    {before middle after pass : Fin n} {H : ℝ} {e : Point}
    (flat : base (ms middle) H) (paired : PairedTipContinuations ms before middle after pass e) :
    ∃ a∈(ms before).reflectingSegment, ∃ b∈(ms after).reflectingSegment,
      ∃ c∈(ms pass).reflectingSegment,
        (a.2<H ∧ b.2<H ∧ H<c.2) ∨ (H<a.2 ∧ H<b.2 ∧ c.2<H) := by
  obtain ⟨a,t,τ,s,beforeOn,first,atTip,_,reflectHit,_,passHit,_⟩ := paired
  let b := afterHit a (ms middle) t
  let c : Ray := ⟨e,a.direction⟩
  have atLevel : e.2=H :=
    ObtuseDirectTipAim.level_at_closed_point flat (atTip ▸ first.1.2.1)
  have bOrigin : b.origin=e := atTip
  have direction : b.direction=(a.direction.1,-a.direction.2) := by
    have reflection := reflected_base flat a.direction.1 a.direction.2
    rw [Prod.eta] at reflection
    exact reflection
  have beforeY : a.origin.2+t*a.direction.2=H := (congrArg Prod.snd atTip).trans atLevel
  have afterY : (advance b.origin b.direction τ).2=H-τ*a.direction.2 := by
    change b.origin.2+τ*b.direction.2=_
    rw [bOrigin,atLevel,direction]
    ring
  have passY : (advance c.origin c.direction s).2=H+s*a.direction.2 := by
    change e.2+s*a.direction.2=_
    rw [atLevel]
  have vertical : a.direction.2≠0 := by
    intro still
    have tangent : (ms middle).tangent.2=0 := by simp [Mirror.tangent,flat.1,flat.2]
    exact first.1.2.2 (by simp [Mirror.sideRate,tangent,still])
  refine ⟨a.origin,beforeOn,_,reflectHit.2.1,_,passHit.2.1,?_⟩
  rcases lt_or_gt_of_ne vertical with down | up
  · exact .inr ⟨by linarith only [beforeY,mul_neg_of_pos_of_neg first.1.1 down],
      by linarith only [afterY,mul_neg_of_pos_of_neg reflectHit.1 down],
      by linarith only [passY,mul_neg_of_pos_of_neg passHit.1 down]⟩
  · exact .inl ⟨by linarith only [beforeY,mul_pos first.1.1 up],
      by linarith only [afterY,mul_pos reflectHit.1 up],
      by linarith only [passY,mul_pos passHit.1 up]⟩

/-- Passing straight through preserves the flight from the preceding
mirror. It cannot hit that mirror again without changing direction. -/
theorem passed_tip_hits_different_mirror {n : ℕ} {ms : Fin n → Mirror}
    {before middle after pass : Fin n} {e : Point}
    (paired : PairedTipContinuations ms before middle after pass e) :
    pass≠before ∧ pass≠middle := by
  obtain ⟨a,t,τ,s,beforeOn,first,atTip,_,_,passFirst,_,_⟩ := paired
  constructor
  · intro same
    rw [same] at passFirst
    have later : ClosedContact a (ms before) (t+s) := by
      refine ⟨add_pos first.1.1 passFirst.1.1,?_,passFirst.1.2.2⟩
      have shifted : advance e a.direction s=advance a.origin a.direction (t+s) := by
        rw [←atTip]
        apply Prod.ext <;> dsimp [advance] <;> ring
      exact shifted ▸ passFirst.1.2.1
    exact ObtuseProjectionTrimming.no_contact_from_own_segment (reflecting_closed beforeOn) later
  · intro same
    rw [same] at passFirst
    exact ObtuseProjectionTrimming.no_contact_from_own_segment (atTip ▸ first.1.2.1) passFirst.1

private theorem below_near_is_tilt {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) {i : Fin 4} {z : Point}
    (member : z∈(ms i).reflectingSegment) (below : z.2<H) : i=0 ∨ i=1 := by
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact (below.ne (ObtuseDirectTipAim.level_at_closed_point geo.near
      (reflecting_closed member))).elim
  · have level := ObtuseDirectTipAim.level_at_closed_point geo.far (reflecting_closed member)
    exact (geo.heights.not_gt (level ▸ below)).elim

/-- A lower-tip arrival from below has two tilted neighbors on its
reflecting path. An arrival from above must pass to a tilted mirror. -/
theorem paired_near_tip_uses_tilt_below {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) {before after pass : Fin 4} {e : Point}
    (paired : PairedTipContinuations ms before 2 after pass e) :
    ((before=0 ∨ before=1) ∧ (after=0 ∨ after=1)) ∨ (pass=0 ∨ pass=1) := by
  obtain ⟨a,aOn,b,bOn,c,cOn,heights⟩ := paired_horizontal_tip_heights geo.near paired
  rcases heights with ⟨aLow,bLow,_⟩ | ⟨_,_,cLow⟩
  · exact .inl ⟨below_near_is_tilt geo aOn aLow,below_near_is_tilt geo bOn bLow⟩
  · exact .inr (below_near_is_tilt geo cOn cLow)

theorem closed_point_height_bounds {m : Mirror} {z : Point}
    (member : z∈m.closedSegment) :
    min m.startPoint.2 m.endPoint.2≤z.2 ∧ z.2≤max m.startPoint.2 m.endPoint.2 := by
  obtain ⟨l,lLo,lHi,position⟩ := member
  have height : z.2=(1-l)*m.startPoint.2+l*m.endPoint.2 := by
    rw [position]
    dsimp [advance,Mirror.tangent]
    ring
  have weight : 0≤1-l := sub_nonneg.mpr lHi
  constructor
  · have start := mul_le_mul_of_nonneg_left (min_le_left m.startPoint.2 m.endPoint.2) weight
    have stop := mul_le_mul_of_nonneg_left (min_le_right m.startPoint.2 m.endPoint.2) lLo
    linarith only [height,start,stop]
  · have start := mul_le_mul_of_nonneg_left (le_max_left m.startPoint.2 m.endPoint.2) weight
    have stop := mul_le_mul_of_nonneg_left (le_max_right m.startPoint.2 m.endPoint.2) lLo
    linarith only [height,start,stop]

/-- If both continuations meet one mirror, that mirror extends strictly
above and below the horizontal tip. -/
theorem same_receiver_straddles_horizontal_tip {n : ℕ} {ms : Fin n → Mirror}
    {before middle after : Fin n} {H : ℝ} {e : Point}
    (flat : base (ms middle) H) (paired : PairedTipContinuations ms before middle after after e) :
    min (ms after).startPoint.2 (ms after).endPoint.2<H ∧
      H<max (ms after).startPoint.2 (ms after).endPoint.2 := by
  obtain ⟨_,_,b,bOn,c,cOn,heights⟩ := paired_horizontal_tip_heights flat paired
  have bBounds := closed_point_height_bounds (reflecting_closed bOn)
  have cBounds := closed_point_height_bounds (reflecting_closed cOn)
  rcases heights with ⟨_,bLow,cHigh⟩ | ⟨_,bHigh,cLow⟩
  · exact ⟨bBounds.1.trans_lt bLow,cHigh.trans_le cBounds.2⟩
  · exact ⟨cBounds.1.trans_lt cLow,bHigh.trans_le bBounds.2⟩

/-- Escape follows if every surviving tip transition fails one of
the existing tests or lacks a straight-through continuation. -/
theorem escape_of_excluding_paired_tip_candidates {ms : Fin 4 → Mirror}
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
        ¬PairedTipContinuations ms before i after pass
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
    fails | ⟨depth,cutoff⟩ | impossible
  · obtain ⟨_,_,_,exactTip⟩ := visits 0
    obtain ⟨pass,paired⟩ := first_tip_has_paired_continuations apart outside generic trapped exactTip
    obtain ⟨differentBefore,differentMiddle⟩ := passed_tip_hits_different_mirror paired
    have tilted (atNear : i=2) :
        ((before=0 ∨ before=1) ∧ (after=0 ∨ after=1)) ∨ (pass=0 ∨ pass=1) := by
      subst i
      exact paired_near_tip_uses_tilt_below geo paired
    have straddles (atNear : i=2) (same : pass=after) :
        min (ms after).startPoint.2 (ms after).endPoint.2<H ∧
          H<max (ms after).startPoint.2 (ms after).endPoint.2 := by
      subst i
      subst pass
      exact same_receiver_straddles_horizontal_tip geo.near paired
    exact fails pass differentBefore differentMiddle tilted straddles paired
  · obtain ⟨u,left,right,exactTip⟩ := visits depth
    exact cutoff u left right exactTip
  · exact impossible visible

#print axioms first_tip_has_paired_unbounded_tails
#print axioms first_tip_has_paired_tails
#print axioms first_tip_has_paired_continuations
#print axioms paired_horizontal_tip_heights
#print axioms passed_tip_hits_different_mirror
#print axioms paired_near_tip_uses_tilt_below
#print axioms same_receiver_straddles_horizontal_tip
#print axioms escape_of_excluding_paired_tip_candidates

end OMA.S_mo_286155.ObtusePairedTipContinuations
