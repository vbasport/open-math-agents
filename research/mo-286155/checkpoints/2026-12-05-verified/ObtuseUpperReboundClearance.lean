import ObtuseThreeBounceCapOverlap

namespace OMA.S_mo_286155.ObtuseUpperReboundClearance

open TrapezoidBase ObtuseWedgePhase ObtuseDirectTipAim ObtuseDirectTipEscape
open MirrorEndpointEvents MirrorTipConventions MirrorInteriorLeg AdaptiveApex
open ObtuseDescendingRightShadow ObtuseNearLeftGapFan ObtuseLeftNearLeftEscape
open ObtuseClosedTiltBridge ObtuseThreeBounceCapBudget ObtuseNearLeftHeightSpread
open MirrorClearPath MirrorEndpointPerturbation ObtuseRightTipAngleIntervals

/-- Signed horizontal clearance above a fixed coordinate at a specified
height, scaled by the downward component of the direction. -/
noncomputable def capReturnMargin (A : Point) (H x : ℝ) (v : Point) : ℝ :=
  (A.1-x)*(-v.2)+(A.2-H)*v.1

def LeftDescentMiss (m : Mirror) (p K : ℝ) (A v : Point) : Prop :=
  K≤min m.startPoint.2 m.endPoint.2 ∨
    descendingCutMargin A p (min m.startPoint.2 m.endPoint.2) v<0 ∨
    0<descendingCutMargin A p (max m.startPoint.2 m.endPoint.2) v

def RightDescentMiss (m : Mirror) (q K : ℝ) (A v : Point) : Prop :=
  K≤min m.startPoint.2 m.endPoint.2 ∨
    0<descendingCutMargin A q (min m.startPoint.2 m.endPoint.2) v ∨
    descendingCutMargin A q (max m.startPoint.2 m.endPoint.2) v<0

def NearDescentMiss (m : Mirror) (H : ℝ) (A v : Point) : Prop :=
  capReturnMargin A H (min m.startPoint.1 m.endPoint.1) v<0 ∨
    0<capReturnMargin A H (max m.startPoint.1 m.endPoint.1) v

/-- The exact descending-segment test with the ray starting to the
right of the supporting line. -/
theorem descending_misses_left_iff {m : Mirror} {p : ℝ} {o v : Point}
    (line : side m p 0) (start : 0<sideValue p o) (down : v.2<0) :
    (∀ t, ¬ClosedContact ⟨o,v⟩ m t) ↔ LeftDescentMiss m p o.2 o v := by
  let F := ObtuseCornerReduction.flip
  let O : Point := (-o.1,o.2)
  let V : Point := (-v.1,v.2)
  have ray : F.ray ⟨o,v⟩=⟨O,V⟩ := by
    unfold MirrorFrame.Frame.ray
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector]
  have horizon (h : ℝ) : descendingCutMargin O (-p) h V=
      -descendingCutMargin o p h v := by
    dsimp [O,V,descendingCutMargin]
    ring
  have side : sideValue (-p) O<0 := by
    dsimp [O,sideValue] at *
    linarith only [start]
  have test := descending_misses_iff (ObtuseCornerReduction.flip_line line)
    (show min (F.mirror m).startPoint.2 (F.mirror m).endPoint.2=
      min m.startPoint.2 m.endPoint.2 by
      change min (F.point m.startPoint).2 (F.point m.endPoint).2=_
      rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point])
    (show max (F.mirror m).startPoint.2 (F.mirror m).endPoint.2=
      max m.startPoint.2 m.endPoint.2 by
      change max (F.point m.startPoint).2 (F.point m.endPoint).2=_
      rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_point])
    side (show V.2<0 from down)
  rw [horizon,horizon] at test
  simp only [neg_pos,neg_lt_zero] at test
  have same (t : ℝ) := MirrorEndpointFrame.map_closed_contact F m (⟨o,v⟩ : Ray) t
  have mapped : (∀ t, ¬ClosedContact ⟨O,V⟩ (F.mirror m) t) ↔
      ∀ t, ¬ClosedContact ⟨o,v⟩ m t := by
    rw [←ray]
    exact ⟨fun h t c => h t ((same t).mpr c),fun h t c => h t ((same t).mp c)⟩
  exact mapped.symm.trans (by simpa only [LeftDescentMiss,O] using test)

private theorem near_miss_from_upper_iff {m : Mirror} {H K d : ℝ} {r : Ray} {A : Point}
    (flat : base m H) (levels : H<K) (height : r.origin.2=K)
    (down : r.direction.2<0) (position : r.origin=advance A r.direction d) :
    (∀ t, ¬ClosedContact r m t) ↔ NearDescentMiss m H A r.direction := by
  have speed : 0< -r.direction.2 := neg_pos.mpr down
  have time : 0<horizontalTime H r := by
    unfold horizontalTime
    rw [height]
    exact div_pos_of_neg_of_neg (sub_neg.mpr levels) down
  have margin (x : ℝ) : capReturnMargin A H x r.direction=
      (xAtHeight r H-x)*(-r.direction.2) := by
    have tScale : horizontalTime H r*r.direction.2=H-r.origin.2 :=
      div_mul_cancel₀ _ down.ne
    have horizontal : r.origin.1=A.1+d*r.direction.1 := congrArg Prod.fst position
    have vertical : r.origin.2=A.2+d*r.direction.2 := congrArg Prod.snd position
    change (A.1-x)*(-r.direction.2)+(A.2-H)*r.direction.1=
      (r.origin.1+horizontalTime H r*r.direction.1-x)*(-r.direction.2)
    rw [horizontal]
    have clock := congrArg (fun v : ℝ => v*r.direction.1) tScale
    have increment := congrArg (fun v : ℝ => v*r.direction.1) vertical
    nlinarith only [clock,increment]
  rw [←horizontal_miss_iff flat]
  unfold HorizontalMiss NearDescentMiss
  rw [margin,margin]
  have negative (x : ℝ) : (xAtHeight r H-x)*(-r.direction.2)<0 ↔ xAtHeight r H<x := by
    constructor
    · intro h
      by_contra! wrong
      exact (mul_nonneg (sub_nonneg.mpr wrong) speed.le).not_gt h
    · intro h
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h) speed
  simp only [down.ne,false_or,time.not_ge,negative,mul_pos_iff_of_pos_right speed,sub_pos]

/-- The remaining ray is clear exactly when it misses both tilted
spans and the lower horizontal mirror. The tests can all be taken
at a virtual source on its line. -/
theorem descending_from_upper_clear_iff {ms : Fin 4 → Mirror} {p q H K d : ℝ}
    {r : Ray} {A : Point} (geo : Layout ms p q H K)
    (height : r.origin.2=K) (left : 0<sideValue p r.origin)
    (right : sideValue q r.origin<0) (down : r.direction.2<0)
    (position : r.origin=advance A r.direction d) :
    (∀ i t, ¬ClosedContact r (ms i) t) ↔
      LeftDescentMiss (ms 0) p K A r.direction ∧
      RightDescentMiss (ms 1) q K A r.direction ∧
      NearDescentMiss (ms 2) H A r.direction := by
  have atSource (k h : ℝ) : descendingCutMargin r.origin k h r.direction=
      descendingCutMargin A k h r.direction := by
    calc
      _ = descendingCutMargin (advance A r.direction d) k h r.direction :=
        congrArg (fun origin => descendingCutMargin origin k h r.direction) position
      _ = _ := descending_cut_margin_advance A r.direction k h d
  have leftIff : (∀ t, ¬ClosedContact r (ms 0) t) ↔ LeftDescentMiss (ms 0) p K A r.direction := by
    have check : (∀ t, ¬ClosedContact r (ms 0) t) ↔
        LeftDescentMiss (ms 0) p r.origin.2 r.origin r.direction := by
      cases r
      exact descending_misses_left_iff geo.left left down
    simpa only [LeftDescentMiss,height,atSource] using check
  have rightIff : (∀ t, ¬ClosedContact r (ms 1) t) ↔ RightDescentMiss (ms 1) q K A r.direction := by
    have check : (∀ t, ¬ClosedContact r (ms 1) t) ↔
        RightDescentMiss (ms 1) q r.origin.2 r.origin r.direction := by
      cases r
      exact descending_misses_iff geo.right rfl rfl right down
    simpa only [RightDescentMiss,height,atSource] using check
  have nearIff := near_miss_from_upper_iff geo.near geo.heights height down position
  constructor
  · intro clear
    exact ⟨leftIff.mp (clear 0),rightIff.mp (clear 1),nearIff.mp (clear 2)⟩
  · rintro ⟨leftMiss,rightMiss,nearMiss⟩ i t hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact leftIff.mpr leftMiss t hit
    · exact rightIff.mpr rightMiss t hit
    · exact nearIff.mpr nearMiss t hit
    · have level := level_at_closed_point geo.far hit.2.1
      change r.origin.2+t*r.direction.2=K at level
      linarith only [level,height,mul_neg_of_pos_of_neg hit.1 down]

/-- The upper reflection mirrors the virtual source in its horizontal
support and keeps the horizontal component of the velocity. -/
theorem upper_reflection_virtual_line {m : Mirror} {K d t : ℝ} {r : Ray} {A : Point}
    (flat : base m K) (position : r.origin=advance A r.direction d)
    (hits : ClosedContact r m t) :
    let b := afterHit r m t
    b.origin.2=K ∧ b.direction=(r.direction.1,-r.direction.2) ∧
      b.origin=advance (A.1,2*K-A.2) b.direction (d+t) := by
  let b := afterHit r m t
  have height : b.origin.2=K := level_at_closed_point flat hits.2.1
  have bDirection : b.direction=(r.direction.1,-r.direction.2) :=
    reflected_base flat _ _
  refine ⟨height,bDirection,?_⟩
  have origin : b.origin=advance A r.direction (d+t) := by
    change advance r.origin r.direction t=_
    conv_lhs => rw [position]
    apply Prod.ext <;> dsimp [advance] <;> ring
  apply Prod.ext
  · rw [origin,bDirection]
    rfl
  · rw [height,bDirection]
    have level := congrArg Prod.snd origin
    rw [height] at level
    dsimp [advance] at level ⊢
    linarith only [level]

/-- An upper bounce from inside the wedge has an exact terminal
clearance criterion in the reflected virtual coordinates. -/
theorem upper_bounce_terminal_clear_iff {ms : Fin 4 → Mirror} {p q H K d t : ℝ}
    {r : Ray} {A : Point} (geo : Layout ms p q H K) (ordered : p<q)
    (inside : MovesInsideWedge p q r)
    (line : r.origin=advance A r.direction d)
    (hit : ClosedContact r (ms 3) t) :
    let B : Point := (A.1,2*K-A.2)
    let w : Point := (r.direction.1,-r.direction.2)
    let b := afterHit r (ms 3) t
    (∀ i s, ¬ClosedContact b (ms i) s) ↔
      LeftDescentMiss (ms 0) p K B w ∧ RightDescentMiss (ms 1) q K B w ∧
        NearDescentMiss (ms 2) H B w := by
  obtain ⟨left,right,leaveLeft,leaveRight⟩ := inside
  let b := afterHit r (ms 3) t
  obtain ⟨height,direction,position⟩ := upper_reflection_virtual_line geo.far line hit
  have bLeft : 0<sideValue p b.origin := by
    change 0<sideValue p (advance r.origin r.direction t)
    rw [sideValue_advance]
    exact add_pos_of_nonneg_of_pos left (mul_pos hit.1 leaveLeft)
  have bRight : sideValue q b.origin<0 := by
    change sideValue q (advance r.origin r.direction t)<0
    rw [sideValue_advance]
    exact add_neg_of_nonpos_of_neg right (mul_neg_of_pos_of_neg hit.1 leaveRight)
  have bDown : b.direction.2<0 := by
    rw [direction]
    exact neg_neg_of_pos (moves_inside_wedge_rises ordered ⟨left,right,leaveLeft,leaveRight⟩)
  have clearance := descending_from_upper_clear_iff geo height bLeft bRight bDown position
  rwa [direction] at clearance

private noncomputable def widerFar : Mirror :=
  ⟨(57/10,4),(69/10,4),by intro eq; have x := congrArg Prod.fst eq; norm_num at x⟩

noncomputable def upperReboundScene (i : Fin 4) : Mirror :=
  if i=3 then widerFar else capBudgetScene i

private theorem example_left : upperReboundScene 0=capBudgetScene 0 := rfl
private theorem example_right : upperReboundScene 1=capBudgetScene 1 := rfl
private theorem example_near : upperReboundScene 2=capBudgetScene 2 := rfl
private theorem example_far : upperReboundScene 3=widerFar := rfl
private theorem left_start : (upperReboundScene 0).startPoint=(1/2,-1) := rfl
private theorem left_end : (upperReboundScene 0).endPoint=(-5/4,5/2) := rfl
private theorem right_start : (upperReboundScene 1).startPoint=(12/5,4/5) := rfl
private theorem right_end : (upperReboundScene 1).endPoint=(21/5,7/5) := rfl
private theorem near_start : (upperReboundScene 2).startPoint=(-17/20,2) := rfl
private theorem near_end : (upperReboundScene 2).endPoint=(-13/20,2) := rfl

private theorem example_layout : Layout upperReboundScene (-(1/2)) 3 2 4 := by
  constructor <;> norm_num [side,base,left_start,left_end,right_start,right_end,
    near_start,near_end,example_far,widerFar]

theorem upper_rebound_scene_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (upperReboundScene i).closedSegment (upperReboundScene j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro z a b
  obtain ⟨s,sLo,sHi,atA⟩ := a
  obtain ⟨t,tLo,tHi,atB⟩ := b
  have X := congrArg Prod.fst (atA.symm.trans atB)
  have Y := congrArg Prod.snd (atA.symm.trans atB)
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact different rfl
  all_goals
    norm_num [advance,Mirror.tangent,left_start,left_end,right_start,right_end,
      near_start,near_end,example_far,widerFar] at X Y <;>
    linarith only [sLo,sHi,tLo,tHi,X,Y]

private theorem append_closed_first_interior {n : ℕ} {ms : Fin n → Mirror}
    {start r : Ray} {word : List (Fin n)} {i : Fin n} {t : ℝ}
    (path : ClearPrefix ms start word r) (first : ClosedFirst ms r i t)
    (notStart : (advance r.origin r.direction t)≠(ms i).startPoint)
    (notEnd : (advance r.origin r.direction t)≠(ms i).endPoint) :
    ClearPrefix ms start (word++[i]) (afterHit r (ms i) t) := by
  have inside : advance r.origin r.direction t∈(ms i).reflectingSegment := by
    obtain ⟨s,low,high,eq⟩ := first.1.2.1
    refine ⟨s,lt_of_le_of_ne low ?_,lt_of_le_of_ne high ?_,eq⟩
    · intro edge
      rw [←edge] at eq
      exact notStart (by simpa [advance] using eq)
    · intro edge
      rw [edge] at eq
      apply notEnd
      rw [eq]
      apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring
  refine .next path
    ⟨⟨first.1.1,inside,sub_ne_zero.mp first.1.2.2⟩,
      fun j s earlier occurs => first.2 j s earlier (closed_contact_of_hit occurs)⟩ ?_
  intro j s forward earlier across member
  exact first.2 j s earlier ⟨forward,member,sub_ne_zero.mpr across⟩

/-- A concrete ray hits the lower horizontal, left tilt, right tilt,
and upper horizontal segments in order, then clears the layout. -/
theorem four_reflections_clear_prefix_example :
    ∃ z, ClearPrefix upperReboundScene ⟨(-(1/5),1),(-(11/20),1)⟩ [2,0,1,3] z ∧
      z.direction≠(0,0) ∧ ∀ i t, ¬ClosedContact z (upperReboundScene i) t := by
  let r : Ray := ⟨(-(1/5),1),(-(11/20),1)⟩
  let a := afterHit r (upperReboundScene 2) 1
  let b := afterHit a (upperReboundScene 0) (5/21)
  let c := afterHit b (upperReboundScene 1) (1850/483)
  let z := afterHit c (upperReboundScene 3) (229500/64883)
  have aEq : a=⟨(-(3/4),2),(-(11/20),-1)⟩ := by
    norm_num [a,r,afterHit,advance,reflected_base example_layout.near]
  have bEq : b=⟨(-(37/42),37/21),(113/100,-(4/25))⟩ := by
    norm_num [b,aEq,afterHit,advance,reflected,dot,Mirror.tangent,left_start,left_end]
  have cEq : c=⟨(555/161,185/161),(101/125,403/500)⟩ := by
    norm_num [c,bEq,afterHit,advance,reflected,dot,Mirror.tangent,right_start,right_end]
  have atNear : (-(1/5)+(2-1)*(-(11/20)),2)∈(upperReboundScene 2).closedSegment := by
    apply (ObtuseCornerReduction.horizontal_closed example_layout.near _).mpr
    norm_num [near_start,near_end,min_def,max_def]
  have nearFirst : ClosedFirst upperReboundScene r 2 1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      ObtuseNearLowerGapFan.first_near_of_inside_landing example_layout
        (by norm_num : (1:ℝ)<2) (by norm_num : (-(1/2):ℝ)*1< -(1/5))
        (by norm_num : (-(1/5):ℝ)<3*1)
        (by norm_num : (-(1/2):ℝ)*2< -(1/5)+(2-1)*(-(11/20)))
        (by norm_num : -(1/5)+(2-1)*(-(11/20))<(3:ℝ)*2) atNear
  have actualLeft : ClosedContact a (upperReboundScene 0) (5/21) := by
    rw [aEq]
    refine ⟨by norm_num,?_,transverse_to_tilt example_layout.left ?_⟩
    · have member := tilted_closed (Z := 37/21) example_layout.left
        (by norm_num [left_start,left_end,min_def]) (by norm_num [left_start,left_end,max_def])
      convert member using 1
      norm_num [advance]
    · norm_num [sideValue]
  have leftFirst : ClosedFirst upperReboundScene a 0 (5/21) := by
    obtain ⟨_,_,_,s,second⟩ := budget_route (-(11/20)) (by norm_num)
    have state : (⟨(-(1/5)+(2-1)*(-(11/20)),2),(-(11/20),-1)⟩ : Ray)=a := by
      norm_num [aEq]
    rw [state] at second
    have clock : s=5/21 := closed_contact_time_unique second.1 (example_left ▸ actualLeft)
    rw [clock] at second
    refine ⟨actualLeft,?_⟩
    intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact second.2 0 t earlier (example_left ▸ hit)
    · exact second.2 1 t earlier (example_right ▸ hit)
    · exact second.2 2 t earlier (example_near ▸ hit)
    · have level := level_at_closed_point example_layout.far hit.2.1
      norm_num [aEq,advance] at level
      linarith only [level,hit.1]
  have actualRight : ClosedContact b (upperReboundScene 1) (1850/483) := by
    rw [bEq]
    refine ⟨by norm_num,?_,transverse_to_tilt example_layout.right ?_⟩
    · have member := tilted_closed (Z := 185/161) example_layout.right
        (by norm_num [right_start,right_end,min_def]) (by norm_num [right_start,right_end,max_def])
      convert member using 1
      norm_num [advance]
    · norm_num [sideValue]
  have rightFirst : ClosedFirst upperReboundScene b 1 (1850/483) := by
    refine ⟨actualRight,?_⟩
    intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point example_layout.left hit.2.1
      rw [sideValue_advance,bEq] at on
      norm_num [sideValue] at on
      linarith only [on,hit.1]
    · exact earlier.ne (closed_contact_time_unique hit actualRight)
    · have level := level_at_closed_point example_layout.near hit.2.1
      norm_num [bEq,advance] at level
      linarith only [level,hit.1]
    · have level := level_at_closed_point example_layout.far hit.2.1
      norm_num [bEq,advance] at level
      linarith only [level,hit.1]
  have inside : MovesInsideWedge (-(1/2)) 3 c := by
    rw [cEq]
    norm_num [MovesInsideWedge,sideValue]
  have missedNear : ∀ t, ¬ClosedContact c (upperReboundScene 2) t := by
    apply (horizontal_miss_iff example_layout.near).mp
    right
    right
    right
    rw [cEq]
    norm_num [xAtHeight,horizontalTime,near_start,near_end,max_def]
  have fourthContact : ClosedContact c (upperReboundScene 3) (229500/64883) := by
    apply (horizontal_contact_exact example_layout.far).mpr
    rw [cEq]
    norm_num [xAtHeight,horizontalTime,example_far,widerFar,max_def,min_def]
  have farFirst : ClosedFirst upperReboundScene c 3 (229500/64883) := by
    obtain ⟨clearLeft,clearRight⟩ := moves_inside_wedge_clears_tilts example_layout.left example_layout.right inside
    refine ⟨fourthContact,?_⟩
    intro i t earlier hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact clearLeft t hit
    · exact clearRight t hit
    · exact missedNear t hit
    · exact earlier.ne (closed_contact_time_unique hit fourthContact)
  let A : Point := (-(81/125),-(367/125))
  have chart : c.origin=advance A c.direction (1+5/21+1850/483) := by
    rw [cEq]
    norm_num [A,advance]
  have remainder := upper_bounce_terminal_clear_iff example_layout (by norm_num) inside chart fourthContact
  have finalClear : ∀ i t, ¬ClosedContact z (upperReboundScene i) t := by
    apply remainder.mpr
    rw [cEq]
    norm_num [A,LeftDescentMiss,RightDescentMiss,NearDescentMiss,descendingCutMargin,capReturnMargin,
      left_start,left_end,right_start,right_end,near_start,near_end,min_def,max_def]
  have moving : z.direction≠(0,0) := by
    intro stopped
    have turned := upper_reflection_virtual_line example_layout.far chart fourthContact
    have down := congrArg Prod.snd turned.2.1
    change z.direction.2= -c.direction.2 at down
    rw [stopped,cEq] at down
    norm_num at down
  have nearPath : ClearPrefix upperReboundScene r [2] a :=
    append_closed_first_interior (r := r) .nil nearFirst
      (by norm_num [r,advance,near_start]) (by norm_num [r,advance,near_end])
  have leftPath : ClearPrefix upperReboundScene r [2,0] b :=
    append_closed_first_interior (r := a) nearPath leftFirst
      (by norm_num [aEq,advance,left_start]) (by norm_num [aEq,advance,left_end])
  have rightPath : ClearPrefix upperReboundScene r [2,0,1] c :=
    append_closed_first_interior (r := b) leftPath rightFirst
      (by norm_num [bEq,advance,right_start]) (by norm_num [bEq,advance,right_end])
  have farPath : ClearPrefix upperReboundScene r [2,0,1,3] z :=
    append_closed_first_interior (r := c) rightPath farFirst
      (by norm_num [cEq,advance,example_far,widerFar])
      (by norm_num [cEq,advance,example_far,widerFar])
  exact ⟨z,farPath,moving,finalClear⟩

/-- The four-bounce path has a neighborhood of launches sharing
the same word and escaping under both tip conventions. -/
theorem four_reflections_escape_interval_example :
    HoldsNear 1 (fun u => ∃ z,
      ClearPrefix upperReboundScene ⟨(-(1/5),1),(-(11/20),u)⟩ [2,0,1,3] z ∧
        (∀ i t, ¬ClosedContact z (upperReboundScene i) t) ∧
        EscapesWithReflectingTips upperReboundScene ⟨(-(1/5),1),(-(11/20),u)⟩ ∧
        Escapes upperReboundScene ⟨(-(1/5),1),(-(11/20),u)⟩) := by
  obtain ⟨_,path,_,clear⟩ := four_reflections_clear_prefix_example
  have outside (i : Fin 4) : ((-(1/5):ℝ),1)∉(upperReboundScene i).closedSegment := by
    intro on
    rcases index_values i with rfl | rfl | rfl | rfl
    · have left := side_at_closed_point example_layout.left on
      norm_num [sideValue] at left
    · have right := side_at_closed_point example_layout.right on
      norm_num [sideValue] at right
    · have near := level_at_closed_point example_layout.near on
      norm_num at near
    · have far := level_at_closed_point example_layout.far on
      norm_num at far
  exact MirrorEscapeStability.both_escape_near_clear_path (by norm_num) outside
    upper_rebound_scene_disjoint path clear

/-- The wider upper mirror covers the full third-reflection slope
range of the preceding example. Escape here occurs on the descent. -/
theorem wide_upper_covers_projected_fan :
    Set.Icc (38/41:ℝ) (107/99) ⊆
      horizontalSlopeSpan (-(81/125),-(367/125)) (upperReboundScene 3) 4 := by
  intro u band
  have lo := band.1
  have hi := band.2
  change
    (min (upperReboundScene 3).startPoint.1 (upperReboundScene 3).endPoint.1-(-(81/125)))/
        (4-(-(367/125)))≤u ∧
      u≤(max (upperReboundScene 3).startPoint.1 (upperReboundScene 3).endPoint.1-(-(81/125)))/
        (4-(-(367/125)))
  norm_num [example_far,widerFar,min_def,max_def]
  constructor <;> linarith only [lo,hi]

/-- For a fixed unfolded source, every clearance test varies
affinely with the launch parameter through a verified word. -/
theorem return_margins_affine (A : Point) (f : AffineDirection) (p L H x u : ℝ) :
    descendingCutMargin A p L (f.eval u)=
      descendingCutMargin A p L f.offset+descendingCutMargin A p L f.rate*u ∧
    capReturnMargin A H x (f.eval u)=
      capReturnMargin A H x f.offset+capReturnMargin A H x f.rate*u := by
  constructor <;> dsimp [descendingCutMargin,capReturnMargin,AffineDirection.eval] <;> ring

#print axioms descending_misses_left_iff
#print axioms descending_from_upper_clear_iff
#print axioms upper_reflection_virtual_line
#print axioms upper_bounce_terminal_clear_iff
#print axioms upper_rebound_scene_disjoint
#print axioms four_reflections_clear_prefix_example
#print axioms four_reflections_escape_interval_example
#print axioms wide_upper_covers_projected_fan
#print axioms return_margins_affine

end OMA.S_mo_286155.ObtuseUpperReboundClearance
