import ObtuseRotatingRepeatBound
import ObtuseMirrorPriority

namespace OMA.S_mo_286155.ObtuseTerminalCopyPacking

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open ObtuseReflectingEndpointNeighborhood ObtuseRotatingRepeatBound

/-- Coordinate distance in the unfolded plane. -/
noncomputable def separation (a b : Point) : ℝ :=
  |a.1-b.1|+|a.2-b.2|

private theorem separation_triangle (a b c : Point) :
    separation a c≤separation a b+separation c b := by
  have x := abs_add_le (a.1-b.1) (b.1-c.1)
  have y := abs_add_le (a.2-b.2) (b.2-c.2)
  rw [sub_add_sub_cancel,abs_sub_comm b.1 c.1] at x
  rw [sub_add_sub_cancel,abs_sub_comm b.2 c.2] at y
  unfold separation
  linarith only [x,y]

private theorem closed_time_from_source {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {a z : Ray} {δ : ℝ}
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (path : ClosedFollows ms word a z) (nonempty : word≠[]) :
    ∃ t, 0≤t ∧ ((word.length:ℝ)-1)*δ≤2*(t*length₁ a.direction) ∧
      wordPoint (word.map ms) z.origin=advance a.origin a.direction t := by
  cases path with
  | nil a => exact (nonempty rfl).elim
  | @hit i s rest a z first tail =>
    obtain ⟨t,tPos,lower,position⟩ := unfolded_distance_grows gap tail
      (ObtuseReturnPressure.conserve_motion (ms i) a.direction) ⟨i,first.1.2.1⟩
    have speed : 0≤length₁ a.direction := add_nonneg (abs_nonneg _) (abs_nonneg _)
    refine ⟨s+t,add_nonneg first.1.1.le tPos,?_,?_⟩
    · have gain := mul_nonneg first.1.1.le speed
      simp only [List.length_cons,Nat.cast_succ,add_sub_cancel_right]
      linarith only [lower,gain]
    · rw [List.map_cons,wordPoint,position,ObtuseTwoGlue.image_advance]
      change advance (ObtuseTwoGlue.image (ms i) (advance a.origin a.direction s))
        (reflected (ms i) (reflected (ms i) a.direction)) t=_
      rw [mirror_involution,ObtuseTwoGlue.image_fixes_closed (ms i) _ first.1.2.1]
      apply Prod.ext <;> dsimp [advance] <;> ring

/-- Two long physical traces can be compared even when their mirror
words differ. If their final unfolded points are close, their
launch slopes must be close. Both traces use reflecting tips. -/
theorem slopes_close_of_unfolded_endpoints_close {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {u v M δ : ℝ} {w q : List (Fin n)} {a b : Ray}
    (cap : 0≤M) (uBound : |u|≤M) (vBound : |v|≤M)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (nonempty : w≠[]) (first : ClosedFollows ms w ⟨o,(1,u)⟩ a)
    (second : ClosedFollows ms q ⟨o,(1,v)⟩ b) :
    ((w.length:ℝ)-1)*δ*|u-v|≤
      2*(1+M)^2*separation (wordPoint (w.map ms) a.origin) (wordPoint (q.map ms) b.origin) := by
  obtain ⟨t,tPos,lower,A⟩ := closed_time_from_source gap first nonempty
  obtain ⟨_,s,_,_,B⟩ := closed_unfolded second
  rw [A,B]
  let dx := (advance o (1,u) t).1-(advance o (1,v) s).1
  let dy := (advance o (1,u) t).2-(advance o (1,v) s).2
  have formula : t*(u-v)=dy-v*dx := by dsimp [dx,dy,advance]; ring
  have slopeTravel : t*|u-v|≤(1+M)*(|dx|+|dy|) := by
    rw [←abs_of_nonneg tPos,←abs_mul,formula]
    calc
      _ ≤ |dy|+|v*dx| := abs_sub _ _
      _ ≤ |dy|+M*|dx| := by
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right vBound (abs_nonneg dx))
      _ ≤ |dy|+M*|dx|+(M*|dy|+|dx|) :=
        le_add_of_nonneg_right (add_nonneg (mul_nonneg cap (abs_nonneg dy)) (abs_nonneg dx))
      _ = _ := by ring
  have speed : length₁ (1,u)≤1+M := by
    dsimp [length₁]
    simpa only [abs_one,add_le_add_iff_left] using uBound
  have firstLower : ((w.length:ℝ)-1)*δ≤2*(t*(1+M)) := by
    have travel := mul_le_mul_of_nonneg_left speed tPos
    linarith only [lower,travel]
  have scaled := mul_le_mul_of_nonneg_right firstLower (abs_nonneg (u-v))
  have final := mul_le_mul_of_nonneg_left slopeTravel (by linarith only [cap] : 0≤2*(1+M))
  change ((w.length:ℝ)-1)*δ*|u-v|≤2*(1+M)^2*(|dx|+|dy|)
  nlinarith only [scaled,final]

/-- The unfolded final point belongs to the final mirror copy
of its word, including if it is on a tip. -/
theorem final_point_on_unfolded_copy {n : ℕ} {ms : Fin n → Mirror} {o : Point} {u : ℝ}
    {w : List (Fin n)} {a : Ray} {i : Fin n}
    (last : some i=w.getLast?) (path : ClosedFollows ms w ⟨o,(1,u)⟩ a) :
    wordPoint (w.map ms) a.origin∈(MirrorSlopePaths.copy ms w i).closedSegment := by
  obtain ⟨T,state⟩ := exists_closed_checkpoint path
  have point := congrArg Ray.origin state.ray_eq
  change (MirrorSlopeSigns.frame (w.map ms)).point a.origin=advance o (1,u) T at point
  rw [MirrorSlopeSigns.frame_point] at point
  rw [point]
  exact (state.previous_hit i last).2.1

/-- A short list of small regions covering the terminal unfolded
points cannot account for a full launch interval of trapped rays.
The cover can group points reached along different mirror words. -/
theorem escape_from_small_terminal_cover {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    {lo hi M δ R : ℝ} (width : lo<hi) (cap : 0≤M)
    (slopeBound : ∀ u, lo<u → u<hi → |u|≤M)
    (gapPositive : 0<δ)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (depth : ℕ) (deep : 1≤depth) (sites : List Point)
    (small : 4*(1+M)^2*R<((depth:ℝ)-1)*δ*((hi-lo)/(2*((sites.length:ℝ)+1))))
    (cover : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩ →
      ∃ (w : List (Fin n)) (a : Ray) (c : Point), depth≤w.length ∧
        ClosedFollows ms w ⟨o,(1,u)⟩ a ∧ c∈sites ∧ separation (wordPoint (w.map ms) a.origin) c≤R) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ ∧ Escapes ms ⟨o,(1,u)⟩ := by
  classical
  by_contra missing
  let count := sites.length+1
  let stride := (hi-lo)/(2*(count:ℝ))
  have denominator : 0<2*(count:ℝ) := by simp only [count,Nat.cast_succ]; positivity
  have stridePos : 0<stride := div_pos (sub_pos.mpr width) denominator
  have full : stride*(2*(count:ℝ))=hi-lo := div_mul_cancel₀ _ denominator.ne'
  let start (i : Fin count) := lo+2*(i.val:ℝ)*stride
  let finish (i : Fin count) := lo+(2*(i.val:ℝ)+1)*stride
  have slots (i : Fin count) : lo≤start i ∧ start i<finish i ∧ finish i≤hi := by
    have iNonneg : 0≤(i.val:ℝ) := Nat.cast_nonneg i.val
    have iUpper : (i.val:ℝ)+1≤count := by exact_mod_cast i.isLt
    have endBelow := mul_le_mul_of_nonneg_right (show 2*(i.val:ℝ)+1≤2*(count:ℝ) by linarith) stridePos.le
    dsimp [start,finish]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) iNonneg) stridePos.le),?_,?_⟩
    · linarith only [stridePos]
    · nlinarith only [endBelow,full]
  have available (i : Fin count) : ∃ u, start i<u ∧ u<finish i ∧ ∀ k, u∉endpointSlopes ms o k :=
    MirrorWordAvoidance.avoid_finite_lists (endpointSlopes ms o) _ _ (slots i).2.1
  choose launch insideLow insideHigh regular using available
  have lower (i : Fin count) : lo<launch i := (slots i).1.trans_lt (insideLow i)
  have upper (i : Fin count) : launch i<hi := (insideHigh i).trans_le (slots i).2.2
  have trapped (i : Fin count) : ¬EscapesWithReflectingTips ms ⟨o,(1,launch i)⟩ := by
    intro escape
    have agree := escapes_agree (h := (1:ℝ)) one_ne_zero (regular i)
    rw [one_mul] at agree
    exact missing ⟨launch i,lower i,upper i,escape,agree.mp escape⟩
  have copies (i : Fin count) := cover (launch i) (lower i) (upper i) (trapped i)
  choose word ray site lengths paths members close using copies
  have forward (i j : Fin count) (order : i.val<j.val) : stride≤launch j-launch i := by
    have valOrder : (i.val:ℝ)+1≤j.val := by exact_mod_cast order
    have apart := mul_le_mul_of_nonneg_right (show 2*(i.val:ℝ)+2≤2*(j.val:ℝ) by linarith)
      stridePos.le
    have lx := insideHigh i
    have ly := insideLow j
    dsimp only [start,finish] at lx ly
    linarith only [lx,ly,apart]
  have spaced {i j : Fin count} (different : i≠j) : stride≤|launch i-launch j| := by
    rcases lt_or_gt_of_ne (fun equal => different (Fin.ext equal)) with order | order
    · exact (forward i j order).trans (abs_sub_comm (launch j) (launch i) ▸ le_abs_self _)
    · exact (forward j i order).trans (le_abs_self _)
  have injective : Function.Injective site := by
    intro i j same
    by_contra different
    have nonempty : word i≠[] := by
      intro nil
      have size := lengths i
      rw [nil,List.length_nil] at size
      omega
    have closePoints := separation_triangle (wordPoint ((word i).map ms) (ray i).origin)
      (site i) (wordPoint ((word j).map ms) (ray j).origin)
    have boundJ := close j
    rw [←same] at boundJ
    have near : separation (wordPoint ((word i).map ms) (ray i).origin)
        (wordPoint ((word j).map ms) (ray j).origin)≤2*R := by
      linarith only [closePoints,close i,boundJ]
    have wide := slopes_close_of_unfolded_endpoints_close cap
      (slopeBound _ (lower i) (upper i)) (slopeBound _ (lower j) (upper j)) gap nonempty (paths i) (paths j)
    have depthCast : (depth:ℝ)≤(word i).length := by exact_mod_cast lengths i
    have one : (1:ℝ)≤depth := by exact_mod_cast deep
    have factor : 0≤((depth:ℝ)-1)*δ := mul_nonneg (sub_nonneg.mpr one) gapPositive.le
    have inOrder := mul_le_mul_of_nonneg_right (sub_le_sub_right depthCast 1) gapPositive.le
    have cost := (mul_le_mul_of_nonneg_left (spaced different) factor).trans
      (mul_le_mul_of_nonneg_right inOrder (abs_nonneg _))
    have good := mul_le_mul_of_nonneg_left near (by positivity : 0≤2*(1+M)^2)
    have margin : 4*(1+M)^2*R<((depth:ℝ)-1)*δ*stride := by
      simpa only [stride,count,Nat.cast_succ] using small
    nlinarith only [cost,wide,good,margin]
  let selected := (List.finRange count).map site
  have unique : selected.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange count).imp (fun different same => different (injective same)))
  have finiteBound := unique.length_le_of_subset (fun x member => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact members i)
  simp [selected,count] at finiteBound

/-- Sublinear growth in the number of bounded covering regions
along an unbounded sequence of depths forces an escape. The
centers may move with depth and may cover different mirror words. -/
theorem escape_of_sublinear_terminal_covers {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    {lo hi M δ R : ℝ} (width : lo<hi) (cap : 0≤M) (radius : 0≤R)
    (slopeBound : ∀ u, lo<u → u<hi → |u|≤M)
    (gapPositive : 0<δ)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (sublinear : ∀ ε>0, ∃ (depth : ℕ) (sites : List Point),
      1≤depth ∧ (sites.length:ℝ)+1≤ε*((depth:ℝ)-1) ∧
      ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩ →
        ∃ (w : List (Fin n)) (a : Ray) (c : Point), depth≤w.length ∧
          ClosedFollows ms w ⟨o,(1,u)⟩ a ∧ c∈sites ∧ separation (wordPoint (w.map ms) a.origin) c≤R) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ ∧ Escapes ms ⟨o,(1,u)⟩ := by
  let C := 4*(1+M)^2*R
  let ε := δ*(hi-lo)/(2*C+1)
  have Cnonnegative : 0≤C := by dsimp [C]; positivity
  have denominator : 0<2*C+1 := by linarith only [Cnonnegative]
  have εpos : 0<ε := div_pos (mul_pos gapPositive (sub_pos.mpr width)) denominator
  obtain ⟨depth,sites,deep,few,cover⟩ := sublinear ε εpos
  have countPos : 0<(sites.length:ℝ)+1 := by positivity
  have scale : ε*(2*C+1)=δ*(hi-lo) := div_mul_cancel₀ _ denominator.ne'
  have shrinks := mul_le_mul_of_nonneg_right few denominator.le
  have expanded := congrArg (fun s : ℝ => s*((depth:ℝ)-1)) scale
  have strict : (2*C)*((sites.length:ℝ)+1)<((depth:ℝ)-1)*δ*(hi-lo) := by
    nlinarith only [shrinks,expanded,countPos]
  have intervalDivide : C<((depth:ℝ)-1)*δ*((hi-lo)/(2*((sites.length:ℝ)+1))) := by
    rw [←mul_div_assoc]
    apply (lt_div_iff₀ (mul_pos (by norm_num) countPos)).mpr
    nlinarith only [strict]
  exact escape_from_small_terminal_cover ms o width cap slopeBound gapPositive gap depth deep sites intervalDivide cover

private theorem segment_within_endpoint_radius {m : Mirror} {p : Point} {R : ℝ}
    (extent : separation m.endPoint m.startPoint≤R) (inside : p∈m.closedSegment) :
    separation p m.startPoint≤R := by
  obtain ⟨θ,thetaNonnegative,thetaAtMostOne,rfl⟩ := inside
  have endpointLength : length₁ m.tangent=separation m.endPoint m.startPoint := rfl
  have atPoint : separation (advance m.startPoint m.tangent θ) m.startPoint=θ*length₁ m.tangent := by
    dsimp [separation,advance,length₁]
    rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_mul,abs_of_nonneg thetaNonnegative]
    ring
  rw [atPoint,endpointLength]
  exact (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) thetaAtMostOne).trans extent

/-- Counting terminal mirror copies is sufficient for the
sublinear-cover criterion. A copy may serve different itineraries
and its endpoint separation gives a covering radius. -/
theorem escape_of_sublinear_terminal_mirrors {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    {lo hi M δ R : ℝ} (width : lo<hi) (cap : 0≤M) (radius : 0≤R)
    (slopeBound : ∀ u, lo<u → u<hi → |u|≤M)
    (gapPositive : 0<δ)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (sublinear : ∀ ε>0, ∃ (depth : ℕ) (copies : List Mirror),
      1≤depth ∧ (copies.length:ℝ)+1≤ε*((depth:ℝ)-1) ∧
      (∀ m∈copies, separation m.endPoint m.startPoint≤R) ∧
      ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩ →
        ∃ (w : List (Fin n)) (a : Ray) (j : Fin n), depth≤w.length ∧
          ClosedFollows ms w ⟨o,(1,u)⟩ a ∧ some j=w.getLast? ∧ MirrorSlopePaths.copy ms w j∈copies) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ ∧ Escapes ms ⟨o,(1,u)⟩ := by
  apply escape_of_sublinear_terminal_covers ms o width cap radius slopeBound gapPositive gap
  intro ε positive
  obtain ⟨depth,copies,deep,few,extent,covers⟩ := sublinear ε positive
  refine ⟨depth,copies.map Mirror.startPoint,deep,by simpa only [List.length_map] using few,?_⟩
  intro u uLo uHi trapped
  obtain ⟨w,a,j,length,path,last,member⟩ := covers u uLo uHi trapped
  let m := MirrorSlopePaths.copy ms w j
  exact ⟨w,a,m.startPoint,length,path,List.mem_map.mpr ⟨m,member,rfl⟩,
    segment_within_endpoint_radius (extent m member) (final_point_on_unfolded_copy last path)⟩

#print axioms escape_of_sublinear_terminal_mirrors
#print axioms escape_of_sublinear_terminal_covers
#print axioms escape_from_small_terminal_cover
#print axioms slopes_close_of_unfolded_endpoints_close
#print axioms final_point_on_unfolded_copy

end OMA.S_mo_286155.ObtuseTerminalCopyPacking
