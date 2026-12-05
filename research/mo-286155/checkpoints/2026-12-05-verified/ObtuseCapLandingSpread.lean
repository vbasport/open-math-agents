import ObtuseReturnBranchDomain
import ObtuseRotatingRepeatBound
import ObtuseUpwardCapFrequency

namespace OMA.S_mo_286155.ObtuseCapLandingSpread

open MirrorEndpointEvents MirrorTipConventions MirrorWordUnfold
open ObtuseLowerGapMap ObtuseReflectingEndpointNeighborhood ObtuseRotatingRepeatBound

private theorem unfolded_time_after_source {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {a b : Ray} {δ : ℝ} (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (path : ClosedFollows ms word a b) (nonempty : word≠[]) :
    ∃ t, 0<t ∧ ((word.length:ℝ)-1)*δ≤2*t*length₁ a.direction ∧
      wordPoint (word.map ms) b.origin=advance a.origin a.direction t := by
  cases path with
  | nil => exact (nonempty rfl).elim
  | @hit i s rest a b first tail =>
    obtain ⟨t,tNonnegative,lower,position⟩ := unfolded_distance_grows gap tail
      (ObtuseReturnPressure.conserve_motion (ms i) a.direction) ⟨i,first.1.2.1⟩
    refine ⟨s+t,add_pos_of_pos_of_nonneg first.1.1 tNonnegative,?_,?_⟩
    · simp only [List.length_cons,Nat.cast_succ,add_sub_cancel_right]
      have speedNonnegative : 0≤length₁ a.direction := add_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith only [lower,mul_nonneg first.1.1.le speedNonnegative]
    · rw [List.map_cons,wordPoint,position,ObtuseTwoGlue.image_advance]
      change advance (ObtuseTwoGlue.image (ms i) (advance a.origin a.direction s))
        (reflected (ms i) (reflected (ms i) a.direction)) t=_
      rw [mirror_involution,ObtuseTwoGlue.image_fixes_closed (ms i) _ first.1.2.1]
      apply Prod.ext <;> dsimp only [advance] <;> ring

/-- Two downward launches with the same mirror word and final
horizontal level have an exact signed landing separation. The
unfolded time is bounded below by the number of inter-mirror flights. -/
theorem horizontal_landing_separation {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {u v δ : ℝ} {a b : Ray}
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (nonempty : word≠[]) (first : ClosedFollows ms word ⟨o,(u,-1)⟩ a)
    (second : ClosedFollows ms word ⟨o,(v,-1)⟩ b) (sameHeight : a.origin.2=b.origin.2) :
    ∃ t>0, ((word.length:ℝ)-1)*δ≤2*t*(1+|u|) ∧
      t*(u-v)=(wordLinear (word.map ms)).sign*(b.origin.1-a.origin.1)*b.direction.2 := by
  obtain ⟨t,tPos,lower,movedA⟩ := unfolded_time_after_source gap first nonempty
  obtain ⟨velocityB,s,_,_,movedB⟩ := closed_unfolded second
  let A := wordLinear (word.map ms)
  let W := word.map ms
  let diff (z w : Point) : Point := (z.1-w.1,z.2-w.2)
  have scale : length₁ (u,-1)=1+|u| := by simp [length₁,add_comm]
  refine ⟨t,tPos,by simpa only [scale] using lower,?_⟩
  have affine : diff (wordPoint W a.origin) (wordPoint W b.origin)=
      A.apply (a.origin.1-b.origin.1,0) := by
    rw [word_affine W a.origin,word_affine W b.origin]
    have Aeq : wordLinear W=A := rfl
    rw [Aeq]
    apply Prod.ext <;> dsimp only [diff,advance,Orthogonal.apply] <;> rw [sameHeight] <;> ring
  have unfoldedMoment : moment (diff (wordPoint W a.origin) (wordPoint W b.origin)) (v,-1)=
      t*(u-v) := by
    rw [movedA,movedB]
    dsimp only [moment,diff,advance]
    ring
  have physicalMoment : moment (A.apply (a.origin.1-b.origin.1,0)) (v,-1)=
      A.sign*(b.origin.1-a.origin.1)*b.direction.2 := by
    rw [←show A.apply b.direction=(v,-1) from velocityB]
    calc
      _ = (A.a*A.a+A.b*A.b)*(A.sign*(b.origin.1-a.origin.1)*b.direction.2) := by
        dsimp only [moment,Orthogonal.apply]
        ring
      _ = _ := by rw [A.unit,one_mul]
  rw [affine,physicalMoment] at unfoldedMoment
  exact unfoldedMoment.symm

/-- At a common downward arrival level the landing coordinate is
strictly monotone in launch slope. Its orientation is the parity of
the physical word. -/
theorem horizontal_landing_order {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {u v δ : ℝ} {a b : Ray}
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (nonempty : word≠[]) (first : ClosedFollows ms word ⟨o,(u,-1)⟩ a)
    (second : ClosedFollows ms word ⟨o,(v,-1)⟩ b)
    (sameHeight : a.origin.2=b.origin.2) (ordered : u<v) (down : b.direction.2<0) :
    0<(wordLinear (word.map ms)).sign*(b.origin.1-a.origin.1) := by
  obtain ⟨t,tPos,_,exactDistance⟩ := horizontal_landing_separation gap nonempty first second sameHeight
  have product : (wordLinear (word.map ms)).sign*(b.origin.1-a.origin.1)*b.direction.2<0 :=
    exactDistance ▸ mul_neg_of_pos_of_neg tPos (sub_neg.mpr ordered)
  by_contra! opposite
  exact product.not_ge (mul_nonneg_of_nonpos_of_nonpos opposite down.le)

private theorem trace_energy {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)} {r a : Ray}
    (path : ClosedFollows ms word r a) : dot a.direction a.direction=dot r.direction r.direction := by
  induction path with
  | nil => rfl
  | hit _ _ ih => exact ih.trans (ObtuseReturnPressure.conserve_motion _ _)

/-- The angular width mapping into a narrow horizontal landing
window is bounded by the window width divided by the reflection
count minus one, uniformly on a bounded launch-slope chart. -/
theorem horizontal_landing_window_bound {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {u v δ M : ℝ} {a b : Ray}
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (nonempty : word≠[]) (first : ClosedFollows ms word ⟨o,(u,-1)⟩ a)
    (second : ClosedFollows ms word ⟨o,(v,-1)⟩ b) (sameHeight : a.origin.2=b.origin.2)
    (uBound : |u|≤M) (vBound : |v|≤M) :
    ((word.length:ℝ)-1)*δ*|u-v|≤2*(1+M)^2*|b.origin.1-a.origin.1| := by
  obtain ⟨t,tPos,lower,exactDistance⟩ := horizontal_landing_separation gap nonempty first second sameHeight
  have Mnonnegative := (abs_nonneg v).trans vBound
  have energy := trace_energy second
  have vertical : |b.direction.2|≤1+M := by
    apply (sq_le_sq₀ (abs_nonneg _) (by linarith only [Mnonnegative])).mp
    rw [sq_abs]
    dsimp only [dot] at energy
    have vSquare := (sq_le_sq₀ (abs_nonneg v) Mnonnegative).mpr vBound
    rw [sq_abs] at vSquare
    nlinarith only [energy,vSquare,sq_nonneg b.direction.1,Mnonnegative]
  have flight := lower.trans (mul_le_mul_of_nonneg_left (show 1+|u|≤1+M by linarith only [uBound])
    (mul_nonneg (by norm_num) tPos.le))
  have scaled := mul_le_mul_of_nonneg_right flight (abs_nonneg (u-v))
  have identity := congrArg abs exactDistance
  rw [abs_mul,abs_of_nonneg tPos.le,abs_mul,abs_mul,word_sign_parity,abs_pow,abs_neg,
    abs_one,one_pow,one_mul] at identity
  have exactBound := identity.trans_le (mul_le_mul_of_nonneg_left vertical (abs_nonneg _))
  have ceiling := mul_le_mul_of_nonneg_left exactBound
    (show 0≤2*(1+M) by linarith only [Mnonnegative])
  nlinarith only [scaled,ceiling]

private theorem mapped_sum_bound {α : Type*} (xs : List α) (f g : α → ℝ)
    (bound : ∀ x∈xs, f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (bound x List.mem_cons_self) (ih (fun y member => bound y (List.mem_cons_of_mem _ member)))

private theorem interval_start_margin (windows : List Point) (lo : ℝ) :
    ∃ ε>0, ∀ p∈windows, lo<p.1 → lo+ε≤p.1 := by
  classical
  induction windows with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons p tail ih =>
    obtain ⟨ε,positive,distances⟩ := ih
    let d := if lo<p.1 then p.1-lo else 1
    have dPos : 0<d := by dsimp [d]; split <;> linarith
    refine ⟨min ε d,lt_min positive dPos,?_⟩
    intro q member toRight
    rcases List.mem_cons.mp member with rfl | later
    · have minimum := min_le_right ε d
      dsimp only [d]
      rw [if_pos toRight]
      dsimp only [d] at minimum
      rw [if_pos toRight] at minimum
      linarith only [minimum]
    · exact (add_le_add_right (min_le_left ε d) lo).trans (distances q later toRight)

private theorem interval_cover_length (windows : List Point) {lo hi : ℝ} (positive : lo<hi)
    (ordered : ∀ p∈windows, p.1≤p.2)
    (covers : ∀ u, lo<u → u<hi → ∃ p∈windows, p.1≤u ∧ u≤p.2) :
    hi-lo≤(windows.map (fun p => p.2-p.1)).sum := by
  obtain ⟨ε,epsPos,margin⟩ := interval_start_margin windows lo
  let d := min ε (hi-lo)
  have dPos : 0<d := lt_min epsPos (sub_pos.mpr positive)
  let u := lo+d/2
  have after : lo<u := by dsimp [u]; linarith only [dPos]
  have before : u<hi := by
    have bound : d≤hi-lo := min_le_right _ _
    dsimp [u]
    linarith only [dPos,bound]
  have withinMargin : u<lo+ε := by
    have bound : d≤ε := min_le_left _ _
    dsimp [u]
    linarith only [dPos,bound]
  obtain ⟨p,member,left,keep⟩ := covers u after before
  have begins : p.1≤lo := le_of_not_gt
    (fun later => withinMargin.not_ge ((margin p member later).trans left))
  have ends : lo<p.2 := after.trans_le keep
  obtain ⟨front,tail,split⟩ := List.append_of_mem member
  have included (q : Point) (belongs : q∈front++tail) : q∈windows := by
    rw [split]
    rcases List.mem_append.mp belongs with onFront | onTail
    · exact List.mem_append_left _ onFront
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ onTail)
  have sumEq : (windows.map (fun q => q.2-q.1)).sum=
      ((front++tail).map (fun q => q.2-q.1)).sum+(p.2-p.1) := by
    simp only [split,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    ring
  by_cases enough : hi≤p.2
  · have nonnegative : 0≤((front++tail).map (fun q => q.2-q.1)).sum := by
      have bound := mapped_sum_bound (front++tail) (fun _ => 0) (fun q => q.2-q.1)
        (fun q belongs => sub_nonneg.mpr (ordered q (included q belongs)))
      have zero : ((front++tail).map (fun _ => (0:ℝ))).sum=0 := by
        induction front++tail with
        | nil => rfl
        | cons _ _ _ => simp
      rwa [zero] at bound
    linarith only [sumEq,nonnegative,enough,begins]
  have remaining (x : ℝ) (passed : p.2<x) (inside : x<hi) :
      ∃ q∈front++tail, q.1≤x ∧ x≤q.2 := by
    obtain ⟨q,inList,beforeQ,afterQ⟩ := covers x (ends.trans passed) inside
    rw [split] at inList
    have kept : q∈front++tail := by
      rcases List.mem_append.mp inList with onFront | onTail
      · exact List.mem_append_left _ onFront
      · rcases List.mem_cons.mp onTail with rfl | afterP
        · exact (passed.not_ge afterQ).elim
        · exact List.mem_append_right _ afterP
    exact ⟨q,kept,beforeQ,afterQ⟩
  have tailWidth := interval_cover_length (front++tail) (lt_of_not_ge enough)
    (fun q belongs => ordered q (included q belongs)) remaining
  linarith only [tailWidth,sumEq,begins]
termination_by windows.length
decreasing_by rw [split]; simp

/-- Rays assigned to this window must take its word and land on its
horizontal level within its specified range. -/
structure LandingWindow (n : ℕ) where
  word : List (Fin n)
  level : ℝ
  low : ℝ
  high : ℝ

def LandingWindow.Reached {n : ℕ} (g : LandingWindow n) (ms : Fin n → Mirror) (o : Point) (u : ℝ) : Prop :=
  ∃ a, ClosedFollows ms g.word ⟨o,(u,-1)⟩ a ∧ a.origin.2=g.level ∧ g.low≤a.origin.1 ∧ a.origin.1≤g.high

noncomputable def LandingWindow.slopeWidth {n : ℕ} (g : LandingWindow n) (δ M : ℝ) : ℝ :=
  2*(1+M)^2*(g.high-g.low)/(((g.word.length:ℝ)-1)*δ)

/-- If prescribed horizontal landing windows cover every nonescaping
launch in an open interval, their angular widths must cover the
interval or there is an escape. Different windows may be reached
at different depths. -/
theorem escape_of_small_landing_window_cover {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    {lo hi δ M : ℝ} (width : lo<hi) (positiveGap : 0<δ)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (slopeBound : ∀ u, lo<u → u<hi → |u|≤M)
    (windows : List (LandingWindow n))
    (valid : ∀ g∈windows, 2≤g.word.length ∧ g.low≤g.high)
    (small : (windows.map (fun g => g.slopeWidth δ M)).sum<hi-lo)
    (cover : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(u,-1)⟩ →
      ∃ g∈windows, g.Reached ms o u) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(u,-1)⟩ := by
  classical
  let S (g : LandingWindow n) : Set ℝ := {u | lo<u ∧ u<hi ∧ g.Reached ms o u}
  have below (g : LandingWindow n) : BddBelow (S g) := ⟨lo,fun _ member => member.1.le⟩
  have above (g : LandingWindow n) : BddAbove (S g) := ⟨hi,fun _ member => member.2.1.le⟩
  let cut (g : LandingWindow n) : Point := if (S g).Nonempty then (sInf (S g),sSup (S g)) else (0,0)
  have fits {g : LandingWindow n} {u : ℝ} (member : u∈S g) : (cut g).1≤u ∧ u≤(cut g).2 := by
    rw [show cut g=(sInf (S g),sSup (S g)) from if_pos ⟨u,member⟩]
    exact ⟨csInf_le (below g) member,le_csSup (above g) member⟩
  have intervalBounds (g : LandingWindow n) (listed : g∈windows) :
      (cut g).1≤(cut g).2 ∧ (cut g).2-(cut g).1≤g.slopeWidth δ M := by
    obtain ⟨length,ordered⟩ := valid g listed
    have cast : (2:ℝ)≤g.word.length := by exact_mod_cast length
    have denominator : 0<((g.word.length:ℝ)-1)*δ :=
      mul_pos (by linarith only [cast]) positiveGap
    by_cases hasSlope : (S g).Nonempty
    · have narrow (u v : ℝ) (inU : u∈S g) (inV : v∈S g) : v-u≤g.slopeWidth δ M := by
        obtain ⟨a,first,atA,lowA,highA⟩ := inU.2.2
        obtain ⟨b,second,atB,lowB,highB⟩ := inV.2.2
        have wordNonempty : g.word≠[] := by
          intro empty
          simp [empty] at length
        have bound := horizontal_landing_window_bound gap wordNonempty first second (atA.trans atB.symm)
          (slopeBound u inU.1 inU.2.1) (slopeBound v inV.1 inV.2.1)
        have capacity : |b.origin.1-a.origin.1|≤g.high-g.low := abs_le.mpr
          ⟨by linarith only [lowB,highA],by linarith only [lowA,highB]⟩
        have numerator := bound.trans (mul_le_mul_of_nonneg_left capacity
          (mul_nonneg (by norm_num) (sq_nonneg _)))
        have absWidth : |u-v|≤g.slopeWidth δ M := (le_div_iff₀ denominator).mpr (by nlinarith only [numerator])
        simpa only [neg_sub] using (neg_le_abs (u-v)).trans absWidth
      have upper (u : ℝ) (member : u∈S g) : sSup (S g)≤u+g.slopeWidth δ M :=
        csSup_le hasSlope (fun v other => by linarith only [narrow u v member other])
      have lower : sSup (S g)-g.slopeWidth δ M≤sInf (S g) :=
        le_csInf hasSlope (fun u member => by linarith only [upper u member])
      obtain ⟨u,member⟩ := show (S g).Nonempty from hasSlope
      exact ⟨(fits member).1.trans (fits member).2,by
        simp only [cut,if_pos hasSlope]
        linarith only [lower]⟩
    · simp only [cut,if_neg hasSlope,sub_zero,le_refl,true_and]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr ordered))
        denominator.le
  by_contra! trapped
  have allCovered (u : ℝ) (left : lo<u) (right : u<hi) :
      ∃ w∈windows.map cut, w.1≤u ∧ u≤w.2 := by
    obtain ⟨g,listed,reached⟩ := cover u left right (trapped u left right)
    exact ⟨cut g,List.mem_map.mpr ⟨g,listed,rfl⟩,fits (show u∈S g from ⟨left,right,reached⟩)⟩
  have required := interval_cover_length (windows.map cut) width (by
    intro w member
    obtain ⟨g,listed,rfl⟩ := List.mem_map.mp member
    exact (intervalBounds g listed).1) allCovered
  rw [List.map_map] at required
  exact small.not_ge (required.trans (mapped_sum_bound windows
    (fun g => (cut g).2-(cut g).1) (fun g => g.slopeWidth δ M)
    (fun g listed => (intervalBounds g listed).2)))

/-- A finite escape certificate needs to cover only the physical
non-grazing returns in a bounded range of reflection counts. Every
infinite path contributes one such return in that range. -/
theorem escape_from_finite_steep_window_certificate {n : ℕ} (ms : Fin n → Mirror)
    (height : Fin n → Option ℝ) {K : ℝ} (cap : 0<K)
    (shape : ∀ i, match height i with
      | some h => TrapezoidBase.base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, TrapezoidBase.side (ms i) p 0)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ η>0, ∃ B : ℕ, ∃ δ>0, ∀ (o : Point) (depth : ℕ) {lo hi M : ℝ}, lo<hi →
      (∀ u, lo<u → u<hi → |u|≤M) → ∀ windows : List (LandingWindow n),
      (∀ g∈windows, 2≤g.word.length ∧ g.low≤g.high) →
      (windows.map (fun g => g.slopeWidth δ M)).sum<hi-lo →
      (∀ u, lo<u → u<hi → ∀ (word : List (Fin n)) (a : Ray),
        depth+2≤word.length → word.length≤depth+B+1 →
        ClosedFollows ms word ⟨o,(u,-1)⟩ a →
        (∃ i, height i=some a.origin.2) →
        a.direction.2 < -(η*length₁ (u,-1)) →
        ∃ g∈windows, g.Reached ms o u) →
      ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(u,-1)⟩ := by
  obtain ⟨η,eta,B,returns⟩ := ObtuseUpwardCapFrequency.uniform_steep_upward_caps ms height
    cap shape different disjoint
  obtain ⟨δ,positive,gap⟩ := MirrorSeparation.finite ms different disjoint
  refine ⟨η,eta,B,δ,positive,?_⟩
  intro o depth lo hi M width slopes windows valid budget certificate
  apply escape_of_small_landing_window_cover ms o width positive gap slopes windows valid budget
  intro u lower upper trapped
  let start : Ray := ⟨o,(u,-1)⟩
  have moving : start.direction≠(0,0) := by
    intro zero
    have y := congrArg Prod.snd zero
    norm_num [start] at y
  obtain ⟨r,i,t,initial,steps⟩ := ObtuseReflectingSwitchDepth.closed_infinite_path moving trapped
  obtain ⟨j,after,before,flat,up⟩ := returns r i t (by rwa [initial]) steps depth
  let word := (List.range' 0 (j+1)).map i
  have size : word.length=j+1 := by simp [word]
  have path := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps 0 (j+1)
  rw [Nat.zero_add,initial] at path
  have capReturn : (∃ k, height k=some (r (j+1)).origin.2) ∧
      (r (j+1)).direction.2 < -(η*length₁ (u,-1)) := by
    cases level : height (i j) with
    | none => simp [level] at flat
    | some h =>
      have profile := shape (i j)
      rw [level] at profile
      have onLevel : (r (j+1)).origin.2=h := by
        rw [(steps j).2]
        exact ObtuseDirectTipAim.level_at_closed_point profile.1 (steps j).1.1.2.1
      refine ⟨⟨i j,onLevel.symm ▸ level⟩,?_⟩
      have turn := TrapezoidBase.reflected_base profile.1 (r j).direction.1 (r j).direction.2
      rw [Prod.eta] at turn
      rw [initial] at up
      rw [(steps j).2]
      change (reflected (ms (i j)) (r j).direction).2 < _
      rw [turn]
      exact neg_lt_neg up
  exact certificate u lower upper word (r (j+1)) (by rw [size]; omega) (by rw [size]; omega)
    path capReturn.1 capReturn.2

#print axioms horizontal_landing_separation
#print axioms horizontal_landing_order
#print axioms horizontal_landing_window_bound
#print axioms escape_of_small_landing_window_cover
#print axioms escape_from_finite_steep_window_certificate

end OMA.S_mo_286155.ObtuseCapLandingSpread
