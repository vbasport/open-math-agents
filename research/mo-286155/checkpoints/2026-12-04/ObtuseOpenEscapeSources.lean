import ObtuseJointEscapeWords
import ObtuseReflectingStateClosure

namespace OMA.S_mo_286155.ObtuseOpenEscapeSources

open MirrorEndpointPerturbation MirrorEndpointEvents MirrorClearPath MirrorTipConventions
open MirrorWordUnfold MirrorSeparation MirrorSlopeSigns MirrorEscapeStability ObtuseWedgePhase
open ObtuseJointEscapeWords ObtuseJointTipPerturbation ObtuseReflectingEndpointNeighborhood

private theorem signed_delta_bound (x y : ℝ) (p q : Point) :
    |x*(p.1-q.1)+y*(p.2-q.2)|≤ (|x|+|y|)*distance p q := by
  calc
    _ ≤ |x*(p.1-q.1)|+|y*(p.2-q.2)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      dsimp only [distance]
      nlinarith only [mul_nonneg (abs_nonneg x) (abs_nonneg (p.2-q.2)),
        mul_nonneg (abs_nonneg y) (abs_nonneg (p.1-q.1))]

private theorem closed_segment_gap {m : Mirror} {o : Point} (outside : o∉m.closedSegment) :
    ∃ δ>0, ∀ p∈m.closedSegment, δ≤distance p o := by
  let x := m.tangent.1
  let y := m.tangent.2
  let D := x*x+y*y
  let L := 1+|x|+|y|
  have lPos : 0<L := by dsimp only [L]; positivity
  by_cases off : m.signedSide o=0
  · have dPos : 0<D := by
      by_contra! collapsed
      have zeroX : x=0 := by
        by_contra nonzero
        exact (add_pos_of_pos_of_nonneg (mul_self_pos.mpr nonzero) (mul_self_nonneg y)).not_ge collapsed
      have zeroY : y=0 := by
        have square : y*y≤0 := by dsimp only [D] at collapsed; simpa [zeroX] using collapsed
        exact mul_self_eq_zero.mp (le_antisymm square (mul_self_nonneg _))
      apply m.nondegenerate
      exact Prod.ext (sub_eq_zero.mp zeroX).symm (sub_eq_zero.mp zeroY).symm
    let score (p : Point) := x*(p.1-m.startPoint.1)+y*(p.2-m.startPoint.2)
    let u := score o/D
    have product : u*D=score o := div_mul_cancel₀ _ dPos.ne'
    have support : (o.1-m.startPoint.1)*y-(o.2-m.startPoint.2)*x=0 := off
    have located : o=advance m.startPoint m.tangent u := by
      apply Prod.ext
      · change o.1=m.startPoint.1+u*x
        apply mul_right_cancel₀ dPos.ne'
        dsimp only [score,D] at product ⊢
        nlinarith only [product,congrArg (fun w : ℝ => w*y) support,
          congrArg (fun w : ℝ => w*x) product]
      · change o.2=m.startPoint.2+u*y
        apply mul_right_cancel₀ dPos.ne'
        dsimp only [score,D] at product ⊢
        nlinarith only [product,congrArg (fun w : ℝ => w*x) support,
          congrArg (fun w : ℝ => w*y) product]
    have far : score o<0 ∨ D<score o := by
      by_contra! inside
      exact outside ⟨u,div_nonneg inside.1 dPos.le, (div_le_iff₀ dPos).mpr (by simpa using inside.2),located⟩
    have range {p : Point} (member : p∈m.closedSegment) : 0≤score p ∧ score p≤D := by
      obtain ⟨s,lo,hi,rfl⟩ := member
      have equation : score (advance m.startPoint m.tangent s)=s*D := by
        dsimp [score,advance,D,x,y]
        ring
      rw [equation]
      exact ⟨mul_nonneg lo dPos.le,mul_le_of_le_one_left dPos.le hi⟩
    have delta (p : Point) : |score p-score o|≤L*distance p o := by
      have eq : score p-score o=x*(p.1-o.1)+y*(p.2-o.2) := by dsimp [score]; ring
      rw [eq]
      exact (signed_delta_bound x y p o).trans (mul_le_mul_of_nonneg_right
        (by dsimp only [L]; linarith) (by dsimp [distance]; positivity))
    rcases far with left | right
    · refine ⟨(-score o)/L,div_pos (neg_pos.mpr left) lPos,?_⟩
      intro p member
      apply (div_le_iff₀ lPos).mpr
      have d := delta p
      have actual := (range member).1
      rw [abs_of_nonneg (by linarith only [actual,left])] at d
      linarith only [d,actual]
    · refine ⟨(score o-D)/L,div_pos (sub_pos.mpr right) lPos,?_⟩
      intro p member
      apply (div_le_iff₀ lPos).mpr
      have d := delta p
      have actual := (range member).2
      rw [abs_of_nonpos (by linarith only [actual,right])] at d
      linarith only [d,actual]
  · refine ⟨|m.signedSide o|/L,div_pos (abs_pos.mpr off) lPos,?_⟩
    intro p member
    have score := MirrorSeparation.on_support member
    have equation : x*(p.2-o.2)-y*(p.1-o.1)=m.signedSide o := by
      dsimp [Mirror.signedSide,x,y] at score ⊢
      linarith only [score]
    have norm := signed_delta_bound (-y) x p o
    have identity : (-y)*(p.1-o.1)+x*(p.2-o.2)=m.signedSide o := by linarith only [equation]
    rw [identity,abs_neg] at norm
    apply (div_le_iff₀ lPos).mpr
    have coefficient : |y|+|x|≤L := by dsimp only [L]; linarith
    have nonnegative : 0≤distance p o := by dsimp [distance]; positivity
    rw [mul_comm (distance p o) L]
    exact norm.trans (mul_le_mul_of_nonneg_right coefficient nonnegative)

/-- Every source outside the finite family of closed mirrors has
a positive radius containing no material of any mirror. -/
theorem source_clearance {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    (outside : ∀ i, o∉(ms i).closedSegment) :
    ∃ δ>0, ∀ i p, distance p o<δ → p∉(ms i).closedSegment := by
  classical
  have each (i : Fin n) := closed_segment_gap (outside i)
  choose radius pos gap using each
  obtain ⟨δ,positive,small⟩ := MirrorSeparation.finite_min radius pos
  exact ⟨δ,positive,fun i p close member => close.not_ge ((small i).trans (gap i p member))⟩

private theorem ClearPrefix.has_zero_tips {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} (path : ClearPrefix ms r word a) :
    CountedTipPrefix ms r word a 0 := by
  induction path with
  | nil => exact .nil
  | @next word a i t earlier first safe ih =>
    refine .interior ih ⟨closed_contact_of_hit first.1,?_⟩ first.1
    intro j s before contact
    exact safe j s contact.1 before (sub_ne_zero.mp contact.2.2) contact.2.1

/-- A clear escape persists for small source-height changes in
either direction, keeping the original launch direction and word. -/
theorem clear_escape_stable_in_source_height {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {z : Ray} (axis : h≠0)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word z)
    (finalClear : ∀ k t, ¬ClosedContact z (ms k) t) :
    HoldsNear o.2 (fun y => ∃ w, ClearPrefix ms ⟨(o.1,y),(h,u)⟩ word w ∧
      (∀ k t, ¬ClosedContact w (ms k) t)) := by
  obtain ⟨T,flights,tips,record,length⟩ := record_counted_prefix (ClearPrefix.has_zero_tips path)
  have empty : tips=[] := List.length_eq_zero_iff.mp length
  subst tips
  have translate (a : ℝ) (nz : a≠0) :=
    joint_recorded_escape_persists (a := a) (b := 0) axis outside disjoint record (by simp)
      (fun f member k other previous s positive lo hi pivot => (nz (by simpa using pivot)).elim)
      (fun s pivot => (nz (by simpa using pivot)).elim) finalClear
  obtain ⟨r1,p1,above⟩ := translate 1 one_ne_zero
  obtain ⟨r2,p2,below⟩ := translate (-1) (by norm_num)
  refine ⟨min r1 r2,lt_min p1 p2,?_⟩
  intro y near
  rcases lt_trichotomy y o.2 with lower | same | higher
  · let e := o.2-y
    have pos : 0<e := sub_pos.mpr lower
    have close : |e-0|<r2 := by
      rw [sub_zero,abs_of_pos pos]
      have gap := (abs_lt.mp near).1
      linarith only [gap,min_le_right r1 r2]
    obtain ⟨w,wordPath,clear,_,_⟩ := below e close pos
    have eq : shiftedLaunch o h u (-1) 0 e=⟨(o.1,y),(h,u)⟩ := by simp [shiftedLaunch,e]
    exact ⟨w,eq ▸ wordPath,clear⟩
  · subst y
    exact ⟨z,by simpa only [Prod.eta] using path,finalClear⟩
  · let e := y-o.2
    have pos : 0<e := sub_pos.mpr higher
    have close : |e-0|<r1 := by simpa only [e,sub_zero] using near.trans_le (min_le_left r1 r2)
    obtain ⟨w,wordPath,clear,_,_⟩ := above e close pos
    have eq : shiftedLaunch o h u 1 0 e=⟨(o.1,y),(h,u)⟩ := by simp [shiftedLaunch,e]
    exact ⟨w,eq ▸ wordPath,clear⟩

private theorem compose_advance (o v : Point) (s t : ℝ) :
    advance (advance o v s) v t=advance o v (s+t) := by
  apply Prod.ext <;> dsimp [advance] <;> ring

private theorem closed_escape_slide {n : ℕ} {ms : Fin n → Mirror} {o v : Point} {s : ℝ}
    (safe : ∀ i t, min 0 s≤t → t≤max 0 s → advance o v t∉(ms i).closedSegment)
    (escape : EscapesWithReflectingTips ms ⟨o,v⟩) :
    EscapesWithReflectingTips ms ⟨advance o v s,v⟩ := by
  let r : Ray := ⟨advance o v s,v⟩
  have convert {i : Fin n} {t : ℝ} (hit : ClosedContact r (ms i) t) :
      ClosedContact ⟨o,v⟩ (ms i) (s+t) := by
    have atPoint := hit.2.1
    change advance (advance o v s) v t∈(ms i).closedSegment at atPoint
    rw [compose_advance] at atPoint
    have time : 0<s+t := by
      by_contra! early
      exact safe i (s+t) ((min_le_right _ _).trans (le_add_of_nonneg_right hit.1.le))
        (early.trans (le_max_left _ _)) atPoint
    exact ⟨time,atPoint,hit.2.2⟩
  obtain ⟨word,a,path,moving,clear⟩ := escape
  cases path with
  | nil => exact ⟨[],r,.nil _,moving,fun i t hit => clear i (s+t) (convert hit)⟩
  | @hit i T rest start z first tail =>
    have late : s<T := by
      by_contra! tooLate
      exact safe i T ((min_le_left _ _).trans first.1.1.le) (tooLate.trans (le_max_right _ _)) first.1.2.1
    have point : advance r.origin r.direction (T-s)=advance o v T := by
      change advance (advance o v s) v (T-s)=_
      rw [compose_advance,show s+(T-s)=T by ring]
    have selected : ClosedFirst ms r i (T-s) := by
      refine ⟨⟨sub_pos.mpr late,point.symm ▸ first.1.2.1,first.1.2.2⟩,?_⟩
      intro j t before hit
      exact first.2 j (s+t) (by linarith only [before]) (convert hit)
    have same : afterHit r (ms i) (T-s)=afterHit ⟨o,v⟩ (ms i) T := by
      change Ray.mk (advance r.origin r.direction (T-s)) (reflected (ms i) v)=_
      rw [point]
      rfl
    exact ⟨i::rest,a,.hit selected (same.symm ▸ tail),moving,clear⟩

private theorem ordinary_escape_slide {n : ℕ} {ms : Fin n → Mirror} {o v : Point} {s : ℝ}
    (safe : ∀ i t, min 0 s≤t → t≤max 0 s → advance o v t∉(ms i).closedSegment)
    (escape : Escapes ms ⟨o,v⟩) : Escapes ms ⟨advance o v s,v⟩ := by
  let r : Ray := ⟨advance o v s,v⟩
  have convert {i : Fin n} {t : ℝ} (hit : Hit r (ms i) t) : Hit ⟨o,v⟩ (ms i) (s+t) := by
    have atPoint := hit.2.1
    change advance (advance o v s) v t∈(ms i).reflectingSegment at atPoint
    rw [compose_advance] at atPoint
    have time : 0<s+t := by
      by_contra! early
      exact safe i (s+t) ((min_le_right _ _).trans (le_add_of_nonneg_right hit.1.le))
        (early.trans (le_max_left _ _)) (MirrorSeparation.reflecting_closed atPoint)
    exact ⟨time,atPoint,hit.2.2⟩
  cases escape with
  | free _ moving clear => exact .free r moving (fun i t hit => clear i (s+t) (convert hit))
  | bounce _ i T first earliest tail =>
    have late : s<T := by
      by_contra! tooLate
      exact safe i T ((min_le_left _ _).trans first.1.le) (tooLate.trans (le_max_right _ _))
        (MirrorSeparation.reflecting_closed first.2.1)
    have point : advance r.origin r.direction (T-s)=advance o v T := by
      change advance (advance o v s) v (T-s)=_
      rw [compose_advance,show s+(T-s)=T by ring]
    have selected : Hit r (ms i) (T-s) := ⟨sub_pos.mpr late,point.symm ▸ first.2.1,first.2.2⟩
    have same : afterHit r (ms i) (T-s)=afterHit ⟨o,v⟩ (ms i) T := by
      change Ray.mk (advance r.origin r.direction (T-s)) (reflected (ms i) v)=_
      rw [point]
      rfl
    have shiftedTail : Escapes ms (afterHit r (ms i) (T-s)) := by rw [same]; exact tail
    exact .bounce r i (T-s) selected (fun j t earlier hit =>
      earliest j (s+t) (by linarith only [earlier]) (convert hit)) shiftedTail

private theorem clear_prefix_keeps_moving {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {r : Ray}
    (axis : h≠0) (route : ClearPrefix ms ⟨o,(h,u)⟩ word r) :
    r.direction≠(0,0) := by
    have preserve := (unfolded route.follows).1
    intro stopped
    rw [stopped] at preserve
    have zero : (wordLinear (word.map ms)).apply (0,0)=(0,0) := by simp [Orthogonal.apply]
    rw [zero] at preserve
    exact axis (congrArg Prod.fst preserve).symm

/-- A clear escaping itinerary gives an open region of source
positions with a common escape using the same launch direction. -/
theorem clear_escape_stable_in_source_position {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {z : Ray} (axis : h≠0)
    (outside : ∀ k, o∉(ms k).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : ClearPrefix ms ⟨o,(h,u)⟩ word z)
    (finalClear : ∀ k t, ¬ClosedContact z (ms k) t) :
    ∃ δ>0, ∀ p, distance p o<δ →
      EscapesWithReflectingTips ms ⟨p,(h,u)⟩ ∧ Escapes ms ⟨p,(h,u)⟩ := by
  obtain ⟨heightRadius,hPos,nearHeight⟩ := clear_escape_stable_in_source_height axis outside disjoint path finalClear
  obtain ⟨sourceRadius,sPos,nearSource⟩ := source_clearance outside
  let C := 1+|u|/|h|
  have cPos : 0<C := by dsimp only [C]; positivity
  let δ := min heightRadius sourceRadius/(2*C)
  have denom : 0<2*C := mul_pos (by norm_num) cPos
  refine ⟨δ,div_pos (lt_min hPos sPos) denom,?_⟩
  intro p close
  let η := (p.1-o.1)/h
  let y := p.2-η*u
  let q : Point := (o.1,y)
  have scaled : distance p o*(2*C)<min heightRadius sourceRadius := (lt_div_iff₀ denom).mp close
  have dx : |p.1-o.1|≤distance p o := le_add_of_nonneg_right (abs_nonneg _)
  have dy : |p.2-o.2|≤distance p o := le_add_of_nonneg_left (abs_nonneg _)
  have ηHeight : |η*u|≤(|u|/|h|)*distance p o := by
    rw [abs_mul,show |η|=|p.1-o.1|/|h| by dsimp [η]; exact abs_div _ _]
    calc
      _ = (|u|/|h|)*|p.1-o.1| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left dx (div_nonneg (abs_nonneg _) (abs_nonneg _))
  have yDelta : |y-o.2|≤C*distance p o := by
    have equation : y-o.2=(p.2-o.2)-η*u := by dsimp [y]; ring
    rw [equation]
    refine (abs_sub _ _).trans ?_
    dsimp only [C]
    rw [add_mul,one_mul]
    exact add_le_add dy ηHeight
  have heightNear : |y-o.2|<heightRadius := by
    have positive : 0≤C*distance p o := mul_nonneg cPos.le (by dsimp [distance]; positivity)
    linarith only [yDelta,positive,scaled,min_le_left heightRadius sourceRadius]
  obtain ⟨w,route,final⟩ := nearHeight y heightNear
  have moving := clear_prefix_keeps_moving axis route
  obtain ⟨closed,ordinary⟩ := both_escape_of_clear_prefix route moving final
  have point : advance q (h,u) η=p := by
    apply Prod.ext
    · change o.1+η*h=p.1
      have step : η*h=p.1-o.1 := div_mul_cancel₀ _ axis
      linarith only [step]
    · change y+η*u=p.2
      dsimp only [y]
      ring
  have safe (i : Fin n) (t : ℝ) (lo : min 0 η≤t) (hi : t≤max 0 η) :
      advance q (h,u) t∉(ms i).closedSegment := by
    apply nearSource
    have tBound : |t|≤|η| := by
      apply abs_le.mpr
      cases le_total 0 η with
      | inl nonnegative =>
        rw [min_eq_left nonnegative] at lo
        rw [max_eq_right nonnegative] at hi
        rw [abs_of_nonneg nonnegative]
        exact ⟨(neg_nonpos.mpr nonnegative).trans lo,hi⟩
      | inr nonpositive =>
        rw [min_eq_right nonpositive] at lo
        rw [max_eq_left nonpositive] at hi
        rw [abs_of_nonpos nonpositive,neg_neg]
        exact ⟨lo,hi.trans (neg_nonneg.mpr nonpositive)⟩
    have x : |(advance q (h,u) t).1-o.1|≤distance p o := by
      change |o.1+t*h-o.1|≤_
      rw [add_sub_cancel_left,abs_mul]
      have step : |η| * |h| = |p.1-o.1| := by
        rw [←abs_mul,show η*h=p.1-o.1 from div_mul_cancel₀ _ axis]
      exact ((mul_le_mul_of_nonneg_right tBound (abs_nonneg h)).trans_eq step).trans dx
    have tHeight : |t*u|≤(|u|/|h|)*distance p o := by
      calc
        _ = |t| * |u| := abs_mul _ _
        _ ≤ |η| * |u| := mul_le_mul_of_nonneg_right tBound (abs_nonneg u)
        _ = |η*u| := (abs_mul _ _).symm
        _ ≤ _ := ηHeight
    have yBound : |(advance q (h,u) t).2-o.2|≤C*distance p o + (|u|/|h|)*distance p o := by
      change |y+t*u-o.2|≤_
      rw [show y+t*u-o.2=(y-o.2)+t*u by ring]
      exact (abs_add_le _ _).trans (add_le_add yDelta tHeight)
    have bound : distance (advance q (h,u) t) o≤(2*C)*distance p o := by
      dsimp only [distance] at x yBound ⊢
      dsimp only [C] at yBound ⊢
      linarith only [x,yBound]
    have belowMin : (2*C)*distance p o<min heightRadius sourceRadius := by
      rw [mul_comm (2*C)]
      exact scaled
    exact bound.trans_lt (belowMin.trans_le (min_le_right _ _))
  rw [←point]
  exact ⟨closed_escape_slide safe closed,ordinary_escape_slide safe ordinary⟩

private theorem framed_clear_prefix {n : ℕ} (F : MirrorFrame.Frame) {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} (path : ClearPrefix ms r word a) :
    ClearPrefix (fun j => F.mirror (ms j)) (F.ray r) word (F.ray a) := by
  induction path with
  | nil => exact .nil
  | @next old a i t _ first clear ih =>
    rw [MirrorEndpointFrame.map_after_hit]
    refine .next ih ((MirrorEndpointFrame.map_first F ms a i t).mpr first) ?_
    intro j s positive early transverse member
    have contact := (MirrorEndpointFrame.map_closed_contact F (ms j) a s).mp
      ⟨positive,member,sub_ne_zero.mpr transverse⟩
    exact clear j s positive early (sub_ne_zero.mp contact.2.2) contact.2.1

open ObtuseGenericSourceClosedTrace ObtuseReflectingStateClosure

/-- For either tip convention, nearby source positions share any
given clear escaping direction, including a vertical launch. -/
theorem clear_escape_open_in_source {n : ℕ} {ms : Fin n → Mirror}
    {o v : Point} (moving : v≠(0,0))
    (outside : ∀ k, o∉(ms k).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (escape : ClearEscape ms ⟨o,v⟩) :
    ∃ δ>0, ∀ p, distance p o<δ →
      EscapesWithReflectingTips ms ⟨p,v⟩ ∧ Escapes ms ⟨p,v⟩ := by
  obtain ⟨word,a,route,_,clear⟩ := escape
  by_cases horizontal : v.1=0
  · let F := swapAxes
    let scene (j : Fin n) := F.mirror (ms j)
    have vertical : v.2≠0 := fun zero => moving (Prod.ext horizontal zero)
    have mappedOutside (j : Fin n) : F.point o∉(scene j).closedSegment :=
      fun member => outside j ((MirrorFrame.map_closedSegment F o (ms j)).mp member)
    have mappedDisjoint (i j : Fin n) (ne : i≠j) :
        Disjoint (scene i).closedSegment (scene j).closedSegment :=
      (MirrorFrame.map_disjoint F (ms i) (ms j)).mpr (disjoint i j ne)
    have launch (p : Point) : F.ray ⟨p,v⟩=⟨F.point p,(v.2,v.1)⟩ := by
      change Ray.mk (F.point p) (swapAxes.vector v)=_
      rw [swap_vector]
    have mapped := framed_clear_prefix F route
    rw [launch] at mapped
    have mappedClear (j : Fin n) (t : ℝ) : ¬ClosedContact (F.ray a) (scene j) t :=
      fun hit => clear j t ((MirrorEndpointFrame.map_closed_contact F (ms j) a t).mp hit)
    obtain ⟨δ,pos,stable⟩ := clear_escape_stable_in_source_position vertical mappedOutside
      mappedDisjoint mapped mappedClear
    refine ⟨δ,pos,fun p close => ?_⟩
    have sameDistance : distance (F.point p) (F.point o)=distance p o := by
      change distance (swapAxes.point p) (swapAxes.point o)=_
      rw [swap_point,swap_point]
      exact add_comm _ _
    have ⟨closed,ordinary⟩ := stable (F.point p) (sameDistance.symm ▸ close)
    exact ⟨(MirrorTipFrame.map_tip_escape_iff F ms _).mp (launch p ▸ closed),
      (MirrorFrame.map_escapes_iff F ms _).mp (launch p ▸ ordinary)⟩
  · have inChart : ClearPrefix ms ⟨o,(v.1,v.2)⟩ word a := by simpa only [Prod.eta] using route
    simpa only [Prod.eta] using clear_escape_stable_in_source_position horizontal outside disjoint inChart clear

open MirrorDoubleTip ObtuseFarTargetSource ObtuseUnfoldedTarget

private theorem clear_escape_direction_in_chart {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} (axis : h≠0)
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (escape : EscapesWithReflectingTips ms ⟨o,(h,u)⟩) :
    ∃ w : Point, w≠(0,0) ∧ ClearEscape ms ⟨o,w⟩ := by
  obtain ⟨word,a,path,_,clear⟩ := escape
  obtain ⟨count,counted⟩ := closed_prefix_has_tip_count path
  have atMost := reflecting_prefix_has_at_most_one_tip
    (fun zero => axis (congrArg Prod.fst zero)) (generic word.length) counted
  obtain ⟨side,nonzero,δ,pos,near⟩ := escape_with_one_tip_has_open_interval axis
    outside disjoint counted atMost clear
  obtain ⟨s,close,branch⟩ := choose_on_side (u := u) pos nonzero
  obtain ⟨b,route,final,_,_⟩ := near s close branch
  have moving := clear_prefix_keeps_moving axis route
  exact ⟨(h,s),fun zero => axis (congrArg Prod.fst zero),word,b,route,moving,final⟩

private theorem clear_escape_direction_at_generic_source {n : ℕ} {ms : Fin n → Mirror}
    {o v : Point} (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (escape : EscapesWithReflectingTips ms ⟨o,v⟩) :
    ∃ w : Point, w≠(0,0) ∧ ClearEscape ms ⟨o,w⟩ := by
  by_cases horizontal : v.1=0
  · let F := swapAxes
    let scene (j : Fin n) := F.mirror (ms j)
    have vertical : v.2≠0 := by
      intro zero
      have stopped : v=(0,0) := Prod.ext horizontal zero
      obtain ⟨word,a,path,moving,_⟩ := escape
      cases path with
      | nil => exact moving stopped
      | hit first _ => exact first.1.2.2 (by simp [Mirror.sideRate,stopped])
    have mappedEscape : EscapesWithReflectingTips scene ⟨F.point o,(v.2,v.1)⟩ := by
      have mapped := (MirrorTipFrame.map_tip_escape_iff F ms ⟨o,v⟩).mpr escape
      change EscapesWithReflectingTips scene ⟨F.point o,swapAxes.vector v⟩ at mapped
      simpa only [swap_vector] using mapped
    have mappedOutside (j : Fin n) : F.point o∉(scene j).closedSegment :=
      fun member => outside j ((MirrorFrame.map_closedSegment F o (ms j)).mp member)
    have mappedDisjoint (i j : Fin n) (ne : i≠j) :
        Disjoint (scene i).closedSegment (scene j).closedSegment :=
      (MirrorFrame.map_disjoint F (ms i) (ms j)).mpr (disjoint i j ne)
    obtain ⟨w,moving,clear⟩ := clear_escape_direction_in_chart vertical mappedOutside mappedDisjoint
      (MirrorTipFrame.generic_source_under_frame F ms o generic) mappedEscape
    have launch : F.ray ⟨o,(w.2,w.1)⟩=⟨F.point o,w⟩ := by
      change Ray.mk (F.point o) (swapAxes.vector (w.2,w.1))=_
      rw [swap_vector,Prod.eta]
    refine ⟨(w.2,w.1),fun stopped => moving (Prod.ext (congrArg Prod.snd stopped)
      (congrArg Prod.fst stopped)),?_⟩
    exact MirrorEndpointFrame.unmap_clear_escape F (launch.symm ▸ clear)
  · have inChart : EscapesWithReflectingTips ms ⟨o,(v.1,v.2)⟩ := by simpa only [Prod.eta] using escape
    exact clear_escape_direction_in_chart horizontal outside disjoint generic inChart

/-- At a source off the exceptional endpoint-pair rays, an escape
under either convention gives a whole neighborhood of sources with
a single launch direction escaping under both conventions. -/
theorem generic_escape_open_in_source {n : ℕ} {ms : Fin n → Mirror}
    (i₀ : Fin n) {o v : Point} (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (escape : EscapesWithReflectingTips ms ⟨o,v⟩ ∨ Escapes ms ⟨o,v⟩) :
    ∃ (w : Point) (δ : ℝ), 0<δ ∧ ∀ p, distance p o<δ →
      EscapesWithReflectingTips ms ⟨p,w⟩ ∧ Escapes ms ⟨p,w⟩ := by
  have existsClosed : ∃ w, EscapesWithReflectingTips ms ⟨o,w⟩ := by
    rcases escape with closed | ordinary
    · exact ⟨v,closed⟩
    · obtain ⟨w,_,closed,_⟩ := MirrorTipFrame.generic_source_common_escape_in_any_direction ms
        i₀ o v outside disjoint generic ordinary 1 one_pos
      exact ⟨w,closed⟩
  obtain ⟨w,closed⟩ := existsClosed
  obtain ⟨u,moving,clear⟩ := clear_escape_direction_at_generic_source outside disjoint generic closed
  obtain ⟨δ,pos,stable⟩ := clear_escape_open_in_source moving outside disjoint clear
  exact ⟨u,δ,pos,stable⟩

#print axioms generic_escape_open_in_source
#print axioms clear_escape_open_in_source
#print axioms clear_escape_stable_in_source_position
#print axioms source_clearance
#print axioms clear_escape_stable_in_source_height

end OMA.S_mo_286155.ObtuseOpenEscapeSources
