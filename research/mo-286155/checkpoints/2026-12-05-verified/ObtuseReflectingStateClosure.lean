import ObtuseGenericSourceClosedTrace

namespace OMA.S_mo_286155.ObtuseReflectingStateClosure

open MirrorFrame MirrorSeparation MirrorWordUnfold MirrorSlopeSigns MirrorClearPath
open MirrorTipConventions MirrorEndpointEvents MirrorEndpointPerturbation
open ObtuseReflectingEndpointNeighborhood ObtuseGenericSourceClosedTrace
open MirrorDoubleTip ObtuseFarTargetSource ObtuseWedgePhase

/-- Sum of the coordinate errors in a ray's position and direction. -/
noncomputable def rayDistance (a b : Ray) : ℝ :=
  distance a.origin b.origin + distance a.direction b.direction

private theorem inverse_distance_bound (F : Frame) :
    ∃ C>0, ∀ z w, distance z w≤C*distance (F.vector z) (F.vector w) := by
  let L := |F.axis.1|+|F.axis.2|+|F.sign*F.axis.1|+|F.sign*F.axis.2|
  let C := (1+L)/F.scaleSq
  have scale := scale_pos F
  have total : 0≤L := by dsimp only [L]; positivity
  refine ⟨C,div_pos (by linarith only [total]) scale,?_⟩
  intro z w
  let d := (z.1-w.1,z.2-w.2)
  let e := ((F.vector z).1-(F.vector w).1,(F.vector z).2-(F.vector w).2)
  have linear : F.vector d=e := by
    apply Prod.ext <;> dsimp [d,e,Frame.vector] <;> ring
  have invert : d=F.unvector e := (unvector_vector F d).symm.trans (congrArg F.unvector linear)
  change |d.1|+|d.2|≤C*(|e.1|+|e.2|)
  rw [invert]
  dsimp only [Frame.unvector,Prod.fst,Prod.snd]
  rw [abs_div,abs_div,abs_of_pos scale,←add_div,div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right scale).mpr
  calc
    _ ≤ (|F.axis.1*e.1|+|F.sign*F.axis.2*e.2|)+
        (|F.axis.2*e.1|+|F.sign*F.axis.1*e.2|) :=
          add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ ≤ (1+L)*(|e.1|+|e.2|) := by
      simp only [abs_mul]
      have x : |F.axis.1|+|F.axis.2|≤1+L := by
        dsimp only [L]
        linarith only [abs_nonneg (F.sign*F.axis.1),abs_nonneg (F.sign*F.axis.2)]
      have y : |F.sign*F.axis.2|+|F.sign*F.axis.1|≤1+L := by
        dsimp only [L]
        linarith only [abs_nonneg F.axis.1,abs_nonneg F.axis.2]
      simp only [abs_mul] at y
      nlinarith only [mul_le_mul_of_nonneg_right x (abs_nonneg e.1),
        mul_le_mul_of_nonneg_right y (abs_nonneg e.2)]

private theorem inverse_ray_distance_bound (F : Frame) :
    ∃ C>0, ∀ a b, rayDistance a b≤C*rayDistance (F.ray a) (F.ray b) := by
  obtain ⟨C,pos,vectorBound⟩ := inverse_distance_bound F
  refine ⟨C,pos,?_⟩
  intro a b
  let orig (r : Ray) : Point := (r.origin.1-F.origin.1,r.origin.2-F.origin.2)
  have p (r : Ray) : F.point r.origin=
      (F.target.1+(F.vector (orig r)).1,F.target.2+(F.vector (orig r)).2) := rfl
  have physicalEq : distance (orig a) (orig b)=distance a.origin b.origin := by
    dsimp [orig,distance]
    congr 2 <;> ring
  have mappedEq : distance (F.vector (orig a)) (F.vector (orig b))=
      distance (F.point a.origin) (F.point b.origin) := by
    rw [p,p]
    dsimp [distance]
    congr 2 <;> ring
  have origin := vectorBound (orig a) (orig b)
  rw [physicalEq,mappedEq] at origin
  change distance a.origin b.origin + distance a.direction b.direction≤
    C*(distance (F.point a.origin) (F.point b.origin)+distance (F.vector a.direction) (F.vector b.direction))
  rw [mul_add]
  exact add_le_add origin (vectorBound a.direction b.direction)

private theorem unfolded_state_near {o : Point} {h u v T S δ : ℝ}
    (δpos : 0<δ) (small : δ≤1) (angle : |v-u|<δ) (time : |S-T|<δ) :
    rayDistance ⟨advance o (h,v) S,(h,v)⟩ ⟨advance o (h,u) T,(h,u)⟩ ≤
      (|h|+|u|+|T|+2)*δ := by
  have vBound : |v|≤|u|+1 := by
    calc
      |v| = |u+(v-u)| := by rw [add_sub_cancel]
      _ ≤ |u|+|v-u| := abs_add_le _ _
      _ ≤ |u|+1 := add_le_add le_rfl (angle.le.trans small)
  have x : (advance o (h,v) S).1-(advance o (h,u) T).1=(S-T)*h := by
    dsimp [advance]
    ring
  have y : (advance o (h,v) S).2-(advance o (h,u) T).2=(S-T)*v+T*(v-u) := by
    dsimp [advance]
    ring
  change |(advance o (h,v) S).1-(advance o (h,u) T).1|+
    |(advance o (h,v) S).2-(advance o (h,u) T).2|+(|h-h|+|v-u|)≤_
  rw [x,y,abs_mul,sub_self,abs_zero,zero_add]
  have first := mul_le_mul_of_nonneg_right time.le (abs_nonneg h)
  have second := mul_le_mul time.le vBound (abs_nonneg v) δpos.le
  have third := mul_le_mul_of_nonneg_left angle.le (abs_nonneg T)
  have yBound := abs_add_le ((S-T)*v) (T*(v-u))
  rw [abs_mul,abs_mul] at yBound
  nlinarith only [first,second,third,yBound,angle.le]

/-- A clear interior prefix that continues a closed word near an
aim also approaches the physical position and direction of that word. -/
theorem same_word_state_persists {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u : ℝ} {word : List (Fin n)} {a : Ray} {allowed : ℝ → Prop}
    (path : ClosedFollows ms word ⟨o,(h,u)⟩ a)
    (available : HoldsNear u (fun v => allowed v → ∃ b, ClearPrefix ms ⟨o,(h,v)⟩ word b))
    {ε : ℝ} (pos : 0<ε) :
    HoldsNear u (fun v => allowed v → ∃ b, Follows ms word ⟨o,(h,v)⟩ b ∧ rayDistance b a<ε) := by
  obtain ⟨T,atT⟩ := exists_closed_checkpoint path
  let F := frame (word.map ms)
  obtain ⟨C,cPos,bound⟩ := inverse_ray_distance_bound F
  let M := |h|+|u|+|T|+2
  have mPos : 0<M := by dsimp only [M]; positivity
  let δ := min 1 (ε/(C*M+1))
  have denom : 0<C*M+1 := by positivity
  have dPos : 0<δ := lt_min zero_lt_one (div_pos pos denom)
  have small : δ≤1 := min_le_left _ _
  have target : C*(M*δ)<ε := by
    have le : δ*(C*M+1)≤ε := (le_div_iff₀ denom).mp (min_le_right _ _)
    nlinarith only [le,dPos]
  obtain ⟨δ',ddPos,tracked⟩ := nearby_checkpoint atT dPos available
  refine ⟨min δ δ',lt_min dPos ddPos,?_⟩
  intro v close accept
  obtain ⟨b,before,clear,atBefore,time⟩ := tracked v (close.trans_le (min_le_right _ _)) accept
  have estimate := bound b a
  change rayDistance b a≤C*rayDistance ((frame (word.map ms)).ray b) ((frame (word.map ms)).ray a) at estimate
  rw [atBefore.ray_eq,atT.ray_eq] at estimate
  exact ⟨b,clear.follows,(estimate.trans (mul_le_mul_of_nonneg_left
    (unfolded_state_near dPos small (close.trans_le (min_le_left _ _)) time) cPos.le)).trans_lt target⟩

theorem swap_point (z : Point) : swapAxes.point z=(z.2,z.1) := by
  apply Prod.ext <;> simp [swapAxes,Frame.point,Frame.vector]

theorem swap_ray_distance (a b : Ray) :
    rayDistance (swapAxes.ray a) (swapAxes.ray b)=rayDistance a b := by
  change distance (swapAxes.point a.origin) (swapAxes.point b.origin)+
    distance (swapAxes.vector a.direction) (swapAxes.vector b.direction)=_
  rw [swap_point,swap_point,swap_vector,swap_vector]
  dsimp [rayDistance,distance]
  ring

/-- At a source off the exceptional rays, ordinary paths with the
same finite word approximate both the launch and its final state. -/
theorem generic_closed_state_approximation {n : ℕ} {ms : Fin n → Mirror}
    {o v : Point} {word : List (Fin n)} {a : Ray} (moving : v≠(0,0))
    (outside : ∀ j, o∉(ms j).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay o pair)
    (path : ClosedFollows ms word ⟨o,v⟩ a) :
    ∀ ε>0, ∃ (w : Point) (b : Ray), distance w v<ε ∧ w≠(0,0) ∧
      Follows ms word ⟨o,w⟩ b ∧ rayDistance b a<ε := by
  have inChart {ms : Fin n → Mirror} {s : Point} {h u : ℝ} {stop : Ray}
      (axis : h≠0)
      (outside : ∀ j, s∉(ms j).closedSegment)
      (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
      (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay s pair)
      (path : ClosedFollows ms word ⟨s,(h,u)⟩ stop) (ε : ℝ) (pos : 0<ε) :
      ∃ w, |w-u|<ε ∧ ∃ b, Follows ms word ⟨s,(h,w)⟩ b ∧ rayDistance b stop<ε := by
    obtain ⟨σ,nz,near⟩ := generic_closed_prefix_persists axis outside disjoint generic path
    obtain ⟨δ,dPos,states⟩ := same_word_state_persists path near pos
    obtain ⟨w,close,side⟩ := choose_on_side (u := u) (lt_min pos dPos) nz
    exact ⟨w,close.trans_le (min_le_left _ _),states w (close.trans_le (min_le_right _ _)) side⟩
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
      fun member => outside j ((map_closedSegment F o (ms j)).mp member)
    have mappedDisjoint (i j : Fin n) (ne : i≠j) :
        Disjoint (scene i).closedSegment (scene j).closedSegment :=
      (map_disjoint F (ms i) (ms j)).mpr (disjoint i j ne)
    obtain ⟨s,near,b,ordinary,close⟩ := inChart vertical mappedOutside mappedDisjoint
      (MirrorTipFrame.generic_source_under_frame F ms o generic) mapped ε pos
    let w : Point := (s,v.2)
    have movingW : w≠(0,0) := fun zero => vertical (congrArg Prod.snd zero)
    have rayMap : F.ray ⟨o,w⟩=⟨F.point o,(v.2,s)⟩ := by
      change Ray.mk (F.point o) (swapAxes.vector w)=_
      rw [swap_vector]
    rw [←rayMap] at ordinary
    obtain ⟨z,eq,ordinary⟩ := MirrorEndpointFrame.unmap_follows F ordinary
    rw [eq,swap_ray_distance] at close
    exact ⟨w,z,by simpa [w,distance] using near,movingW,ordinary,close⟩
  · have original : ClosedFollows ms word ⟨o,(v.1,v.2)⟩ a := by simpa only [Prod.eta] using path
    obtain ⟨s,near,b,ordinary,close⟩ := inChart horizontal outside disjoint generic original ε pos
    exact ⟨(v.1,s),b,by simpa [distance] using near,fun zero => horizontal (congrArg Prod.fst zero),
      ordinary,close⟩

private theorem linear_le_of_approximations {z : Point} (α β M : ℝ)
    (approx : ∀ ε>0, ∃ w : Point, distance w z<ε ∧ α*w.1+β*w.2≤M) :
    α*z.1+β*z.2≤M := by
  by_contra! tooHigh
  let L := 1+|α|+|β|
  let gap := α*z.1+β*z.2-M
  let ε := gap/L
  have lPos : 0<L := by dsimp only [L]; positivity
  have gPos : 0<gap := sub_pos.mpr tooHigh
  obtain ⟨w,close,bound⟩ := approx ε (div_pos gPos lPos)
  have x : α*(z.1-w.1)≤|α| * |w.1-z.1| := by
    rw [abs_sub_comm w.1 z.1,←abs_mul]
    exact le_abs_self _
  have y : β*(z.2-w.2)≤|β| * |w.2-z.2| := by
    rw [abs_sub_comm w.2 z.2,←abs_mul]
    exact le_abs_self _
  have displacement : gap≤L*distance w z := by
    dsimp only [gap,L,distance]
    nlinarith only [x,y,bound,abs_nonneg (w.1-z.1),abs_nonneg (w.2-z.2),
      mul_nonneg (abs_nonneg α) (abs_nonneg (w.2-z.2)),
      mul_nonneg (abs_nonneg β) (abs_nonneg (w.1-z.1))]
  have room := (lt_div_iff₀ lPos).mp close
  exact room.not_ge (by simpa only [mul_comm L] using displacement)

open TrapezoidBase

/-- In the normalized obtuse trap with a generic source, every
reflecting-tip state obeys the closed bounds of the ordinary trap
region. Every transverse tilted hit still has inward incidence. -/
theorem generic_reflecting_trap_region_and_incidence {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0)∈(ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {v : Point} {word : List (Fin n)} {a : Ray} (moving : v≠(0,0))
    (path : ClosedFollows ms word ⟨(x,y),v⟩ a) :
    let upper := min K (max (ms Q).startPoint.2 (ms Q).endPoint.2)
    ((q*upper)/p≤a.origin.2 ∧ a.origin.2≤K ∧ p*a.origin.2≤a.origin.1 ∧
      p*K≤a.origin.1 ∧ a.origin.1≤q*upper) ∧
    ∀ {i : Fin n} {t : ℝ} {k : ℝ}, ClosedFirst ms a i t →
      (k=p ∨ k=q) → side (ms i) k 0 → 0<k*sideValue k a.direction := by
  let upper := min K (max (ms Q).startPoint.2 (ms Q).endPoint.2)
  have outside (i : Fin n) : (x,y)∉(ms i).closedSegment := by
    intro member
    rcases complete i with rfl | rfl | rfl | rfl
    · exact left.ne (sub_eq_zero.mp (ObtuseDirectTipAim.side_at_closed_point pLine member)).symm
    · exact right.ne (sub_eq_zero.mp (ObtuseDirectTipAim.side_at_closed_point qLine member))
    · exact below.ne (ObtuseDirectTipAim.level_at_closed_point nearLine member)
    · exact (below.trans levels).ne (ObtuseDirectTipAim.level_at_closed_point farLine member)
  have noOrdinary : ¬∃ w : Point, w≠(0,0) ∧ Escapes ms ⟨(x,y),w⟩ :=
    fun openEscape => trapped ((generic_source_escape_existence_agrees ms P (x,y)
      outside disjoint generic).mpr openEscape)
  have approximate {word : List (Fin n)} {z : Ray}
      (path : ClosedFollows ms word ⟨(x,y),v⟩ z) (ε : ℝ) (pos : 0<ε) :
      ∃ (w : Point) (b : Ray) (r : ℕ → Ray) (idx : ℕ → Fin n) (time : ℕ → ℝ),
        rayDistance b z<ε ∧ r 0=⟨(x,y),w⟩ ∧ Follows ms word ⟨(x,y),w⟩ b ∧
        ∀ j, First ms (r j) (idx j) (time j) ∧ r (j+1)=afterHit (r j) (ms (idx j)) (time j) := by
    obtain ⟨w,b,_,moves,ordinary,close⟩ :=
      generic_closed_state_approximation moving outside disjoint generic path ε pos
    obtain ⟨r,idx,time,start,steps⟩ := MirrorWordAvoidance.infinite_path ms ⟨(x,y),w⟩ moves
      (fun escape => noOrdinary ⟨w,moves,escape⟩)
    exact ⟨w,b,r,idx,time,close,start,ordinary,steps⟩
  have position (ε : ℝ) (pos : 0<ε) :
      ∃ z : Point, distance z a.origin<ε ∧
        (q*upper)/p≤z.2 ∧ z.2≤K ∧ p*z.2≤z.1 ∧ p*K≤z.1 ∧ z.1≤q*upper := by
    obtain ⟨w,b,r,idx,time,close,start,ordinary,steps⟩ := approximate path ε pos
    have state := MirrorWordAvoidance.agrees_with_trace ordinary disjoint r idx time start steps
    have region := ObtuseTrapRegion.trap_region ms P Q C D p q H K x y pneg qpos wide
      height below levels left right complete pLine qLine nearLine farLine apex disjoint noOrdinary
      r idx time (congrArg Ray.origin start) steps word.length 0 le_rfl (steps word.length).1.1.1.le
    rw [state] at region
    simp only [advance,zero_mul,add_zero] at region
    exact ⟨b.origin,(le_add_of_nonneg_right (by unfold distance; positivity)).trans_lt close,
      region.1.le,region.2.1,region.2.2.1,region.2.2.2.1.le,region.2.2.2.2.le⟩
  constructor
  · have lowerY := linear_le_of_approximations (z := a.origin) 0 (-1) (-(q*upper/p)) (by
      intro ε pos
      obtain ⟨z,close,bound,_,_,_,_⟩ := position ε pos
      exact ⟨z,close,by linarith only [bound]⟩)
    have upperY := linear_le_of_approximations (z := a.origin) 0 1 K (by
      intro ε pos
      obtain ⟨z,close,_,bound,_,_,_⟩ := position ε pos
      exact ⟨z,close,by simpa using bound⟩)
    have sideBound := linear_le_of_approximations (z := a.origin) (-1) p 0 (by
      intro ε pos
      obtain ⟨z,close,_,_,bound,_,_⟩ := position ε pos
      exact ⟨z,close,by linarith only [bound]⟩)
    have lowerX := linear_le_of_approximations (z := a.origin) (-1) 0 (-(p*K)) (by
      intro ε pos
      obtain ⟨z,close,_,_,_,bound,_⟩ := position ε pos
      exact ⟨z,close,by linarith only [bound]⟩)
    have upperX := linear_le_of_approximations (z := a.origin) 1 0 (q*upper) (by
      intro ε pos
      obtain ⟨z,close,_,_,_,_,bound⟩ := position ε pos
      exact ⟨z,close,by simpa using bound⟩)
    exact ⟨by linarith only [lowerY],by simpa using upperY,by linarith only [sideBound],
      by linarith only [lowerX],by simpa using upperX⟩
  · intro i t k first named line
    let after := afterHit a (ms i) t
    have departure : k*after.direction.1+(-(k*k))*after.direction.2≤0 := by
      apply linear_le_of_approximations
      intro ε pos
      obtain ⟨w,b,r,idx,time,close,start,ordinary,steps⟩ :=
        approximate (append_first path first) ε pos
      obtain ⟨c,τ,before,contact,endState⟩ := MirrorSlopePaths.split_last ordinary
      have state := MirrorWordAvoidance.agrees_with_trace before disjoint r idx time start steps
      have actual := (steps word.length).1
      rw [state] at actual
      obtain ⟨active,_⟩ := first_unique disjoint actual contact
      have inward := ObtuseTiltSwitches.inward_incidence ms P Q C D p q H K x y pneg qpos wide
        height below levels left right complete pLine qLine nearLine farLine apex disjoint noOrdinary
        r idx time (congrArg Ray.origin start) steps word.length
      have useLine : side (ms (idx word.length)) k 0 := active.symm ▸ line
      have signed : 0<k*sideValue k c.direction := by
        rw [←state]
        rcases named with rfl | rfl
        · exact inward.1 useLine
        · exact inward.2 useLine
      have turned : k*sideValue k b.direction<0 := by
        rw [endState]
        change k*sideValue k (reflected (ms i) c.direction)<0
        rw [own_turn line,mul_neg]
        exact neg_lt_zero.mpr signed
      refine ⟨b.direction,(le_add_of_nonneg_left (by unfold distance; positivity)).trans_lt close,?_⟩
      dsimp only [sideValue] at turned
      nlinarith only [turned]
    have leave : k*sideValue k after.direction≤0 := by
      dsimp only [sideValue]
      nlinarith only [departure]
    change k*sideValue k (reflected (ms i) a.direction)≤0 at leave
    rw [own_turn line,mul_neg] at leave
    have nonnegative : 0≤k*sideValue k a.direction := neg_nonpos.mp leave
    have kNonzero : k≠0 := named.elim (fun eq => eq.symm ▸ pneg.ne) (fun eq => eq.symm ▸ qpos.ne')
    have rate : sideValue k a.direction≠0 := by
      intro zero
      have tan : (ms i).tangent.1=k*(ms i).tangent.2 := by
        dsimp [Mirror.tangent]
        rw [line.1,line.2]
        ring
      apply first.1.2.2
      unfold Mirror.sideRate
      rw [tan,show a.direction.1*(ms i).tangent.2-a.direction.2*(k*(ms i).tangent.2)=
        sideValue k a.direction*(ms i).tangent.2 by dsimp [sideValue]; ring,zero,zero_mul]
    exact lt_of_le_of_ne nonnegative (mul_ne_zero kNonzero rate).symm

private theorem linear_bound_during_flight {r : Ray} {s T α β M : ℝ}
    (start : α*r.origin.1+β*r.origin.2≤M)
    (finish : let z := advance r.origin r.direction T; α*z.1+β*z.2≤M)
    (nonnegative : 0≤s) (beforeEnd : s≤T) :
    let z := advance r.origin r.direction s; α*z.1+β*z.2≤M := by
  let rate := α*r.direction.1+β*r.direction.2
  have atTime (u : ℝ) :
      let z := advance r.origin r.direction u
      α*z.1+β*z.2=α*r.origin.1+β*r.origin.2+u*rate := by
    dsimp [advance,rate]
    ring
  change α*(advance r.origin r.direction T).1+β*(advance r.origin r.direction T).2≤M at finish
  change α*(advance r.origin r.direction s).1+β*(advance r.origin r.direction s).2≤M
  rw [atTime T] at finish
  rw [atTime s]
  by_cases increasing : 0≤rate
  · linarith only [finish,mul_le_mul_of_nonneg_right beforeEnd increasing]
  · linarith only [start,mul_nonpos_of_nonneg_of_nonpos nonnegative (le_of_not_ge increasing)]

/-- All flights of a reflecting-tip trajectory in a generic-source
trap stay in the closed region. At a tilted contact the corresponding
incidence inequality is strict. -/
theorem generic_reflecting_trap_confined {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) (p q H K x y : ℝ) (pneg : p<0) (qpos : 0<q) (wide : 1+p*q≤0)
    (height : 0<y) (below : y<H) (levels : H<K) (left : p*y<x) (right : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (pLine : side (ms P) p 0) (qLine : side (ms Q) q 0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (apex : (0,0)∈(ms P).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (generic : ∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay (x,y) pair)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    {v : Point} (r : ℕ → Ray) (idx : ℕ → Fin n) (time : ℕ → ℝ)
    (initial : r 0=⟨(x,y),v⟩)
    (steps : ∀ j, ClosedFirst ms (r j) (idx j) (time j) ∧
      r (j+1)=afterHit (r j) (ms (idx j)) (time j)) :
    ∀ j, (∀ s, 0≤s → s≤time j →
      let z := advance (r j).origin (r j).direction s
      let upper := min K (max (ms Q).startPoint.2 (ms Q).endPoint.2)
      (q*upper)/p≤z.2 ∧ z.2≤K ∧ p*z.2≤z.1 ∧ p*K≤z.1 ∧ z.1≤q*upper) ∧
      (idx j=P → 0<p*sideValue p (r j).direction) ∧
      (idx j=Q → 0<q*sideValue q (r j).direction) := by
  have moving : v≠(0,0) := by
    intro zero
    have cross := (steps 0).1.1.2.2
    rw [initial] at cross
    exact cross (by simp [Mirror.sideRate,zero])
  have confined (j : ℕ) :=
    generic_reflecting_trap_region_and_incidence ms P Q C D p q H K x y pneg qpos wide
      height below levels left right complete pLine qLine nearLine farLine apex disjoint generic trapped moving
      (by simpa only [initial,Nat.zero_add] using
        ObtuseReflectingTiltRuns.indexed_closed_block r idx time steps 0 j)
  intro j
  refine ⟨?_,fun onP => (confined j).2 (k := p) (steps j).1 (.inl rfl) (onP.symm ▸ pLine),
    fun onQ => (confined j).2 (k := q) (steps j).1 (.inr rfl) (onQ.symm ▸ qLine)⟩
  intro s sPos sEarly
  have start := (confined j).1
  have finish := (confined (j+1)).1
  rw [(steps j).2] at finish
  let upper := min K (max (ms Q).startPoint.2 (ms Q).endPoint.2)
  let z := advance (r j).origin (r j).direction s
  let b := advance (r j).origin (r j).direction (time j)
  change (q*upper)/p≤b.2 ∧ b.2≤K ∧ p*b.2≤b.1 ∧ p*K≤b.1 ∧ b.1≤q*upper at finish
  change (q*upper)/p≤z.2 ∧ z.2≤K ∧ p*z.2≤z.1 ∧ p*K≤z.1 ∧ z.1≤q*upper
  have lowerY := linear_bound_during_flight
    (r := r j) (α := 0) (β := -1) (M := -(q*upper/p))
    (by linarith only [start.1]) (by change 0*b.1+(-1)*b.2≤_; linarith only [finish.1]) sPos sEarly
  have upperY := linear_bound_during_flight
    (r := r j) (α := 0) (β := 1) (M := K)
    (by simpa using start.2.1) (by change 0*b.1+1*b.2≤_; simpa using finish.2.1) sPos sEarly
  have leftLine := linear_bound_during_flight
    (r := r j) (α := -1) (β := p) (M := 0)
    (by linarith only [start.2.2.1]) (by change (-1)*b.1+p*b.2≤_; linarith only [finish.2.2.1]) sPos sEarly
  have lowerX := linear_bound_during_flight
    (r := r j) (α := -1) (β := 0) (M := -(p*K))
    (by linarith only [start.2.2.2.1])
    (by change (-1)*b.1+0*b.2≤_; linarith only [finish.2.2.2.1]) sPos sEarly
  have upperX := linear_bound_during_flight
    (r := r j) (α := 1) (β := 0) (M := q*upper)
    (by simpa using start.2.2.2.2) (by change 1*b.1+0*b.2≤_; simpa using finish.2.2.2.2) sPos sEarly
  exact ⟨by change 0*z.1+(-1)*z.2≤-(q*upper/p) at lowerY; linarith only [lowerY],
    by simpa [z] using upperY,
    by change (-1)*z.1+p*z.2≤0 at leftLine; linarith only [leftLine],
    by change (-1)*z.1+0*z.2≤-(p*K) at lowerX; linarith only [lowerX],
    by simpa [z] using upperX⟩

#print axioms generic_reflecting_trap_confined
#print axioms generic_reflecting_trap_region_and_incidence
#print axioms same_word_state_persists
#print axioms generic_closed_state_approximation

end OMA.S_mo_286155.ObtuseReflectingStateClosure
