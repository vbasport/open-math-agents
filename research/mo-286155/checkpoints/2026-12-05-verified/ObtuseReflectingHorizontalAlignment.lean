import ObtuseReflectingTiltRuns

namespace OMA.S_mo_286155.ObtuseReflectingHorizontalAlignment

open TrapezoidBase ObtuseWedgePhase MirrorWordUnfold MirrorTipConventions MirrorEndpointEvents

private theorem closed_base_height {m : Mirror} {r : Ray} {h t : ℝ}
    (line : base m h) (hit : ClosedContact r m t) :
    (advance r.origin r.direction t).2=h := by
  obtain ⟨s,_,_,point⟩ := hit.2.1
  rw [point]
  simp [advance,Mirror.tangent,line.1,line.2]

/-- Reflect the source across the mirrors in the order the ray hits them. -/
noncomputable def virtualSource : List Mirror → Point → Point
  | [], source => source
  | m::rest, source => virtualSource rest (ObtuseTwoGlue.image m source)

/-- The physical ray after a finite word lies on the straight line
from the corresponding virtual source. -/
theorem virtual_source_line {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {start stop : Ray} (path : ClosedFollows ms word start stop) :
    ∃ T≥0, stop.origin=advance (virtualSource (word.map ms) start.origin) stop.direction T := by
  have continued {origin : Point} {U : ℝ} (past : 0≤U)
      (aligned : start.origin=advance origin start.direction U) :
      ∃ T≥0, stop.origin=advance (virtualSource (word.map ms) origin) stop.direction T := by
    induction path generalizing origin U with
    | nil r => exact ⟨U,past,aligned⟩
    | @hit i t rest r a first tail ih =>
      let next := afterHit r (ms i) t
      have transport : next.origin=advance origin r.direction (U+t) := by
        change advance r.origin r.direction t=_
        rw [aligned]
        apply Prod.ext <;> dsimp only [advance] <;> ring
      have revised : next.origin=advance (ObtuseTwoGlue.image (ms i) origin) next.direction (U+t) := by
        calc
          next.origin = ObtuseTwoGlue.image (ms i) next.origin :=
            (ObtuseTwoGlue.image_fixes_closed (ms i) next.origin first.1.2.1).symm
          _ = ObtuseTwoGlue.image (ms i) (advance origin r.direction (U+t)) :=
            congrArg (ObtuseTwoGlue.image (ms i)) transport
          _ = _ := ObtuseTwoGlue.image_advance (ms i) origin r.direction (U+t)
      exact ih (add_nonneg past first.1.1.le) revised
  exact continued le_rfl (by simp [advance])

private theorem time_between_levels {m : Mirror} {r : Ray} {H K c t : ℝ}
    (levels : H<K) (fromCap : r.origin.2=H ∨ r.origin.2=K)
    (toCap : c=H ∨ c=K) (line : base m c) (hit : ClosedContact r m t) :
    t * |r.direction.2|=K-H := by
  have contact : r.origin.2+t*r.direction.2=c := closed_base_height line hit
  have travel : c-r.origin.2=t*r.direction.2 := by linarith only [contact]
  have different : c≠r.origin.2 := by
    intro same
    have stopped : t*r.direction.2=0 := by linarith only [travel,same]
    have vertical := (mul_eq_zero.mp stopped).resolve_left hit.1.ne'
    have flat : m.tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
    exact hit.2.2 (by simp [Mirror.sideRate,vertical,flat])
  have spacing : |c-r.origin.2|=K-H := by
    rcases fromCap with fromH | fromK <;> rcases toCap with toH | toK
    · exact (different (toH.trans fromH.symm)).elim
    · rw [fromH,toK,abs_of_pos (sub_pos.mpr levels)]
    · rw [fromK,toH,abs_sub_comm,abs_of_pos (sub_pos.mpr levels)]
    · exact (different (toK.trans fromK.symm)).elim
  rw [travel,abs_mul,abs_of_pos hit.1] at spacing
  exact spacing

private theorem horizontal_word_time {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} {H K : ℝ} (levels : H<K)
    (path : ClosedFollows ms word r a)
    (flat : ∀ i∈word, base (ms i) H ∨ base (ms i) K)
    (countsFirst : Bool) (start : countsFirst=true → r.origin.2=H ∨ r.origin.2=K) :
    ∃ T≥0, a.origin.1=r.origin.1+T*r.direction.1 ∧
      ((word.length:ℝ)-(if countsFirst then 0 else 1))*(K-H)≤T * |r.direction.2| := by
  induction path generalizing countsFirst with
  | nil =>
    refine ⟨0,le_rfl,by ring,?_⟩
    cases countsFirst with
    | false =>
      simp
      linarith only [levels]
    | true => simp
  | @hit i t rest r a first tail ih =>
    obtain ⟨c,line,atCap⟩ : ∃ c : ℝ, base (ms i) c ∧ (c=H ∨ c=K) := by
      rcases flat i List.mem_cons_self with near | far
      · exact ⟨H,near,.inl rfl⟩
      · exact ⟨K,far,.inr rfl⟩
    let next := afterHit r (ms i) t
    have Y : next.origin.2=c := closed_base_height line first.1
    have level : next.origin.2=H ∨ next.origin.2=K :=
      atCap.elim (fun eq => .inl (Y.trans eq)) (fun eq => .inr (Y.trans eq))
    obtain ⟨T,nonnegative,position,count⟩ := ih (fun j mem => flat j (List.mem_cons_of_mem _ mem))
      true (fun _ => level)
    have turn : next.direction=(r.direction.1,-r.direction.2) := by
      change reflected (ms i) r.direction=(r.direction.1,-r.direction.2)
      have law := reflected_base line r.direction.1 r.direction.2
      simpa only [Prod.eta] using law
    change a.origin.1=next.origin.1+T*next.direction.1 at position
    have along : next.origin.1=r.origin.1+t*r.direction.1 := rfl
    have elapsed : (rest.length:ℝ)*(K-H)≤T * |r.direction.2| := by
      change ((rest.length:ℝ)-(if true then 0 else 1))*(K-H)≤T * |next.direction.2| at count
      simpa only [if_true,sub_zero,turn,abs_neg] using count
    refine ⟨t+T,add_nonneg first.1.1.le nonnegative,?_,?_⟩
    · rw [position,along,turn]
      dsimp only
      ring
    · cases countsFirst with
      | false =>
        simp [List.length_cons,Nat.cast_succ]
        linarith only [elapsed,mul_nonneg first.1.1.le (abs_nonneg r.direction.2)]
      | true =>
        have firstLeg := time_between_levels levels (start rfl) atCap line first.1
        simp only [List.length_cons,Nat.cast_succ,if_true,sub_zero]
        linarith only [elapsed,firstLeg]

/-- After the first contact of a horizontal-only run, each leg moves
through the full vertical gap between the horizontal supports. -/
theorem horizontal_word_length_times_speed {n : ℕ} {ms : Fin n → Mirror}
    {word : List (Fin n)} {r a : Ray} {H K : ℝ} (levels : H<K)
    (path : ClosedFollows ms word r a) (flat : ∀ i∈word, base (ms i) H ∨ base (ms i) K) :
    ((word.length:ℝ)-1)*(K-H)* |r.direction.1|≤|a.origin.1-r.origin.1| * |r.direction.2| := by
  obtain ⟨T,time,position,count⟩ := horizontal_word_time levels path flat false (by simp)
  have delta : a.origin.1-r.origin.1=T*r.direction.1 := by linarith only [position]
  have cost : ((word.length:ℝ)-1)*(K-H)≤T * |r.direction.2| := count
  rw [delta,abs_mul,abs_of_nonneg time]
  calc
    _ ≤ (T* |r.direction.2|)* |r.direction.1| := mul_le_mul_of_nonneg_right cost (abs_nonneg _)
    _ = _ := by ring

/-- If an ascending flight starts a run of at least two horizontal
reflections, those first two contacts are far then near. -/
theorem ascending_two_caps {n : ℕ} {ms : Fin n → Mirror} {C D i j : Fin n}
    {r : Ray} {H K t u : ℝ} (levels : H<K)
    (nearLine : base (ms C) H) (farLine : base (ms D) K) (up : 0<r.direction.2)
    (firstCap : i=C ∨ i=D) (secondCap : j=C ∨ j=D)
    (first : ClosedContact r (ms i) t) (second : ClosedContact (afterHit r (ms i) t) (ms j) u) :
    i=D ∧ j=C := by
  have falls {a b : ℝ} (line : base (ms i) a) (next : base (ms j) b) : b<a := by
    let v := afterHit r (ms i) t
    have atFirst : v.origin.2=a := closed_base_height line first
    have atSecond : v.origin.2+u*v.direction.2=b := closed_base_height next second
    have turn := reflected_base line r.direction.1 r.direction.2
    rw [Prod.eta] at turn
    have vertical : v.direction.2= -r.direction.2 := congrArg Prod.snd turn
    rw [atFirst,vertical] at atSecond
    linarith only [atSecond,mul_neg_of_pos_of_neg second.1 (neg_lt_zero.mpr up)]
  rcases firstCap with rfl | rfl
  all_goals rcases secondCap with rfl | rfl
  · exact ((falls nearLine nearLine).false).elim
  · exact (levels.not_ge (falls nearLine farLine).le).elim
  · exact ⟨rfl,rfl⟩
  · exact ((falls farLine farLine).false).elim


private theorem far_then_near_geometry {n : ℕ} {ms : Fin n → Mirror} {C D : Fin n}
    {H K t u : ℝ} {r : Ray}
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (farHit : ClosedContact r (ms D) t) (nearHit : ClosedContact (afterHit r (ms D) t) (ms C) u) :
    let a := afterHit r (ms D) t
    let z := advance a.origin a.direction u
    z.1=r.origin.1+(t+u)*r.direction.1 ∧ (t+u)*r.direction.2=2*K-H-r.origin.2 := by
  let a := afterHit r (ms D) t
  have position : a.origin=advance r.origin r.direction t := rfl
  have turn : a.direction=(r.direction.1,-r.direction.2) := by
    change reflected (ms D) r.direction=(r.direction.1,-r.direction.2)
    have formula := reflected_base farLine r.direction.1 r.direction.2
    simpa only [Prod.eta] using formula
  have atFar : a.origin.2=K := closed_base_height farLine farHit
  have atNear : (advance a.origin a.direction u).2=H := closed_base_height nearLine nearHit
  have before : r.origin.2+t*r.direction.2=K := atFar
  rw [turn] at atNear
  change a.origin.2+u*(-r.direction.2)=H at atNear
  change (advance a.origin a.direction u).1=r.origin.1+(t+u)*r.direction.1 ∧
    (t+u)*r.direction.2=2*K-H-r.origin.2
  refine ⟨?_,by linarith only [atNear,atFar,before]⟩
  rw [turn,position]
  dsimp only [advance]
  ring

/-- If the upward crossing misses the entire near segment and the
return hits it, a near endpoint lies strictly past that first crossing.
This holds when the return itself lands exactly at the endpoint. -/
theorem entry_virtual_endpoint_bound {n : ℕ} {ms : Fin n → Mirror} {C D : Fin n}
    {H K t u T : ℝ} {r : Ray} {o : Point}
    (levels : H<K) (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (below : r.origin.2<H) (up : 0<r.direction.2)
    (elapsed : 0≤T) (aligned : r.origin=advance o r.direction T)
    (farFirst : ClosedFirst ms r D t)
    (nearHit : ClosedContact (afterHit r (ms D) t) (ms C) u) :
    ∃ e : ℝ, (e=(ms C).startPoint.1 ∨ e=(ms C).endPoint.1) ∧ e≠o.1 ∧
      |e-o.1| * r.direction.2≤(2*(K-H)+|2*K-H-o.2|)* |r.direction.1| := by
  let X := r.direction.1
  let Y := r.direction.2
  let s := (H-r.origin.2)/Y
  let before := advance r.origin r.direction s
  let a := afterHit r (ms D) t
  let z := advance a.origin a.direction u
  obtain ⟨loc,flight⟩ := far_then_near_geometry nearLine farLine farFirst.1 nearHit
  change z.1=r.origin.1+(t+u)*X at loc
  change (t+u)*Y=2*K-H-r.origin.2 at flight
  have sPos : 0<s := div_pos (sub_pos.mpr below) up
  have sFlight : s*Y=H-r.origin.2 := div_mul_cancel₀ _ up.ne'
  have beforeH : before.2=H := by
    change r.origin.2+s*Y=H
    linarith only [sFlight]
  have farH : r.origin.2+t*Y=K := closed_base_height farLine farFirst.1
  have sEarlier : s<t := (div_lt_iff₀ up).mpr (by linarith only [farH,levels])
  have missed : (before.1,H)∉(ms C).closedSegment := by
    intro member
    have point : before=(before.1,H) := Prod.ext rfl beforeH
    have onBefore : before ∈ (ms C).closedSegment := point.symm ▸ member
    exact farFirst.2 C s sEarlier ⟨sPos,onBefore,
      ObtuseReflectingFanCapReturn.transverse_to_horizontal nearLine up.ne'⟩
  have returnH : z.2=H := closed_base_height nearLine nearHit
  have returnMember : (z.1,H)∈(ms C).closedSegment := by
    have point : z=(z.1,H) := Prod.ext rfl returnH
    exact point ▸ nearHit.2.1
  obtain ⟨lo,hi⟩ := (ObtuseCornerReduction.horizontal_closed nearLine z.1).mp returnMember
  obtain ⟨e,endpoint,between⟩ : ∃ e : ℝ,
      (e=(ms C).startPoint.1 ∨ e=(ms C).endPoint.1) ∧
      ((before.1<e ∧ e≤z.1) ∨ (z.1≤e ∧ e<before.1)) := by
    by_cases low : before.1<min (ms C).startPoint.1 (ms C).endPoint.1
    · exact ⟨_,min_choice _ _,.inl ⟨low,lo⟩⟩
    have high : max (ms C).startPoint.1 (ms C).endPoint.1<before.1 := by
      by_contra! bound
      exact missed ((ObtuseCornerReduction.horizontal_closed nearLine before.1).mpr
        ⟨le_of_not_gt low,bound⟩)
    exact ⟨_,max_choice _ _,.inr ⟨hi,high⟩⟩
  have x : r.origin.1=o.1+T*X := congrArg Prod.fst aligned
  have y : r.origin.2=o.2+T*Y := congrArg Prod.snd aligned
  have beforeX : before.1=o.1+(T+s)*X := by
    change r.origin.1+s*X=_
    rw [x]
    ring
  have afterX : z.1=o.1+(T+t+u)*X := by rw [loc,x]; ring
  have positiveBefore : 0<T+s := add_pos_of_nonneg_of_pos elapsed sPos
  have positiveAfter : 0<T+t+u := add_pos_of_nonneg_of_pos
    (add_nonneg elapsed farFirst.1.1.le) nearHit.1
  have different : e≠o.1 := by
    intro eq
    rw [eq,beforeX,afterX] at between
    rcases lt_trichotomy X 0 with negative | zero | positive
    · have earlier := mul_neg_of_pos_of_neg positiveBefore negative
      have later := mul_neg_of_pos_of_neg positiveAfter negative
      rcases between with ⟨_,right⟩ | ⟨_,left⟩
      · linarith only [later,right]
      · linarith only [earlier,left]
    · rcases between with ⟨strict,_⟩ | ⟨_,strict⟩ <;> simp [zero] at strict
    · have earlier := mul_pos positiveBefore positive
      have later := mul_pos positiveAfter positive
      rcases between with ⟨left,_⟩ | ⟨right,_⟩
      · linarith only [earlier,left]
      · linarith only [later,right]
  have distance : |z.1-e|≤ |z.1-before.1| := by
    rcases between with ⟨asc,ret⟩ | ⟨ret,asc⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr ret),
          abs_of_nonneg (sub_nonneg.mpr (asc.le.trans ret))]
      linarith only [asc]
    · rw [abs_of_nonpos (sub_nonpos.mpr ret),
          abs_of_nonpos (sub_nonpos.mpr (ret.trans asc.le))]
      linarith only [asc]
  have span : (z.1-before.1)*Y=(2*(K-H))*X := by
    rw [afterX,beforeX]
    calc
      _ = ((t+u)*Y-s*Y)*X := by ring
      _ = _ := by rw [flight,sFlight]; ring
  have gap : |z.1-e| * Y≤2*(K-H)* |X| := by
    have absolute := congrArg abs span
    rw [abs_mul,abs_mul,abs_of_pos up,abs_of_pos (by linarith only [levels] : 0<2*(K-H))]
      at absolute
    exact (mul_le_mul_of_nonneg_right distance up.le).trans_eq absolute
  have full : (z.1-o.1)*Y=(2*K-H-o.2)*X := by
    rw [loc,x]
    calc
      _ = ((t+u)*Y+T*Y)*X := by ring
      _ = _ := by rw [flight,y]; ring
  have scaled : |z.1-o.1| * Y=|2*K-H-o.2| * |X| := by
    have yPos : 0<Y := up
    simpa only [abs_mul,abs_of_pos yPos] using congrArg abs full
  have triangle : |e-o.1|≤ |z.1-e|+|z.1-o.1| := by
    calc
      |e-o.1| = |(e-z.1)+(z.1-o.1)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := by rw [←abs_sub_comm e z.1]; exact abs_add_le _ _
  refine ⟨e,endpoint,different,?_⟩
  calc
    |e-o.1| * Y ≤ (|z.1-e|+|z.1-o.1|)*Y := mul_le_mul_of_nonneg_right triangle up.le
    _ = |z.1-e| * Y+|z.1-o.1| * Y := by ring
    _ ≤ (2*(K-H)+|2*K-H-o.2|)* |X| := by rw [scaled,add_mul]; linarith only [gap]

private theorem high_tilt_departure_speed {n : ℕ} {ms : Fin n → Mirror} {C D : Fin n}
    {p q H K t u clearance : ℝ} {r : Ray}
    (pneg : p<0) (qpos : 0<q) (above : H≤r.origin.2) (up : 0<r.direction.2)
    (startSide : r.origin.1=p*r.origin.2 ∨ r.origin.1=q*r.origin.2)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (farHit : ClosedContact r (ms D) t) (nearHit : ClosedContact (afterHit r (ms D) t) (ms C) u)
    (gaps : let a := afterHit r (ms D) t
      let z := advance a.origin a.direction u
      p*H+clearance≤z.1 ∧ z.1≤q*H-clearance) :
    clearance*r.direction.2≤2*(K-H)* |r.direction.1| := by
  let a := afterHit r (ms D) t
  let z := advance a.origin a.direction u
  change p*H+clearance≤z.1 ∧ z.1≤q*H-clearance at gaps
  obtain ⟨returnX,total⟩ := far_then_near_geometry nearLine farLine farHit nearHit
  change z.1=r.origin.1+(t+u)*r.direction.1 at returnX
  let height := 2*K-H-r.origin.2
  change (t+u)*r.direction.2=height at total
  have heightNonneg : 0≤height :=
    total ▸ mul_nonneg (add_nonneg farHit.1.le nearHit.1.le) up.le
  have heightLe : height≤2*(K-H) := by
    dsimp only [height]
    linarith only [above]
  have displacement : (z.1-r.origin.1)*r.direction.2=height*r.direction.1 := by
    rw [returnX,←total]
    ring
  have distance : |z.1-r.origin.1| * r.direction.2=height* |r.direction.1| := by
    have norm := congrArg abs displacement
    rwa [abs_mul,abs_of_pos up,abs_mul,abs_of_nonneg heightNonneg] at norm
  have lower : clearance≤|z.1-r.origin.1| := by
    rcases startSide with left | right
    · have startLe : r.origin.1≤p*H := left.le.trans
        (mul_le_mul_of_nonpos_left above pneg.le)
      exact (show clearance≤z.1-r.origin.1 by linarith only [startLe,gaps.1]).trans (le_abs_self _)
    · have startLe : q*H≤r.origin.1 :=
        (mul_le_mul_of_nonneg_left above qpos.le).trans right.ge
      have bound : clearance≤-(z.1-r.origin.1) := by linarith only [startLe,gaps.2]
      exact bound.trans (neg_le_abs _)
  calc
    _ ≤ |z.1-r.origin.1| * r.direction.2 := mul_le_mul_of_nonneg_right lower up.le
    _ = height* |r.direction.1| := distance
    _ ≤ _ := mul_le_mul_of_nonneg_right heightLe (abs_nonneg _)

private theorem far_near_first {n : ℕ} {ms : Fin n → Mirror} {C D : Fin n}
    {H K : ℝ} {r stop : Ray} {word : List (Fin n)}
    (levels : H<K) (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (up : 0<r.direction.2) (path : ClosedFollows ms word r stop) (long : 2≤word.length)
    (only : ∀ i∈word, i=C ∨ i=D) :
    ∃ t u, ClosedFirst ms r D t ∧ ClosedContact (afterHit r (ms D) t) (ms C) u := by
  cases path with
  | nil => simp at long
  | @hit i t rest r stop first tail =>
    have head := only i List.mem_cons_self
    cases tail with
    | nil => simp at long
    | @hit j u rest next stop second tail =>
      have secondChoice := only j (List.mem_cons_of_mem i List.mem_cons_self)
      obtain ⟨rfl,rfl⟩ := ascending_two_caps levels nearLine farLine up
        head secondChoice first.1 second.1
      exact ⟨t,u,first,second.1⟩

private theorem horizontal_start_moves {n : ℕ} {ms : Fin n → Mirror} {C D : Fin n}
    {H K : ℝ} {r stop : Ray} {word : List (Fin n)}
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (path : ClosedFollows ms word r stop) (nonempty : word≠[])
    (only : ∀ i∈word, i=C ∨ i=D) :
    r.direction.2≠0 := by
  cases path with
  | nil => contradiction
  | @hit i t rest r stop first tail =>
    rcases only i List.mem_cons_self with rfl | rfl
    · intro zero
      have flat : (ms i).tangent.2=0 := by simp [Mirror.tangent,nearLine.1,nearLine.2]
      exact first.1.2.2 (by simp [Mirror.sideRate,zero,flat])
    · intro zero
      have flat : (ms i).tangent.2=0 := by simp [Mirror.tangent,farLine.1,farLine.2]
      exact first.1.2.2 (by simp [Mirror.sideRate,zero,flat])

/-- An inward tilt departure is either ascending or already bounded
away from vertical in horizontal-to-vertical speed ratio. -/
theorem inward_tilt_departure {m : Mirror} {r : Ray} {p q k t : ℝ}
    (line : side m k 0) (onSide : k=p ∨ k=q) (hit : ClosedContact r m t)
    (incidence : 0<k*sideValue k r.direction) :
    let a := afterHit r m t
    (a.origin.1=p*a.origin.2 ∨ a.origin.1=q*a.origin.2) ∧
      (0<a.direction.2 ∨ min |p| |q| * |a.direction.2|≤ |a.direction.1|) := by
  let a := afterHit r m t
  have atSide : a.origin.1=k*a.origin.2 := by
    change (advance r.origin r.direction t).1=k*(advance r.origin r.direction t).2
    exact sub_eq_zero.mp (ObtuseDirectTipAim.side_at_closed_point line hit.2.1)
  have minSide : min |p| |q|≤ |k| := by
    rcases onSide with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨onSide.elim (fun left => .inl (left ▸ atSide)) (fun right => .inr (right ▸ atSide)),?_⟩
  by_cases upward : 0<a.direction.2
  · exact .inl upward
  · right
    by_contra! steep
    have angle := steep.trans_le (mul_le_mul_of_nonneg_right minSide (abs_nonneg _))
    exact upward (ObtuseSteepCapEntry.steep_tilt_points_up line incidence angle)

/-- After a fixed prefix from a fixed source, every subsequent
horizontal-only block has a bound uniform over launch directions.
An endpoint aligned with the virtual source cannot admit the block. -/
theorem horizontal_length_after_prefix {n : ℕ} {ms : Fin n → Mirror}
    (word : List (Fin n)) (source : Point) {C D : Fin n}
    {p q H K clearance width : ℝ}
    (pneg : p<0) (qpos : 0<q) (levels : H<K)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (clearancePos : 0<clearance) (widthNonneg : 0≤width)
    (leftGap : p*H+clearance≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (rightGap : max (ms C).startPoint.1 (ms C).endPoint.1≤q*H-clearance) :
    ∃ bound : ℝ, 1≤bound ∧ ∀ {v : Point} {r stop : Ray} {horizontal : List (Fin n)},
      ClosedFollows ms word ⟨source,v⟩ r →
      (0<r.direction.2 ∨ min |p| |q| * |r.direction.2|≤ |r.direction.1|) →
      (H≤r.origin.2 → r.origin.1=p*r.origin.2 ∨ r.origin.1=q*r.origin.2) →
      ClosedFollows ms horizontal r stop → (∀ i∈horizontal, i=C ∨ i=D) →
      |stop.origin.1-r.origin.1|≤width → (horizontal.length:ℝ)≤bound := by
  let V := virtualSource (word.map ms) source
  let gap := K-H
  let separation (e : ℝ) := if e=V.1 then 1 else |e-V.1|
  let δ := min (separation (ms C).startPoint.1) (separation (ms C).endPoint.1)
  let rise := 2*gap+|2*K-H-V.2|
  let η := min (min |p| |q|) (min (clearance/(2*gap)) (δ/rise))
  have gapPos : 0<gap := sub_pos.mpr levels
  have doublePos : 0<2*gap := mul_pos (by norm_num) gapPos
  have risePos : 0<rise := add_pos_of_pos_of_nonneg doublePos (abs_nonneg _)
  have sepPos (e : ℝ) : 0<separation e := by
    by_cases equal : e=V.1
    · simp [separation,equal]
    · simpa only [separation,if_neg equal] using abs_pos.mpr (sub_ne_zero.mpr equal)
  have δpos : 0<δ := lt_min (sepPos _) (sepPos _)
  have ηpos : 0<η := lt_min (lt_min (abs_pos.mpr pneg.ne) (abs_pos.mpr qpos.ne'))
    (lt_min (div_pos clearancePos doublePos) (div_pos δpos risePos))
  have weightPos : 0<gap*η := mul_pos gapPos ηpos
  let bound := 1+width/(gap*η)
  have boundPos : 1≤bound := le_add_of_nonneg_right (div_nonneg widthNonneg weightPos.le)
  refine ⟨bound,boundPos,?_⟩
  intro v r stop horizontal path departure highSide block only room
  by_cases long : 2≤horizontal.length
  · have moving : r.direction.2≠0 :=
      horizontal_start_moves nearLine farLine block (by intro empty; simp [empty] at long) only
    have verticalPos : 0< |r.direction.2| := abs_pos.mpr moving
    have slope : η* |r.direction.2|≤ |r.direction.1| := by
      rcases departure with up | already
      · rw [abs_of_pos up]
        obtain ⟨t,u,first,second⟩ := far_near_first levels nearLine farLine up block long only
        have lower : η≤δ/rise := (min_le_right _ _).trans (min_le_right _ _)
        have upper : η≤clearance/(2*gap) := (min_le_right _ _).trans (min_le_left _ _)
        by_cases below : r.origin.2<H
        · obtain ⟨T,elapsed,aligned⟩ := virtual_source_line path
          obtain ⟨e,isEnd,different,close⟩ := entry_virtual_endpoint_bound levels nearLine farLine
            below up elapsed aligned first second
          have sep : δ≤separation e := by
            rcases isEnd with eq | eq
            · rw [eq]; exact min_le_left _ _
            · rw [eq]; exact min_le_right _ _
          change e≠V.1 at different
          have nearest : δ≤ |e-V.1| := by simpa only [separation,if_neg different] using sep
          have projected : δ*r.direction.2≤rise* |r.direction.1| :=
            (mul_le_mul_of_nonneg_right nearest up.le).trans close
          have ratio : (δ/rise)*r.direction.2≤ |r.direction.1| := by
            rw [div_mul_eq_mul_div]
            apply (div_le_iff₀ risePos).mpr
            simpa only [mul_comm |r.direction.1| rise] using projected
          exact (mul_le_mul_of_nonneg_right lower up.le).trans ratio
        · have high := le_of_not_gt below
          let z := advance (afterHit r (ms D) t).origin (afterHit r (ms D) t).direction u
          have point : z=(z.1,H) := Prod.ext rfl (closed_base_height nearLine second)
          have onNear : (z.1,H) ∈ (ms C).closedSegment := by
            rw [←point]
            exact second.2.1
          obtain ⟨lo,hi⟩ := (ObtuseCornerReduction.horizontal_closed nearLine z.1).mp onNear
          have speed := high_tilt_departure_speed pneg qpos high up (highSide high) nearLine farLine
            first.1 second ⟨leftGap.trans lo,hi.trans rightGap⟩
          have ratio : (clearance/(2*gap))*r.direction.2≤ |r.direction.1| := by
            rw [div_mul_eq_mul_div]
            apply (div_le_iff₀ doublePos).mpr
            simpa only [mul_comm |r.direction.1| (2*gap)] using speed
          exact (mul_le_mul_of_nonneg_right upper up.le).trans ratio
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) verticalPos.le).trans already
    let count := (horizontal.length:ℝ)-1
    have countNonneg : 0≤count := sub_nonneg.mpr (by exact_mod_cast (show 1≤horizontal.length by omega))
    have flights := horizontal_word_length_times_speed levels block
      (fun i member => (only i member).elim (fun near => .inl (near.symm ▸ nearLine))
        (fun far => .inr (far.symm ▸ farLine)))
    have cap : (count*(gap*η))* |r.direction.2|≤width* |r.direction.2| := by
      calc
        _ = (count*gap)*(η* |r.direction.2|) := by ring
        _ ≤ (count*gap)* |r.direction.1| :=
          mul_le_mul_of_nonneg_left slope (mul_nonneg countNonneg gapPos.le)
        _ ≤ |stop.origin.1-r.origin.1| * |r.direction.2| := flights
        _ ≤ _ := mul_le_mul_of_nonneg_right room verticalPos.le
    have budget := (le_div_iff₀ weightPos).mpr (le_of_mul_le_mul_right cap verticalPos)
    dsimp only [count] at budget
    dsimp only [bound]
    linarith only [budget]
  · exact (show (horizontal.length:ℝ)≤1 by exact_mod_cast (show horizontal.length≤1 by omega)).trans boundPos

theorem split_trace {n : ℕ} {ms : Fin n → Mirror} {r stop : Ray}
    {priorWord suffix : List (Fin n)} (path : ClosedFollows ms (priorWord++suffix) r stop) :
    ∃ a, ClosedFollows ms priorWord r a ∧ ClosedFollows ms suffix a stop := by
  induction priorWord generalizing r with
  | nil => exact ⟨r,.nil r,path⟩
  | cons i rest ih =>
    change ClosedFollows ms (i::(rest++suffix)) r stop at path
    cases path with
    | hit first tail =>
      obtain ⟨a,before,after⟩ := ih tail
      exact ⟨a,.hit first before,after⟩

private theorem last_tagged {α : Type*} (tag : α → Bool) (word : List α) :
    (∀ i∈word, ¬tag i) ∨
    ∃ priorWord i suffix, word=(priorWord++[i])++suffix ∧ tag i ∧ (∀ j∈suffix, ¬tag j) := by
  induction word with
  | nil => exact .inl (by simp)
  | cons i rest ih =>
    rcases ih with none | ⟨priorWord,j,suffix,path,hasTag,tail⟩
    · by_cases marked : tag i
      · exact .inr ⟨[],i,rest,rfl,marked,none⟩
      · exact .inl (by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro marked none)
    · exact .inr ⟨i::priorWord,j,suffix,congrArg (List.cons i) path,hasTag,tail⟩

private theorem bound_of_mem {α : Type*} (f : α → ℕ) {items : List α} {item : α}
    (member : item∈items) : f item≤((items.map f).foldr max 0) := by
  induction items with
  | nil => simp at member
  | cons first rest ih =>
    change f item≤max (f first) ((rest.map f).foldr max 0)
    rcases List.mem_cons.mp member with same | inside
    · exact same ▸ le_max_left _ _
    · exact (ih inside).trans (le_max_right _ _)

/-- Local bounds after every tilted prefix give a uniform bound
on the number of first hits for any fixed tilted-hit budget. -/
theorem uniform_length_for_tilt_budget {n : ℕ} (ms : Fin n → Mirror) (source : Point)
    (tag : Fin n → Bool)
    (boundedBlock : ∀ priorWord : List (Fin n),
      (priorWord=[] ∨ ∃ w i, priorWord=w++[i] ∧ tag i) →
      ∃ B : ℕ, ∀ {v : Point} {a stop : Ray} {suffix : List (Fin n)},
        ClosedFollows ms priorWord ⟨source,v⟩ a → ClosedFollows ms suffix a stop →
        (∀ i∈suffix, ¬tag i) → suffix.length≤B) :
    ∀ N : ℕ, ∃ B : ℕ, ∀ {v : Point} {stop : Ray} {word : List (Fin n)},
      ClosedFollows ms word ⟨source,v⟩ stop → word.countP tag≤N → word.length≤B := by
  classical
  let eligible (priorWord : List (Fin n)) := priorWord=[] ∨ ∃ w i, priorWord=w++[i] ∧ tag i
  have localBound (priorWord : List (Fin n)) :
      ∃ B : ℕ, eligible priorWord → ∀ {v : Point} {a stop : Ray} {suffix : List (Fin n)},
        ClosedFollows ms priorWord ⟨source,v⟩ a → ClosedFollows ms suffix a stop →
        (∀ i∈suffix, ¬tag i) → suffix.length≤B := by
    by_cases allowed : eligible priorWord
    · obtain ⟨B,bound⟩ := boundedBlock priorWord allowed
      exact ⟨B,fun _ => bound⟩
    · exact ⟨0,fun conflict => (allowed conflict).elim⟩
  let B (priorWord : List (Fin n)) := Classical.choose (localBound priorWord)
  have works (priorWord : List (Fin n)) := Classical.choose_spec (localBound priorWord)
  have initial {v : Point} {stop : Ray} {word : List (Fin n)}
      (path : ClosedFollows ms word ⟨source,v⟩ stop) (flat : ∀ i∈word, ¬tag i) :
      word.length≤B [] := works [] (.inl rfl) (.nil _) path flat
  intro N
  induction N with
  | zero =>
    exact ⟨B [],fun path budget => initial path (List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero budget))⟩
  | succ N ih =>
    obtain ⟨before,limit⟩ := ih
    let maxBlock := ((words n (before+1)).map B).foldr max 0
    refine ⟨max (B []) ((before+1)+maxBlock),?_⟩
    intro v stop word path budget
    rcases last_tagged tag word with flat | ⟨priorWord,i,suffix,division,hasTag,tail⟩
    · exact (initial path flat).trans (le_max_left _ _)
    · subst word
      obtain ⟨a,beforeI,afterI⟩ := split_trace path
      obtain ⟨b,prior,tilt⟩ := split_trace beforeI
      have fewer : priorWord.countP tag≤N := by
        simpa [List.countP_eq_zero.mpr tail,hasTag] using budget
      have short : (priorWord++[i]).length≤before+1 := by simpa using Nat.succ_le_succ (limit prior fewer)
      have tailBound := works (priorWord++[i]) (.inr ⟨priorWord,i,rfl,hasTag⟩) beforeI afterI tail
      have fits : B (priorWord++[i])≤maxBlock := bound_of_mem B (mem_words (before+1) _ short)
      have total : ((priorWord++[i])++suffix).length≤(before+1)+maxBlock := by
        rw [List.length_append]
        exact Nat.add_le_add short (tailBound.trans fits)
      exact total.trans (le_max_right _ _)

private theorem first_horizontal_from_below {n : ℕ} {ms : Fin n → Mirror} {C D : Fin n}
    {H K : ℝ} {r stop : Ray} {word : List (Fin n)}
    (levels : H<K) (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (below : r.origin.2<H) (path : ClosedFollows ms word r stop) (nonempty : word≠[])
    (only : ∀ i∈word, i=C ∨ i=D) :
    0<r.direction.2 := by
  cases path with
  | nil => contradiction
  | @hit i t rest r stop first tail =>
    have rises : r.origin.2<(advance r.origin r.direction t).2 := by
      rcases only i List.mem_cons_self with rfl | rfl
      · exact below.trans_eq (closed_base_height nearLine first.1).symm
      · exact (below.trans levels).trans_eq (closed_base_height farLine first.1).symm
    change r.origin.2<r.origin.2+t*r.direction.2 at rises
    have positive : 0<t*r.direction.2 := by linarith only [rises]
    exact pos_of_mul_pos_right positive first.1.1.le

/-- A bounded family of first-hit paths with inward tilted hits has
uniformly bounded total reflection depth at any fixed tilt count.
The bound ranges over all launch directions from the source. -/
theorem uniform_length_from_inward_tilts {n : ℕ} (ms : Fin n → Mirror) (source : Point)
    (tag : Fin n → Bool) {C D : Fin n} {p q H K clearance width : ℝ}
    (pneg : p<0) (qpos : 0<q) (levels : H<K) (sourceBelow : source.2<H)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (clearancePos : 0<clearance) (widthNonneg : 0≤width)
    (leftGap : p*H+clearance≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (rightGap : max (ms C).startPoint.1 (ms C).endPoint.1≤q*H-clearance)
    (caps : ∀ i, ¬tag i → i=C ∨ i=D)
    (tilts : ∀ {v : Point} {a : Ray} {i : Fin n} {t : ℝ} {w : List (Fin n)},
      ClosedFollows ms w ⟨source,v⟩ a → tag i → ClosedFirst ms a i t →
      ∃ k, (k=p ∨ k=q) ∧ side (ms i) k 0 ∧ 0<k*sideValue k a.direction)
    (confined : ∀ {v : Point} {a stop : Ray} {w tail : List (Fin n)},
      ClosedFollows ms w ⟨source,v⟩ a → ClosedFollows ms tail a stop →
      (∀ i∈tail, ¬tag i) → |stop.origin.1-a.origin.1|≤width) :
    ∀ N : ℕ, ∃ B : ℕ, ∀ {v : Point} {stop : Ray} {word : List (Fin n)},
      ClosedFollows ms word ⟨source,v⟩ stop → word.countP tag≤N → word.length≤B := by
  apply uniform_length_for_tilt_budget ms source tag
  intro w eligible
  obtain ⟨bound,_,controls⟩ := horizontal_length_after_prefix (ms := ms) w source
    pneg qpos levels nearLine farLine clearancePos widthNonneg leftGap rightGap
  obtain ⟨B,larger⟩ := exists_nat_gt bound
  refine ⟨B,?_⟩
  intro v a stop tail path horizontal flat
  have only : ∀ i∈tail, i=C ∨ i=D := fun i member => caps i (flat i member)
  by_cases empty : tail=[]
  · simp [empty]
  have limit : (tail.length:ℝ)≤bound := by
    rcases eligible with initial | ⟨priorWord,i,endWord,marked⟩
    · subst w
      cases path with
      | nil =>
        have up := first_horizontal_from_below levels nearLine farLine sourceBelow horizontal empty only
        exact controls (.nil _) (.inl up) (fun high => (sourceBelow.not_ge high).elim)
          horizontal only (confined (.nil _) horizontal flat)
    · subst w
      obtain ⟨before,prior,one⟩ := split_trace path
      cases one with
      | @hit i t rest before a first nothing =>
        cases nothing with
        | nil =>
          obtain ⟨k,which,line,incidence⟩ := tilts prior marked first
          obtain ⟨high,angle⟩ := inward_tilt_departure line which first.1 incidence
          exact controls path angle (fun _ => high) horizontal only (confined path horizontal flat)
  exact_mod_cast (limit.trans larger.le)


private theorem property_of_origin {n : ℕ} {ms : Fin n → Mirror} {P : Point → Prop}
    {start stop : Ray} {word : List (Fin n)}
    (path : ClosedFollows ms word start stop) (initial : P start.origin)
    (onSegments : ∀ i z, z∈(ms i).closedSegment → P z) : P stop.origin := by
  induction path with
  | nil => exact initial
  | hit first tail ih => exact ih (onSegments _ _ first.1.2.1)

private theorem incidence_of_origin {m : Mirror} {k t : ℝ} {r : Ray}
    (line : side m k 0) (kNonzero : k≠0) (inside : k*sideValue k r.origin≤0)
    (hit : ClosedContact r m t) : 0<k*sideValue k r.direction := by
  have impact := ObtuseDirectTipAim.side_at_closed_point line hit.2.1
  rw [sideValue_advance] at impact
  have motion : sideValue k r.direction≠0 := by
    intro still
    have tangent : m.tangent.1=k*m.tangent.2 := by
      dsimp [Mirror.tangent]
      rw [line.1,line.2]
      ring
    apply hit.2.2
    unfold Mirror.sideRate
    rw [tangent,show r.direction.1*m.tangent.2-r.direction.2*(k*m.tangent.2)=
      sideValue k r.direction*m.tangent.2 by dsimp [sideValue]; ring,still,zero_mul]
  have weighted := congrArg (fun a : ℝ => k*a) impact
  have time : t*(k*sideValue k r.direction)= -(k*sideValue k r.origin) := by
    change k*(sideValue k r.origin+t*sideValue k r.direction)=k*0 at weighted
    linarith only [weighted]
  have productNonneg : 0≤t*(k*sideValue k r.direction) := time.symm ▸ neg_nonneg.mpr inside
  have weightedNonneg : 0≤k*sideValue k r.direction := by
    by_contra! negative
    exact (mul_neg_of_pos_of_neg hit.1 negative).not_ge productNonneg
  exact lt_of_le_of_ne weightedNonneg (mul_ne_zero kNonzero motion).symm

/-- A ray from a source and segments in the closed wedge can contact
a tilted support transversely only from its inward side. -/
theorem closed_wedge_inward_incidence {n : ℕ} {ms : Fin n → Mirror} {source : Point}
    {k : ℝ} {v : Point} {a : Ray} {i : Fin n} {t : ℝ} {word : List (Fin n)}
    (line : side (ms i) k 0) (nonzero : k≠0) (sourceInside : k*sideValue k source≤0)
    (inside : ∀ j z, z∈(ms j).closedSegment → k*sideValue k z≤0)
    (path : ClosedFollows ms word ⟨source,v⟩ a) (hit : ClosedContact a (ms i) t) :
    0<k*sideValue k a.direction :=
  incidence_of_origin line nonzero (property_of_origin path sourceInside inside) hit

/-- If every segment and the source lie in the closed wedge, a
transverse tilted contact necessarily arrives from the inward side.
The uniform depth bound then needs only the near mirror's clearance. -/
theorem uniform_length_in_closed_wedge {ms : Fin 4 → Mirror} {source : Point}
    {p q H K clearance : ℝ} (geo : MirrorInteriorLeg.Layout ms p q H K)
    (pneg : p<0) (qpos : 0<q) (sourceBelow : source.2<H)
    (sourceInside : 0≤sideValue p source ∧ sideValue q source≤0)
    (inWedge : ∀ i z, z∈(ms i).closedSegment → 0≤sideValue p z ∧ sideValue q z≤0)
    (clearancePos : 0<clearance)
    (leftGap : p*H+clearance≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (rightGap : max (ms 2).startPoint.1 (ms 2).endPoint.1≤q*H-clearance) :
    ∀ N : ℕ, ∃ B : ℕ, ∀ {v : Point} {stop : Ray} {word : List (Fin 4)},
      ClosedFollows ms word ⟨source,v⟩ stop →
      word.countP (fun i => decide (i=0 ∨ i=1))≤N → word.length≤B := by
  let tag : Fin 4 → Bool := fun i => decide (i=0 ∨ i=1)
  let extent (i : Fin 4) := |(ms i).startPoint.1|+|(ms i).endPoint.1|
  let radius := |source.1|+extent 0+extent 1+extent 2+extent 3
  have extentNonneg (i : Fin 4) : 0≤extent i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have initialX : |source.1|≤radius := by
    dsimp only [radius]
    linarith only [extentNonneg 0,extentNonneg 1,extentNonneg 2,extentNonneg 3]
  have radiusNonneg : 0≤radius := (abs_nonneg _).trans initialX
  have xBound (i : Fin 4) (z : Point) (member : z∈(ms i).closedSegment) :
      |z.1|≤radius := by
    have endpointSum : extent i≤radius := by
      dsimp only [radius]
      rcases MirrorInteriorLeg.index_values i with rfl | rfl | rfl | rfl <;>
        linarith only [abs_nonneg source.1,extentNonneg 0,extentNonneg 1,
          extentNonneg 2,extentNonneg 3]
    obtain ⟨s,lo,hi,rfl⟩ := member
    have x : (advance (ms i).startPoint (ms i).tangent s).1=
        (1-s)*(ms i).startPoint.1+s*(ms i).endPoint.1 := by
      dsimp [advance,Mirror.tangent]
      ring
    rw [x]
    calc
      _ ≤ |(1-s)*(ms i).startPoint.1|+|s*(ms i).endPoint.1| := abs_add_le _ _
      _ = (1-s)*|(ms i).startPoint.1|+s*|(ms i).endPoint.1| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hi),abs_of_nonneg lo]
      _ ≤ |(ms i).startPoint.1|+|(ms i).endPoint.1| := add_le_add
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [lo]))
        (mul_le_of_le_one_left (abs_nonneg _) hi)
      _ ≤ radius := endpointSum
  have caps (i : Fin 4) (flat : ¬tag i) : i=2 ∨ i=3 := by
    rcases MirrorInteriorLeg.index_values i with zero | one | two | three
    · exact (flat (by simp [tag,zero])).elim
    · exact (flat (by simp [tag,one])).elim
    · exact .inl two
    · exact .inr three
  apply uniform_length_from_inward_tilts ms source tag pneg qpos geo.heights sourceBelow
    geo.near geo.far clearancePos (mul_nonneg (by norm_num : (0:ℝ)≤2) radiusNonneg)
    leftGap rightGap caps
  · intro v a i t w path marked first
    have aInside := property_of_origin path sourceInside inWedge
    have which : i=0 ∨ i=1 := of_decide_eq_true marked
    rcases which with rfl | rfl
    · exact ⟨p,.inl rfl,geo.left,incidence_of_origin geo.left pneg.ne
        (mul_nonpos_of_nonpos_of_nonneg pneg.le aInside.1) first.1⟩
    · exact ⟨q,.inr rfl,geo.right,incidence_of_origin geo.right qpos.ne'
        (mul_nonpos_of_nonneg_of_nonpos qpos.le aInside.2) first.1⟩
  · intro v a stop w tail path block _
    have startBound := property_of_origin path initialX xBound
    have endBound := property_of_origin block startBound xBound
    calc
      |stop.origin.1-a.origin.1| ≤ |stop.origin.1|+|a.origin.1| := abs_sub _ _
      _ ≤ 2*radius := by linarith only [startBound,endBound]

#print axioms entry_virtual_endpoint_bound
#print axioms horizontal_length_after_prefix
#print axioms uniform_length_from_inward_tilts
#print axioms uniform_length_in_closed_wedge

end OMA.S_mo_286155.ObtuseReflectingHorizontalAlignment
