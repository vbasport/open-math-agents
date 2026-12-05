import ObtuseTerminalCopyPacking

namespace OMA.S_mo_286155.ObtuseParallelFlightShadows

open MirrorTipConventions MirrorEndpointEvents TrapezoidBase
open ObtuseReflectingEndpointNeighborhood ObtuseRotatingRepeatBound MirrorWordUnfold

/-- Time at which a flight with vertical velocity `dy` reaches
the height of `p` when it starts on the horizontal line at `height`. -/
noncomputable def shadowTime (height dy : ℝ) (p : Point) : ℝ :=
  (p.2-height)/dy

/-- The horizontal launch coordinate that sends a parallel flight
through the point `p`. -/
noncomputable def projectedStart (height dx dy : ℝ) (p : Point) : ℝ :=
  p.1-shadowTime height dy p*dx

/-- The starting coordinates from which the mirror can be hit
transversely during the open flight. The height restriction clips
the mirror to the part lying strictly within the flight. -/
def FlightShadow (m : Mirror) (height dx dy duration : ℝ) : Set ℝ :=
  {x | m.sideRate (dx,dy)≠0 ∧ ∃ p∈m.closedSegment,
    0<shadowTime height dy p ∧ shadowTime height dy p<duration ∧
      projectedStart height dx dy p=x}

theorem early_contact_iff_flight_shadow {m : Mirror} {height dx dy duration x : ℝ}
    (vertical : dy≠0) :
    (∃ s, s<duration ∧ ClosedContact ⟨(x,height),(dx,dy)⟩ m s) ↔
      x∈FlightShadow m height dx dy duration := by
  constructor
  · rintro ⟨s,early,positive,member,cross⟩
    let p := advance (x,height) (dx,dy) s
    have shadow : shadowTime height dy p=s := by
      dsimp [shadowTime,p,advance]
      rw [add_sub_cancel_left,mul_div_cancel_right₀ _ vertical]
    exact ⟨cross,p,member,by rwa [shadow],by rwa [shadow],by
      dsimp only [projectedStart]; rw [shadow]; dsimp [p,advance]; ring⟩
  · rintro ⟨cross,p,member,positive,early,projected⟩
    let s := shadowTime height dy p
    have place : advance (x,height) (dx,dy) s=p := by
      apply Prod.ext
      · change x+s*dx=p.1
        change p.1-s*dx=x at projected
        linarith only [projected]
      · change height+s*dy=p.2
        dsimp [s,shadowTime]
        rw [div_mul_cancel₀ _ vertical,add_sub_cancel]
    exact ⟨s,early,positive,place.symm ▸ member,cross⟩

/-- A whole launch band clears the open flight whenever it is
disjoint from every mirror's projected shadow. -/
def FlightBandClear {n : ℕ} (ms : Fin n → Mirror) (height dx dy duration : ℝ)
    (band : Set ℝ) : Prop :=
  ∀ i, Disjoint band (FlightShadow (ms i) height dx dy duration)

private theorem transverse_to_base {m : Mirror} {h dx dy : ℝ}
    (baseLine : base m h) (vertical : dy≠0) :
    m.sideRate (dx,dy)≠0 := by
  have flat : m.tangent.2=0 := by simp [Mirror.tangent,baseLine.1,baseLine.2]
  have tangent : m.tangent.1≠0 := by
    intro zero
    exact m.nondegenerate (Prod.ext (sub_eq_zero.mp zero).symm (baseLine.1.trans baseLine.2.symm))
  dsimp [Mirror.sideRate]
  rw [flat,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero vertical tangent)

private theorem first_after_clear_band {n : ℕ} {ms : Fin n → Mirror}
    {height target dx dy duration x : ℝ} {band : Set ℝ} {i : Fin n}
    (vertical : dy≠0) (positive : 0<duration) (level : height+duration*dy=target)
    (baseLine : base (ms i) target)
    (remaining : FlightBandClear ms height dx dy duration band)
    (inside : x∈band) (landing : (x+duration*dx,target)∈(ms i).closedSegment) :
    ClosedFirst ms ⟨(x,height),(dx,dy)⟩ i duration := by
  refine ⟨⟨positive,?_,transverse_to_base baseLine vertical⟩,?_⟩
  · change (x+duration*dx,height+duration*dy)∈(ms i).closedSegment
    rwa [level]
  · intro j t early hit
    exact Set.disjoint_left.mp (remaining j) inside ((early_contact_iff_flight_shadow vertical).mp ⟨t,early,hit⟩)

private theorem affine_between {x h : ℝ} {k N : ℕ} (early : k≤N) :
    x+2*(k:ℝ)*h∈Set.Icc (min x (x+2*N*h)) (max x (x+2*N*h)) := by
  have order : (k:ℝ)≤N := by exact_mod_cast early
  have nonnegative : 0≤(k:ℝ) := Nat.cast_nonneg _
  by_cases forward : 0≤h
  · have gain := mul_nonneg nonnegative forward
    have bound := mul_le_mul_of_nonneg_right order forward
    exact ⟨(min_le_left _ _).trans (by linarith only [gain]),
      (show x+2*(k:ℝ)*h≤x+2*N*h by linarith only [bound]).trans (le_max_right _ _)⟩
  · have back := mul_nonpos_of_nonneg_of_nonpos nonnegative (le_of_not_ge forward)
    have bound := mul_le_mul_of_nonpos_right order (le_of_not_ge forward)
    exact ⟨(min_le_right _ _).trans (by linarith only [bound]),
      (show x+2*(k:ℝ)*h≤x by linarith only [back]).trans (le_max_left _ _)⟩

private theorem segment_between_end_landings {m : Mirror} {H a b x : ℝ}
    (line : base m H) (left : (a,H)∈m.closedSegment) (right : (b,H)∈m.closedSegment)
    (inside : x∈Set.Icc (min a b) (max a b)) : (x,H)∈m.closedSegment := by
  obtain ⟨firstLow,firstHigh⟩ := (ObtuseCornerReduction.horizontal_closed line a).mp left
  obtain ⟨lastLow,lastHigh⟩ := (ObtuseCornerReduction.horizontal_closed line b).mp right
  exact (ObtuseCornerReduction.horizontal_closed line x).mpr
    ⟨(le_min firstLow lastLow).trans inside.1,inside.2.trans (max_le firstHigh lastHigh)⟩

/-- A block of parallel round trips can be certified by its first
and last landings on each mirror and two shadow-free launch bands.
The final point is obtained from the exact arithmetic drift. -/
theorem parallel_round_trips_of_clear_bands {n : ℕ} (ms : Fin n → Mirror) (C D : Fin n)
    {H K τ x dx dy : ℝ} (last : ℕ)
    (positive : 0<τ) (vertical : dy≠0) (levels : H+τ*dy=K)
    (lower : base (ms C) H) (upper : base (ms D) K)
    (upFree : FlightBandClear ms H dx dy τ
      (Set.Icc (min x (x+2*(last:ℝ)*(τ*dx))) (max x (x+2*(last:ℝ)*(τ*dx)))))
    (downFree : FlightBandClear ms K dx (-dy) τ
      (Set.Icc (min (x+τ*dx) (x+τ*dx+2*(last:ℝ)*(τ*dx)))
        (max (x+τ*dx) (x+τ*dx+2*(last:ℝ)*(τ*dx)))))
    (upperFirst : (x+τ*dx,K)∈(ms D).closedSegment)
    (upperLast : (x+τ*dx+2*(last:ℝ)*(τ*dx),K)∈(ms D).closedSegment)
    (lowerFirst : (x+2*(τ*dx),H)∈(ms C).closedSegment)
    (lowerLast : (x+2*(τ*dx)+2*(last:ℝ)*(τ*dx),H)∈(ms C).closedSegment) :
    ClosedFollows ms (blocksThrough (fun _ => [D,C]) (last+1))
      ⟨(x,H),(dx,dy)⟩ ⟨(x+2*((last+1:ℕ):ℝ)*(τ*dx),H),(dx,dy)⟩ := by
  let hop := τ*dx
  let up (k : ℕ) : Ray := ⟨(x+2*(k:ℝ)*hop,H),(dx,dy)⟩
  let down (k : ℕ) : Ray := ⟨(x+hop+2*(k:ℝ)*hop,K),(dx,-dy)⟩
  have downLevels : K+τ*(-dy)=H := by linarith only [levels]
  have firstUp (k : ℕ) (early : k≤last) : ClosedFirst ms (up k) D τ := by
    apply first_after_clear_band vertical positive levels upper upFree (affine_between early)
    rw [show x+2*(k:ℝ)*hop+τ*dx=x+hop+2*(k:ℝ)*hop by dsimp [hop]; ring]
    exact segment_between_end_landings upper upperFirst upperLast (affine_between early)
  have firstDown (k : ℕ) (early : k≤last) : ClosedFirst ms (down k) C τ := by
    apply first_after_clear_band (neg_ne_zero.mpr vertical) positive downLevels lower downFree (affine_between early)
    rw [show x+hop+2*(k:ℝ)*hop+τ*dx=x+2*hop+2*(k:ℝ)*hop by dsimp [hop]; ring]
    exact segment_between_end_landings lower lowerFirst lowerLast (affine_between early)
  have landsUp (k : ℕ) : afterHit (up k) (ms D) τ=down k := by
    dsimp [afterHit,up,down]
    rw [reflected_base upper]
    congr 1
    apply Prod.ext
    · dsimp [advance,hop]; ring
    · exact levels
  have landsDown (k : ℕ) : afterHit (down k) (ms C) τ=up (k+1) := by
    dsimp [afterHit,up,down]
    rw [reflected_base lower,neg_neg]
    congr 1
    apply Prod.ext
    · dsimp [advance,hop]; rw [Nat.cast_succ]; ring
    · exact downLevels
  have path (k : ℕ) (early : k≤last+1) :
      ClosedFollows ms (blocksThrough (fun _ => [D,C]) k) (up 0) (up k) := by
    induction k with
    | zero => exact .nil _
    | succ k ih =>
      have index : k≤last := by omega
      have upPath := append_first (ih (by omega)) (firstUp k index)
      rw [landsUp] at upPath
      have downPath := append_first upPath (firstDown k index)
      rw [landsDown] at downPath
      simpa only [blocksThrough,List.append_assoc,List.singleton_append] using downPath
  simpa [up] using path (last+1) le_rfl

private theorem mix_positive {a b θ : ℝ} (low : 0≤θ) (high : θ≤1) (first : 0<a) (last : 0<b) :
    0<(1-θ)*a+θ*b := by
  rcases eq_or_lt_of_le low with zero | pos
  · simp [←zero,first]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr high) first.le) (mul_pos pos last)

/-- A tilted mirror's blocked launch positions for a fixed flight
form an interval. In particular, along a nonzero horizontal drift,
the blocked round indices are consecutive whenever they exist. -/
theorem flight_shadow_interval {m : Mirror} {height dx dy duration x y θ : ℝ}
    (low : 0≤θ) (high : θ≤1)
    (first : x∈FlightShadow m height dx dy duration)
    (last : y∈FlightShadow m height dx dy duration) :
    (1-θ)*x+θ*y∈FlightShadow m height dx dy duration := by
  obtain ⟨cross,p,⟨a,aLow,aHigh,aEq⟩,pPositive,pEarly,pProjection⟩ := first
  obtain ⟨_,q,⟨b,bLow,bHigh,bEq⟩,qPositive,qEarly,qProjection⟩ := last
  let mix := (1-θ)*a+θ*b
  let z := advance m.startPoint m.tangent mix
  have paramLow : 0≤mix :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr high) aLow) (mul_nonneg low bLow)
  have paramHigh : mix≤1 := by
    have left := mul_le_mul_of_nonneg_left aHigh (sub_nonneg.mpr high)
    have right := mul_le_mul_of_nonneg_left bHigh low
    dsimp [mix]
    linarith only [left,right]
  have time : shadowTime height dy z=(1-θ)*shadowTime height dy p+θ*shadowTime height dy q := by
    rw [aEq,bEq]
    dsimp [z,mix,shadowTime,advance]
    ring
  have projection : projectedStart height dx dy z=
      (1-θ)*projectedStart height dx dy p+θ*projectedStart height dx dy q := by
    dsimp only [projectedStart]
    rw [time,aEq,bEq]
    dsimp [z,mix,advance]
    ring
  refine ⟨cross,z,⟨mix,paramLow,paramHigh,rfl⟩,?_,?_,by rw [projection,pProjection,qProjection]⟩
  · rw [time]
    exact mix_positive low high pPositive qPositive
  · have remaining := mix_positive low high (sub_pos.mpr pEarly) (sub_pos.mpr qEarly)
    rw [time]
    linarith only [remaining]

/-- When starts are an arithmetic progression, a mirror cannot
block two rounds while leaving a round between them clear. -/
theorem blocked_rounds_interval {m : Mirror} {height dx dy duration x drift a b r : ℝ}
    (ar : a≤r) (rb : r≤b)
    (start : x+a*drift∈FlightShadow m height dx dy duration)
    (ending : x+b*drift∈FlightShadow m height dx dy duration) :
    x+r*drift∈FlightShadow m height dx dy duration := by
  rcases eq_or_lt_of_le (ar.trans rb) with same | ordered
  · have equal : r=a := by linarith only [same,ar,rb]
    simpa only [equal] using start
  let θ := (r-a)/(b-a)
  have positive := sub_pos.mpr ordered
  have low : 0≤θ := div_nonneg (sub_nonneg.mpr ar) positive.le
  have high : θ≤1 := by
    apply (div_le_iff₀ positive).mpr
    rw [one_mul]
    linarith only [rb]
  have equation : θ*(b-a)=r-a := div_mul_cancel₀ _ positive.ne'
  have mix := flight_shadow_interval low high start ending
  have value : (1-θ)*(x+a*drift)+θ*(x+b*drift)=x+r*drift := by
    calc
      _ = x+(a+θ*(b-a))*drift := by ring
      _ = _ := by rw [equation]; ring
  exact value ▸ mix

private theorem prefix_velocity_components {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {u : ℝ} {word : List (Fin n)} {a : Ray}
    (path : ClosedFollows ms word ⟨o,(1,u)⟩ a) :
    let A := wordLinear (word.map ms)
    a.direction.1=A.a+A.b*u ∧ a.direction.2=A.sign*(A.a*u-A.b) := by
  let A := wordLinear (word.map ms)
  let v := a.direction
  have transform := (closed_unfolded path).1
  have hX : A.a*v.1-A.sign*A.b*v.2=1 := congrArg Prod.fst transform
  have hY : A.b*v.1+A.sign*A.a*v.2=u := congrArg Prod.snd transform
  have energyX := congrArg (fun s : ℝ => s*v.1) A.unit
  have orientation := congrArg (fun s : ℝ => s*v.2) A.handed
  have outputX := congrArg (fun s : ℝ => A.a*s) hX
  have outputY := congrArg (fun s : ℝ => A.b*s) hY
  have outputY' := congrArg (fun s : ℝ => A.sign*A.a*s) hY
  have outputX' := congrArg (fun s : ℝ => A.sign*A.b*s) hX
  have energyY' := congrArg (fun s : ℝ => s*(A.sign*A.sign*v.2)) A.unit
  change v.1=A.a+A.b*u ∧ v.2=A.sign*(A.a*u-A.b)
  exact ⟨by nlinarith only [outputX,outputY,energyX],
    by nlinarith only [outputY',outputX',energyY',orientation]⟩

private theorem affine_value_le {a b lo hi u upper : ℝ} (inside : u∈Set.Icc lo hi)
    (left : a+b*lo≤upper) (right : a+b*hi≤upper) : a+b*u≤upper := by
  by_cases positive : 0≤b
  · linarith only [right,mul_le_mul_of_nonneg_left inside.2 positive]
  · linarith only [left,mul_le_mul_of_nonpos_left inside.1 (le_of_not_ge positive)]

/-- Endpoint checks in a launch interval bound the length of every
consecutive horizontal run after a fixed prefix, including tip hits.
A uniform nonzero drift can be checked without tracing each slope. -/
theorem horizontal_run_bound_on_slope_interval {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {lo hi u H K drift vertical spread σ : ℝ} {word flatWord : List (Fin n)} {a b : Ray}
    (inside : u∈Set.Icc lo hi) (levels : H<K) (direction : σ=1 ∨ σ= -1)
    (path : ClosedFollows ms word ⟨o,(1,u)⟩ a) (noHit : flatWord≠[])
    (flat : ClosedFollows ms flatWord a b) (horizontal : ∀ i∈flatWord, base (ms i) H ∨ base (ms i) K)
    (extent : |b.origin.1-a.origin.1|≤spread)
    (driftEnds : let A := wordLinear (word.map ms)
      drift≤σ*(A.a+A.b*lo) ∧ drift≤σ*(A.a+A.b*hi))
    (verticalEnds : let A := wordLinear (word.map ms)
      |A.a*lo-A.b|≤vertical ∧ |A.a*hi-A.b|≤vertical) :
    ((flatWord.length:ℝ)-1)*(K-H)*drift≤spread*vertical := by
  let A := wordLinear (word.map ms)
  obtain ⟨vX,vY⟩ := prefix_velocity_components path
  have lower : drift≤σ*(A.a+A.b*u) := by
    have h := affine_value_le (a := -(σ*A.a)) (b := -(σ*A.b)) inside
      (upper := -drift) (by linarith only [driftEnds.1]) (by linarith only [driftEnds.2])
    linarith only [h]
  have hX : drift≤ |a.direction.1| := by
    rw [←vX] at lower
    rcases direction with rfl | rfl
    · exact (by simpa only [one_mul] using lower : drift≤a.direction.1).trans (le_abs_self _)
    · exact (by simpa only [neg_one_mul] using lower : drift≤ -a.direction.1).trans (neg_le_abs _)
  have high : A.a*u-A.b≤vertical := by
    have h := affine_value_le (a := -A.b) (b := A.a) (upper := vertical) inside
      (by linarith only [(abs_le.mp verticalEnds.1).2])
      (by linarith only [(abs_le.mp verticalEnds.2).2])
    linarith only [h]
  have low : -vertical≤A.a*u-A.b := by
    have h := affine_value_le (a := A.b) (b := -A.a) (upper := vertical) inside
      (by linarith only [(abs_le.mp verticalEnds.1).1])
      (by linarith only [(abs_le.mp verticalEnds.2).1])
    linarith only [h]
  have signAbs : |A.sign|=1 := by dsimp [A]; rw [word_sign_parity,abs_pow]; simp
  have hY : |a.direction.2|≤vertical := by rw [vY,abs_mul,signAbs,one_mul]; exact abs_le.mpr ⟨low,high⟩
  have count : (1:ℝ)≤flatWord.length := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun zero => noHit (List.length_eq_zero_iff.mp zero)))
  have factor := mul_nonneg (sub_nonneg.mpr count) (sub_nonneg.mpr levels.le)
  exact (mul_le_mul_of_nonneg_left hX factor).trans
    ((ObtuseReflectingHorizontalAlignment.horizontal_word_length_times_speed levels flat horizontal).trans
      (mul_le_mul extent hY (abs_nonneg _) ((abs_nonneg _).trans extent)))

#print axioms horizontal_run_bound_on_slope_interval
#print axioms flight_shadow_interval
#print axioms blocked_rounds_interval
#print axioms parallel_round_trips_of_clear_bands
#print axioms early_contact_iff_flight_shadow
#print axioms first_after_clear_band

end OMA.S_mo_286155.ObtuseParallelFlightShadows
