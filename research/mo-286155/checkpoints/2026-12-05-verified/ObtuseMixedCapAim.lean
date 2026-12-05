import ObtuseLongApexEscape

namespace OMA.S_mo_286155.ObtuseMixedCapAim

open MirrorWordUnfold MirrorSlopePaths MirrorSlopeSigns MirrorEndpointEvents
open MirrorTipConventions ObtuseReflectingEndpointNeighborhood
open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg

private noncomputable def scale (h : ℝ) (z : Point) : Point := (h*z.1,h*z.2)
private noncomputable def add (a b : Point) : Point := (a.1+b.1,a.2+b.2)

noncomputable def pairMatrix (p : ℝ) : Orthogonal where
  a := (p*p-1)/(1+p*p)
  b := 2*p/(1+p*p)
  sign := 1
  unit := by
    field_simp [(AcuteCapRates.denom_pos p).ne']
    ring
  handed := one_mul _

noncomputable def heightShift (p : ℝ) : Point :=
  (2*(pairMatrix p).b,-2*(pairMatrix p).a)

/-- The image of the apex through the alternating tilted and
horizontal supports, with the horizontal heights given in order. -/
noncomputable def unfoldedApex (p : ℝ) : List ℝ → Point
  | [] => (0,0)
  | c::tail => add ((pairMatrix p).apply (unfoldedApex p tail)) (scale c (heightShift p))

noncomputable def coefficients (p : ℝ) : ℕ → List Point
  | 0 => []
  | n+1 => heightShift p::(coefficients p n).map (pairMatrix p).apply

private noncomputable def weighted : List Point → List ℝ → Point
  | w::ws,c::cs => add (scale c w) (weighted ws cs)
  | _,_ => (0,0)

private theorem map_weighted (A : Orthogonal) (ws : List Point) (cs : List ℝ) :
    A.apply (weighted ws cs)=weighted (ws.map A.apply) cs := by
  induction ws generalizing cs with
  | nil => cases cs <;> simp [weighted,Orthogonal.apply]
  | cons w ws ih =>
    cases cs with
    | nil => simp [weighted,Orthogonal.apply]
    | cons c cs =>
      simp only [weighted,List.map_cons,←ih cs]
      apply Prod.ext <;> dsimp [add,scale,Orthogonal.apply] <;> ring

/-- The dependence of the unfolded target on the cap heights is
linear. The weights are fixed by the tilt and the number of pairs. -/
theorem unfoldedApex_eq_weighted (p : ℝ) (cs : List ℝ) :
    unfoldedApex p cs=weighted (coefficients p cs.length) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [unfoldedApex,ih,map_weighted]
    apply Prod.ext <;> dsimp [List.length_cons,coefficients,weighted,add] <;> ring

private theorem horizontal_image {m : Mirror} {H : ℝ} (line : base m H) (z : Point) :
    ObtuseTwoGlue.image m z=(z.1,2*H-z.2) := by
  unfold ObtuseTwoGlue.image RaySegmentTest.toward
  rw [reflected_base line]
  apply Prod.ext <;> dsimp [advance]
  · ring
  · rw [line.1]
    ring

private theorem pair_image {left cap : Mirror} {p H : ℝ}
    (tilted : side left p 0) (flat : base cap H) (z : Point) :
    ObtuseTwoGlue.image left (ObtuseTwoGlue.image cap z)=
      add ((pairMatrix p).apply z) (scale H (heightShift p)) := by
  rw [horizontal_image flat,ObtuseTipProjectionPair.image_eq_reflected_of_support tilted,
    AcuteCapRates.reflection tilted]
  have nz := (AcuteCapRates.denom_pos p).ne'
  apply Prod.ext <;> dsimp [add,scale,pairMatrix,heightShift,Orthogonal.apply,
    AcuteCapRates.turn,AcuteCapRates.kick] <;> field_simp [nz] <;> ring

def alternatingWord (caps : List (Fin 4)) : List (Fin 4) :=
  caps.flatMap (fun i => [0,i]) ++ [0]

noncomputable def capHeight (K : ℝ) (i : Fin 4) : ℝ :=
  if i=2 then 1 else K

/-- The formula computes the actual unfolded apex for any sequence
of lower and upper mirror choices. -/
theorem unfoldedApex_matches_word {ms : Fin 4 → Mirror} {p q K : ℝ}
    (geo : Layout ms p q 1 K) (caps : List (Fin 4))
    (valid : ∀ i∈caps, i=2 ∨ i=3) :
    wordPoint ((alternatingWord caps).map ms) (0,0)=unfoldedApex p (caps.map (capHeight K)) := by
  induction caps with
  | nil =>
    change ObtuseTwoGlue.image (ms 0) (0,0)=(0,0)
    rw [ObtuseTipProjectionPair.image_eq_reflected_of_support geo.left]
    simp [reflected,dot]
  | cons i tail ih =>
    have shapes := valid i List.mem_cons_self
    have rest := ih (fun j present => valid j (List.mem_cons_of_mem _ present))
    change ObtuseTwoGlue.image (ms 0)
      (ObtuseTwoGlue.image (ms i) (wordPoint ((alternatingWord tail).map ms) (0,0)))=_
    rw [rest]
    rcases shapes with rfl | rfl
    · simpa [capHeight,unfoldedApex] using pair_image geo.left geo.near (unfoldedApex p (tail.map (capHeight K)))
    · simpa [capHeight,unfoldedApex] using pair_image geo.left geo.far (unfoldedApex p (tail.map (capHeight K)))

private theorem weighted_direction (a b : ℝ) (ws : List Point) (cs : List ℝ) :
    a*(weighted ws cs).1+b*(weighted ws cs).2=
      (List.zipWith (fun w c => c*(a*w.1+b*w.2)) ws cs).sum := by
  induction ws generalizing cs with
  | nil => cases cs <;> simp [weighted]
  | cons w ws ih =>
    cases cs with
    | nil => simp [weighted]
    | cons c cs =>
      simp only [weighted,List.zipWith,List.sum_cons]
      rw [←ih]
      dsimp [add,scale]
      ring

private theorem sum_delta_bounds (ws cs : List ℝ) {H K : ℝ}
    (sizes : ws.length=cs.length)
    (levels : ∀ c∈cs, H≤c ∧ c≤K) :
    (K-H)*(ws.map (fun w => min 0 w)).sum ≤
        (List.zipWith (fun w c => c*w) ws cs).sum-H*ws.sum ∧
      (List.zipWith (fun w c => c*w) ws cs).sum-H*ws.sum ≤
        (K-H)*(ws.map (fun w => max 0 w)).sum := by
  induction ws generalizing cs with
  | nil => cases cs <;> simp_all
  | cons w ws ih =>
    cases cs with
    | nil => simp at sizes
    | cons c cs =>
      obtain ⟨cLo,cHi⟩ := levels c List.mem_cons_self
      obtain ⟨lo,hi⟩ := ih cs (by simpa only [List.length_cons,Nat.succ.injEq] using sizes)
        (fun value present => levels value (List.mem_cons_of_mem _ present))
      have loTerm : (K-H)*min 0 w≤(c-H)*w := by
        rcases le_total w 0 with neg | pos
        · rw [min_eq_right neg]
          exact mul_le_mul_of_nonpos_right (sub_le_sub_right cHi _) neg
        · rw [min_eq_left pos, mul_zero]
          exact mul_nonneg (sub_nonneg.mpr cLo) pos
      have hiTerm : (c-H)*w≤(K-H)*max 0 w := by
        rcases le_total w 0 with neg | pos
        · rw [max_eq_left neg,mul_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr cLo) neg
        · rw [max_eq_right pos]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right cHi _) pos
      simp only [List.zipWith,List.sum_cons,List.map_cons]
      constructor <;> linarith only [lo,hi,loTerm,hiTerm]

noncomputable def projection (a b : ℝ) (z : Point) : ℝ := a*z.1+b*z.2

noncomputable def projectedWeights (p a b : ℝ) (n : ℕ) : List ℝ :=
  (coefficients p n).map (projection a b)

private theorem coefficients_length (p : ℝ) (n : ℕ) : (coefficients p n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coefficients,ih]

private theorem zip_projection (a b : ℝ) (ws : List Point) (cs : List ℝ) :
    List.zipWith (fun w c => c*(a*w.1+b*w.2)) ws cs=
      List.zipWith (fun w c => c*w) (ws.map (projection a b)) cs := by
  induction ws generalizing cs with
  | nil => cases cs <;> rfl
  | cons _ _ ih => cases cs <;> simp [List.zipWith,projection,ih]

private theorem constant_sum (ws : List ℝ) (c : ℝ) :
    (List.zipWith (fun w h => h*w) ws (List.replicate ws.length c)).sum=c*ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons,List.replicate_succ,List.zipWith,List.sum_cons,ih,mul_add]

/-- For any projection, the exact extremal shifts over any cap heights
in `[H,K]` are bounded by sums of the negative and positive weights. -/
theorem projected_apex_bounds {p a b H K : ℝ} {cs : List ℝ}
    (levels : ∀ c∈cs, H≤c ∧ c≤K) :
    let ws := projectedWeights p a b cs.length
    let E := projection a b (unfoldedApex p cs)
    let base := projection a b (unfoldedApex p (List.replicate cs.length H))
    (K-H)*(ws.map (fun w => min 0 w)).sum≤E-base ∧
      E-base≤(K-H)*(ws.map (fun w => max 0 w)).sum := by
  let ws := projectedWeights p a b cs.length
  have size : ws.length=cs.length := by simp [ws,projectedWeights,coefficients_length]
  have eval (ls : List ℝ) (count : ls.length=cs.length) :
      projection a b (unfoldedApex p ls)=(List.zipWith (fun w c => c*w) ws ls).sum := by
    rw [unfoldedApex_eq_weighted]
    change a*(weighted _ _).1+b*(weighted _ _).2=_
    rw [weighted_direction,zip_projection,count]
    rfl
  have nominal : projection a b (unfoldedApex p (List.replicate cs.length H))=H*ws.sum := by
    rw [eval _ List.length_replicate,←size,constant_sum]
  dsimp only
  rw [eval _ rfl,nominal]
  exact sum_delta_bounds ws cs size levels

noncomputable def apexSlopeFor (p : ℝ) (o : Point) (cs : List ℝ) : ℝ :=
  let E := unfoldedApex p cs
  (E.1-o.1)/(o.2-E.2)

/-- The normalized downward aim has a slope difference controlled
by one projection of the unfolded apex shift. -/
theorem adaptive_slope_difference {p : ℝ} {o : Point} {cs ref : List ℝ}
    (referenceBelow : (unfoldedApex p ref).2<o.2)
    (targetBelow : (unfoldedApex p cs).2<o.2) :
    let u := apexSlopeFor p o ref
    (o.2-(unfoldedApex p cs).2)*(apexSlopeFor p o cs-u)=
      projection 1 u (unfoldedApex p cs)-projection 1 u (unfoldedApex p ref) := by
  have rNZ := (sub_pos.mpr referenceBelow).ne'
  have cNZ := (sub_pos.mpr targetBelow).ne'
  dsimp [apexSlopeFor,projection]
  field_simp [rNZ,cNZ]
  ring

/-- A realized alternating word at its adaptive aim ends at the
physical apex, provided it is a point of the last left mirror. -/
theorem realized_adaptive_aim_arrives_at_apex {ms : Fin 4 → Mirror} {p q K : ℝ}
    (geo : Layout ms p q 1 K) (caps : List (Fin 4)) (valid : ∀ i∈caps, i=2 ∨ i=3)
    (apexOnMirror : (0,0)∈(ms 0).closedSegment) {o : Point} {a : Ray}
    (below : (unfoldedApex p (caps.map (capHeight K))).2<o.2)
    (path : ClosedFollows ms (alternatingWord caps)
      ⟨o,(apexSlopeFor p o (caps.map (capHeight K)),-1)⟩ a) :
    a.origin=(0,0) := by
  let E := unfoldedApex p (caps.map (capHeight K))
  let u := apexSlopeFor p o (caps.map (capHeight K))
  let word := alternatingWord caps
  let F := frame (word.map ms)
  let S := o.2-E.2
  have positive : 0<S := sub_pos.mpr below
  obtain ⟨T,chart⟩ := exists_closed_checkpoint path
  have last : some (0:Fin 4)=word.getLast? := by simp [word,alternatingWord]
  have prior := chart.previous_hit 0 last
  have vertex : F.point (0,0)=E := by
    rw [show F.point (0,0)=wordPoint (word.map ms) (0,0) from frame_point _ _]
    exact unfoldedApex_matches_word geo caps valid
  have linePoint : advance o (u,-1) S=E := by
    apply Prod.ext
    · change o.1+S*((E.1-o.1)/S)=E.1
      rw [mul_comm,div_mul_cancel₀ _ positive.ne']
      ring
    · dsimp [advance,S]
      ring
  have copyHit : ClosedContact ⟨o,(u,-1)⟩ (copy ms word 0) S := by
    refine ⟨positive,?_,prior.2.2⟩
    rw [linePoint,←vertex]
    exact (MirrorFrame.map_closedSegment F _ _).mpr apexOnMirror
  have equalTime := closed_contact_time_unique prior copyHit
  apply MirrorFrame.point_inj F
  calc
    F.point a.origin = advance o (u,-1) T := congrArg Ray.origin chart.ray_eq
    _ = E := equalTime.symm ▸ linePoint
    _ = F.point (0,0) := vertex.symm

private abbrev QVec := ℚ × ℚ

private def qrotate (z : QVec) : QVec :=
  ((40/41)*z.1+(9/41)*z.2,(-9/41)*z.1+(40/41)*z.2)

private def qShift : QVec := (-18/41,-80/41)

private def qCoefficients : ℕ → List QVec
  | 0 => []
  | n+1 => qShift::(qCoefficients n).map qrotate

private noncomputable def realPoint (z : QVec) : Point := ((z.1:ℝ),(z.2:ℝ))

private theorem real_rotate (z : QVec) : realPoint (qrotate z)=(pairMatrix (-9)).apply (realPoint z) := by
  apply Prod.ext <;> norm_num [realPoint,qrotate,pairMatrix,Orthogonal.apply]

private theorem real_coefficients (n : ℕ) : (qCoefficients n).map realPoint=coefficients (-9) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qCoefficients,coefficients,List.map_cons,List.map_map]
    congr 1
    · apply Prod.ext <;> norm_num [realPoint,qShift,heightShift,pairMatrix]
    · simp only [←ih,List.map_map,Function.comp_def,real_rotate]

private def qProjection (a b : ℚ) (w : QVec) : ℚ := a*w.1+b*w.2
private def qWeights (a b : ℚ) (n : ℕ) : List ℚ := (qCoefficients n).map (qProjection a b)

private theorem real_weights (a b : ℚ) (n : ℕ) :
    (qWeights a b n).map (Rat.cast : ℚ → ℝ)=projectedWeights (-9) a b n := by
  rw [projectedWeights,←real_coefficients]
  simp only [qWeights,List.map_map,Function.comp_def,qProjection,projection,realPoint,Rat.cast_add,Rat.cast_mul]

private theorem cast_sum (xs : List ℚ) : (xs.sum:ℝ)=(xs.map (Rat.cast : ℚ → ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

private theorem real_nominal (a b : ℚ) (n : ℕ) :
    projection a b (unfoldedApex (-9) (List.replicate n 1))=((qWeights a b n).sum:ℝ) := by
  rw [unfoldedApex_eq_weighted,List.length_replicate]
  change (a:ℝ)*(weighted _ _).1+(b:ℝ)*(weighted _ _).2=_
  rw [weighted_direction,zip_projection]
  change (List.zipWith (fun w c => c*w) (projectedWeights (-9) a b n) (List.replicate n 1)).sum=_
  have size : (projectedWeights (-9) a b n).length=n := by simp [projectedWeights,coefficients_length]
  have repeated : List.replicate n (1:ℝ)=List.replicate (projectedWeights (-9) a b n).length 1 := by
    rw [size]
  rw [repeated,constant_sum,one_mul,←real_weights,←cast_sum]

private theorem real_projection_bounds {cs : List ℝ} {n : ℕ} {a b : ℚ} {K : ℝ}
    (count : cs.length=n) (levels : ∀ c∈cs, 1≤c ∧ c≤K) :
    let ws := qWeights a b n
    let E := projection a b (unfoldedApex (-9) cs)
    (K-1)*((ws.map (fun w => min 0 w)).sum:ℝ) ≤ E-(ws.sum:ℝ) ∧
      E-(ws.sum:ℝ)≤(K-1)*((ws.map (fun w => max 0 w)).sum:ℝ) := by
  have bounds := projected_apex_bounds (p := -9) (a := (a:ℝ)) (b := (b:ℝ)) levels
  dsimp only at bounds ⊢
  rw [count,real_nominal,←real_weights] at bounds
  simpa only [cast_sum,List.map_map,Function.comp_def,Rat.cast_min,Rat.cast_max,Rat.cast_zero] using bounds

open ObtuseDeepTraceExample (source)
open ObtuseDeepApexLimit (apexSlope)
open ObtuseLongApexEscape (longApexSlope)

private def qNominal (n : ℕ) : QVec := ((qWeights 1 0 n).sum,(qWeights 0 1 n).sum)

private theorem nominal_coordinates (n : ℕ) :
    unfoldedApex (-9) (List.replicate n 1)=realPoint (qNominal n) := by
  apply Prod.ext
  · have h := real_nominal 1 0 n
    simpa [projection,realPoint,qNominal] using h
  · have h := real_nominal 0 1 n
    simpa [projection,realPoint,qNominal] using h

private def nominalSlope (n : ℕ) : ℚ :=
  ((qNominal n).1-686/125)/(49/50-(qNominal n).2)

private abbrev slopeData (n : ℕ) (u d M : ℚ) : Prop :=
  nominalSlope n=u ∧ 0<d ∧ 0≤M ∧
    (qNominal n).2+((qWeights 0 1 n).map (fun w => max 0 w)).sum/1000000+d≤49/50 ∧
    -(M*d)≤((qWeights 1 u n).map (fun w => min 0 w)).sum ∧
    ((qWeights 1 u n).map (fun w => max 0 w)).sum≤M*d

private theorem slope_data_sound {n : ℕ} {u d M : ℚ} {K : ℝ} {cs : List ℝ}
    (data : slopeData n u d M) (small : K≤1+1/1000000)
    (ordered : 1≤K) (count : cs.length=n) (levels : ∀ c∈cs, 1≤c ∧ c≤K) :
    (unfoldedApex (-9) cs).2<source.2 ∧
      |apexSlopeFor (-9) source cs-(u:ℝ)|≤(M:ℝ)*(K-1) := by
  obtain ⟨aim,dPos,MNonneg,elevation,errMin,errMax⟩ := data
  let ref : List ℝ := List.replicate n 1
  let R := unfoldedApex (-9) ref
  let E := unfoldedApex (-9) cs
  let Y := ((qWeights 0 1 n).map (fun w => max 0 w)).sum
  have yNonneg : 0≤Y := by
    dsimp only [Y]
    induction qWeights 0 1 n with
    | nil => simp
    | cons w ws ih =>
      exact add_nonneg (le_max_left _ _) ih
  have heightRef : R.2=((qNominal n).2:ℝ) := congrArg Prod.snd (nominal_coordinates n)
  have yBound := (real_projection_bounds (a := 0) (b := 1) count levels).2
  have bound : E.2-R.2≤(K-1)*(Y:ℝ) := by
    simpa [projection,E,heightRef,qNominal,Y] using yBound
  have yNonnegReal : 0≤(Y:ℝ) := by exact_mod_cast yNonneg
  have product : (K-1)*(Y:ℝ)≤(1/1000000:ℝ)*(Y:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [small]) yNonnegReal
  have realElevation : R.2+(Y:ℝ)/1000000+(d:ℝ)≤(49/50:ℝ) := by
    rw [heightRef]
    have cast := (Rat.cast_le (K := ℝ)).mpr elevation
    push_cast at cast
    exact cast
  have denom : (d:ℝ)≤source.2-E.2 := by
    change (d:ℝ)≤(49/50:ℝ)-E.2
    linarith only [bound,product,realElevation]
  have refDen : (d:ℝ)≤source.2-R.2 := by
    change (d:ℝ)≤(49/50:ℝ)-R.2
    linarith only [realElevation,yNonnegReal]
  have positive : (0:ℝ)<(d:ℝ) := by exact_mod_cast dPos
  have below : E.2<source.2 := sub_pos.mp (positive.trans_le denom)
  have referenceBelow : R.2<source.2 := sub_pos.mp (positive.trans_le refDen)
  have nominal : apexSlopeFor (-9) source ref=(u:ℝ) := by
    unfold apexSlopeFor
    rw [show ref=List.replicate n 1 from rfl,nominal_coordinates]
    change ((qNominal n).1-(686/125:ℝ))/((49/50:ℝ)-(qNominal n).2)=(u:ℝ)
    simpa [nominalSlope] using congrArg (fun x : ℚ => (x:ℝ)) aim
  have identity := adaptive_slope_difference referenceBelow below
  change (source.2-E.2)*(apexSlopeFor (-9) source cs-apexSlopeFor (-9) source ref)=_
    at identity
  rw [nominal] at identity
  obtain ⟨lo,hi⟩ := real_projection_bounds (a := 1) (b := u) count levels
  have base : projection 1 (u:ℝ) R=((qWeights 1 u n).sum:ℝ) := by
    simpa only [Rat.cast_one] using real_nominal 1 u n
  have loReal : -(M:ℝ)*(d:ℝ)≤((List.map (fun w => min 0 w) (qWeights 1 u n)).sum:ℝ) := by
    rw [neg_mul]
    exact_mod_cast errMin
  have hiReal : ((List.map (fun w => max 0 w) (qWeights 1 u n)).sum:ℝ)≤(M:ℝ)*(d:ℝ) := by
    exact_mod_cast errMax
  have errLo : -(M:ℝ)*(d:ℝ)*(K-1)≤projection 1 (u:ℝ) E-projection 1 (u:ℝ) R := by
    rw [base,mul_comm (-(M:ℝ)*(d:ℝ))]
    simpa only [Rat.cast_one] using (mul_le_mul_of_nonneg_left loReal (sub_nonneg.mpr ordered)).trans lo
  have errHi : projection 1 (u:ℝ) E-projection 1 (u:ℝ) R≤(M:ℝ)*(d:ℝ)*(K-1) := by
    rw [base,mul_comm ((M:ℝ)*(d:ℝ))]
    simpa only [Rat.cast_one] using hi.trans (mul_le_mul_of_nonneg_left hiReal (sub_nonneg.mpr ordered))
  let error := apexSlopeFor (-9) source cs-(u:ℝ)
  have mag : (source.2-E.2)*|error|≤(M:ℝ)*(d:ℝ)*(K-1) := by
    rw [←abs_of_pos (positive.trans_le denom),←abs_mul,identity]
    apply abs_le.mpr
    exact ⟨by linarith only [errLo],errHi⟩
  have scaled := (mul_le_mul_of_nonneg_right denom (abs_nonneg error)).trans mag
  have scaled' : (d:ℝ)*|error|≤(d:ℝ)*((M:ℝ)*(K-1)) := by
    linarith only [scaled,show (M:ℝ)*(d:ℝ)*(K-1)=(d:ℝ)*((M:ℝ)*(K-1)) by ring]
  exact ⟨below,le_of_not_gt (fun bad => scaled'.not_gt (mul_lt_mul_of_pos_left bad positive))⟩

set_option maxRecDepth 100000 in
private theorem twelve_data : slopeData 12 apexSlope (327/100) 15 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem thirteen_data : slopeData 13 longApexSlope (135/100) 105 := by decide +kernel

/-- In the 25-reflection route a unit change in the cap separation
changes the adaptive downward slope by at most fifteen units. -/
theorem twelve_pair_slope_bound {cs : List ℝ} {K : ℝ}
    (small : K≤1+1/1000000) (ordered : 1≤K) (count : cs.length=12)
    (height : ∀ c∈cs, 1≤c ∧ c≤K) :
    (unfoldedApex (-9) cs).2<source.2 ∧
      |apexSlopeFor (-9) source cs-(apexSlope:ℝ)|≤15*(K-1) := by
  simpa using slope_data_sound twelve_data small ordered count height

/-- The 27-reflection route has an analogous uniform slope bound. -/
theorem thirteen_pair_slope_bound {cs : List ℝ} {K : ℝ}
    (small : K≤1+1/1000000) (ordered : 1≤K) (count : cs.length=13)
    (height : ∀ c∈cs, 1≤c ∧ c≤K) :
    (unfoldedApex (-9) cs).2<source.2 ∧
      |apexSlopeFor (-9) source cs-(longApexSlope:ℝ)|≤105*(K-1) := by
  simpa using slope_data_sound thirteen_data small ordered count height

private noncomputable def tiltTurn (p : ℝ) (v : Point) : Point :=
  AcuteCapRates.turn p v.1 v.2

private noncomputable def forwardPair (p : ℝ) (v : Point) : Point :=
  ((tiltTurn p v).1,-(tiltTurn p v).2)

private noncomputable def outgoingVelocity (p : ℝ) : ℕ → Point → Point
  | 0,v => tiltTurn p v
  | n+1,v => outgoingVelocity p n (forwardPair p v)

private theorem tilt_turn_advance (p : ℝ) (u v : Point) (t : ℝ) :
    tiltTurn p (advance u v t)=advance (tiltTurn p u) (tiltTurn p v) t := by
  apply Prod.ext <;> dsimp [tiltTurn,AcuteCapRates.turn,AcuteCapRates.kick,advance] <;>
    simp only [div_eq_mul_inv] <;> ring

private theorem pair_advance (p : ℝ) (u v : Point) (t : ℝ) :
    forwardPair p (advance u v t)=advance (forwardPair p u) (forwardPair p v) t := by
  simp only [forwardPair,tilt_turn_advance]
  apply Prod.ext
  · rfl
  · dsimp only [advance]
    ring

private theorem outgoing_advance (p : ℝ) (n : ℕ) (u v : Point) (t : ℝ) :
    outgoingVelocity p n (advance u v t)=advance (outgoingVelocity p n u) (outgoingVelocity p n v) t := by
  induction n generalizing u v with
  | zero => exact tilt_turn_advance p u v t
  | succ n ih => simp only [outgoingVelocity,pair_advance,ih]

private theorem velocity_of_realized_word {ms : Fin 4 → Mirror} {p q K : ℝ}
    (geo : Layout ms p q 1 K) (caps : List (Fin 4)) (valid : ∀ i∈caps, i=2 ∨ i=3)
    {r a : Ray} (path : ClosedFollows ms (alternatingWord caps) r a) :
    a.direction=outgoingVelocity p caps.length r.direction := by
  have leftTurn (v : Point) : reflected (ms 0) v=tiltTurn p v := by
    rw [←Prod.eta v,AcuteCapRates.reflection geo.left]
    rfl
  induction caps generalizing r a with
  | nil =>
    change ClosedFollows ms [0] r a at path
    cases path with
    | hit _ rest =>
      cases rest
      exact leftTurn _
  | cons i tail ih =>
    have cap := valid i List.mem_cons_self
    have validTail (j : Fin 4) (present : j∈tail) : j=2 ∨ j=3 :=
      valid j (List.mem_cons_of_mem _ present)
    change ClosedFollows ms (0::i::alternatingWord tail) r a at path
    cases path with
    | hit _ rest =>
      cases rest with
      | hit _ past =>
        rw [ih validTail past]
        dsimp only [List.length_cons,outgoingVelocity,afterHit]
        rcases cap with rfl | rfl
        · rw [←Prod.eta (p := reflected (ms 0) r.direction),reflected_base geo.near,leftTurn]
          rfl
        · rw [←Prod.eta (p := reflected (ms 0) r.direction),reflected_base geo.far,leftTurn]
          rfl

private def qTilt (v : QVec) : QVec :=
  ((40/41)*v.1-(9/41)*v.2,(-9/41)*v.1-(40/41)*v.2)

private def qForward (v : QVec) : QVec := ((qTilt v).1,-(qTilt v).2)

private def qOutgoing : ℕ → QVec → QVec
  | 0,v => qTilt v
  | n+1,v => qOutgoing n (qForward v)

private theorem real_tilt (v : QVec) : realPoint (qTilt v)=tiltTurn (-9) (realPoint v) := by
  apply Prod.ext <;> norm_num [realPoint,qTilt,tiltTurn,AcuteCapRates.turn,AcuteCapRates.kick] <;> ring

private theorem real_forward (v : QVec) : realPoint (qForward v)=forwardPair (-9) (realPoint v) := by
  have turn := real_tilt v
  apply Prod.ext
  · change ((qTilt v).1:ℝ)=(tiltTurn (-9) (realPoint v)).1
    exact congrArg Prod.fst turn
  · change ((-(qTilt v).2:ℚ):ℝ)=-(tiltTurn (-9) (realPoint v)).2
    rw [Rat.cast_neg]
    exact congrArg (fun p : Point => -p.2) turn

private theorem real_outgoing (n : ℕ) (v : QVec) :
    realPoint (qOutgoing n v)=outgoingVelocity (-9) n (realPoint v) := by
  induction n generalizing v with
  | zero => exact real_tilt v
  | succ n ih => rw [qOutgoing,ih,real_forward,outgoingVelocity]

private theorem outgoing_difference {n : ℕ} {u : ℝ} {u0 : ℚ}
    (xCoeff : |(qOutgoing n (1,0)).1|≤1) (yCoeff : |(qOutgoing n (1,0)).2|≤1) :
    let a := outgoingVelocity (-9) n (u,-1)
    let b := qOutgoing n (u0,-1)
    |a.1-(b.1:ℝ)|≤|u-(u0:ℝ)| ∧ |a.2-(b.2:ℝ)|≤|u-(u0:ℝ)| := by
  let b := qOutgoing n (u0,-1)
  have coordinates : (u,(-1:ℝ))=advance ((u0:ℝ),-1) (1,0) (u-u0) := by
    apply Prod.ext <;> dsimp [advance] <;> ring
  have slope : outgoingVelocity (-9) n (u,-1)=
      advance (realPoint b) (realPoint (qOutgoing n (1,0))) (u-u0) := by
    conv_lhs => rw [coordinates,outgoing_advance]
    have base := real_outgoing n (u0,-1)
    have linear := real_outgoing n (1,0)
    norm_num [realPoint] at base linear ⊢
    rw [←base,←linear]
  dsimp only
  rw [slope]
  dsimp [advance,realPoint,b]
  rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_mul]
  constructor
  · have bound : |((qOutgoing n (1,0)).1:ℝ)|≤1 := by exact_mod_cast xCoeff
    simpa only [mul_one] using mul_le_mul_of_nonneg_left bound (abs_nonneg (u-(u0:ℝ)))
  · have bound : |((qOutgoing n (1,0)).2:ℝ)|≤1 := by exact_mod_cast yCoeff
    simpa only [mul_one] using mul_le_mul_of_nonneg_left bound (abs_nonneg (u-(u0:ℝ)))

set_option maxRecDepth 100000 in
private theorem twelve_velocity_data :
    |(qOutgoing 12 (1,0)).1|≤1 ∧ |(qOutgoing 12 (1,0)).2|≤1 ∧
      69/10≤(qOutgoing 12 (apexSlope,-1)).1 ∧
        85/100≤(qOutgoing 12 (apexSlope,-1)).2 ∧ (qOutgoing 12 (apexSlope,-1)).2≤86/100 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem thirteen_velocity_data :
    |(qOutgoing 13 (1,0)).1|≤1 ∧ |(qOutgoing 13 (1,0)).2|≤1 ∧
      17≤(qOutgoing 13 (longApexSlope,-1)).1 ∧
        -27/100≤(qOutgoing 13 (longApexSlope,-1)).2 ∧ (qOutgoing 13 (longApexSlope,-1)).2≤ -1/4 := by
  decide +kernel

private theorem cap_levels {K : ℝ} {caps : List (Fin 4)} (ordered : 1≤K) :
    ∀ c∈caps.map (capHeight K), 1≤c ∧ c≤K := by
  intro c member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  by_cases lower : i=2
  · simpa [capHeight,lower] using ordered
  · simpa [capHeight,lower] using ordered

/-- If a physical reflecting trajectory follows twelve chosen cap
reflections and the last left hit at its adaptive aim, it escapes. The
horizontal mirror heights may differ by at most one millionth. -/
theorem realized_twelve_pair_aim_escapes {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (caps : List (Fin 4)) (count : caps.length=12) (valid : ∀ i∈caps, i=2 ∨ i=3)
    (apexOnMirror : (0,0)∈(ms 0).closedSegment) {a : Ray}
    (path : ClosedFollows ms (alternatingWord caps)
      ⟨source,(apexSlopeFor (-9) source (caps.map (capHeight K)),-1)⟩ a) :
    EscapesWithReflectingTips ms ⟨source,(apexSlopeFor (-9) source (caps.map (capHeight K)),-1)⟩ := by
  let u := apexSlopeFor (-9) source (caps.map (capHeight K))
  obtain ⟨below,aimBound⟩ := twelve_pair_slope_bound small geo.heights.le
    (by simpa only [List.length_map] using count) (cap_levels (caps := caps) geo.heights.le)
  have atApex := realized_adaptive_aim_arrives_at_apex geo caps valid apexOnMirror below path
  have velocity := velocity_of_realized_word geo caps valid path
  rw [count] at velocity
  obtain ⟨cx,cy,x0,y0,y1⟩ := twelve_velocity_data
  have xBase : (69/10:ℝ)≤((qOutgoing 12 (apexSlope,-1)).1:ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr x0
  have yBase : (85/100:ℝ)≤((qOutgoing 12 (apexSlope,-1)).2:ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr y0
  have yHigh : ((qOutgoing 12 (apexSlope,-1)).2:ℝ)≤86/100 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr y1
  obtain ⟨dx,dy⟩ := outgoing_difference (u := u) (u0 := apexSlope) cx cy
  rw [←velocity] at dx dy
  have up : 0<a.direction.2 := by
    linarith only [yBase,(abs_le.mp dy).1,aimBound,small]
  have fast : 8*a.direction.2<a.direction.1 := by
    linarith only [xBase,yHigh,(abs_le.mp dx).1,(abs_le.mp dy).2,aimBound,small]
  have east := ObtuseUpperLeftDeparture.both_escape_from_closed_east_side geo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [atApex,sideValue]) (by simp [atApex,sideValue]) up fast
  exact ObtuseCapTipHandoff.prepend_closed_prefix path east.1

/-- After thirteen realized cap reflections and the apex hit, the
adaptive ray leaves southeast and has no further contact. -/
theorem realized_thirteen_pair_aim_escapes {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (caps : List (Fin 4)) (count : caps.length=13) (valid : ∀ i∈caps, i=2 ∨ i=3)
    (apexOnMirror : (0,0)∈(ms 0).closedSegment) {a : Ray}
    (path : ClosedFollows ms (alternatingWord caps)
      ⟨source,(apexSlopeFor (-9) source (caps.map (capHeight K)),-1)⟩ a) :
    EscapesWithReflectingTips ms ⟨source,(apexSlopeFor (-9) source (caps.map (capHeight K)),-1)⟩ := by
  let u := apexSlopeFor (-9) source (caps.map (capHeight K))
  obtain ⟨below,aimBound⟩ := thirteen_pair_slope_bound small geo.heights.le
    (by simpa only [List.length_map] using count) (cap_levels (caps := caps) geo.heights.le)
  have atApex := realized_adaptive_aim_arrives_at_apex geo caps valid apexOnMirror below path
  have velocity := velocity_of_realized_word geo caps valid path
  rw [count] at velocity
  obtain ⟨cx,cy,x0,y0,y1⟩ := thirteen_velocity_data
  have xBase : (17:ℝ)≤((qOutgoing 13 (longApexSlope,-1)).1:ℝ) := by exact_mod_cast x0
  have yBase : (-27/100:ℝ)≤((qOutgoing 13 (longApexSlope,-1)).2:ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr y0
  have yHigh : ((qOutgoing 13 (longApexSlope,-1)).2:ℝ)≤ -1/4 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr y1
  obtain ⟨dx,dy⟩ := outgoing_difference (u := u) (u0 := longApexSlope) cx cy
  rw [←velocity] at dx dy
  have down : a.direction.2<0 := by
    linarith only [yHigh,(abs_le.mp dy).2,aimBound,small]
  have east : 0<a.direction.1 := by
    linarith only [xBase,(abs_le.mp dx).1,aimBound,small]
  have away : 0<sideValue (-9) a.direction := by
    unfold sideValue
    linarith only [xBase,yBase,(abs_le.mp dx).1,(abs_le.mp dy).1,aimBound,small]
  have clear := ObtuseLongApexEscape.clear_southeast_from_apex geo atApex down east away
  exact ObtuseCapTipHandoff.prepend_closed_prefix path
    ⟨[],a,.nil a,fun eq => east.ne' (congrArg Prod.fst eq),clear⟩

open ReflectingBranchCertificate (ContactRange QRay point)
open ReflectingItineraryCertificate (checkItinerary follows_of_checkItinerary)

private def qUnfolded : List ℚ → QVec
  | [] => (0,0)
  | c::tail =>
    let z := qrotate (qUnfolded tail)
    (z.1+c*qShift.1,z.2+c*qShift.2)

private theorem real_unfolded (cs : List ℚ) :
    realPoint (qUnfolded cs)=unfoldedApex (-9) (cs.map (Rat.cast : ℚ → ℝ)) := by
  induction cs with
  | nil => norm_num [qUnfolded,realPoint,unfoldedApex]
  | cons c tail ih =>
    have rotate := real_rotate (qUnfolded tail)
    have shift : realPoint qShift=heightShift (-9) := by
      apply Prod.ext <;> norm_num [realPoint,qShift,heightShift,pairMatrix]
    rw [List.map_cons,unfoldedApex,←ih,←rotate,←shift]
    apply Prod.ext <;> simp [qUnfolded,add,scale,realPoint]

def mixedHeight : ℚ := 1+1/1000000

def mixedCaps : List (Fin 4) := [2,2,2,2,2,3,3,2,2,2,2,2]

private def qMixedHeight (K : ℚ) (i : Fin 4) : ℚ := if i=2 then 1 else K

/-- The rational unfolded target for prescribed lower and upper hits. -/
def alternatingTarget (K : ℚ) (caps : List (Fin 4)) : ℚ × ℚ :=
  qUnfolded (caps.map (qMixedHeight K))

def mixedTarget (K : ℚ) : ℚ × ℚ := alternatingTarget K mixedCaps

def mixedRanges (i : Fin 4) : ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-9),⟨none,none⟩,some (-1/100,4/5)⟩
  | 1 => ⟨.tilt 8,⟨some 0,none⟩,none⟩
  | 2 => ⟨.flat 1,⟨some (-689/100),none⟩,some (-681/100,-14/5)⟩
  | _ => ⟨.flat mixedHeight,⟨none,none⟩,some (-691/100,-69/10)⟩

def mixedLaunch : QRay :=
  let e := mixedTarget mixedHeight
  ⟨(686/125,49/50),((e.1-686/125)/(49/50-e.2),-1)⟩

private theorem mixed_launch_real :
    mixedLaunch.real=⟨source,(apexSlopeFor (-9) source (mixedCaps.map (capHeight mixedHeight)),-1)⟩ := by
  have cast_levels : (mixedCaps.map (qMixedHeight mixedHeight)).map (Rat.cast : ℚ → ℝ)=
      mixedCaps.map (capHeight mixedHeight) := by
    rw [List.map_map]
    congr 1
    funext i
    by_cases lower : i=2 <;> simp [qMixedHeight,capHeight,lower]
  have target := real_unfolded (mixedCaps.map (qMixedHeight mixedHeight))
  rw [cast_levels] at target
  simp [mixedLaunch,mixedTarget,alternatingTarget,QRay.real,point,source,apexSlopeFor,←target,realPoint]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mixed_checked :
    checkItinerary mixedRanges (alternatingWord mixedCaps) mixedLaunch=true := by
  decide +kernel

/-- A physically realized 25-contact escape includes two upper and
ten lower reflections. The right mirror can start arbitrarily close
to the apex and the horizontal spans need only fit the stated ranges. -/
theorem verified_mixed_cap_escape {ms : Fin 4 → Mirror}
    (fits : ∀ j, (mixedRanges j).Fits (ms j)) :
    ClosedFollows ms (alternatingWord mixedCaps) mixedLaunch.real
        (ReflectingItineraryCertificate.itineraryEnd
          mixedRanges (alternatingWord mixedCaps) mixedLaunch).real ∧
      EscapesWithReflectingTips ms mixedLaunch.real := by
  have path := follows_of_checkItinerary fits (alternatingWord mixedCaps) mixedLaunch mixed_checked
  refine ⟨path,?_⟩
  have geo : Layout ms (-9) 8 1 (mixedHeight:ℝ) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa [mixedRanges,ReflectingBranchCertificate.Face.fits] using (fits 0).line
    · simpa [mixedRanges,ReflectingBranchCertificate.Face.fits] using (fits 1).line
    · simpa [mixedRanges,ReflectingBranchCertificate.Face.fits] using (fits 2).line
    · exact (fits 3).line
    · norm_num [mixedHeight]
  have apex : (0,0)∈(ms 0).closedSegment := by
    apply (fits 0).coverage (show (mixedRanges 0).required=some (-1/100,4/5) from rfl)
    all_goals norm_num [mixedRanges,ReflectingBranchCertificate.Face.signedReal,
      ReflectingBranchCertificate.Face.coordReal,sideValue]
  have valid : ∀ i∈mixedCaps, i=2 ∨ i=3 := by simp [mixedCaps]
  rw [mixed_launch_real] at path ⊢
  exact realized_twelve_pair_aim_escapes geo (by norm_num [mixedHeight])
    mixedCaps (by decide) valid apex path

#print axioms unfoldedApex_matches_word
#print axioms projected_apex_bounds
#print axioms adaptive_slope_difference
#print axioms realized_adaptive_aim_arrives_at_apex
#print axioms twelve_pair_slope_bound
#print axioms thirteen_pair_slope_bound
#print axioms realized_twelve_pair_aim_escapes
#print axioms realized_thirteen_pair_aim_escapes
#print axioms verified_mixed_cap_escape

end OMA.S_mo_286155.ObtuseMixedCapAim
