import AdaptiveApexHalfTurnMargins

namespace OMA.S_mo_286155.AdaptiveApex

private theorem inverse_aim_vertical {k : ℝ} {A : Point} (positive : 0<k)
    (norm : dot A A=k*k+1) : -(k+1)≤A.2 ∧ A.2≤k+1 := by
  dsimp [dot] at norm
  constructor <;> by_contra! outside
  · have sq := mul_pos (show 0 < -A.2-(k+1) by linarith only [outside])
      (show 0 < -A.2+(k+1) by linarith only [positive,outside])
    nlinarith only [sq,norm,sq_nonneg A.1,positive]
  · have sq := mul_pos (sub_pos.mpr outside)
      (show 0 < A.2+(k+1) by linarith only [positive,outside])
    nlinarith only [sq,norm,sq_nonneg A.1,positive]

private theorem inverse_aim_horizontal {k : ℝ} {A o z : Point} (large : 24≤k)
    (zEast : z.1≤-19*k/20) (zSouth : 0≤z.2)
    (oxLow : k-2≤o.1) (oxHigh : o.1≤k+6) (oyLow : -1≤o.2) (oyHigh : o.2≤3)
    (norm : dot A A=k*k+1)
    (prod : dot A o=dot (k,-1) z) : A.1≤-3*k/5 := by
  have positive : 0<k := by linarith only [large]
  have growth := mul_nonneg positive.le (sub_nonneg.mpr large)
  have yBound := inverse_aim_vertical positive norm
  have ayoy : -3*(k+1)≤A.2*o.2 := by
    rcases le_or_gt 0 o.2 with pos | neg
    · linarith only [mul_le_mul_of_nonneg_right yBound.1 pos,
        mul_le_mul_of_nonpos_left oyHigh (show -(k+1)≤0 by linarith only [positive])]
    · linarith only [mul_le_mul_of_nonpos_right yBound.2 neg.le,
        mul_le_mul_of_nonneg_left oyLow (show 0≤k+1 by linarith only [positive]),large]
  by_contra! wrong
  have lo := mul_le_mul_of_nonneg_right wrong.le (show 0≤o.1 by linarith only [large,oxLow])
  have hi := mul_le_mul_of_nonpos_left oxHigh (show -3*k/5≤0 by linarith only [positive])
  have dotCap := mul_le_mul_of_nonneg_left zEast positive.le
  dsimp [dot] at prod
  nlinarith only [prod,lo,hi,ayoy,dotCap,zSouth,growth,large]

private theorem first_rotated_source_bounds_in_strip {k x y : ℝ}
    (large : 24≤k) (xLo : -1≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1) :
    let o := turn (pairCos k) (pairSin k) (k+x,y-1)
    k-2≤o.1 ∧ o.1≤k+6 ∧ y+249/250+(pairSin k)*x≤o.2 ∧ o.2≤3 := by
  let c := pairCos k
  let s := pairSin k
  have positive : 0<k := by linarith only [large]
  have growth := mul_nonneg positive.le (sub_nonneg.mpr large)
  have den := AcuteCapRates.denom_pos k
  have cHi : c≤1 := (div_le_iff₀ den).mpr (by linarith)
  have cLow : 0≤c := (div_nonneg (by nlinarith only [large,growth]) den.le)
  have small : (1-c)*(k+6)≤1/2 := by
    have identity : (1-c)*(k+6)=2*(k+6)/(1+k*k) := by
      dsimp [c,pairCos]
      field_simp [den.ne']
      ring
    rw [identity]
    exact (div_le_iff₀ den).mpr (by nlinarith only [growth,large])
  have sLo : 0≤s := div_nonneg (by linarith only [large]) den.le
  have sHi : s≤1/12 := (div_le_iff₀ den).mpr (by nlinarith only [growth])
  have sk : 499/250≤s*k ∧ s*k≤2 := by
    dsimp [s,pairSin]
    rw [div_mul_eq_mul_div]
    constructor
    · exact (le_div_iff₀ den).mpr (by nlinarith only [large,growth])
    · exact (div_le_iff₀ den).mpr (by nlinarith)
  have after := mul_le_mul_of_nonneg_left (show x≤6 by linarith only [xHi]) (sub_nonneg.mpr cHi)
  have sy := mul_le_mul_of_nonneg_right sHi (show 0≤1-y by linarith only [yHi])
  have sy' := mul_nonneg sLo (show 0≤1-y by linarith only [yHi])
  have cx := mul_le_mul_of_nonneg_right cHi (show 0≤k+x by linarith only [large,xLo])
  have cy := mul_le_mul_of_nonpos_right cHi (show y-1≤0 by linarith only [yHi])
  have sx := (mul_le_mul_of_nonneg_left xHi sLo).trans
    (mul_le_mul_of_nonneg_right sHi (by norm_num : 0≤(57/10:ℝ)))
  change k-2≤c*(k+x)-s*(y-1) ∧ c*(k+x)-s*(y-1)≤k+6 ∧
    y+249/250+s*x≤s*(k+x)+c*(y-1) ∧ s*(k+x)+c*(y-1)≤3
  exact ⟨by nlinarith only [after,small,sy',xLo],
    by nlinarith only [cx,sy,yLo,xHi],
    by nlinarith only [cy,sk.1],
    by nlinarith only [sx,sk.2,mul_nonpos_of_nonneg_of_nonpos cLow (sub_nonpos.mpr yHi.le),xHi]⟩

theorem first_rotated_source_height_narrow {k x y : ℝ}
    (large : 24≤k) (xLo : -(1/16)≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1) :
    y+99/100≤(turn (pairCos k) (pairSin k) (k+x,y-1)).2 := by
  have lower := (first_rotated_source_bounds_in_strip large (by linarith only [xLo])
    xHi yLo yHi).2.2.1
  have kPos : 0<k := by linarith only [large]
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have sLo : 0≤pairSin k := div_nonneg (by positivity) (AcuteCapRates.denom_pos k).le
  have sHi : pairSin k≤1/12 :=
    (div_le_iff₀ (AcuteCapRates.denom_pos k)).mpr (by nlinarith only [growth])
  have sx := mul_le_mul_of_nonneg_left xLo sLo
  linarith only [lower,sx,sHi]

theorem first_rotated_source_height_wide {k x y : ℝ}
    (large : 24≤k) (xLo : -1≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1) :
    y+9/10≤(turn (pairCos k) (pairSin k) (k+x,y-1)).2 := by
  have lower := (first_rotated_source_bounds_in_strip large xLo xHi yLo yHi).2.2.1
  have kPos : 0<k := by linarith only [large]
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have sLo : 0≤pairSin k := div_nonneg (by positivity) (AcuteCapRates.denom_pos k).le
  have sHi : pairSin k≤1/12 :=
    (div_le_iff₀ (AcuteCapRates.denom_pos k)).mpr (by nlinarith only [growth])
  have sx := mul_le_mul_of_nonneg_left xLo sLo
  linarith only [lower,sx,sHi]

/-- A sufficient source condition for the first left contact to
land strictly between the lower corner and the apex. -/
def HalfTurnFirstLandingMarginAt (k x y phase : ℝ) : Prop :=
  x*(k*phase+(37/20)*k)<(8/5)*k*(k*y)

def HalfTurnFirstLandingMargin (k y : ℝ) : Prop :=
  HalfTurnFirstLandingMarginAt k (57/10) y (9*k/50)

theorem first_landing_margin_mono {k x x' y phase : ℝ}
    (source : x≤x') (kPos : 0≤k) (phasePos : 0≤phase)
    (margin : HalfTurnFirstLandingMarginAt k x' y phase) :
    HalfTurnFirstLandingMarginAt k x y phase :=
  (mul_le_mul_of_nonneg_right source
    (add_nonneg (mul_nonneg kPos phasePos) (by positivity))).trans_lt margin

/-- Clearance at the first tilt, expressed in the initial unfolded frame.
For a source with nonnegative horizontal coordinate, the last term is
an upper bound for its contribution to the crossing determinant. -/
def HalfTurnFirstLandingCertificate (k x y phase : ℝ) : Prop :=
  ∀ a z : Point, 0≤x → z.1≤-19*k/20 → 0≤z.2 → dot a a=k*k+1 →
    dot a (k+x,y-1)=dot (k,-1) z →
    (a.1-(k+x))*(k*y+x)+x*(k*phase+(37/20)*k)<0

theorem first_landing_certificate_of_margin {k x y phase : ℝ}
    (large : 24≤k) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1)
    (margin : HalfTurnFirstLandingMarginAt k x y phase) :
    HalfTurnFirstLandingCertificate k x y phase := by
  intro a z nonneg east zUp norm prod
  have kPos : 0<k := by linarith only [large]
  have left := inverse_aim_horizontal large east zUp
    (show k-2≤k+x by linarith only [nonneg])
    (show k+x≤k+6 by linarith only [xHi])
    (show -1≤y-1 by linarith only [yLo])
    (show y-1≤3 by linarith only [yHi]) norm prod
  have upper := (mul_le_mul_of_nonneg_right
      (show a.1-(k+x)≤-8*k/5 by linarith only [left,nonneg])
      (add_nonneg (mul_nonneg kPos.le yLo.le) nonneg)).trans
    (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right nonneg)
      (by linarith only [kPos] : -8*k/5≤0))
  unfold HalfTurnFirstLandingMarginAt at margin
  nlinarith only [upper,margin]

/-- The sharper inverse-frame projection retains the horizontal
source coordinate in the first crossing estimate. -/
theorem first_landing_certificate_of_phase {k x y phase : ℝ}
    (large : 24≤k) (yLo : 0<y) (yHi : y<1)
    (right : 0≤x → (phase-1/20)*x<(19/10)*k*y) :
    HalfTurnFirstLandingCertificate k x y phase := by
  intro a z nonneg east zUp norm prod
  have kPos : 0<k := by linarith only [large]
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have vertical := (inverse_aim_vertical kPos norm).2
  have verticalTerm : -(k+1)≤a.2*(y-1) := by
    have lower := mul_le_mul_of_nonpos_right vertical (sub_nonpos.mpr yHi.le)
    have raised := mul_nonneg (show 0≤k+1 by linarith only [kPos]) yLo.le
    nlinarith only [lower,raised]
  have left : a.1-(k+x)≤-(19/10)*k := by
    by_contra! wrong
    have lo := mul_le_mul_of_nonneg_right wrong.le
      (add_nonneg kPos.le nonneg)
    have cross := mul_nonneg kPos.le nonneg
    have cap := mul_le_mul_of_nonneg_left east kPos.le
    dsimp [dot] at prod
    nlinarith only [prod,lo,cross,sq_nonneg x,verticalTerm,cap,zUp,growth,large]
  have upper := mul_le_mul_of_nonneg_right left
    (add_nonneg (mul_nonneg kPos.le yLo.le) nonneg)
  have geometry := mul_lt_mul_of_pos_left (right nonneg) kPos
  nlinarith only [upper,geometry]

theorem first_landing_certificate_of_wedge {k x y phase : ℝ}
    (large : 40≤k) (yLo : 0<y) (yHi : y<1)
    (right : x≤(6/5)*k*y) (phaseHi : phase≤8/5) :
    HalfTurnFirstLandingCertificate k x y phase := by
  have kPos : 0<k := by linarith only [large]
  apply first_landing_certificate_of_phase (by linarith only [large]) yLo yHi
  intro nonneg
  have bound := mul_le_mul_of_nonneg_right phaseHi nonneg
  nlinarith only [bound,right,mul_pos kPos yLo]

/-- The first cap landing must stay short of the other tilted support. -/
def HalfTurnFirstNearMarginAtHeight (k phase height : ℝ) : Prop :=
  (19/3)*(k*phase+(37/20)*k)<(49/50)*k*((3/2)*k*height)

def HalfTurnFirstNearMargin (k y phase : ℝ) : Prop :=
  HalfTurnFirstNearMarginAtHeight k phase (y+99/100)

theorem first_near_margin_of_height {k y k₀ y₀ phase : ℝ} (kPos : 0<k)
    (size : k₀≤k) (height : y₀≤y) (phaseHi : phase≤9*k/50)
    (slope : 0≤(49/50)*(3/2)*(y₀+99/100)-(19/3)*(9/50))
    (slack : (19/3)*(37/20)<((49/50)*(3/2)*(y₀+99/100)-(19/3)*(9/50))*k₀) :
    HalfTurnFirstNearMargin k y phase := by
  have scale := slack.trans_le (mul_le_mul_of_nonneg_left size slope)
  have more := mul_lt_mul_of_pos_right scale kPos
  have raised := mul_le_mul_of_nonneg_left height (mul_nonneg kPos.le kPos.le)
  have cap := mul_le_mul_of_nonneg_left phaseHi kPos.le
  unfold HalfTurnFirstNearMargin HalfTurnFirstNearMarginAtHeight
  nlinarith only [more,raised,cap]

theorem first_landing_margin_of_height {k y k₀ y₀ : ℝ} (kPos : 0≤k)
    (size : k₀≤k) (height : y₀≤y)
    (slope : 0≤(8/5)*y₀-(57/10)*(9/50))
    (slack : (57/10)*(37/20)<((8/5)*y₀-(57/10)*(9/50))*k₀)
    (moving : 0<k) :
    HalfTurnFirstLandingMargin k y := by
  have scale := slack.trans_le (mul_le_mul_of_nonneg_left size slope)
  have more := mul_lt_mul_of_pos_right scale moving
  have raised := mul_le_mul_of_nonneg_left height (mul_nonneg kPos kPos)
  unfold HalfTurnFirstLandingMargin HalfTurnFirstLandingMarginAt
  nlinarith only [more,raised]

/-- Bounds the first left and lower horizontal crossings of the same
chord, seen in the initial frame and in the frame after one pair. -/
theorem near_half_turn_first_landings_of_certificate {k x y phase height : ℝ} {n : ℕ} (large : 24≤k)
    (xLo : -1≤x) (xHi : x≤57/10) (left : 0<x+k*y) (yLo : 0<y) (yHi : y<1) (sector : k+6≤k*phase)
    (firstLanding : HalfTurnFirstLandingCertificate k x y phase)
    (heightNonneg : 0≤height)
    (heightBound : height≤(turn (pairCos k) (pairSin k) (k+x,y-1)).2)
    (firstNear : HalfTurnFirstNearMarginAtHeight k phase height) (nPos : 0<n)
    (bounds :
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n;
      -(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) :
    let c := pairCos k
    let s := pairSin k
    let A : Point := (k,-1)
    let a₀ := turnSteps c (-s) A n
    let a₁ := turnSteps c (-s) A (n-1)
    let o₁ := turn c s (k+x,y-1)
    orientedArea (a₀.1-k,a₀.2+1) (x,y)<0 ∧
      orientedArea (a₁.1-(k-1/3),a₁.2) (o₁.1-(k-1/3),o₁.2)<0 := by
  dsimp only
  let c := pairCos k
  let s := pairSin k
  let A : Point := (k,-1)
  let v : Point := (k+x,y-1)
  let U := turnSteps c s v
  let z := U n
  let a₀ := turnSteps c (-s) A n
  let a₁ := turnSteps c (-s) A (n-1)
  let o₁ := U 1
  have unit : c*c+s*s=1 := pair_unit k
  have norm (i : ℕ) : dot (turnSteps c (-s) A i) (turnSteps c (-s) A i)=k*k+1 :=
    (turns_preserve_squared_radius (by nlinarith only [unit]) A i).trans (by simp [A,dot])
  have eqA (j : ℕ) : turnSteps c s (turnSteps c (-s) A j) j=A := undo_turns unit A j
  have eqO : turnSteps c s o₁ (n-1)=z := by
    rw [show o₁=U 1 from rfl,show U 1=turnSteps c s v 1 from rfl,turns_add,show 1+(n-1)=n by omega]
  have area₀ : orientedArea a₀ v=orientedArea (k,-1) z := by
    rw [←area_turns unit a₀ v n,eqA n]
  have area₁ : orientedArea a₁ o₁=orientedArea (k,-1) z := by
    rw [←area_turns unit a₁ o₁ (n-1),eqA (n-1),eqO]
  have dot₀ : dot a₀ v=dot (k,-1) z := by
    rw [←dot_turns unit a₀ v n,eqA n]
  have dot₁ : dot a₁ o₁=dot (k,-1) z := by
    rw [←dot_turns unit a₁ o₁ (n-1),eqA (n-1),eqO]
  obtain ⟨west,east,south,north⟩ := bounds
  have kPos : 0<k := by linarith only [large]
  have phaseLo : 1≤phase := by
    apply le_of_mul_le_mul_left _ kPos
    linarith only [sector]
  have zUp : 0≤z.2 := by linarith only [south,large,phaseLo]
  have left₀ : a₀.1≤-3*k/5 := inverse_aim_horizontal large east zUp
    (show k-2≤v.1 by dsimp [v]; linarith only [xLo])
    (show v.1≤k+6 by dsimp [v]; linarith only [xHi])
    (show -1≤v.2 by dsimp [v]; linarith only [yLo])
    (show v.2≤3 by dsimp [v]; linarith only [yHi])
    (norm n) dot₀
  obtain ⟨oxLo,oxHi,_,oyHi⟩ := first_rotated_source_bounds_in_strip large xLo xHi yLo yHi
  have yBound : height≤o₁.2 := heightBound
  have oY : -1≤o₁.2 := by linarith only [yBound,heightNonneg]
  have left₁ : a₁.1≤-3*k/5 := inverse_aim_horizontal large east zUp
    oxLo oxHi oY oyHi (norm (n-1)) dot₁
  let det := orientedArea A z
  have detBound : det≤k*phase+(37/20)*k := by
    have cap := mul_le_mul_of_nonneg_left north kPos.le
    dsimp [det,A,orientedArea]
    nlinarith only [cap,east]
  have detPos : 0≤det := by
    have bound := mul_le_mul_of_nonneg_left south kPos.le
    dsimp [det,A,orientedArea]
    nlinarith only [bound,west,sector,kPos]
  change orientedArea (a₀.1-k,a₀.2+1) (x,y)<0 ∧
    orientedArea (a₁.1-(k-1/3),a₁.2) (o₁.1-(k-1/3),o₁.2)<0
  constructor
  · have relation : orientedArea (a₀.1-k,a₀.2+1) (x,y)*(k+x)=
        (a₀.1-(k+x))*(k*y+x)+x*det := by
      rw [show det=orientedArea a₀ v from area₀.symm]
      dsimp [orientedArea,v]
      ring
    have negative : orientedArea (a₀.1-k,a₀.2+1) (x,y)*(k+x)<0 := by
      rw [relation]
      rcases le_or_gt 0 x with nonneg|neg
      · have bound := firstLanding a₀ z nonneg east zUp (norm n) dot₀
        have other := mul_le_mul_of_nonneg_left detBound nonneg
        linarith only [bound,other]
      · exact add_neg_of_neg_of_nonpos
          (mul_neg_of_neg_of_pos (by linarith only [left₀,large,xLo]) (by linarith only [left]))
          (mul_nonpos_of_nonpos_of_nonneg neg.le detPos)
    exact neg_of_mul_neg_left negative (by linarith only [large,xLo])
  · let r := k-1/3
    have relation : orientedArea (a₁.1-r,a₁.2) (o₁.1-r,o₁.2)*o₁.1=
        r*((a₁.1-o₁.1)*o₁.2)+det*(o₁.1-r) := by
      rw [show det=orientedArea a₁ o₁ from area₁.symm]
      dsimp [orientedArea]
      ring
    have X : k-2≤o₁.1 := oxLo
    have X' : o₁.1≤k+6 := oxHi
    have rLo : 49/50*k≤r := by dsimp [r]; linarith only [large]
    have product := (mul_le_mul_of_nonneg_right
      (show a₁.1-o₁.1≤-(3/2)*k by linarith only [left₁,X,large])
      (by linarith only [yBound,heightNonneg] : 0≤o₁.2)).trans
      (mul_le_mul_of_nonpos_left yBound (by linarith only [kPos] : -(3/2)*k≤0))
    have bound := (mul_le_mul_of_nonneg_left product
        (by linarith only [rLo,kPos] : 0≤r)).trans
      (mul_le_mul_of_nonpos_right rLo (mul_nonpos_of_nonpos_of_nonneg (by linarith only [kPos]) heightNonneg))
    have other := (mul_le_mul_of_nonneg_left
      (by dsimp [r]; linarith only [X'] : o₁.1-r≤19/3) detPos).trans
      (mul_le_mul_of_nonneg_right detBound (by norm_num))
    have negative : orientedArea (a₁.1-r,a₁.2) (o₁.1-r,o₁.2)*o₁.1<0 := by
      rw [relation]
      unfold HalfTurnFirstNearMarginAtHeight at firstNear
      nlinarith only [bound,other,firstNear]
    exact neg_of_mul_neg_left negative (by linarith only [X,large])

theorem near_half_turn_first_landings_at_height {k x y phase height : ℝ} {n : ℕ} (large : 24≤k)
    (xLo : -1≤x) (xHi : x≤57/10) (left : 0<x+k*y) (yLo : 0<y) (yHi : y<1) (sector : k+6≤k*phase)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (heightNonneg : 0≤height)
    (heightBound : height≤(turn (pairCos k) (pairSin k) (k+x,y-1)).2)
    (firstNear : HalfTurnFirstNearMarginAtHeight k phase height) (nPos : 0<n)
    (bounds :
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n;
      -(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) :
    let c := pairCos k
    let s := pairSin k
    let A : Point := (k,-1)
    let a₀ := turnSteps c (-s) A n
    let a₁ := turnSteps c (-s) A (n-1)
    let o₁ := turn c s (k+x,y-1)
    orientedArea (a₀.1-k,a₀.2+1) (x,y)<0 ∧
      orientedArea (a₁.1-(k-1/3),a₁.2) (o₁.1-(k-1/3),o₁.2)<0 := by
  exact near_half_turn_first_landings_of_certificate large xLo xHi left yLo yHi sector
    (first_landing_certificate_of_margin large xHi yLo yHi firstLanding)
    heightNonneg heightBound firstNear nPos bounds

theorem near_half_turn_first_landings_in_wedge {k x y phase : ℝ} {n : ℕ} (large : 24≤k)
    (xLo : -(1/16)≤x) (xHi : x≤57/10) (left : 0<x+k*y) (yLo : 0<y) (yHi : y<1) (sector : k+6≤k*phase)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase) (nPos : 0<n)
    (bounds :
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n;
      -(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) :
    let c := pairCos k
    let s := pairSin k
    let A : Point := (k,-1)
    let a₀ := turnSteps c (-s) A n
    let a₁ := turnSteps c (-s) A (n-1)
    let o₁ := turn c s (k+x,y-1)
    orientedArea (a₀.1-k,a₀.2+1) (x,y)<0 ∧
      orientedArea (a₁.1-(k-1/3),a₁.2) (o₁.1-(k-1/3),o₁.2)<0 := by
  exact near_half_turn_first_landings_at_height large (by linarith only [xLo])
    xHi left yLo yHi sector firstLanding (by linarith only [yLo])
    (first_rotated_source_height_narrow large xLo xHi yLo yHi) firstNear nPos bounds

theorem near_half_turn_first_landings_in_sector {k x y phase : ℝ} {n : ℕ} (large : 24≤k)
    (xLo : 0≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1) (sector : k+6≤k*phase)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase) (nPos : 0<n)
    (bounds :
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n;
      -(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) :
    let c := pairCos k
    let s := pairSin k
    let A : Point := (k,-1)
    let a₀ := turnSteps c (-s) A n
    let a₁ := turnSteps c (-s) A (n-1)
    let o₁ := turn c s (k+x,y-1)
    orientedArea (a₀.1-k,a₀.2+1) (x,y)<0 ∧
      orientedArea (a₁.1-(k-1/3),a₁.2) (o₁.1-(k-1/3),o₁.2)<0 := by
  have h := mul_pos (show 0<k by linarith only [large]) yLo
  exact near_half_turn_first_landings_in_wedge large (by linarith only [xLo])
    xHi (by linarith only [xLo,h]) yLo yHi sector firstLanding firstNear nPos bounds

theorem near_half_turn_first_landings_at_phase {k x y phase : ℝ} {n : ℕ} (large : 24≤k)
    (xLo : 0≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1) (phaseLo : 4≤phase)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase) (nPos : 0<n)
    (bounds :
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n;
      -(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) :
    let c := pairCos k
    let s := pairSin k
    let A : Point := (k,-1)
    let a₀ := turnSteps c (-s) A n
    let a₁ := turnSteps c (-s) A (n-1)
    let o₁ := turn c s (k+x,y-1)
    orientedArea (a₀.1-k,a₀.2+1) (x,y)<0 ∧
      orientedArea (a₁.1-(k-1/3),a₁.2) (o₁.1-(k-1/3),o₁.2)<0 := by
  have bound := mul_le_mul_of_nonneg_left phaseLo (show 0≤k by linarith only [large])
  exact near_half_turn_first_landings_in_sector large xLo xHi yLo yHi
    (by linarith only [bound,large]) firstLanding firstNear nPos bounds

theorem near_half_turn_first_landings {k x y : ℝ} {n : ℕ} (large : 24≤k)
    (xLo : 1≤x) (xHi : x≤57/10) (yLo : 71/100≤y) (yHi : y<1)
    (firstLanding : HalfTurnFirstLandingMargin k y) (nPos : 0<n)
    (bounds :
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n;
      -(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ 9*k/50+3/20≤z.2 ∧ z.2≤9*k/50+14/5) :
    let c := pairCos k
    let s := pairSin k
    let A : Point := (k,-1)
    let a₀ := turnSteps c (-s) A n
    let a₁ := turnSteps c (-s) A (n-1)
    let o₁ := turn c s (k+x,y-1)
    orientedArea (a₀.1-k,a₀.2+1) (x,y)<0 ∧
      orientedArea (a₁.1-(k-1/3),a₁.2) (o₁.1-(k-1/3),o₁.2)<0 := by
  have kPos : 0<k := by linarith only [large]
  have firstNear := first_near_margin_of_height kPos large yLo (le_rfl : 9*k/50≤9*k/50)
    (by norm_num) (by norm_num)
  exact near_half_turn_first_landings_at_phase large (by linarith only [xLo]) xHi
    (by linarith only [yLo]) yHi (by linarith only [large])
    (first_landing_margin_mono xHi kPos.le (by positivity) firstLanding) firstNear nPos bounds

#print axioms first_rotated_source_height_narrow
#print axioms first_rotated_source_height_wide
#print axioms first_landing_certificate_of_margin
#print axioms first_landing_certificate_of_phase
#print axioms first_landing_certificate_of_wedge
#print axioms near_half_turn_first_landings_of_certificate
#print axioms near_half_turn_first_landings_at_height
#print axioms near_half_turn_first_landings_in_wedge
#print axioms near_half_turn_first_landings_in_sector
#print axioms near_half_turn_first_landings_at_phase
#print axioms near_half_turn_first_landings

end OMA.S_mo_286155.AdaptiveApex
