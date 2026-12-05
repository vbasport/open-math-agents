import AdaptiveApexChordBounds
import AdaptiveApexEdgeOrder

namespace OMA.S_mo_286155.AdaptiveApex

def CrossingBoundsAt (k floor : ℝ) (A z : Point) (n : ℕ) : Prop :=
  let C := turnSteps (pairCos k) (pairSin k) (1,0)
  let P := turnSteps (pairCos k) (pairSin k) (k,1)
  ∀ i<n,
    let t := crossingParameter A z (C i)
    let w := crossingParameter A z (P i)
    0<t ∧ t<w ∧ w<1 ∧
    (i+1<n → w<crossingParameter A z (C (i+1))) ∧
    (∃ a>0, blend A z t=(a*(C i).1,a*(C i).2)) ∧
    (∃ b>0, blend A z w=(b*(P i).1,b*(P i).2)) ∧
    floor^2<dot (blend A z t) (blend A z t) ∧
    dot (blend A z t) (blend A z t)<(k-1/3)^2 ∧
    dot (blend A z w) (blend A z w)<k*k+1

/-- Crossing bounds specialized to the original quarter-turn route. -/
def CrossingBounds (k x : ℝ) (A z : Point) (n : ℕ) : Prop :=
  CrossingBoundsAt k (nearRadiusFloor k x) A z n

def CrossingSector (k : ℝ) (A z : Point) (n : ℕ) : Prop :=
  let C := turnSteps (pairCos k) (pairSin k) (1,0)
  let P := turnSteps (pairCos k) (pairSin k) (k,1)
  0<orientedArea A z ∧
    ∀ i<n,
      0<orientedArea A (C i) ∧ 0<orientedArea (C i) z ∧
      0<orientedArea A (P i) ∧ 0<orientedArea (P i) z ∧
      0<orientedArea (C i) (P i) ∧ 0<orientedArea (P i) (C (i+1))

/-- The ordered crossings at the two ends control all intermediate
upper bounds by convexity of squared distance along the chord. -/
theorem crossing_bounds_of_endpoint_margins {k floor : ℝ} {A z : Point} {n : ℕ}
    (nPos : 0<n) (sector : CrossingSector k A z n)
    (firstLeft : let P := turnSteps (pairCos k) (pairSin k) (k,1) (n-1)
      dot (blend A z (crossingParameter A z P)) (blend A z (crossingParameter A z P))<k*k+1)
    (firstNear : let C := turnSteps (pairCos k) (pairSin k) (1,0) (n-1)
      dot (blend A z (crossingParameter A z C)) (blend A z (crossingParameter A z C))<(k-1/3)^2)
    (lastNear : dot (blend A z (crossingParameter A z (1,0)))
      (blend A z (crossingParameter A z (1,0)))<(k-1/3)^2)
    (apexNorm : dot A A≤k*k+1)
    (lowRadius : ∀ t : ℝ, 0≤t → t≤1 → floor^2<dot (blend A z t) (blend A z t)) :
    CrossingBoundsAt k floor A z n := by
  obtain ⟨aU,edges⟩ := sector
  let C := turnSteps (pairCos k) (pairSin k) (1,0)
  let P := turnSteps (pairCos k) (pairSin k) (k,1)
  let Tc (i : ℕ) := crossingParameter A z (C i)
  let Tp (i : ℕ) := crossingParameter A z (P i)
  let atT (t : ℝ) := blend A z t
  let sqT (t : ℝ) := dot (atT t) (atT t)
  let last := n-1
  have lastLt : last<n := by dsimp [last]; omega
  have firstP : sqT (Tp last)<k*k+1 := firstLeft
  have firstC : sqT (Tc last)<(k-1/3)^2 := firstNear
  have lastC : sqT (Tc 0)<(k-1/3)^2 := lastNear
  have phaseOne (i : ℕ) (hi : i<n) : Tc i<Tp i := by
    obtain ⟨leftC,rightC,leftP,rightP,order,_⟩ := edges i hi
    exact radial_crossing_order aU order leftC rightC leftP rightP
  have phaseTwo (i : ℕ) (hi : i+1<n) : Tp i<Tc (i+1) := by
    obtain ⟨_,_,leftP,rightP,_,order⟩ := edges i (by omega)
    obtain ⟨leftC,rightC,_,_,_,_⟩ := edges (i+1) hi
    exact radial_crossing_order aU order leftP rightP leftC rightC
  have compare (clock : ℕ → ℝ) (increasing : ∀ i, i+1<n → clock i≤clock (i+1))
      (a b : ℕ) (le : a≤b) (bLt : b<n) : clock a≤clock b := by
    induction b with
    | zero => rw [show a=0 by omega]
    | succ b ih =>
      rcases eq_or_lt_of_le le with eq|lt
      · rw [eq]
      · exact (ih (by omega) (by omega)).trans (increasing b bLt)
  have monotoneC := compare Tc (fun i hi => ((phaseOne i (by omega)).trans (phaseTwo i hi)).le)
  have monotoneP := compare Tp (fun i hi => ((phaseTwo i hi).trans (phaseOne (i+1) hi)).le)
  intro i hi
  have iEnd : i≤last := by omega
  obtain ⟨leftC,rightC,leftP,rightP,_,_⟩ := edges i hi
  obtain ⟨ctPos,ctHi,caPos,caEq⟩ := radial_crossing aU leftC rightC
  obtain ⟨ptPos,ptHi,paPos,paEq⟩ := radial_crossing aU leftP rightP
  change 0<Tc i at ctPos
  change Tc i<1 at ctHi
  change 0<Tp i at ptPos
  have capC : sqT (Tc i)<(k-1/3)^2 := squared_radius_between_strict A z
    (monotoneC 0 i (Nat.zero_le i) hi) (monotoneC i last iEnd lastLt) lastC firstC
  have capP : sqT (Tp i)<k*k+1 := squared_radius_between_of_right_strict A z
    ptPos (monotoneP i last iEnd lastLt) (by simpa [sqT,atT,blend] using apexNorm) firstP
  exact ⟨ctPos,phaseOne i hi,ptHi,phaseTwo i,⟨_,caPos,caEq⟩,⟨_,paPos,paEq⟩,
    lowRadius _ ctPos.le ctHi.le,capC,capP⟩

/-- In the final unfolded frame, the apex-to-source chord meets all
boundary rays in reverse reflection order. Its crossing radii meet the
strict inequalities necessary for the forced mirror spans. -/
theorem large_tilt_chord_with_sector {k x y : ℝ} (large : 35≤k)
    (xLo : -y≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1) :
    let A : Point := (k,-1)
    let c := pairCos k
    let s := pairSin k
    let U := turnSteps c s (k+x,y-1)
    ∃ n : ℕ, 2≤n ∧ (U n).1≤1 ∧ 0<(U n).2 ∧ (U n).2≤k+1 ∧
      CrossingSector k A (U n) n ∧ CrossingBounds k x A (U n) n := by
  dsimp only
  let A : Point := (k,-1)
  let c := pairCos k
  let s := pairSin k
  let v : Point := (k+x,y-1)
  let U := turnSteps c s v
  let C := turnSteps c s (1,0)
  let P := turnSteps c s (k,1)
  have unit : c*c+s*s=1 := pair_unit k
  obtain ⟨n, nMin, aU, xU, yU, yMax, xMin, safeDot, edges⟩ := large_tilt_edge_sector large xLo xHi yLo yHi
  let z := U n
  let last := n-1
  let Tc (i : ℕ) := crossingParameter A z (C i)
  let Tp (i : ℕ) := crossingParameter A z (P i)
  let atT (t : ℝ) := blend A z t
  let sqT (t : ℝ) := dot (atT t) (atT t)
  have endEq : last+1=n := by dsimp [last]; omega
  have lastLt : last<n := by omega
  have kPos : 0<k := by linarith only [large]
  have aNorm : dot A A=k*k+1 := by dsimp [A,dot]; ring
  have zMin : (k+min x 0)^2≤dot z z := by
    have norm := turns_preserve_squared_radius unit v n
    have low := (source_squared_radius_bounds large xLo xHi yLo yHi).1
    change (k+min x 0)^2≤dot v v at low
    exact norm ▸ low
  have azLow : -(2*k+k*pairSin k+1)≤dot A z := by
    change -(1+pairSin k)≤z.1 at xMin
    change z.2≤k+1 at yMax
    change -(2*k+k*pairSin k+1)≤k*z.1+(-1)*z.2
    have term := mul_le_mul_of_nonneg_left xMin kPos.le
    nlinarith only [term,yMax]
  have lowRadius {t : ℝ} (tPos : 0≤t) (tHi : t≤1) :
      (nearRadiusFloor k x)^2<sqT t := by
    have xMin : -1≤x := by linarith only [xLo,yHi]
    have minimum : -1≤min x 0 := le_min xMin (by norm_num)
    have lowRadius : (k+min x 0)^2≤k*k := by
      have nonpositive := min_le_right x 0
      nlinarith only [mul_nonneg (neg_nonneg.mpr nonpositive)
        (show 0≤2*k+min x 0 by linarith only [large,minimum])]
    have aMin : (k+min x 0)^2≤dot A A := lowRadius.trans (by rw [aNorm]; linarith)
    exact large_tilt_chord_below_extent large xMin aMin zMin azLow tPos tHi
  let a' := turnSteps c (-s) A last
  let src' := U 1
  have backA : turnSteps c s a' last=A := undo_turns unit A last
  have backS : turnSteps c s src' last=z := by
    have back := turns_add c s v 1 last
    simpa only [src',U,z,show 1+last=n by omega] using back
  have srcBounds : k-2≤src'.1 ∧ src'.1≤k+x+3/50 ∧ y+93/100≤src'.2 ∧ src'.2≤3 :=
    first_pair_bounds large xLo xHi yLo yHi
  have a'Norm : dot a' a'=k*k+1 := by
    have norm := turns_preserve_squared_radius (c:=c) (s:=-s)
      (by nlinarith only [unit]) A last
    exact norm.trans aNorm
  have azHigh : dot A z≤0 := by
    change k*z.1≤z.2 at safeDot
    change k*z.1+(-1)*z.2≤0
    linarith only [safeDot]
  have relation : dot a' src'=dot A z := by
    rw [←dot_turns unit a' src' last,backA,backS]
  have areaLeft {e : Point} :
      orientedArea A (turnSteps c s e last)=orientedArea a' e := by
    rw [←area_turns unit a' e last,backA]
  have areaRight {e : Point} :
      orientedArea (turnSteps c s e last) z=orientedArea e src' := by
    rw [←area_turns unit e src' last,backS]
  have areaMiddle : orientedArea A z=orientedArea a' src' := by
    rw [←area_turns unit a' src' last,backA,backS]
  have a'Bounds := first_pair_target_bounds large a'Norm (relation ▸ azHigh) (areaMiddle ▸ aU) srcBounds.1
    (by linarith only [srcBounds.2.2.1,yLo]) srcBounds.2.2.2
  have firstNearBound := first_near_below large xHi yLo yHi
    a'Bounds.1 a'Bounds.2.1 a'Bounds.2.2 srcBounds.2.1 srcBounds.2.2.1
  let a₀ := turnSteps c (-s) A n
  have baseA : turnSteps c s a₀ n=A := undo_turns unit A n
  have a₀Norm : dot a₀ a₀=k*k+1 :=
    (turns_preserve_squared_radius (c:=c) (s:=-s) (by nlinarith only [unit]) A n).trans aNorm
  have dotBase : dot A z=dot a₀ v := by
    rw [←dot_turns unit a₀ v n,baseA]
  have areaBase : orientedArea A z=orientedArea a₀ v := by
    rw [←area_turns unit a₀ v n,baseA]
  have firstLeftBound := first_left_below large xLo xHi yLo yHi
    a₀Norm (dotBase ▸ azHigh) (areaBase ▸ aU)
  have edgeImage : turn c s A=(k,1) := by
    have den := (AcuteCapRates.denom_pos k).ne'
    apply Prod.ext <;> dsimp [A,c,s,turn,pairCos,pairSin] <;> field_simp [den] <;> ring
  have farEdge : P last = turnSteps c s A n := by
    simpa only [edgeImage,endEq,P] using turns_from_first c s A last
  have firstP : sqT (Tp last)<k*k+1 := by
    obtain ⟨_,_,leftP,rightP,_,_⟩ := edges last lastLt
    have baseLeft : orientedArea A (P last)=orientedArea a₀ A := by
      rw [farEdge,←area_turns unit a₀ A n,baseA]
    have baseRight : orientedArea (P last) z=orientedArea A v := by
      rw [farEdge,←area_turns unit A v n]
    have order : orientedArea A z/(orientedArea A (P last)+orientedArea (P last) z)<1 := by
      rw [baseLeft,baseRight,areaBase]
      apply radial_crossing_below (baseLeft ▸ leftP) (baseRight ▸ rightP)
      change orientedArea (a₀.1-1*k,a₀.2-1*(-1)) (k+x-1*k,y-1-1*(-1))<0
      have simplify : (k+x-1*k,y-1-1*(-1))=(x,y) := by
        apply Prod.ext <;> dsimp <;> ring
      rw [simplify]
      simpa only [one_mul,sub_neg_eq_add] using firstLeftBound
    have norm : dot (P last) (P last)=k*k+1 :=
      (turns_preserve_squared_radius unit (k,1) last).trans (by simp [dot])
    exact radial_crossing_squared_lt aU leftP rightP (by rw [norm]; nlinarith only [sq_nonneg k])
      (by rw [norm]; ring) order
  have firstC : sqT (Tc last)<(k-1/3)^2 := by
    obtain ⟨leftC,rightC,_,_,_,_⟩ := edges last lastLt
    have order : orientedArea A z/(orientedArea A (C last)+orientedArea (C last) z)<k-1/3 := by
      dsimp only [C]
      rw [areaLeft,areaRight,areaMiddle]
      apply radial_crossing_below
      · exact areaLeft ▸ leftC
      · exact areaRight ▸ rightC
      · simpa [orientedArea] using firstNearBound
    have norm : dot (C last) (C last)=1 :=
      (turns_preserve_squared_radius unit (1,0) last).trans (by norm_num [dot])
    exact radial_crossing_squared_lt aU leftC rightC (norm ▸ zero_lt_one) (by rw [norm,mul_one,pow_two]) order
  have lastC : sqT (Tc 0)<(k-1/3)^2 := by
    obtain ⟨aC,Cz,_,_,_,_⟩ := edges 0 (by omega)
    exact radial_crossing_squared_lt aU aC Cz (by norm_num [C,turnSteps,dot])
      (by simp [C,turnSteps,dot,pow_two]) (last_near_below_offset large xU yU yMax)
  exact ⟨n,nMin,xU,yU,yMax,⟨aU,edges⟩,
    crossing_bounds_of_endpoint_margins (by omega) ⟨aU,edges⟩ firstP firstC lastC aNorm.le
      (fun _ => lowRadius)⟩

theorem large_tilt_chord {k x y : ℝ} (large : 35≤k)
    (xLo : -y≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1) :
    let A : Point := (k,-1)
    let U := turnSteps (pairCos k) (pairSin k) (k+x,y-1)
    ∃ n : ℕ, 2≤n ∧ (U n).1≤1 ∧ 0<(U n).2 ∧ (U n).2≤k+1 ∧
      CrossingBounds k x A (U n) n := by
  obtain ⟨n,two,xMax,positive,yMax,_,crossings⟩ :=
    large_tilt_chord_with_sector large xLo xHi yLo yHi
  exact ⟨n,two,xMax,positive,yMax,crossings⟩

#print axioms large_tilt_chord

end OMA.S_mo_286155.AdaptiveApex
