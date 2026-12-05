import AdaptiveApexCrossing
import AdaptiveApexRotation

namespace OMA.S_mo_286155.AdaptiveApex

/-- A shifted determinant tests whether the radial crossing is closer
to the unfolding center than a prescribed point on the same ray. -/
theorem radial_crossing_below {u v edge : Point} {r : ℝ}
    (ue : 0<orientedArea u edge) (ev : 0<orientedArea edge v)
    (below : orientedArea (u.1-r*edge.1,u.2-r*edge.2)
      (v.1-r*edge.1,v.2-r*edge.2)<0) :
    orientedArea u v/(orientedArea u edge+orientedArea edge v)<r := by
  apply (div_lt_iff₀ (add_pos ue ev)).mpr
  dsimp [orientedArea] at below ⊢
  nlinarith only [below]

/-- The last near crossing is inside the radius of the near-left corner
aim whenever the unfolded source has passed the vertical axis. -/
theorem last_near_below {k : ℝ} {z : Point}
    (kPos : 0<k) (zX : z.1≤0) (zY : 0<z.2) :
    orientedArea (k,-1) z/(orientedArea (k,-1) (1,0)+orientedArea (1,0) z)<k := by
  apply radial_crossing_below (by norm_num [orientedArea]) (by simpa [orientedArea] using zY)
  dsimp [orientedArea]
  linarith only [kPos,zX]

/-- In the original frame, the first left landing has positive height
when the source lies between the vertical axis and x=y. -/
theorem first_left_below {k x y : ℝ} {target : Point}
    (large : 35≤k) (xLo : -y≤x) (xHi : x<y) (yLo : 0<y) (yHi : y<1)
    (norm : dot target target=k*k+1) (behind : dot target (k+x,y-1)≤0)
    (ordered : 0<orientedArea target (k+x,y-1)) :
    orientedArea (target.1-k,target.2+1) (x,y)<0 := by
  have kPos : 0<k := by linarith only [large]
  have startX : 0<k+x := by linarith only [large,xLo,yHi]
  have startY : y-1<0 := sub_neg.mpr yHi
  have targetX : target.1<0 := by
    by_contra! pos
    have lhs := mul_nonpos_of_nonneg_of_nonpos pos startY.le
    dsimp [orientedArea] at ordered
    have down := neg_of_mul_neg_left (show target.2*(k+x)<0 by linarith only [lhs,ordered]) startX.le
    dsimp [dot] at behind
    linarith only [behind,mul_nonneg pos startX.le,mul_pos_of_neg_of_neg down startY]
  have targetXLo : -(k+1)≤target.1 := by
    by_contra! low
    have q := mul_pos (sub_pos.mpr low) (show 0< -target.1+k+1 by linarith only [low,large])
    dsimp [dot] at norm
    nlinarith only [q,sq_nonneg target.2,norm,large]
  have targetYHi : target.2≤2 := by
    by_contra! hi
    have big := mul_lt_mul_of_pos_right hi startX
    have lighter := mul_le_mul_of_nonpos_right targetXLo startY.le
    dsimp [orientedArea] at ordered
    nlinarith only [big,lighter,ordered,xLo,yHi,mul_nonneg kPos.le yLo.le,large]
  have targetY : -k≤target.2+1 := by
    by_contra! low
    have h : target.2 < -(k+1) := by linarith only [low]
    have q := mul_pos (sub_pos.mpr h) (show 0< -target.2+k+1 by linarith only [h,kPos])
    dsimp [dot] at norm
    nlinarith only [q,sq_nonneg target.1,norm,kPos]
  dsimp [orientedArea]
  by_cases xNonneg : 0≤x
  · nlinarith only [mul_neg_of_neg_of_pos targetX yLo,
      mul_le_mul_of_nonneg_right targetY xNonneg,mul_lt_mul_of_pos_left xHi kPos]
  · have cap := (mul_le_mul_of_nonpos_right (show target.2+1≤3 by linarith only [targetYHi])
      (show x≤0 by linarith only [xNonneg]))
    nlinarith only [cap,xLo,mul_neg_of_neg_of_pos targetX yLo,
      mul_pos (show 0<k-3 by linarith only [large]) yLo]

theorem last_near_below_offset_of_small_bound {k : ℝ} {z : Point}
    (large : 3≤k) (zX : z.1≤1) (zY : 0<z.2) (top : z.2≤k+1) :
    orientedArea (k,-1) z/(orientedArea (k,-1) (1,0)+orientedArea (1,0) z)<k-1/3 := by
  apply radial_crossing_below (by norm_num [orientedArea]) (by simpa [orientedArea] using zY)
  dsimp [orientedArea]
  linarith only [large,zX,top]

theorem last_near_below_offset {k : ℝ} {z : Point}
    (large : 35≤k) (zX : z.1≤1) (zY : 0<z.2) (top : z.2≤k+1) :
    orientedArea (k,-1) z/(orientedArea (k,-1) (1,0)+orientedArea (1,0) z)<k-1/3 :=
  last_near_below_offset_of_small_bound (by linarith only [large]) zX zY top

theorem first_near_below {k x y : ℝ} {apex src : Point}
    (large : 35≤k) (xHi : x<y) (yLo : 0<y) (yHi : y<1)
    (apexX : apex.1≤4) (apexYLo : -(k+1)≤apex.2) (apexYHi : apex.2≤0)
    (srcX : src.1≤k+x+3/50) (srcY : y+93/100≤src.2) :
    orientedArea (apex.1-(k-1/3),apex.2) (src.1-(k-1/3),src.2)<0 := by
  have xNeg : apex.1-(k-1/3)≤0 := by linarith only [apexX,large]
  have xBound : src.1-(k-1/3)≤y+2/5 := by linarith only [srcX,xHi]
  have aBound : apex.1-(k-1/3)≤5-k := by linarith only [apexX]
  have upper := (mul_le_mul_of_nonpos_left srcY xNeg).trans
    (mul_le_mul_of_nonneg_right aBound (by linarith only [yLo]))
  have other := (mul_le_mul_of_nonpos_left xBound apexYHi).trans'
    (mul_le_mul_of_nonneg_right apexYLo (show 0≤y+2/5 by linarith only [yLo]))
  dsimp [orientedArea]
  nlinarith only [upper,other,large,yHi]

/-- A lower bound on the near contact radius, with coordinates centered
at the crossing of the left and near supporting lines. -/
noncomputable def nearRadiusFloor (k x : ℝ) : ℝ :=
  if 0≤x then 2*k/3+2/3 else 2*(k+x)/3

theorem near_radius_floor_pos {k x : ℝ} (large : 35≤k) (xMin : -1≤x) :
    0<nearRadiusFloor k x := by
  unfold nearRadiusFloor
  split <;> linarith only [large,xMin]

/-- Keeping the source radius and the forced near extent tied to the
same source coordinate gives enough chord clearance. -/
theorem large_tilt_chord_below_extent {k x t : ℝ} {u v : Point}
    (large : 35≤k) (xMin : -1≤x)
    (uMin : (k+min x 0)^2≤dot u u) (vMin : (k+min x 0)^2≤dot v v)
    (angle : -(2*k+k*pairSin k+1)≤dot u v) (tLo : 0≤t) (tHi : t≤1) :
    (nearRadiusFloor k x)^2<dot (blend u v t) (blend u v t) := by
  let a := (1-t)*(1-t)
  let b := t*t
  let c := 2*t*(1-t)
  let r := k+min x 0
  have total : a+b=1-c := by dsimp [a,b,c]; ring
  have cNonneg : 0≤c := mul_nonneg (mul_nonneg (by norm_num) tLo) (sub_nonneg.mpr tHi)
  have cMax : c≤1/2 := by dsimp [c]; nlinarith only [sq_nonneg (2*t-1)]
  have body : dot (blend u v t) (blend u v t)=a*dot u u+b*dot v v+c*dot u v := by
    dsimp [a,b,c,blend,dot]
    ring
  have lower := add_le_add (add_le_add (mul_le_mul_of_nonneg_left uMin (mul_self_nonneg (1-t)))
    (mul_le_mul_of_nonneg_left vMin (mul_self_nonneg t))) (mul_le_mul_of_nonneg_left angle cNonneg)
  change a*r^2+b*r^2+c*(-(2*k+k*pairSin k+1))≤_ at lower
  rw [body]
  have sinPos : 0<pairSin k := div_pos (by linarith only [large]) (AcuteCapRates.denom_pos k)
  have ks : k*pairSin k<2 := by
    unfold pairSin
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (AcuteCapRates.denom_pos k)).mpr (by nlinarith)
  have compare : (r^2-(2*k+k*pairSin k+1))/2≤a*r^2+b*r^2+c*(-(2*k+k*pairSin k+1)) := by
    nlinarith only [congrArg (fun z : ℝ => z*r^2) total,
      mul_nonneg (sub_nonneg.mpr cMax)
        (show 0≤r^2+2*k+k*pairSin k+1 by nlinarith only [sq_nonneg r,large,mul_pos (show 0<k by linarith only [large]) sinPos])]
  have growth := mul_nonneg (show 0≤k by linarith only [large]) (sub_nonneg.mpr large)
  have space : (nearRadiusFloor k x)^2≤(r^2-(2*k+3))/2 := by
    by_cases nonnegative : 0≤x
    · dsimp [r]
      rw [nearRadiusFloor,if_pos nonnegative,min_eq_right nonnegative,add_zero]
      nlinarith only [growth,large]
    · have negative : x≤0 := (lt_of_not_ge nonnegative).le
      dsimp [r]
      rw [nearRadiusFloor,if_neg nonnegative,min_eq_left negative]
      have radiusLower : (k-1)^2≤(k+x)^2 := by
        nlinarith only [mul_nonneg (show 0≤x+1 by linarith only [xMin])
          (show 0≤2*k+x-1 by linarith only [large,xMin])]
      nlinarith only [radiusLower,growth,large]
  have sharp : (r^2-(2*k+3))/2<(r^2-(2*k+k*pairSin k+1))/2 := by linarith only [ks]
  exact (space.trans_lt sharp).trans_le (compare.trans lower)

#print axioms first_left_below
#print axioms first_near_below
#print axioms last_near_below
#print axioms large_tilt_chord_below_extent

end OMA.S_mo_286155.AdaptiveApex
