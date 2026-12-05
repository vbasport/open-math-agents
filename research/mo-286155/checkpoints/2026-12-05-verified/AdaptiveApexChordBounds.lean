import AdaptiveApexLandings

namespace OMA.S_mo_286155.AdaptiveApex

theorem squared_radius_convex (u v : Point) {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    dot (blend u v t) (blend u v t)≤(1-t)*dot u u+t*dot v v := by
  let diff : Point := (u.1-v.1,u.2-v.2)
  have relation : dot (blend u v t) (blend u v t)=
      (1-t)*dot u u+t*dot v v-t*(1-t)*dot diff diff := by
    dsimp [dot,blend,diff]
    ring
  have nonnegative : 0≤dot diff diff :=
    add_nonneg (mul_self_nonneg diff.1) (mul_self_nonneg diff.2)
  rw [relation]
  exact sub_le_self _ (mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) nonnegative)

theorem blend_subsegment (u v : Point) {a b t : ℝ} (order : a<b) :
    blend (blend u v a) (blend u v b) ((t-a)/(b-a))=blend u v t := by
  have nonzero := (sub_pos.mpr order).ne'
  apply Prod.ext <;> dsimp [blend] <;> field_simp [nonzero] <;> ring

theorem squared_radius_between_of_right_strict (u v : Point) {a b t bound : ℝ}
    (aLt : a<t) (bLe : t≤b)
    (aBound : dot (blend u v a) (blend u v a)≤bound)
    (bBound : dot (blend u v b) (blend u v b)<bound) :
    dot (blend u v t) (blend u v t)<bound := by
  have ordered := aLt.trans_le bLe
  let s := (t-a)/(b-a)
  have sPos : 0<s := div_pos (sub_pos.mpr aLt) (sub_pos.mpr ordered)
  have sHi : s≤1 := (div_le_one (sub_pos.mpr ordered)).mpr (by linarith only [bLe])
  have square := squared_radius_convex (blend u v a) (blend u v b) sPos.le sHi
  change dot (blend (blend u v a) (blend u v b) ((t-a)/(b-a)))
    (blend (blend u v a) (blend u v b) ((t-a)/(b-a)))≤_ at square
  rw [blend_subsegment u v ordered] at square
  have first := mul_le_mul_of_nonneg_left aBound (sub_nonneg.mpr sHi)
  have last := mul_lt_mul_of_pos_left bBound sPos
  nlinarith only [square,first,last]

theorem squared_radius_between_strict (u v : Point) {a b t bound : ℝ}
    (aLe : a≤t) (bLe : t≤b)
    (aBound : dot (blend u v a) (blend u v a)<bound)
    (bBound : dot (blend u v b) (blend u v b)<bound) :
    dot (blend u v t) (blend u v t)<bound := by
  rcases eq_or_lt_of_le aLe with eq|lt
  · simpa only [←eq] using aBound
  · exact squared_radius_between_of_right_strict u v lt bLe aBound.le bBound

theorem radial_crossing_squared_lt {u v edge : Point} {r bound : ℝ}
    (uv : 0<orientedArea u v) (ue : 0<orientedArea u edge) (ev : 0<orientedArea edge v)
    (edgeNorm : 0<dot edge edge) (boundEq : r*r*dot edge edge=bound)
    (under : orientedArea u v/(orientedArea u edge+orientedArea edge v)<r) :
    dot (blend u v (crossingParameter u v edge)) (blend u v (crossingParameter u v edge))<bound := by
  obtain ⟨_,_,pos,hit⟩ := radial_crossing uv ue ev
  let amount := orientedArea u v/(orientedArea u edge+orientedArea edge v)
  have relation : dot (blend u v (crossingParameter u v edge))
      (blend u v (crossingParameter u v edge))=amount*amount*dot edge edge := by
    rw [show blend u v (crossingParameter u v edge)=(amount*edge.1,amount*edge.2) from hit]
    dsimp [dot]
    ring
  have small : amount*amount<r*r := by
    have rPos : 0<r := pos.trans under
    nlinarith only [mul_pos (sub_pos.mpr under) (add_pos rPos pos)]
  rw [relation,←boundEq]
  exact mul_lt_mul_of_pos_right small edgeNorm

#print axioms squared_radius_between_of_right_strict
#print axioms radial_crossing_squared_lt

end OMA.S_mo_286155.AdaptiveApex
