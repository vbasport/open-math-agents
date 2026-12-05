import AdaptiveApexChord

namespace OMA.S_mo_286155.AdaptiveApex

/-- Signed area of the two vectors from the unfolding center. -/
noncomputable def orientedArea (u v : Point) : ℝ := u.1*v.2-u.2*v.1

noncomputable def crossingParameter (u v edge : Point) : ℝ :=
  orientedArea u edge/(orientedArea u edge+orientedArea edge v)

theorem radial_crossing {u v edge : Point}
    (uv : 0<orientedArea u v) (ue : 0<orientedArea u edge) (ev : 0<orientedArea edge v) :
    let t := crossingParameter u v edge
    let r := orientedArea u v/(orientedArea u edge+orientedArea edge v)
    0<t ∧ t<1 ∧ 0<r ∧ blend u v t=(r*edge.1,r*edge.2) := by
  let d := orientedArea u edge+orientedArea edge v
  have dPos : 0<d := add_pos ue ev
  change 0<orientedArea u edge/d ∧ orientedArea u edge/d<1 ∧ 0<orientedArea u v/d ∧
    blend u v (orientedArea u edge/d)=(orientedArea u v/d*edge.1,orientedArea u v/d*edge.2)
  refine ⟨div_pos ue dPos,(div_lt_one dPos).mpr ?_,div_pos uv dPos,?_⟩
  · exact lt_add_of_pos_right _ ev
  · apply Prod.ext
    · change (1-orientedArea u edge/d)*u.1+(orientedArea u edge/d)*v.1=_
      field_simp [dPos.ne']
      dsimp [d,orientedArea]
      ring
    · change (1-orientedArea u edge/d)*u.2+(orientedArea u edge/d)*v.2=_
      field_simp [dPos.ne']
      dsimp [d,orientedArea]
      ring

theorem radial_crossing_order {u v earlier later : Point}
    (uv : 0<orientedArea u v) (arc : 0<orientedArea earlier later)
    (firstA : 0<orientedArea u earlier) (firstB : 0<orientedArea earlier v)
    (lastA : 0<orientedArea u later) (lastB : 0<orientedArea later v) :
    crossingParameter u v earlier<crossingParameter u v later := by
  unfold crossingParameter
  apply (div_lt_div_iff₀ (add_pos firstA firstB) (add_pos lastA lastB)).mpr
  have relation :
      orientedArea u later*(orientedArea u earlier+orientedArea earlier v)-
        orientedArea u earlier*(orientedArea u later+orientedArea later v)=
          orientedArea u v*orientedArea earlier later := by
    dsimp [orientedArea]
    ring
  exact sub_pos.mp (relation ▸ mul_pos uv arc)

theorem radial_crossing_unique {u v edge : Point} {t : ℝ}
    (ue : 0<orientedArea u edge) (ev : 0<orientedArea edge v)
    (on : orientedArea edge (blend u v t)=0) :
    t=crossingParameter u v edge := by
  have affine : orientedArea edge (blend u v t)=
      t*(orientedArea u edge+orientedArea edge v)-orientedArea u edge := by
    dsimp [orientedArea,blend]
    ring
  rw [crossingParameter,eq_div_iff (ne_of_gt (add_pos ue ev))]
  rw [affine] at on
  exact sub_eq_zero.mp on

#print axioms radial_crossing
#print axioms radial_crossing_order
#print axioms radial_crossing_unique

end OMA.S_mo_286155.AdaptiveApex
