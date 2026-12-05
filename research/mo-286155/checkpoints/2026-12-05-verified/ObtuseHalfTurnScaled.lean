import ObtuseHalfTurnEscape
import ObtuseAdaptiveApexScaled

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions

/-- The relative gap and source bounds expressed at an arbitrary
positive height of the lower horizontal mirror. -/
theorem escape_for_large_left_tilts_at_relative_gap_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤107/10) (short : K≤H+(H-y)/14)
    (xBounds : x∈Set.Icc H ((57/10)*H)) (yLo : (71/100)*H≤y) (under : y<H)
    (east : x<q*y) (rightMargin : (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo hPos
  intro scene mapped
  have gap : K/H≤1+(1-y/H)/14 := by
    apply (div_le_iff₀ hPos).mpr
    have identity : (1+(1-y/H)/14)*H=H+(H-y)/14 := by
      field_simp [hPos.ne']
    simpa only [identity] using short
  have source : x/H∈Set.Icc (1:ℝ) (57/10) :=
    ⟨(le_div_iff₀ hPos).mpr (by simpa only [one_mul] using xBounds.1),
      (div_le_iff₀ hPos).mpr xBounds.2⟩
  have within : (71/100:ℝ)≤y/H := (le_div_iff₀ hPos).mpr yLo
  have below : y/H<1 := (div_lt_one hPos).mpr under
  have right : x/H<q*(y/H) := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right east hPos
  have margin : (q*q-1)*(y/H)≤2*q*(x/H) := by
    rw [←mul_div_assoc,←mul_div_assoc]
    exact div_le_div_of_nonneg_right rightMargin hPos.le
  exact escape_for_large_left_tilts_at_relative_gap mapped large qLo qHi gap source within below right margin
    (fun i j distinct => (MirrorFrame.map_disjoint (normalizationFrame H hPos) _ _).mpr (disjoint i j distinct))

#print axioms escape_for_large_left_tilts_at_relative_gap_scaled

end OMA.S_mo_286155.ObtuseHalfTurnEscape
