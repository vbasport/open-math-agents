import ObtuseHeightAdaptivePhase
import ObtuseHalfTurnScaled

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions

/-- The height-adaptive rotation certificate expressed at any
positive height of the lower horizontal mirror. -/
theorem escape_for_large_left_tilts_with_height_adaptive_phase_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H) (large : 100≤k)
    (yPos : 0<y) (qLo : (1:ℝ)≤q) (qHi : q≤107/10)
    (short : K≤H+(y/H)*(H-y)/14)
    (xBounds : x∈Set.Icc (0:ℝ) ((57/10)*H)) (under : y<H)
    (east : x<q*y) (rightMargin : (q*q-1)*y≤2*q*x)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo hPos
  intro scene mapped
  have yPositive : 0<y/H := div_pos yPos hPos
  have gap : K/H≤1+(y/H)*(1-y/H)/14 := by
    apply (div_le_iff₀ hPos).mpr
    have identity : (1+(y/H)*(1-y/H)/14)*H=H+(y/H)*(H-y)/14 := by
      field_simp [hPos.ne']
    simpa only [identity] using short
  have source : x/H∈Set.Icc (0:ℝ) (57/10) :=
    ⟨div_nonneg xBounds.1 hPos.le,(div_le_iff₀ hPos).mpr xBounds.2⟩
  have below : y/H<1 := (div_lt_one hPos).mpr under
  have right : x/H<q*(y/H) := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right east hPos
  have margin : (q*q-1)*(y/H)≤2*q*(x/H) := by
    rw [←mul_div_assoc,←mul_div_assoc]
    exact div_le_div_of_nonneg_right rightMargin hPos.le
  exact escape_for_large_left_tilts_with_height_adaptive_phase mapped large yPositive
    qLo qHi gap source below right margin
    (fun i j distinct => (MirrorFrame.map_disjoint (normalizationFrame H hPos) _ _).mpr (disjoint i j distinct))

#print axioms escape_for_large_left_tilts_with_height_adaptive_phase_scaled

end OMA.S_mo_286155.ObtuseHalfTurnEscape
