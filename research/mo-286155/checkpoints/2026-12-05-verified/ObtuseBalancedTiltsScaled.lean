import ObtuseBalancedTilts
import ObtuseOpposingTiltsScaled

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions

/-- Equal tilt magnitudes and any upper level, at an arbitrary
positive lower-mirror height. -/
theorem escape_for_balanced_tilts_at_any_upper_height_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤k)
    (xLo : 0≤x) (yPos : 0<y) (central : x≤(13/25)*k*y) (east : x<q*y)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (lowSource : x+k*y≤H/8)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo hPos
  intro scene mapped
  have center : x/H≤(13/25)*k*(y/H) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right central hPos.le
  have right : x/H<q*(y/H) := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right east hPos
  have low : x/H+k*(y/H)≤1/8 := by
    rw [←mul_div_assoc,←add_div]
    exact (div_le_iff₀ hPos).mpr (by linarith only [lowSource])
  exact escape_for_balanced_tilts_at_any_upper_height mapped large qLo qHi
    (div_nonneg xLo hPos.le) (div_pos yPos hPos) center right
    (normalize_apex_placement hPos placement) low
    (fun i j distinct => (MirrorFrame.map_disjoint (normalizationFrame H hPos) _ _).mpr (disjoint i j distinct))

#print axioms escape_for_balanced_tilts_at_any_upper_height_scaled

end OMA.S_mo_286155.ObtuseHalfTurnEscape
