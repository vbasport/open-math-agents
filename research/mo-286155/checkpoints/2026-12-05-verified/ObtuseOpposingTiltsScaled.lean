import ObtuseOpposingTilts
import ObtuseHalfTurnScaled

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions

/-- The two alternatives for the opposite apex transport under scaling. -/
theorem normalize_apex_placement {ms : Fin 4 → Mirror} {H q x y : ℝ} (hPos : 0<H)
    (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x) :
    (0,0)∉((normalizationFrame H hPos).mirror (ms 1)).reflectingSegment ∨
      (q*q-1)*(y/H)≤2*q*(x/H) := by
  let F := normalizationFrame H hPos
  rcases placement with noRight|margin
  · left
    intro hit
    apply noRight
    apply (MirrorFrame.map_reflectingSegment F (0,0) (ms 1)).mp
    have zero : F.point (0,0)=(0,0) := by simp [F,normalized_point]
    rwa [zero]
  · right
    rw [←mul_div_assoc,←mul_div_assoc]
    exact div_le_div_of_nonneg_right margin hPos.le

/-- The upper mirror may be at any height above the lower one.
The source condition is in the original units. -/
theorem escape_for_opposing_tilts_at_any_upper_height_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H) (large : 100≤k)
    (qLo : (1:ℝ)≤q) (qHi : q≤k/4) (xLo : 0≤x) (yPos : 0<y)
    (east : x<q*y) (placement : (0,0)∉(ms 1).reflectingSegment ∨ (q*q-1)*y≤2*q*x)
    (lowSource : x+k*y≤H*radiusForTilts k q)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo hPos
  intro scene mapped
  let F := normalizationFrame H hPos
  have right : x/H<q*(y/H) := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right east hPos
  have low : x/H+k*(y/H)≤radiusForTilts k q := by
    rw [←mul_div_assoc,←add_div]
    exact (div_le_iff₀ hPos).mpr (by simpa only [mul_comm] using lowSource)
  exact escape_for_opposing_tilts_at_any_upper_height mapped large qLo qHi
    (div_nonneg xLo hPos.le) (div_pos yPos hPos) right (normalize_apex_placement hPos placement) low
    (fun i j distinct => (MirrorFrame.map_disjoint F _ _).mpr (disjoint i j distinct))

#print axioms escape_for_opposing_tilts_at_any_upper_height_scaled

end OMA.S_mo_286155.ObtuseHalfTurnEscape
