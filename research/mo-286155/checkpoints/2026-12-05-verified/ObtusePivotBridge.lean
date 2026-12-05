import ObtusePivotBridgePart1
import ObtusePivotBridgePart2
import ObtusePivotBridgePart3
import ObtusePivotBridgePart4
import ObtuseAdaptivePivotBand
import ObtuseHalfTurnEscape

namespace OMA.S_mo_286155.ObtusePivotBridge

open MirrorSlopeArithmetic TrapezoidBase MirrorInteriorLeg MirrorTipConventions
open PivotSlopeIntervals
open ObtuseAdaptivePivotCheck (check sources certificate)
open ObtuseAdaptivePivotGeometry (escape_of_adaptive_pivot_certificate)
open ObtusePivotBridgeRange (boundary slopes partition)

private theorem checked {i : ℕ} (small : i≤13) :
    ∃ depth, bisectCheck (check (22+i)) depth (slopes i) = true := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨
      i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨5,ObtusePivotBridgePart1.confirmed_22⟩
  · exact ⟨5,ObtusePivotBridgePart1.confirmed_23⟩
  · exact ⟨5,ObtusePivotBridgePart1.confirmed_24⟩
  · exact ⟨5,ObtusePivotBridgePart1.confirmed_25⟩
  · exact ⟨4,ObtusePivotBridgePart2.confirmed_26⟩
  · exact ⟨4,ObtusePivotBridgePart2.confirmed_27⟩
  · exact ⟨4,ObtusePivotBridgePart2.confirmed_28⟩
  · exact ⟨4,ObtusePivotBridgePart2.confirmed_29⟩
  · exact ⟨4,ObtusePivotBridgePart3.confirmed_30⟩
  · exact ⟨4,ObtusePivotBridgePart3.confirmed_31⟩
  · exact ⟨4,ObtusePivotBridgePart3.confirmed_32⟩
  · exact ⟨4,ObtusePivotBridgePart3.confirmed_33⟩
  · exact ⟨3,ObtusePivotBridgePart4.confirmed_34⟩
  · exact ⟨3,ObtusePivotBridgePart4.confirmed_35⟩

/-- Alternating reflection counts fill the interval between the finite
source-box certificate and the unbounded rotation argument. -/
theorem escape_in_bridge_interval {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLo : (149/10:ℝ)≤k) (kHi : k≤607/25)
    (qLo : (61/10:ℝ)≤q) (qHi : q≤107/10) (short : K≤1+1/2000)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have inside : sources.contains x y := by
    simpa [sources,MirrorAffineBounds.Box.contains] using
      ⟨xBounds.1,xBounds.2,yBounds.1,yBounds.2⟩
  obtain ⟨i,small,tilt⟩ := partition (k := k) (by simpa [boundary] using kLo) 13
    (by norm_num [boundary]; linarith only [kHi])
  obtain ⟨depth,good⟩ := checked small
  have selected := certificate (old := .lit (.lit 0)) tilt inside good
  exact escape_of_adaptive_pivot_certificate geo (by linarith only [kLo])
    qLo qHi short xBounds yBounds disjoint ⟨22+i,selected⟩

/-- Escape for every left tilt of magnitude at least 10.9 in this
source rectangle and horizontal gap range. -/
theorem escape_above_left_tilt_threshold {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLo : (109/10:ℝ)≤k)
    (qLo : (61/10:ℝ)≤q) (qHi : q≤107/10) (short : K≤1+1/2000)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  rcases le_or_gt k (149/10:ℝ) with below|above
  · exact ObtuseAdaptivePivotBand.escape_in_adaptive_left_tilt_band geo kLo below
      qLo qHi short xBounds yBounds disjoint
  rcases le_or_gt k (24:ℝ) with below|above'
  · exact escape_in_bridge_interval geo above.le (by linarith only [below])
      qLo qHi short xBounds yBounds disjoint
  exact ObtuseHalfTurnEscape.escape_for_unbounded_left_tilts geo above'.le
    qLo qHi short xBounds yBounds disjoint

#print axioms escape_in_bridge_interval
#print axioms escape_above_left_tilt_threshold

end OMA.S_mo_286155.ObtusePivotBridge
