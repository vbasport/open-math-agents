import ObtuseAdaptivePivotGeometry
import ObtuseAdaptivePivotBand16
import ObtuseAdaptivePivotBand17
import ObtuseAdaptivePivotBand18
import ObtuseAdaptivePivotBand19
import ObtuseAdaptivePivotBand20
import ObtuseAdaptivePivotBand21

namespace OMA.S_mo_286155.ObtuseAdaptivePivotBand

open MirrorSlopeArithmetic ParametricApexChart FixedApex
open TrapezoidBase MirrorInteriorLeg MirrorTipConventions ObtuseWedgePhase
open ObtuseAdaptivePivotCheck (sources span certificate)
open ObtuseAdaptivePivotGeometry (escape_of_adaptive_pivot_certificate)

/-- Depending on the left tilt, between sixteen and twenty-one pairs of
reflections suffice to certify an escaping ray in this region. -/
theorem escape_in_adaptive_left_tilt_band {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLo : (109/10:ℝ) ≤ k) (kHi : k ≤ 149/10)
    (qLo : (61/10:ℝ) ≤ q) (qHi : q ≤ 107/10) (short : K ≤ 1+1/2000)
    (xBounds : x ∈ Set.Icc (53/10:ℝ) (57/10)) (yBounds : y ∈ Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v ≠ (0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have inside : sources.contains x y := by
    simpa [sources,MirrorAffineBounds.Box.contains] using
      ⟨xBounds.1,xBounds.2,yBounds.1,yBounds.2⟩
  apply escape_of_adaptive_pivot_certificate geo (by linarith only [kLo])
    qLo qHi short xBounds yBounds disjoint
  rcases le_or_gt k (1156/100:ℝ) with h16 | lo17
  · refine ⟨16,certificate ?_ inside ObtuseAdaptivePivotBand16.confirmed⟩
    constructor <;> norm_num [ObtuseAdaptivePivotBand16.slopes] <;> linarith only [kLo,h16]
  rcases le_or_gt k (1223/100:ℝ) with h17 | lo18
  · refine ⟨17,certificate ?_ inside ObtuseAdaptivePivotBand17.confirmed⟩
    constructor <;> norm_num [ObtuseAdaptivePivotBand17.slopes] <;> linarith only [lo17,h17]
  rcases le_or_gt k (129/10:ℝ) with h18 | lo19
  · refine ⟨18,certificate ?_ inside ObtuseAdaptivePivotBand18.confirmed⟩
    constructor <;> norm_num [ObtuseAdaptivePivotBand18.slopes] <;> linarith only [lo18,h18]
  rcases le_or_gt k (1357/100:ℝ) with h19 | lo20
  · refine ⟨19,certificate ?_ inside ObtuseAdaptivePivotBand19.confirmed⟩
    constructor <;> norm_num [ObtuseAdaptivePivotBand19.slopes] <;> linarith only [lo19,h19]
  rcases le_or_gt k (1423/100:ℝ) with h20 | lo21
  · refine ⟨20,certificate ?_ inside ObtuseAdaptivePivotBand20.confirmed⟩
    constructor <;> norm_num [ObtuseAdaptivePivotBand20.slopes] <;> linarith only [lo20,h20]
  refine ⟨21,certificate ?_ inside ObtuseAdaptivePivotBand21.confirmed⟩
  constructor <;> norm_num [ObtuseAdaptivePivotBand21.slopes] <;> linarith only [lo21,kHi]

#print axioms escape_in_adaptive_left_tilt_band

end OMA.S_mo_286155.ObtuseAdaptivePivotBand
