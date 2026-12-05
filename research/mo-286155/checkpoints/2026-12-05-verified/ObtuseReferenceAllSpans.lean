import ObtuseLongApexEscape
import ObtuseCornerLaunchEscape

namespace OMA.S_mo_286155.ObtuseReferenceAllSpans

open TrapezoidBase MirrorInteriorLeg MirrorTipConventions
open ObtuseCornerLaunchEscape
open ObtuseDeepTraceExample (source)

/-- At the reference source and tilt angles, sufficiently close
horizontal levels admit escape for every choice of segment endpoints. -/
theorem escape_for_all_spans_at_close_heights {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+10/3077)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨source,v⟩ := by
  by_contra trapped
  obtain ⟨west,east⟩ := trapped_lower_span_strictly_covers_far_projections_any_upper_span
    ms 0 1 2 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [source]) (by norm_num [source]) geo.heights
    (by norm_num [source]) (by norm_num [source]) index_values
    geo.left geo.right geo.near geo.far (disjoint 0 3 (by decide)) (disjoint 1 3 (by decide)) trapped
  have gap := geo.heights
  have denom : 0<K-source.2 := by
    change 0<K-49/50
    linarith only [gap]
  have westBound : lowerCrossingOfSupportAim (-9) 1 K source.1 source.2≤ -7 := by
    have quotient : (K-1)*(source.1-(-9)*source.2)/(K-source.2)≤2 := by
      apply (div_le_iff₀ denom).mpr
      change (K-1)*((686/125:ℝ)-(-9)*(49/50))≤2*(K-49/50)
      linarith only [small]
    unfold lowerCrossingOfSupportAim
    linarith only [quotient]
  have eastBound : (-27/10:ℝ)≤lowerCrossingOfSupportAim 8 1 K source.1 source.2 := by
    have quotient : (-3:ℝ)≤(K-1)*(source.1-8*source.2)/(K-source.2) := by
      apply (le_div_iff₀ denom).mpr
      change -3*(K-49/50)≤(K-1)*((686/125:ℝ)-8*(49/50))
      linarith only [gap]
    unfold lowerCrossingOfSupportAim
    linarith only [quotient]
  have cover (x : ℝ) (inside : x∈Set.Icc (-7:ℝ) (-27/10)) :
      (x,1)∈(ms 2).closedSegment := by
    apply (ObtuseCornerReduction.horizontal_closed geo.near x).mpr
    exact ⟨west.le.trans (westBound.trans inside.1),inside.2.trans (eastBound.trans east.le)⟩
  obtain ⟨h,s,axis,δ,pos,near⟩ := ObtuseDeepShortLeft.common_interval_with_lower_coverage
    geo cover disjoint
  exact trapped ⟨(h,h*s),fun zero => axis (congrArg Prod.fst zero),
    (near s (by simpa using pos)).1⟩

#print axioms escape_for_all_spans_at_close_heights

end OMA.S_mo_286155.ObtuseReferenceAllSpans
