import ObtuseTiltDependentPhase

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open TrapezoidBase MirrorInteriorLeg MirrorTipConventions

example {ms : Fin 4 → Mirror} {K : ℝ} (geo : Layout ms (-40) 48 2 K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(-1/25,1/200),v⟩ := by
  exact escape_for_comparable_tilts_at_adaptive_phase_scaled geo (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [min_def]) (by norm_num [max_def]) disjoint

example {ms : Fin 4 → Mirror} (geo : Layout ms (-40) 48 2 (10003/5000))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(1/25,9/5),v⟩ := by
  exact escape_for_comparable_tilts_at_adaptive_phase_relative_gap_scaled geo (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [min_def]) (by norm_num [max_def]) disjoint

example {ms : Fin 4 → Mirror} (geo : Layout ms (-40) 48 2 (10003/5000))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(-9/5,9/5),v⟩ := by
  exact escape_for_comparable_tilts_at_adaptive_phase_relative_gap_scaled geo (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [min_def]) (by norm_num [max_def]) disjoint

example {ms : Fin 4 → Mirror} {K : ℝ} (geo : Layout ms (-100) 125 1 K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(0,1/1000),v⟩ := by
  exact escape_for_comparable_tilts_at_adaptive_phase geo (by norm_num) (by norm_num)
    (by norm_num [tiltTarget]) (by norm_num [tiltTarget]) (by norm_num)
    (by norm_num [min_def]) (by norm_num [max_def]) disjoint

example {ms : Fin 4 → Mirror} {K : ℝ} (geo : Layout ms (-40) 48 2 K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(3/20,1/200),v⟩ := by
  exact escape_for_comparable_tilts_in_wedge_scaled geo (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (.inl (by norm_num [max_def])) disjoint

example {ms : Fin 4 → Mirror} (geo : Layout ms (-40) 48 2 (10003/5000))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(19/10,1/25),v⟩ := by
  exact escape_for_comparable_tilts_in_wedge_scaled geo (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (.inr ⟨by norm_num,by norm_num [max_def]⟩) disjoint

example {ms : Fin 4 → Mirror} (geo : Layout ms (-40) 48 2 (40023/20000))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(0,9/5),v⟩ := by
  exact escape_with_small_corner_projections_scaled geo (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) disjoint

example {ms : Fin 4 → Mirror} {K : ℝ} (geo : Layout ms (-40) 48 2 K)
    (missing : (0,0)∉(ms 1).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(-9/5,1/20),v⟩ := by
  have denom : 0<K-(1/20:ℝ) := by linarith only [geo.heights]
  have weight : (K-2)/(K-(1/20:ℝ))<1 :=
    (div_lt_one denom).mpr (by linarith)
  apply escape_with_small_left_corner_projection_scaled geo (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ _ missing disjoint
  · have bound := mul_lt_mul_of_pos_left weight (by norm_num : (0:ℝ)<1/5)
    norm_num at bound ⊢
    linarith only [bound]
  · have bound := mul_lt_mul_of_pos_left weight (by norm_num : (0:ℝ)<21/5)
    norm_num at bound ⊢
    linarith only [bound]

example {ms : Fin 4 → Mirror} (geo : Layout ms (-24) 27 2 (20017/10000))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(7/5,9/5),v⟩ := by
  exact escape_with_small_corner_projections_at_phase_scaled geo (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [tiltTarget]) (by norm_num [tiltTarget])
    (by norm_num) (by norm_num) (by norm_num) (.inl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) disjoint

example {ms : Fin 4 → Mirror} (geo : Layout ms (-28) 28 2 (20019/10000))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(19/10,9/5),v⟩ := by
  exact escape_with_small_corner_projections_at_phase_scaled geo (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [tiltTarget]) (by norm_num [tiltTarget])
    (by norm_num) (by norm_num) (by norm_num) (.inr ⟨by norm_num,by norm_num⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) disjoint

end OMA.S_mo_286155.ObtuseHalfTurnEscape
