import ObtuseDeepShortLeft
import ObtuseOpenEscapeSources

namespace OMA.S_mo_286155.ObtuseDeepSourceNeighborhood

open MirrorEndpointEvents MirrorEndpointPerturbation MirrorEscapeStability MirrorInteriorLeg
open MirrorSeparation MirrorTipConventions MirrorWordAvoidance MirrorWordUnfold
open ObtuseOpenEscapeSources ObtuseWedgePhase TrapezoidBase
open ObtuseDeepTraceExample (ranges source source_clear_of_faces)
open ObtuseDeepShortLeft (common_interval_with_lower_coverage)
open ReflectingBranchCertificate (Face)

/-- A common interval of escaping launch slopes contains a regular
direction. Its clear finite escape persists when the source moves. -/
theorem common_interval_gives_open_source_region {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h s : ℝ} (axis : h≠0)
    (outside : ∀ i, o∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (interval : HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨o,(h,h*v)⟩ ∧ Escapes ms ⟨o,(h,h*v)⟩)) :
    ∃ (v : ℝ) (δ : ℝ), 0<δ ∧ ∀ p, distance p o<δ →
      EscapesWithReflectingTips ms ⟨p,(h,h*v)⟩ ∧ Escapes ms ⟨p,(h,h*v)⟩ := by
  obtain ⟨ε,positive,escapes⟩ := interval
  obtain ⟨v,lo,hi,regular⟩ := avoid_finite_lists (endpointSlopes ms o)
    (s-ε) (s+ε) (by linarith only [positive])
  have close : |v-s|<ε := abs_lt.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  obtain ⟨word,a,route,moving,clear⟩ := (escapes v close).1
  have openRoute := (follows_agrees_after_word axis regular (Follows.nil ⟨o,(h,h*v)⟩)).mp route
  have clearEscape : ClearEscape ms ⟨o,(h,h*v)⟩ :=
    ⟨word,a,regular_word_is_clear axis regular openRoute,moving,clear⟩
  obtain ⟨δ,pos,near⟩ := clear_escape_open_in_source
    (fun zero => axis (congrArg Prod.fst zero)) outside disjoint clearEscape
  exact ⟨v,δ,pos,near⟩

/-- With only the lower cap coverage requirement, every disjoint layout
in the apex-escape family has an open two-dimensional region of sources
sharing an escaping direction under both tip conventions. -/
theorem open_source_region_with_lower_coverage {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (covers : ∀ z∈Set.Icc (-7:ℝ) (-27/10), (z,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ (w : Point) (δ : ℝ), w≠(0,0) ∧ 0<δ ∧ ∀ p, distance p source<δ →
      (0<p.2 ∧ p.2<1 ∧ (-9)*p.2<p.1 ∧ p.1<8*p.2) ∧
      (∀ i, p∉(ms i).closedSegment) ∧
      EscapesWithReflectingTips ms ⟨p,w⟩ ∧ Escapes ms ⟨p,w⟩ := by
  have faces (i : Fin 4) (active : i≠3) : (ranges i).face.fits (ms i) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Face.fits] using geo.left
    · simpa [ranges,Face.fits] using geo.right
    · simpa [ranges,Face.fits] using geo.near
    · exact (active rfl).elim
  have outside := source_clear_of_faces geo.heights faces geo.far
  obtain ⟨h,s,axis,interval⟩ := common_interval_with_lower_coverage geo covers disjoint
  obtain ⟨v,δ,pos,stable⟩ := common_interval_gives_open_source_region axis outside disjoint interval
  obtain ⟨r,rPos,noContact⟩ := source_clearance outside
  refine ⟨(h,h*v),min (min δ r) (1/100),fun zero => axis (congrArg Prod.fst zero),
    lt_min (lt_min pos rPos) (by norm_num),fun p close => ?_⟩
  have safe := close.trans_le (min_le_left _ _)
  have small := close.trans_le (min_le_right _ _)
  have x : |p.1-(686/125:ℝ)|<1/100 := by
    exact (le_add_of_nonneg_right (abs_nonneg (p.2-source.2))).trans_lt small
  have y : |p.2-(49/50:ℝ)|<1/100 := by
    exact (le_add_of_nonneg_left (abs_nonneg (p.1-source.1))).trans_lt small
  obtain ⟨xlo,xhi⟩ := abs_lt.mp x
  obtain ⟨ylo,yhi⟩ := abs_lt.mp y
  refine ⟨⟨?_,?_,?_,?_⟩,fun i => noContact i p (safe.trans_le (min_le_right _ _)),
    stable p (safe.trans_le (min_le_left _ _))⟩ <;> linarith only [xlo,xhi,ylo,yhi]

#print axioms common_interval_gives_open_source_region
#print axioms open_source_region_with_lower_coverage

end OMA.S_mo_286155.ObtuseDeepSourceNeighborhood
