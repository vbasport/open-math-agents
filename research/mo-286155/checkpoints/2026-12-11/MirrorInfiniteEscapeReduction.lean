import MirrorFiniteEscape

namespace OMA.S_mo_286155.MirrorInfiniteEscapeReduction

open MirrorTipConventions MirrorEnclosingSquare MirrorRegularArenaRays MirrorArenaSection
open MirrorWallSaturation MirrorWallBoundaryTips MirrorLoopFreeHeading MirrorFiniteEscape MirrorArenaOrbits

/-- On a generic line, either one launch from the source escapes under
both conventions or a nonrepeating orbit remains on the wall-access
boundary in one of the two unfolded directions. -/
theorem escape_or_infinite_boundary_on_a_line {n : ℕ} {ms : Fin n → Mirror}
    {R : ℝ} (positive : 0<R) (contained : ∀ i p, p∈(ms i).closedSegment → InsideSquare R p)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {source : Point} (inside : InsideSquare R source) (outside : ∀ i, source∉(ms i).closedSegment)
    {u : ℝ} (forward : VertexFreeDirection (enclosedMirrors ms R positive) source (1,u))
    (reverse : VertexFreeDirection (enclosedMirrors ms R positive) source (-1,-u))
    (loopFree : LoopFreeHeading ms (enclosedMirrors ms R positive) (1,u))
    (reverseLoopFree : LoopFreeHeading ms (enclosedMirrors ms R positive) (-1,-u)) :
    (∃ v : Point, (v=(1,u) ∨ v=(-1,-u)) ∧ EscapesWithReflectingTips ms ⟨source,v⟩ ∧ Escapes ms ⟨source,v⟩) ∨
      InfiniteBoundaryOrbit (enclosedMirrors ms R positive) R (1,u) ∨
      InfiniteBoundaryOrbit (enclosedMirrors ms R positive) R (-1,-u) := by
  classical
  let arena := enclosedMirrors ms R positive
  by_cases hasBoundary : ∃ x, InHeadingSection arena R (1,u) x ∧ WallBoundary arena R (1,u) x
  · obtain ⟨x,valid,boundary⟩ := hasBoundary
    exact .inr (boundary_yields_infinite_orbit_in_one_direction positive contained apart forward reverse
      loopFree reverseLoopFree valid boundary)
  · have none {x} (valid : InHeadingSection arena R (1,u) x) : ¬WallBoundary arena R (1,u) x :=
      fun boundary => hasBoundary ⟨x,valid,boundary⟩
    rcases escape_from_line_of_no_wall_boundary positive contained apart inside outside forward reverse none with a | b
    · exact .inl ⟨(1,u),.inl rfl,a,
        transparent_escape_from_vertex_free_reflecting_escape positive contained inside forward a⟩
    · exact .inl ⟨(-1,-u),.inr rfl,b,
        transparent_escape_from_vertex_free_reflecting_escape positive contained inside reverse b⟩

/-- If no launch from the source works under both tip rules, every
open slope interval contains a generic line with an infinite boundary
orbit. Every collision of that orbit uses an original mirror. -/
theorem trapping_forces_infinite_boundary_in_every_interval {n : ℕ} {ms : Fin n → Mirror}
    {R : ℝ} (positive : 0<R) (contained : ∀ i p, p∈(ms i).closedSegment → InsideSquare R p)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {source : Point} (inside : InsideSquare R source) (outside : ∀ i, source∉(ms i).closedSegment)
    (trapped : ∀ v : Point, v≠(0,0) → ¬(EscapesWithReflectingTips ms ⟨source,v⟩ ∧ Escapes ms ⟨source,v⟩))
    {lo hi : ℝ} (wide : lo<hi) :
    ∃ u, lo<u ∧ u<hi ∧
      (InfiniteBoundaryOrbit (enclosedMirrors ms R positive) R (1,u) ∨
        InfiniteBoundaryOrbit (enclosedMirrors ms R positive) R (-1,-u)) := by
  obtain ⟨u,low,high,forward,reverse,loopFree,reverseLoopFree⟩ :=
    exists_loop_free_vertex_free_line ms (enclosedMirrors ms R positive) source wide
  refine ⟨u,low,high,?_⟩
  rcases escape_or_infinite_boundary_on_a_line positive contained apart inside outside forward reverse loopFree reverseLoopFree
      with ⟨v,onLine,both⟩ | orbit
  · have moving : v≠(0,0) := by
      rcases onLine with rfl | rfl
      · exact fun stopped => one_ne_zero (congrArg Prod.fst stopped)
      · exact fun stopped => (neg_ne_zero.mpr one_ne_zero) (congrArg Prod.fst stopped)
    exact (trapped v moving both).elim
  · exact orbit

/-- To force escape, it suffices to exclude infinite nonrepeating
boundary orbits in both directions over one open slope interval. -/
theorem escape_of_interval_excluding_infinite_boundaries {n : ℕ} {ms : Fin n → Mirror}
    {R : ℝ} (positive : 0<R) (contained : ∀ i p, p∈(ms i).closedSegment → InsideSquare R p)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {source : Point} (inside : InsideSquare R source) (outside : ∀ i, source∉(ms i).closedSegment)
    {lo hi : ℝ} (wide : lo<hi)
    (noOrbit : ∀ u, lo<u → u<hi →
      ¬(InfiniteBoundaryOrbit (enclosedMirrors ms R positive) R (1,u) ∨
        InfiniteBoundaryOrbit (enclosedMirrors ms R positive) R (-1,-u))) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨source,v⟩ ∧ Escapes ms ⟨source,v⟩ := by
  by_contra! trapped
  obtain ⟨u,low,high,orbit⟩ := trapping_forces_infinite_boundary_in_every_interval positive contained apart
    inside outside (fun v moving both => trapped v moving both.1 both.2) wide
  exact noOrbit u low high orbit

#print axioms escape_or_infinite_boundary_on_a_line
#print axioms trapping_forces_infinite_boundary_in_every_interval
#print axioms escape_of_interval_excluding_infinite_boundaries

end OMA.S_mo_286155.MirrorInfiniteEscapeReduction
