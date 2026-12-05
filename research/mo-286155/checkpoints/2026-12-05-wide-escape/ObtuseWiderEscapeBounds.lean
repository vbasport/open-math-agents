import ObtuseWiderTraceExamples

namespace OMA.S_mo_286155.ObtuseWiderEscapeBounds

open ObtuseWiderTraceExamples ObtuseWideRationalTrace ObtuseWideWestObstruction
open MirrorTipConventions MirrorEndpointEvents
open ReflectingBranchCertificate (point)
open ObtuseRationalWideFamily (layout source)

theorem example_has_unit_speed_escape (sample : Example) :
    ∃ v : Point, dot v v=1 ∧ ∃ a,
      ClosedFollows (fun i => (layout sample.width sample.wide i).real) sample.word
        ⟨point (source sample.width),v⟩ a ∧
      ∀ i t, ¬ClosedContact a (layout sample.width sample.wide i).real t := by
  obtain ⟨a,path,_,clear⟩ := sample.escaped
  exact normalize_escaping_word (by norm_num) path clear

/-- The lower bound transfers to nonzero velocities of any magnitude. -/
theorem escape_length_at_any_speed (s : ℚ) (wide : 1≤s) {v : Point} (moving : v≠(0,0))
    {word : List (Fin 4)} {a : Ray}
    (path : ClosedFollows (fun i => (layout s wide i).real) word ⟨point (source s),v⟩ a)
    (clear : ∀ i t, ¬ClosedContact a (layout s wide i).real t) :
    (s:ℝ)<4*((word.length:ℝ)+1) := by
  obtain ⟨u,unit,b,normalized,terminal⟩ := normalize_escaping_word moving path clear
  exact escape_requires_bounces s wide u unit normalized terminal

/-- This concrete width rules out every escape with at most 82 bounces.
The independent integer replay supplies an escaping route. -/
theorem width332_lower_bound {v : Point} (moving : v≠(0,0))
    {word : List (Fin 4)} {a : Ray}
    (path : ClosedFollows (fun i => (layout (54871/165) (by norm_num) i).real) word
      ⟨point (source (54871/165)),v⟩ a)
    (clear : ∀ i t, ¬ClosedContact a (layout (54871/165) (by norm_num) i).real t) :
    83≤word.length := by
  have bound := escape_length_at_any_speed (54871/165) (by norm_num) moving path clear
  by_contra! short
  have cast : (word.length:ℝ)≤(82:ℝ) := by exact_mod_cast (show word.length≤82 by omega)
  norm_num at bound
  linarith only [bound,cast]

#print axioms example_has_unit_speed_escape
#print axioms escape_length_at_any_speed
#print axioms width332_lower_bound

end OMA.S_mo_286155.ObtuseWiderEscapeBounds
