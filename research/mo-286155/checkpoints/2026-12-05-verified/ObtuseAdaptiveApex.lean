import AdaptiveApexGeometry
import AdaptiveApexBands

namespace OMA.S_mo_286155.AdaptiveApex

open MirrorInteriorLeg TrapezoidBase MirrorTipConventions

/-- The six verified real bands. Each uses a different number of
left–near pairs before the apex reflection. -/
def InBands (p : ℝ) : Prop :=
  ((-47/20:ℝ)≤p ∧ p≤(-41/20:ℝ)) ∨
  ((-73/20:ℝ)≤p ∧ p≤(-67/20:ℝ)) ∨
  ((-99/20:ℝ)≤p ∧ p≤(-93/20:ℝ)) ∨
  ((-61/10:ℝ)≤p ∧ p≤(-117/20:ℝ)) ∨
  ((-359/50:ℝ)≤p ∧ p≤(-141/20:ℝ)) ∨
  ((-821/100:ℝ)≤p ∧ p≤(-819/100:ℝ))

/-- Escape for every choice of mirror spans in each certified tilt band. -/
theorem escape_in_bands {ms : Fin 4 → Mirror} {p q K x y : ℝ}
    (geo : Layout ms p q 1 K) (band : InBands p)
    (qPos : 0<q) (qHi : q≤1) (wide : 1+p*q≤0)
    (coverage : K≤2 ∨ x+p*(1-y)≤p/3+11/24)
    (source : sources.contains x y) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  rcases band with b | b | b | b | b | b
  · exact escape_of_certified_band geo (by linarith only [b.2]) qPos qHi wide coverage
      source right apex pairs1_band (by exact_mod_cast b.1) (by exact_mod_cast b.2)
  · exact escape_of_certified_band geo (by linarith only [b.2]) qPos qHi wide coverage
      source right apex pairs2_band (by exact_mod_cast b.1) (by exact_mod_cast b.2)
  · exact escape_of_certified_band geo (by linarith only [b.2]) qPos qHi wide coverage
      source right apex pairs3_band (by exact_mod_cast b.1) (by exact_mod_cast b.2)
  · exact escape_of_certified_band geo (by linarith only [b.2]) qPos qHi wide coverage
      source right apex pairs4_band (by exact_mod_cast b.1) (by exact_mod_cast b.2)
  · exact escape_of_certified_band geo (by linarith only [b.2]) qPos qHi wide coverage
      source right apex pairs5_band (by exact_mod_cast b.1) (by exact_mod_cast b.2)
  · exact escape_of_certified_band geo (by linarith only [b.2]) qPos qHi wide coverage
      source right apex pairs6_band (by exact_mod_cast b.1) (by exact_mod_cast b.2)

#print axioms escape_in_bands

end OMA.S_mo_286155.AdaptiveApex
