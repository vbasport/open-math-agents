import ReflectingItineraryCertificate
import ObtuseReachableSteepReturn

namespace OMA.S_mo_286155.RationalContactTrace

open ReflectingBranchCertificate (QRay ContactRange)
open ReflectingItineraryCertificate MirrorTipConventions
open ObtuseReachableSteepReturn ObtuseReturnBranchDomain ObtuseReflectingEndpointNeighborhood

/-- The final rational state has no possible transverse contact. -/
def clearCheck {n : ℕ} (config : Fin n → ContactRange) (r : QRay) : Bool :=
  (List.finRange n).all fun j => !(config j).canHit r

/-- Follow a checked first hit at each step, returning a word only after
checking that the final ray is clear. The budget counts reflections. -/
def escapeWord {n : ℕ} (config : Fin n → ContactRange) : ℕ → QRay → Option (List (Fin n))
  | 0, r => if clearCheck config r then some [] else none
  | fuel+1, r =>
    if clearCheck config r then some [] else do
      let j ← (List.finRange n).find? (checkFirst config r)
      List.cons j <$> escapeWord config fuel ((config j).face.bounce r)

theorem escape_word_checks {n : ℕ} {config : Fin n → ContactRange} {fuel : ℕ} {r : QRay}
    {word : List (Fin n)} (found : escapeWord config fuel r = some word) :
    word.length ≤ fuel ∧ checkItinerary config word r = true ∧
      clearCheck config (itineraryEnd config word r) = true := by
  induction fuel generalizing r word with
  | zero =>
    by_cases stop : clearCheck config r = true
    · simp only [escapeWord,if_pos stop,Option.some.injEq] at found
      subst word
      exact ⟨le_rfl,rfl,stop⟩
    · simp [escapeWord,stop] at found
  | succ fuel ih =>
    by_cases stop : clearCheck config r = true
    · simp only [escapeWord,if_pos stop,Option.some.injEq] at found
      subst word
      exact ⟨Nat.zero_le _,rfl,stop⟩
    · simp only [escapeWord,if_neg stop] at found
      cases next : (List.finRange n).find? (checkFirst config r) with
      | none => simp [next] at found
      | some j =>
        cases tail : escapeWord config fuel ((config j).face.bounce r) with
        | none => simp [next,tail] at found
        | some rest =>
          simp [next,tail] at found
          subst word
          obtain ⟨size,path,clear⟩ := ih tail
          exact ⟨Nat.succ_le_succ size,by simp [checkItinerary,List.find?_some next,path],clear⟩

/-- A verified rational escape word is the exact physical downward trace,
including first contacts at reflecting tips. -/
theorem contact_trace_of_escape_word {n : ℕ} {ms : Fin n → Mirror} {config : Fin n → ContactRange}
    (fits : ∀ j, (config j).Fits (ms j))
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {fuel traceBudget : ℕ} {r : QRay} {word : List (Fin n)} {o : Point} {u : ℝ}
    (start : r.real = ⟨o,(u,-1)⟩) (found : escapeWord config fuel r = some word)
    (size : word.length ≤ traceBudget) : contactTrace ms o u traceBudget = word := by
  obtain ⟨_,checks,terminal⟩ := escape_word_checks found
  have path := follows_of_checkItinerary fits word r checks
  have clear := no_contact_of_check fits (itineraryEnd config word r) terminal
  have launch : r.real = downwardRay o.2 u (o.1+o.2*u) := by simpa only [downwardRay,add_sub_cancel_right] using start
  rw [launch] at path
  obtain ⟨_,state⟩ := exists_closed_checkpoint path
  apply contact_trace_eq_of_clear_word disjoint size
  refine ⟨(launch_word_guard_iff ms _ _ _ _).mpr ⟨_,path⟩,?_⟩
  intro j guard
  obtain ⟨t,first⟩ := (first_guard_iff state).mp guard
  exact clear j t first.1

#print axioms escape_word_checks
#print axioms contact_trace_of_escape_word

end OMA.S_mo_286155.RationalContactTrace
