import MirrorInteriorLeg

namespace OMA.S_mo_286155.MirrorBelowExtension

open TrapezoidBase ObtuseWedgePhase ObtuseDirectTipAim
open MirrorEndpointEvents MirrorTipConventions ReflectingBranchCertificate

private theorem side_ne_of_transverse {m : Mirror} {p : ℝ} {v : Point}
    (line : side m p 0) (cross : m.sideRate v≠0) : sideValue p v≠0 := by
  intro zero
  apply cross
  have tangent : m.tangent.1=p*m.tangent.2 := by
    dsimp only [Mirror.tangent]
    rw [line.1,line.2]
    ring
  dsimp only [Mirror.sideRate,sideValue] at zero ⊢
  rw [tangent,sub_eq_zero.mp zero]
  ring

/-- Removing an extension below all other mirrors preserves reflecting-tip
escapes from a source at or above their lower bound. If an itinerary loses
a contact, the ray is already descending below every other mirror. -/
theorem escape_after_retracting_below_mirrors {n : ℕ} {shorter longer : Fin n → Mirror}
    {target : Fin n} {p : ℝ} {r : Ray}
    (shortLine : side (shorter target) p 0) (longLine : side (longer target) p 0)
    (others : ∀ i, i≠target → longer i=shorter i)
    (contained : (shorter target).closedSegment ⊆ (longer target).closedSegment)
    (removedBelow : ∀ z∈(longer target).closedSegment, z∉(shorter target).closedSegment → z.2<0)
    (othersAbove : ∀ i, i≠target → ∀ z∈(shorter i).closedSegment, 0≤z.2)
    (sourceAbove : 0≤r.origin.2) (escape : EscapesWithReflectingTips longer r) :
    EscapesWithReflectingTips shorter r := by
  have enlarged {a : Ray} {i : Fin n} {t : ℝ} (hit : ClosedContact a (shorter i) t) :
      ClosedContact a (longer i) t := by
    by_cases chosen : i=target
    · subst i
      exact ⟨hit.1,contained hit.2.1,transverse_to_tilt longLine (side_ne_of_transverse shortLine hit.2.2)⟩
    · rw [others i chosen]
      exact hit
  have sameTurn (i : Fin n) (v : Point) : reflected (shorter i) v=reflected (longer i) v := by
    by_cases chosen : i=target
    · subst i
      have short := AcuteCapRates.reflection shortLine v.1 v.2
      have long := AcuteCapRates.reflection longLine v.1 v.2
      simpa only [Prod.eta] using short.trans long.symm
    · rw [others i chosen]
  obtain ⟨word,stop,path,moving,clear⟩ := escape
  have transfer {a : Ray} (trace : ClosedFollows longer word a stop)
      (start : 0≤a.origin.2 ∨ sideValue p a.origin=0) : EscapesWithReflectingTips shorter a := by
    clear path
    induction trace with
    | nil a => exact ⟨[],a,.nil _,moving,fun i t hit => clear i t (enlarged hit)⟩
    | @hit i t tail a stop first route ih =>
      by_cases kept : ClosedContact a (shorter i) t
      · have firstShort : ClosedFirst shorter a i t :=
          ⟨kept,fun j s earlier hit => first.2 j s earlier (enlarged hit)⟩
        have next : 0≤(afterHit a (longer i) t).origin.2 ∨
            sideValue p (afterHit a (longer i) t).origin=0 := by
          by_cases chosen : i=target
          · subst i
            exact .inr (side_at_closed_point shortLine kept.2.1)
          · exact .inl (othersAbove i chosen _ kept.2.1)
        have bounce : afterHit a (shorter i) t=afterHit a (longer i) t := by
          simp only [afterHit,sameTurn]
        have continued : EscapesWithReflectingTips shorter (afterHit a (shorter i) t) :=
          bounce.symm ▸ ih moving clear next
        obtain ⟨word,out,path,moving,clear⟩ := continued
        exact ⟨i::word,out,.hit firstShort path,moving,clear⟩
      · have chosen : i=target := by
          by_contra other
          exact kept (others i other ▸ first.1)
        subst i
        have rate := side_ne_of_transverse longLine first.1.2.2
        have omitted : advance a.origin a.direction t∉(shorter target).closedSegment := fun member =>
          kept ⟨first.1.1,member,transverse_to_tilt shortLine rate⟩
        have below := removedBelow _ first.1.2.1 omitted
        have high : 0≤a.origin.2 := by
          rcases start with high | onLine
          · exact high
          · have atHit := side_at_closed_point longLine first.1.2.1
            rw [sideValue_advance,onLine,zero_add] at atHit
            exact (mul_ne_zero first.1.1.ne' rate atHit).elim
        have down : a.direction.2<0 := by
          change a.origin.2+t*a.direction.2<0 at below
          by_contra! increasing
          linarith only [high,below,mul_nonneg first.1.1.le increasing]
        refine ⟨[],a,.nil _,fun zero => down.ne (congrArg Prod.snd zero),?_⟩
        intro j s hit
        by_cases earlier : s<t
        · exact first.2 j s earlier (enlarged hit)
        · by_cases chosen : j=target
          · subst j
            have same := closed_contact_time_unique (enlarged hit) first.1
            exact kept (same ▸ hit)
          · have above := othersAbove j chosen _ hit.2.1
            change 0≤a.origin.2+s*a.direction.2 at above
            change a.origin.2+t*a.direction.2<0 at below
            linarith only [above,below,mul_le_mul_of_nonpos_right (le_of_not_gt earlier) down.le]
  exact transfer path (.inl sourceAbove)

#print axioms escape_after_retracting_below_mirrors

end OMA.S_mo_286155.MirrorBelowExtension
