import ObtuseFarRightReturn

namespace OMA.S_mo_286155.ObtuseFarGapReturn

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg MirrorClearPath MirrorEndpointPerturbation AdaptiveApex
open ObtuseDirectTipAim ObtuseApexEscapeFan ObtuseNearApexEscape ReflectingCornerEscapeFan
open MirrorWordUnfold

/-- A ray leaving the left tilt above the nearer mirror is caught
in the right tilt's interior if its crossing lies between the two
horizontal levels. This also covers a horizontal crossing. -/
theorem right_crossing_between_levels_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y h u T : ℝ} {word : List (Fin 4)} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) (axis : h≠0)
    (path : ClearPrefix ms ⟨(x,y),(h,u)⟩ (word++[0]) r)
    (aboveNear : H<r.origin.2) (belowFar : r.origin.2<K)
    (leftRate : 0<sideValue (-k) r.direction) (rightRate : 0<sideValue q r.direction)
    (line : sideValue q (advance r.origin r.direction T)=0)
    (levels : H<(advance r.origin r.direction T).2 ∧ (advance r.origin r.direction T).2<K) :
    advance r.origin r.direction T∈(ms 1).reflectingSegment ∧
      ClearPrefix ms ⟨(x,y),(h,u)⟩ (word++[0,1]) (afterHit r (ms 1) T) := by
  have startLeft := side_at_closed_point geo.left
    (MirrorSeparation.reflecting_closed (ends_at path.follows).1)
  have hPos := yPos.trans below
  have sourceOutside := source_outside_layout geo left right below
  have rightTime (s : ℝ) (hit : ClosedFirst ms r 1 s) : s=T := by
    have hitLine := side_at_closed_point geo.right hit.1.2.1
    rw [sideValue_advance] at hitLine line
    exact mul_right_cancel₀ rightRate.ne' (by linarith only [hitLine,line])
  by_cases up : 0<r.direction.2
  · let F := (K-r.origin.2)/r.direction.2
    have balance : F*r.direction.2=K-r.origin.2 := div_mul_cancel₀ _ up.ne'
    have early : T<F := by
      apply (lt_div_iff₀ up).mpr
      have high := levels.2
      change r.origin.2+T*r.direction.2<K at high
      linarith only [high]
    have exterior : 0<sideValue q (advance r.origin r.direction F) := by
      rw [sideValue_advance] at line ⊢
      linarith only [line,mul_lt_mul_of_pos_right early rightRate]
    have farBeyond : q*K<r.origin.1+(K-r.origin.2)*(r.direction.1/r.direction.2) := by
      change 0<r.origin.1+F*r.direction.1-q*(r.origin.2+F*r.direction.2) at exterior
      have fx : F*r.direction.1=(K-r.origin.2)*(r.direction.1/r.direction.2) := by
        dsimp [F]
        ring
      rw [balance,fx] at exterior
      linarith only [exterior]
    obtain ⟨s,hit,_,inside,_⟩ := interior_right_contact_before_far_of_no_fan geo kPos qPos wide
      yPos below left right disjoint noFan axis path aboveNear belowFar up leftRate farBeyond
    have equal := rightTime s hit
    rw [equal] at inside hit
    exact ⟨inside,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      extend_at_interior_contact path hit inside⟩
  have nonascending : r.direction.2≤0 := le_of_not_gt up
  have nearBound := ObtuseApexDeparture.near_right_extent_of_no_fan geo kPos qPos wide
    yPos below left right disjoint noFan
  have clear : ∀ i, i≠1 → ∀ t, ¬ClosedContact r (ms i) t := by
    intro i other s hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have on := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance,startLeft,zero_add] at on
      exact (mul_pos hit.1 leftRate).ne' on
    · exact other rfl
    · have height := level_at_closed_point geo.near hit.2.1
      have later : T<s := by
        by_contra! before
        have atT := levels.1
        change H<r.origin.2+T*r.direction.2 at atT
        change r.origin.2+s*r.direction.2=H at height
        linarith only [atT,height,mul_le_mul_of_nonpos_right before nonascending]
      have past : 0<sideValue q (advance r.origin r.direction s) := by
        rw [sideValue_advance] at line ⊢
        linarith only [line,mul_lt_mul_of_pos_right later rightRate]
      have rightGap : q*H<(advance r.origin r.direction s).1 := by
        change 0<(advance r.origin r.direction s).1-q*(advance r.origin r.direction s).2 at past
        rwa [height,sub_pos] at past
      have shape : advance r.origin r.direction s=((advance r.origin r.direction s).1,H) :=
        Prod.ext rfl height
      exact (nearBound.trans rightGap).not_ge
        ((ObtuseCornerReduction.horizontal_closed geo.near _).mp (shape ▸ hit.2.1)).2
    · have level := level_at_closed_point geo.far hit.2.1
      change r.origin.2+s*r.direction.2=K at level
      linarith only [level,belowFar,mul_nonpos_of_nonneg_of_nonpos hit.1.le nonascending]
  obtain ⟨s,hit,inside⟩ := forced_next_interior axis sourceOutside disjoint path noFan clear
  have equal := rightTime s hit
  rw [equal] at inside hit
  exact ⟨inside,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    extend_at_interior_contact path hit inside⟩

#print axioms right_crossing_between_levels_of_no_fan

end OMA.S_mo_286155.ObtuseFarGapReturn
