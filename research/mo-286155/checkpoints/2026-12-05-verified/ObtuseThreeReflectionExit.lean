import ObtuseParallelFlightShadows

namespace OMA.S_mo_286155.ObtuseThreeReflectionExit

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim ObtusePrefixSlopeCells MirrorSlopeSigns RaySegmentTest

/-- A downward ray below both horizontal supports is clear when it
moves to the right of both tilted supports. A start on the right
mirror is allowed when the ray points strictly away from it. -/
theorem descending_right_exit_clear {n : ℕ} {ms : Fin n → Mirror} {p q H K : ℝ} {r : Ray}
    (supports : ObtuseCornerDrift.Supports ms p q H K)
    (belowNear : r.origin.2<H) (belowFar : r.origin.2<K) (down : r.direction.2≤0)
    (leftStart : 0<sideValue p r.origin) (leftMove : 0≤sideValue p r.direction)
    (rightStart : 0≤sideValue q r.origin) (rightMove : 0<sideValue q r.direction) :
    ∀ i t, ¬ClosedContact r (ms i) t := by
  intro i t contact
  have low : (advance r.origin r.direction t).2≤r.origin.2 :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos contact.1.le down)
  rcases supports i with lower | upper | left | right
  · exact (low.trans_lt belowNear).ne (level_at_closed_point lower contact.2.1)
  · exact (low.trans_lt belowFar).ne (level_at_closed_point upper contact.2.1)
  · have line := side_at_closed_point left contact.2.1
    rw [sideValue_advance] at line
    exact (add_pos_of_pos_of_nonneg leftStart (mul_nonneg contact.1.le leftMove)).ne' line
  · have line := side_at_closed_point right contact.2.1
    rw [sideValue_advance] at line
    exact (add_pos_of_nonneg_of_pos rightStart (mul_pos contact.1 rightMove)).ne' line

/-- A sampled arrangement for which the rational angular search
found escape after three reflections in the shortest itinerary. -/
noncomputable def scene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨(4,-5/2),(-28/5,7/2),by intro same; norm_num at same⟩
  | 1 => ⟨(21/50,1/5),(63/5,6),by intro same; norm_num at same⟩
  | 2 => ⟨(-6/5,1),(9/5,1),by intro same; norm_num at same⟩
  | _ => ⟨(-42/5,28/5),(109/10,28/5),by intro same; norm_num at same⟩

private theorem val_zero : (0 : Fin 4).val=0 := rfl
private theorem val_one : (1 : Fin 4).val=1 := rfl
private theorem val_two : (2 : Fin 4).val=2 := rfl
private theorem val_three : (3 : Fin 4).val=3 := rfl

private theorem four_indices (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have bound := i.isLt
  have one : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases one with h | h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (Fin.ext h)))

noncomputable def launch : Ray :=
  ⟨(9/10,9/10),(-11551/20895,1)⟩

private noncomputable def afterNear : Ray :=
  ⟨(88252/104475,1),(-11551/20895,-1)⟩

private noncomputable def afterLeft : Ray :=
  ⟨(243976/1124575,-30497/224915),(407037/619885,347797/371931)⟩

private noncomputable def exit : Ray :=
  ⟨(18999631/40512625,5428466/24307575),(382257517/335357785,-16025453/201214671)⟩

private theorem firstNear : ClosedFirst scene launch 2 (1/10) := by
  constructor
  · norm_num [closed_contact_determinants,launch,scene,val_two,rayDenominator,rayDeterminant,rayHitTime,numerator,orient]
  · intro i t earlier hit
    have contact := closed_contact_determinants.mp hit
    rcases four_indices i with rfl | rfl | rfl | rfl <;>
      norm_num [launch,scene,val_zero,val_one,val_two,val_three,rayDenominator,rayDeterminant,rayHitTime,numerator,orient] at contact
    all_goals linarith

private theorem firstLeft : ClosedFirst scene afterNear 0 (255412/224915) := by
  constructor
  · norm_num [closed_contact_determinants,afterNear,scene,val_zero,rayDenominator,rayDeterminant,rayHitTime,numerator,orient]
  · intro i t earlier hit
    have contact := closed_contact_determinants.mp hit
    rcases four_indices i with rfl | rfl | rfl | rfl <;>
      norm_num [afterNear,scene,val_zero,val_one,val_two,val_three,rayDenominator,rayDeterminant,rayHitTime,numerator,orient] at contact
    all_goals linarith

private theorem firstRight : ClosedFirst scene afterLeft 1 (139894283053/364475882075) := by
  constructor
  · norm_num [closed_contact_determinants,afterLeft,scene,val_one,rayDenominator,rayDeterminant,rayHitTime,numerator,orient]
  · intro i t earlier hit
    have contact := closed_contact_determinants.mp hit
    rcases four_indices i with rfl | rfl | rfl | rfl <;>
      norm_num [afterLeft,scene,val_zero,val_one,val_two,val_three,rayDenominator,rayDeterminant,rayHitTime,numerator,orient] at contact
    all_goals linarith

private theorem turnNear : afterHit launch (scene 2) (1/10)=afterNear := by
  unfold afterHit launch afterNear
  congr 1 <;> apply Prod.ext <;> norm_num [advance,scene,val_two,reflected,dot,Mirror.tangent]

private theorem turnLeft : afterHit afterNear (scene 0) (255412/224915)=afterLeft := by
  unfold afterHit afterNear afterLeft
  congr 1 <;> apply Prod.ext <;> norm_num [advance,scene,val_zero,reflected,dot,Mirror.tangent]

private theorem turnRight : afterHit afterLeft (scene 1) (139894283053/364475882075)=exit := by
  unfold afterHit afterLeft exit
  congr 1 <;> apply Prod.ext <;> norm_num [advance,scene,val_one,reflected,dot,Mirror.tangent]

private theorem scene_supports : ObtuseCornerDrift.Supports scene (-8/5) (21/10) 1 (28/5) := by
  intro i
  rcases four_indices i with rfl | rfl | rfl | rfl <;>
    norm_num [scene,val_zero,val_one,val_two,val_three,base,side]

/-- Reflecting from the lower horizontal mirror, then the left
tilted mirror, then the right tilted mirror yields an escape. -/
theorem three_reflection_escape : EscapesWithReflectingTips scene launch := by
  refine ⟨[2,0,1],exit,?_,?_,?_⟩
  · exact .hit firstNear (turnNear.symm ▸ .hit firstLeft (turnLeft.symm ▸ .hit firstRight (turnRight.symm ▸ .nil _)))
  · intro still
    have horizontal := congrArg Prod.fst still
    norm_num [exit] at horizontal
  · apply descending_right_exit_clear scene_supports <;> norm_num [exit,sideValue]

#print axioms descending_right_exit_clear
#print axioms three_reflection_escape

end OMA.S_mo_286155.ObtuseThreeReflectionExit
