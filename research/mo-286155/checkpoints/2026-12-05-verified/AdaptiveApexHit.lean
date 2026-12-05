import AdaptiveApexFold
import AdaptiveApexGeometry

namespace OMA.S_mo_286155.AdaptiveApex

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim

theorem first_folded_left {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) {r : Ray} {time : ℝ} {dest : Point}
    (positive : 0<time) (land : advance r.origin r.direction time=dest)
    (present : dest∈(ms 0).closedSegment) (destIn : InTriangle (-k) q 1 dest)
    (start : InTriangle (-k) q 1 r.origin) (startLeft : 0<sideValue (-k) r.origin)
    (startRight : sideValue q r.origin<0) (destHeight : dest.2<1) :
    ClosedFirst ms r 0 time := by
  have rate : sideValue (-k) r.direction≠0 := by
    intro equal
    have onto := side_at_closed_point geo.left present
    rw [←land,sideValue_advance,equal,mul_zero,add_zero] at onto
    exact startLeft.ne' onto
  have hit : ClosedContact r (ms 0) time := ⟨positive,land.symm ▸ present,transverse_to_tilt geo.left rate⟩
  exact first_of_leg geo hit start (land.symm ▸ destIn) (Or.inl startLeft) (Or.inl startRight)
    (Or.inr (land.symm ▸ destHeight))

theorem first_folded_near {ms : Fin 4 → Mirror} {k q K : ℝ}
    (geo : Layout ms (-k) q 1 K) {r : Ray} {time : ℝ} {dest : Point}
    (positive : 0<time) (land : advance r.origin r.direction time=dest)
    (present : dest∈(ms 2).closedSegment) (destIn : InTriangle (-k) q 1 dest)
    (start : InTriangle (-k) q 1 r.origin) (destLeft : 0<sideValue (-k) dest)
    (startRight : sideValue q r.origin<0) (startHeight : r.origin.2<1) :
    ClosedFirst ms r 2 time := by
  have rate : r.direction.2≠0 := by
    intro equal
    have onto := level_at_closed_point geo.near present
    rw [←land] at onto
    change r.origin.2+time*r.direction.2=1 at onto
    rw [equal,mul_zero,add_zero] at onto
    exact startHeight.ne onto
  have transverse : (ms 2).sideRate r.direction≠0 :=
    sub_ne_zero.mpr ((ObtuseFarClip.horizontal_rate geo.near _).mpr rate)
  have hit : ClosedContact r (ms 2) time := ⟨positive,land.symm ▸ present,transverse⟩
  exact first_of_leg geo hit start (land.symm ▸ destIn) (Or.inr (land.symm ▸ destLeft))
    (Or.inl startRight) (Or.inl startHeight)

theorem escape_prepend_hit {ms : Fin 4 → Mirror} {r : Ray} {i : Fin 4} {time : ℝ}
    (first : ClosedFirst ms r i time) (rest : EscapesWithReflectingTips ms (afterHit r (ms i) time)) :
    EscapesWithReflectingTips ms r := by
  obtain ⟨word,a,path,moving,clear⟩ := rest
  exact ⟨i::word,a,.hit first path,moving,clear⟩

theorem tilted_point {k q b : ℝ} (kPos : 0<k) (qPos : 0<q) (bPos : 0<b) (bHi : b<1) :
    InTriangle (-k) q 1 (-k*(1-b),1-b) ∧ sideValue q (-k*(1-b),1-b)<0 ∧ 1-b<1 := by
  have h : 0<1-b := sub_pos.mpr bHi
  have on : sideValue (-k) (-k*(1-b),1-b)=0 := by simp [sideValue]
  have right : sideValue q (-k*(1-b),1-b)<0 :=
    sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) h).trans (mul_pos qPos h))
  exact ⟨⟨on.ge,right.le,by linarith only [bPos]⟩,right,by linarith only [bPos]⟩

theorem near_point {k q a : ℝ} (qPos : 0<q) (aPos : 0<a) (aHi : a<k) :
    InTriangle (-k) q 1 (a-k,1) ∧ 0<sideValue (-k) (a-k,1) ∧ sideValue q (a-k,1)<0 := by
  have left : 0<sideValue (-k) (a-k,1) := by dsimp [sideValue]; linarith only [aPos]
  have right : sideValue q (a-k,1)<0 := by dsimp [sideValue]; linarith only [qPos,aHi]
  exact ⟨⟨left.le,right.le,le_rfl⟩,left,right⟩

#print axioms first_folded_left
#print axioms first_folded_near

end OMA.S_mo_286155.AdaptiveApex
