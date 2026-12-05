import AdaptiveApexChordPerturb
import AdaptiveApexHit
import ObtuseApexEscapeFan

namespace OMA.S_mo_286155.AdaptiveApex

open MirrorInteriorLeg TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorEndpointEvents
open ObtuseDirectTipAim

private theorem reflect_advance (m : Mirror) (v a : Point) (h : ℝ) :
    reflected m (advance v a h)=advance (reflected m v) (reflected m a) h := by
  apply Prod.ext <;> dsimp [reflected,advance,dot] <;> simp only [div_eq_mul_inv] <;> ring

private theorem reflected_right_rate_increases {m : Mirror} {k q factor : ℝ} (z : Point)
    (left : side m (-k) 0) (kPos : 0<k) (qPos : 0<q) (past : 1<factor)
    (old : 0≤sideValue q (reflected m (RaySegmentTest.toward z (k,-1)))) :
    0<sideValue q (reflected m (RaySegmentTest.toward z (scalePoint factor (k,-1)))) := by
  let A : Point := (k,-1)
  have fixed : reflected m A=A := by
    rw [show reflected m A=AcuteCapRates.turn (-k) k (-1) from AcuteCapRates.reflection left k (-1)]
    simp [A,AcuteCapRates.turn,AcuteCapRates.kick]
  have shift : RaySegmentTest.toward z (scalePoint factor A)=
      advance (RaySegmentTest.toward z A) A (factor-1) := by
    apply Prod.ext <;> dsimp [RaySegmentTest.toward,scalePoint,advance,A] <;> ring
  change 0<sideValue q (reflected m (RaySegmentTest.toward z (scalePoint factor A)))
  rw [shift,reflect_advance,fixed,sideValue_advance]
  have speed : 0<sideValue q A := by dsimp [sideValue,A]; linarith only [kPos,qPos]
  exact add_pos_of_nonneg_of_pos old (mul_pos (sub_pos.mpr past) speed)

private theorem index_values (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases values with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- The last straight leg can end slightly below the apex. Its only
crossing of the right support occurs inside the gap around the apex. -/
theorem escape_after_lower_aim {ms : Fin 4 → Mirror} {k q K factor T g : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (qPos : 0<q)
    (past : 1<factor) (positive : 0<T) (gPos : 0<g) (short : factor-1<g/(3*k))
    (gap : ∀ v∈(ms 1).closedSegment, g≤|v.2|)
    {r : Ray} (z : Point)
    (height : r.origin.2=1) (xBound : r.origin.1≤-1/3) (pStrict : 0<sideValue (-k) r.origin)
    (dir : r.direction=RaySegmentTest.toward z (scalePoint factor (k,-1)))
    (land : advance r.origin r.direction T=(k*(factor-1),1-factor))
    (present : (k*(factor-1),1-factor)∈(ms 0).closedSegment)
    (outward : 0≤sideValue q (reflected (ms 0) (RaySegmentTest.toward z (k,-1)))) :
    EscapesWithReflectingTips ms r := by
  let B := q-r.origin.1
  let S := (k+q)*(factor-1)
  let Q := sideValue q r.direction
  have Bpos : 0<B := by dsimp [B]; linarith only [qPos,xBound]
  have Spos : 0<S := mul_pos (add_pos kPos qPos) (sub_pos.mpr past)
  have denom : 0<B+S := add_pos Bpos Spos
  have startQ : sideValue q r.origin= -B := by dsimp [sideValue,B]; rw [height]; ring
  have endQ : sideValue q (advance r.origin r.direction T)=S := by
    rw [land]
    dsimp [sideValue,S]
    ring
  have rateQ : T*Q=B+S := by
    rw [sideValue_advance,startQ] at endQ
    change -B+T*Q=S at endQ
    linarith only [endQ]
  have rateY : T*r.direction.2= -factor := by
    have line := congrArg Prod.snd land
    change r.origin.2+T*r.direction.2=1-factor at line
    linarith only [line,height]
  have down : r.direction.2<0 := by
    apply neg_of_mul_neg_left _ positive.le
    rw [mul_comm,rateY]
    linarith only [past]
  have nearClear (i : Fin 4) (t : ℝ) {h : ℝ} (higher : 1≤h) (level : base (ms i) h) :
      ¬ClosedContact r (ms i) t := by
    intro hit
    have atLevel := level_at_closed_point level hit.2.1
    change r.origin.2+t*r.direction.2=h at atLevel
    linarith only [atLevel,height,higher,mul_neg_of_pos_of_neg hit.1 down]
  have rightClear (t : ℝ) : ¬ClosedContact r (ms 1) t := by
    intro hit
    let h := (advance r.origin r.direction t).2
    have contact := side_at_closed_point geo.right hit.2.1
    rw [sideValue_advance,startQ] at contact
    have time : t*Q=B := by change -B+t*Q=0 at contact; linarith only [contact]
    have hEq : h=1+t*r.direction.2 := by dsimp [h,advance]; rw [height]
    have formula : h*(B+S)=(factor-1)*(k+r.origin.1) := by
      calc
        _ = (1+t*r.direction.2)*(T*Q) := by rw [hEq,rateQ]
        _ = T*Q+(t*Q)*(T*r.direction.2) := by ring
        _ = _ := by rw [rateQ,rateY,time]; dsimp [B,S]; ring
    have inside : 0<k+r.origin.1 := by
      dsimp [sideValue] at pStrict
      rw [height] at pStrict
      linarith only [pStrict]
    have hPos := pos_of_mul_pos_left (formula.symm ▸ mul_pos (sub_pos.mpr past) inside) denom.le
    have outer : g≤h := by
      have dist := gap _ hit.2.1
      change g≤|h| at dist
      simpa only [abs_of_pos hPos] using dist
    have lower : g*(1/3)≤h*(B+S) := by
      have margin : 1/3≤B+S := by dsimp [B]; linarith only [xBound,qPos,Spos]
      exact (mul_le_mul_of_nonneg_left margin gPos.le).trans
        (mul_le_mul_of_nonneg_right outer denom.le)
    have upper : h*(B+S)<g*(1/3) := by
      rw [formula]
      have compare := mul_le_mul_of_nonneg_left (show k+r.origin.1≤k by linarith only [xBound])
        (sub_nonneg.mpr past.le)
      have bound := (lt_div_iff₀ (show 0<3*k by linarith only [kPos])).mp short
      nlinarith only [compare,bound]
    exact upper.not_ge lower
  have pEnd : sideValue (-k) (advance r.origin r.direction T)=0 := by
    rw [land]
    dsimp [sideValue]
    ring
  have pRate : sideValue (-k) r.direction<0 := by
    rw [sideValue_advance] at pEnd
    apply neg_of_mul_neg_left _ positive.le
    rw [mul_comm]
    linarith only [pEnd,pStrict]
  have hit : ClosedContact r (ms 0) T :=
    ⟨positive,land.symm ▸ present,transverse_to_tilt geo.left pRate.ne⟩
  have first : ClosedFirst ms r 0 T := by
    refine ⟨hit,?_⟩
    intro i t early contact
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact early.ne (closed_contact_time_unique contact hit)
    · exact rightClear t contact
    · exact nearClear 2 t le_rfl geo.near contact
    · exact nearClear 3 t geo.heights.le geo.far contact
  let a := afterHit r (ms 0) T
  have below : a.origin.2<0 := by
    change (advance r.origin r.direction T).2<0
    rw [land]
    exact sub_neg.mpr past
  have inward : 0<sideValue (-k) a.direction := by
    change 0<sideValue (-k) (reflected (ms 0) r.direction)
    rw [own_turn geo.left]
    exact neg_pos.mpr pRate
  have away : 0<sideValue q a.direction := by
    change 0<sideValue q (reflected (ms 0) r.direction)
    rw [dir]
    exact reflected_right_rate_increases z geo.left kPos qPos past outward
  exact escape_prepend_hit first
    (ReflectingApexDrift.escape_from_lower_left geo (neg_neg_of_pos kPos) qPos one_pos pEnd below inward away)

#print axioms escape_after_lower_aim

end OMA.S_mo_286155.AdaptiveApex
