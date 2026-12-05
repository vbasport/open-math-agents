import ObtuseFarGapReturn

namespace OMA.S_mo_286155.ObtuseFarGapReturn

open MirrorWordUnfold MirrorSlopePaths MirrorClearPath MirrorEndpointPerturbation
open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg AdaptiveApex ObtuseDirectTipAim ObtuseNearApexEscape

theorem linear_velocity_margin_near (F : MirrorFrame.Frame) {h u A B C : ℝ}
    (positive : 0<A+B*(F.unvector (h,u)).1+C*(F.unvector (h,u)).2) :
    HoldsNear u (fun v => 0<A+B*(F.unvector (h,v)).1+C*(F.unvector (h,v)).2) := by
  let base := A+B*(F.unvector (h,0)).1+C*(F.unvector (h,0)).2
  let slope := B*(F.unvector (0,1)).1+C*(F.unvector (0,1)).2
  have formula (v : ℝ) : A+B*(F.unvector (h,v)).1+C*(F.unvector (h,v)).2=base+slope*v := by
    dsimp [base,slope,MirrorFrame.Frame.unvector]
    simp only [div_eq_mul_inv]
    ring
  rw [formula] at positive
  simpa only [formula] using affine_positive positive

/-- Recover a physical ray at an unfolded checkpoint from the
unfolded source's preimage and the unfolded launch direction. -/
theorem checkpoint_coordinates {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o P : Point} {h v S : ℝ} {r : Ray}
    (image : (MirrorSlopeSigns.frame (word.map ms)).point P=o)
    (checkpoint : Checkpoint ms word o h v r S) :
    let F := MirrorSlopeSigns.frame (word.map ms)
    r.direction=F.unvector (h,v) ∧
      r.origin=advance P (F.unvector (h,v)) S := by
  let F := MirrorSlopeSigns.frame (word.map ms)
  have velocity : r.direction=F.unvector (h,v) := by
    apply MirrorFrame.vector_inj F
    rw [MirrorFrame.vector_unvector]
    exact congrArg Ray.direction checkpoint.ray_eq
  refine ⟨velocity,?_⟩
  apply MirrorFrame.point_inj F
  rw [MirrorFrame.map_advance,image,←velocity]
  have unfolded : F.vector r.direction=(h,v) := congrArg Ray.direction checkpoint.ray_eq
  rw [unfolded]
  exact congrArg Ray.origin checkpoint.ray_eq

/-- For a prefix ending at an upper-left point, the condition that
an upward ray must meet the right support before the far level
persists throughout a neighborhood of its launch direction. -/
theorem interior_right_contact_before_far_of_no_fan
    {ms : Fin 4 → Mirror} {k q H K x y h u : ℝ} {word : List (Fin 4)} {r : Ray}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,y)) (axis : h≠0)
    (path : ClearPrefix ms ⟨(x,y),(h,u)⟩ (word++[0]) r)
    (aboveNear : H<r.origin.2) (belowFar : r.origin.2<K)
    (up : 0<r.direction.2) (leftRate : 0<sideValue (-k) r.direction)
    (farBeyond : q*K<r.origin.1+(K-r.origin.2)*(r.direction.1/r.direction.2)) :
    ∃ t, ClosedFirst ms r 1 t ∧ (advance r.origin r.direction t).2<K ∧
      advance r.origin r.direction t∈(ms 1).reflectingSegment ∧
      ClearPrefix ms ⟨(x,y),(h,u)⟩ (word++[0,1]) (afterHit r (ms 1) t) := by
  let p := -k
  let w := word++[0]
  let F := MirrorSlopeSigns.frame (w.map ms)
  obtain ⟨P,atP⟩ := MirrorFrame.point_surj F (x,y)
  let D (v : ℝ) := F.unvector (h,v)
  let e := F.unvector (0,1)
  have velocityLinear (v : ℝ) : D v=advance (D 0) e v := by
    apply Prod.ext <;> dsimp [D,e,advance,MirrorFrame.Frame.unvector] <;>
      simp only [div_eq_mul_inv] <;> ring
  have fromCheckpoint {v : ℝ} {b : Ray} {S : ℝ}
      (checkpoint : Checkpoint ms w (x,y) h v b S) :
      b.direction=D v ∧ b.origin=advance P (D v) S := by
    exact checkpoint_coordinates atP checkpoint
  let den (v : ℝ) := sideValue p (D v)
  let a := P.2*den 0-sideValue p P*(D 0).2
  let b := P.2*sideValue p e-sideValue p P*e.2
  let c := den 0
  let d := sideValue p e
  let z (v : ℝ) := (a+b*v)/(c+d*v)
  have denFormula (v : ℝ) : den v=c+d*v := by
    unfold den
    rw [velocityLinear,sideValue_advance]
    dsimp [c,d,den]
    ring
  have height_formula {v : ℝ} {r' : Ray} {S : ℝ}
      (checkpoint : Checkpoint ms w (x,y) h v r' S)
      (onLeft : sideValue p r'.origin=0) (nonzero : den v≠0) : r'.origin.2=z v := by
    obtain ⟨_,origin⟩ := fromCheckpoint checkpoint
    have balance : S*den v= -sideValue p P := by
      rw [origin,sideValue_advance] at onLeft
      change sideValue p P+S*den v=0 at onLeft
      linarith only [onLeft]
    unfold z
    rw [←denFormula]
    apply (eq_div_iff nonzero).mpr
    rw [origin]
    change (P.2+S*(D v).2)*den v=a+b*v
    calc
      _ = P.2*den v+(S*den v)*(D v).2 := by ring
      _ = _ := by
        rw [balance,denFormula,velocityLinear]
        dsimp [a,b,c,d,advance]
        ring
  have margins {v : ℝ} {r' : Ray} {S : ℝ}
      (checkpoint : Checkpoint ms w (x,y) h v r' S)
      (up' : 0<(D v).2) :
      (q*K<r'.origin.1+(K-r'.origin.2)*(r'.direction.1/r'.direction.2)) ↔
        0<(P.1-q*K)*(D v).2+(K-P.2)*(D v).1 := by
    obtain ⟨vel,orig⟩ := fromCheckpoint checkpoint
    rw [vel,orig]
    change (q*K<P.1+S*(D v).1+(K-(P.2+S*(D v).2))*((D v).1/(D v).2)) ↔ _
    have balance :
        (P.1+S*(D v).1+(K-(P.2+S*(D v).2))*((D v).1/(D v).2))*(D v).2
          =P.1*(D v).2+(K-P.2)*(D v).1 := by
      calc
        _ = (P.1+S*(D v).1)*(D v).2+
              (K-(P.2+S*(D v).2))*(((D v).1/(D v).2)*(D v).2) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ up'.ne']; ring
    have difference :
        (P.1-q*K)*(D v).2+(K-P.2)*(D v).1 =
          (P.1+S*(D v).1+(K-(P.2+S*(D v).2))*((D v).1/(D v).2))*(D v).2
            -(q*K)*(D v).2 := by rw [balance]; ring
    rw [difference,sub_pos]
    exact ⟨fun hlt => mul_lt_mul_of_pos_right hlt up',fun hlt => lt_of_mul_lt_mul_right hlt up'.le⟩
  have centerOnLeft : sideValue p r.origin=0 :=
    side_at_closed_point geo.left (MirrorSeparation.reflecting_closed (ends_at path.follows).1)
  obtain ⟨T,center⟩ := exists_checkpoint path.follows
  have centerVel := (fromCheckpoint center).1
  have denPos : 0<den u := by
    change 0<sideValue p (D u)
    rw [←centerVel]
    exact leftRate
  have centerHeight := height_formula center centerOnLeft denPos.ne'
  have centerUp : 0<(D u).2 := centerVel ▸ up
  have centerBeyond := (margins center centerUp).mp farBeyond
  let ε := min (r.origin.2-H) (K-r.origin.2)
  have εPos : 0<ε := lt_min (sub_pos.mpr aboveNear) (sub_pos.mpr belowFar)
  have heightNear : HoldsNear u (fun v => den v≠0 ∧ |z v-z u|<ε) := by
    simpa [z,denFormula] using affine_ratio_near (a := a) (b := b)
      (c := c) (d := d) ((denFormula u) ▸ denPos.ne') εPos
  have directionNear := linear_velocity_margin_near F (A := 0) (B := 0) (C := 1)
    (by simpa [D] using centerUp)
  have leftNear := linear_velocity_margin_near F (A := 0) (B := 1) (C := -p)
    (by simpa [den,D,sideValue,sub_eq_add_neg] using denPos)
  have beyondNear := linear_velocity_margin_near F (A := 0) (B := K-P.2) (C := P.1-q*K)
    (by simpa [D,add_comm] using centerBeyond)
  have outside := source_outside_layout geo left right below
  have closePaths := MirrorEscapeStability.closed_clear_prefix_near outside disjoint path
  have covered : HoldsNear u (fun v => ∃ (r' : Ray) (S t : ℝ),
      Checkpoint ms w (x,y) h v r' S ∧ ClosedContact r' (ms 1) t) := by
    apply (closePaths.and (heightNear.and (directionNear.and (leftNear.and beyondNear)))).imp
    rintro v ⟨⟨r',rPath⟩,⟨nonzero,zNear⟩,up',left',beyond'⟩
    obtain ⟨S,state⟩ := exists_checkpoint rPath.follows
    have onLeft : sideValue p r'.origin=0 :=
      side_at_closed_point geo.left (MirrorSeparation.reflecting_closed (ends_at rPath.follows).1)
    have height := height_formula state onLeft nonzero
    rw [←height,←centerHeight] at zNear
    have low : H<r'.origin.2 := by
      have bound : |r'.origin.2-r.origin.2|<r.origin.2-H := zNear.trans_le (min_le_left _ _)
      linarith only [(abs_lt.mp bound).1]
    have high : r'.origin.2<K := by
      have bound : |r'.origin.2-r.origin.2|<K-r.origin.2 := zNear.trans_le (min_le_right _ _)
      linarith only [(abs_lt.mp bound).2]
    have rightStart : sideValue q r'.origin<0 := by
      change r'.origin.1-p*r'.origin.2=0 at onLeft
      change r'.origin.1-q*r'.origin.2<0
      have positive := (yPos.trans below).trans low
      linarith only [onLeft,mul_lt_mul_of_pos_right
        (show p<q from (neg_lt_zero.mpr kPos).trans qPos) positive]
    have actualVel := (fromCheckpoint state).1
    have upActual : 0<r'.direction.2 := by
      rw [actualVel]
      simpa [D] using up'
    have leftActual : 0<sideValue p r'.direction := by
      rw [actualVel]
      simpa [D,sideValue,sub_eq_add_neg] using left'
    have outsideFar := (margins state (actualVel ▸ upActual)).mpr (by
      simpa [D,add_comm] using beyond')
    obtain ⟨t,first,_⟩ := right_contact_before_far_of_no_fan geo kPos qPos wide
      yPos below left right disjoint noFan axis rPath low high onLeft.ge rightStart upActual
      leftActual outsideFar
    exact ⟨r',S,t,state,first.1⟩
  have centerRight : sideValue q r.origin<0 := by
    change r.origin.1-p*r.origin.2=0 at centerOnLeft
    change r.origin.1-q*r.origin.2<0
    have positive := (yPos.trans below).trans aboveNear
    linarith only [centerOnLeft,mul_lt_mul_of_pos_right
      (show p<q from (neg_lt_zero.mpr kPos).trans qPos) positive]
  obtain ⟨t,first,high⟩ := right_contact_before_far_of_no_fan geo kPos qPos wide
    yPos below left right disjoint noFan axis path aboveNear belowFar centerOnLeft.ge centerRight
    up leftRate farBeyond
  have interior := MirrorForcedHorizontalLanding.contact_is_interior_of_near_contacts
    axis path first.1 covered
  exact ⟨t,first,high,interior,by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using extend_at_interior_contact path first interior⟩

#print axioms interior_right_contact_before_far_of_no_fan

end OMA.S_mo_286155.ObtuseFarGapReturn
