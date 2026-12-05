import ReflectingApexDrift

namespace OMA.S_mo_286155.ReflectingCornerAims

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg ObtuseDirectTipAim

private theorem travel_twice (z w : Point) (a b : ℝ) :
    advance (advance z w a) w b=advance z w (a+b) := by
  apply Prod.ext <;> dsimp [advance] <;> ring

/-- A clear initial flight may be prepended to a reflecting-tip escape. -/
theorem prepend_clear {ms : Fin 4 → Mirror} {r : Ray} {T : ℝ} (nonnegative : 0≤T)
    (clear : ∀ i t, t≤T → ¬ClosedContact r (ms i) t)
    (tail : EscapesWithReflectingTips ms ⟨advance r.origin r.direction T,r.direction⟩) :
    EscapesWithReflectingTips ms r := by
  have shifted {i : Fin 4} {t : ℝ} (after : T<t) (hit : ClosedContact r (ms i) t) :
      ClosedContact ⟨advance r.origin r.direction T,r.direction⟩ (ms i) (t-T) := by
    refine ⟨sub_pos.mpr after,?_,hit.2.2⟩
    change advance (advance r.origin r.direction T) r.direction (t-T) ∈ _
    rw [travel_twice,show T+(t-T)=t by ring]
    exact hit.2.1
  obtain ⟨word,a,walk,moving,last⟩ := tail
  cases walk with
  | nil =>
    refine ⟨[],r,.nil _,moving,?_⟩
    intro i t hit
    by_cases early : t≤T
    · exact clear i t early hit
    · exact last i (t-T) (shifted (lt_of_not_ge early) hit)
  | @hit i t word _ _ first path =>
    have arrives : advance r.origin r.direction (T+t)=
        advance (advance r.origin r.direction T) r.direction t := by
      rw [travel_twice]
    have actual : ClosedContact r (ms i) (T+t) := by
      exact ⟨add_pos_of_nonneg_of_pos nonnegative first.1.1,arrives.symm ▸ first.1.2.1,first.1.2.2⟩
    have earliest : ClosedFirst ms r i (T+t) := by
      refine ⟨actual,?_⟩
      intro j u early hit
      by_cases firstPart : u≤T
      · exact clear j u firstPart hit
      · exact first.2 j (u-T) (by linarith only [early]) (shifted (lt_of_not_ge firstPart) hit)
    have same : afterHit r (ms i) (T+t)=afterHit ⟨advance r.origin r.direction T,r.direction⟩ (ms i) t := by
      change (⟨advance r.origin r.direction (T+t),reflected (ms i) r.direction⟩ : Ray) = _
      unfold afterHit
      rw [arrives]
    apply ObtuseDirectTipEscape.reflect_and_escape earliest
    rw [same]
    exact ⟨word,a,path,moving,last⟩

private theorem index_values (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases values with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem clear_from_far {ms : Fin 4 → Mirror} {p q H K : ℝ} (geo : Layout ms p q H K)
    {z w : Point} (atFar : z.2=K) (up : 0<w.2)
    (left : 0≤sideValue p z) (leftV : 0<sideValue p w)
    (right : sideValue q z≤0) (rightV : sideValue q w<0) :
    EscapesWithReflectingTips ms ⟨z,w⟩ := by
  refine ⟨[],_,.nil _,fun stopped => up.ne' (congrArg Prod.snd stopped),?_⟩
  intro i t hit
  rcases index_values i with rfl | rfl | rfl | rfl
  · have h := side_at_closed_point geo.left hit.2.1
    rw [sideValue_advance] at h
    exact (add_pos_of_nonneg_of_pos left (mul_pos hit.1 leftV)).ne' h
  · have h := side_at_closed_point geo.right hit.2.1
    rw [sideValue_advance] at h
    exact (add_neg_of_nonpos_of_neg right (mul_neg_of_pos_of_neg hit.1 rightV)).ne h
  · have h := level_at_closed_point geo.near hit.2.1
    change z.2+t*w.2=H at h
    linarith only [h,atFar,geo.heights,mul_pos hit.1 up]
  · have h := level_at_closed_point geo.far hit.2.1
    change z.2+t*w.2=K at h
    linarith only [h,atFar,mul_pos hit.1 up]

/-- If a corner aim misses its required blocking mirror it escapes.
For the near aim the required block is the right tilt. For the far
aim the required block is the preceding near horizontal contact. -/
theorem right_corner_escape {ms : Fin 4 → Mirror} {p q H K x y Y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (wide : 1+p*q≤0) (left : p*y<x) (right : x<q*y) (level : Y=H ∨ Y=K)
    (nearGap : Y=K → (x+(H-y)*(q*K-x)/(K-y),H)∉(ms 2).closedSegment)
    (cornerGap : Y=H → (q*H,H)∉(ms 1).closedSegment) :
    EscapesWithReflectingTips ms ⟨(x,y),(q*Y-x,Y-y)⟩ := by
  let X := q*Y-x
  let B := Y-y
  let r : Ray := ⟨(x,y),(X,B)⟩
  let z : Point := (q*Y,Y)
  have hPos := yPos.trans below
  have hLe : H≤Y := level.elim (fun h => h.symm.le) (fun h => h.symm ▸ geo.heights.le)
  have yBelow := below.trans_le hLe
  have Ypos := yPos.trans yBelow
  have up : 0<B := sub_pos.mpr yBelow
  have fast : q*B<X := by dsimp [B,X]; nlinarith only [right]
  have arrive : advance r.origin r.direction 1=z := by
    apply Prod.ext <;> dsimp [advance,r,z,B,X] <;> ring
  have pPos : 0<sideValue p z := sub_pos.mpr
    ((mul_neg_of_neg_of_pos pNeg Ypos).trans (mul_pos qPos Ypos))
  have qZero : sideValue q z=0 := by simp [z,sideValue]
  have leftRate : 0<sideValue p r.direction := by
    change 0<X-p*B
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos pNeg up).trans
      ((mul_pos qPos up).trans fast))
  have clearPrefix {i : Fin 4} {t : ℝ} (ct : t≤1) (hit : ClosedContact r (ms i) t) :
      t=1 ∧ (i=1 ∧ Y=K ∨ i=2 ∨ i=3) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · have atP := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at atP
      exact ((add_pos (sub_pos.mpr left) (mul_pos hit.1 leftRate)).ne' atP).elim
    · have atQ := side_at_closed_point geo.right hit.2.1
      have rate : sideValue q r.direction>0 := sub_pos.mpr fast
      have value := sideValue_advance q r.origin r.direction 1
      rw [arrive,qZero,one_mul] at value
      rw [sideValue_advance] at atQ
      have eq : t=1 := by
        have same : t*sideValue q r.direction=1*sideValue q r.direction := by linarith only [value,atQ]
        exact mul_right_cancel₀ rate.ne' same
      have far : Y=K := level.resolve_left (fun near => cornerGap near (by
        have mem := hit.2.1
        rw [eq,arrive] at mem
        simpa [z,near] using mem))
      exact ⟨eq,Or.inl ⟨rfl,far⟩⟩
    · have h := level_at_closed_point geo.near hit.2.1
      change y+t*B=H at h
      rcases level with near | far
      · have eq : t*B=1*B := by dsimp [B]; linarith only [h,near]
        exact ⟨mul_right_cancel₀ up.ne' eq,Or.inr (Or.inl rfl)⟩
      · have tEq : t=(H-y)/(K-y) := (eq_div_iff (sub_pos.mpr (below.trans geo.heights)).ne').mpr (by
          simpa [B,far] using (show t*B=H-y by linarith only [h]))
        have target : advance r.origin r.direction t=(x+(H-y)*(q*K-x)/(K-y),H) := by
          apply Prod.ext
          · dsimp [r,X,advance]
            rw [tEq,far]
            ring
          · exact h
        exact (nearGap far (target ▸ hit.2.1)).elim
    · have h := level_at_closed_point geo.far hit.2.1
      change y+t*B=K at h
      have eq : t=1 := by
        have reach := mul_le_mul_of_nonneg_right ct up.le
        have Yle : Y≤K := level.elim (fun h => h.symm ▸ geo.heights.le) (fun h => h.le)
        have product : t*B=1*B := by
          dsimp [B] at reach ⊢
          linarith only [B,h,reach,Yle]
        exact mul_right_cancel₀ up.ne' product
      exact ⟨eq,Or.inr (Or.inr rfl)⟩
  by_cases contact : ∃ i, ClosedContact r (ms i) 1
  · obtain ⟨i,hit⟩ := contact
    have first : ClosedFirst ms r i 1 :=
      ⟨hit,fun j t early actual => early.ne (clearPrefix early.le actual).1⟩
    apply ObtuseDirectTipEscape.reflect_and_escape first
    rcases (clearPrefix (le_refl _) hit).2 with ⟨rfl,far⟩ | near | remote
    · let j := AcuteCapRates.kick q X B
      have neg : j<0 := div_neg_of_neg_of_pos (by linarith only [fast] : 2*(q*B-X)<0)
        (AcuteCapRates.denom_pos q)
      have drift := mul_nonneg_of_nonpos_of_nonpos neg.le wide
      have upAfter : 0<B-q*j := by
        linarith only [up,mul_neg_of_pos_of_neg qPos neg]
      have leftAfter : 0<sideValue p (AcuteCapRates.turn q X B) := by
        have old : 0<X-p*B := leftRate
        change 0<X+j-p*(B-q*j)
        nlinarith only [old,drift]
      have rightAfter : sideValue q (AcuteCapRates.turn q X B)<0 := by
        have law := AcuteCapRates.kick_eq q X B
        change X+j-q*(B-q*j)<0
        nlinarith only [law,fast]
      change EscapesWithReflectingTips ms ⟨advance r.origin r.direction 1,reflected (ms 1) (X,B)⟩
      rw [arrive,AcuteCapRates.reflection geo.right]
      exact clear_from_far geo far upAfter pPos.le leftAfter qZero.le rightAfter
    · subst i
      change EscapesWithReflectingTips ms ⟨advance r.origin r.direction 1,reflected (ms 2) (X,B)⟩
      rw [arrive,TrapezoidBase.reflected_base geo.near]
      apply ReflectingApexDrift.escape geo pNeg qPos hPos
      · exact Or.inr ⟨level,le_rfl⟩
      · simpa only [abs_neg,abs_of_pos up] using fast
    · subst i
      change EscapesWithReflectingTips ms ⟨advance r.origin r.direction 1,reflected (ms 3) (X,B)⟩
      rw [arrive,TrapezoidBase.reflected_base geo.far]
      apply ReflectingApexDrift.escape geo pNeg qPos hPos
      · exact Or.inr ⟨level,le_rfl⟩
      · simpa only [abs_neg,abs_of_pos up] using fast
  · apply prepend_clear (T := 1) zero_le_one
    · intro i t before hit
      exact contact ⟨i,(clearPrefix before hit).1 ▸ hit⟩
    · rw [arrive]
      apply ReflectingApexDrift.escape geo pNeg qPos hPos
      · exact Or.inr ⟨level,le_rfl⟩
      · change q*|B|<X
        simpa only [abs_of_pos up] using fast


/-- An upward ray clearing the near mirror escapes when aimed exactly
at the right far corner. Either possible reflection at the corner escapes. -/
theorem right_corner_arrival_escapes_of_clear_near {ms : Fin 4 → Mirror} {p q H K T : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (Hpos : 0<H)
    (wide : 1+p*q≤0) {r : Ray}
    (nearClear : ∀ t, ¬ClosedContact r (ms 2) t) (fromLeft : 0≤sideValue p r.origin)
    (up : 0<r.direction.2) (outward : 0<sideValue q r.direction) (time : 0<T)
    (arrive : advance r.origin r.direction T=(q*K,K)) :
    EscapesWithReflectingTips ms r := by
  let X := r.direction.1
  let B := r.direction.2
  have moving : r.direction=(X,B) := rfl
  have Bpos : 0<B := up
  have fast : q*B<X := sub_pos.mp outward
  have leftRate : 0<sideValue p r.direction :=
    sub_pos.mpr ((mul_neg_of_neg_of_pos pNeg up).trans ((mul_pos qPos up).trans fast))
  have pPos : 0<sideValue p (q*K,K) := sub_pos.mpr
    ((mul_neg_of_neg_of_pos pNeg (Hpos.trans geo.heights)).trans
      (mul_pos qPos (Hpos.trans geo.heights)))
  have qZero : sideValue q (q*K,K)=0 := by simp [sideValue]
  have clearPrefix {i : Fin 4} {t : ℝ} (hit : ClosedContact r (ms i) t) :
      t=T ∧ (i=1 ∨ i=3) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · have h := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at h
      exact ((add_pos_of_nonneg_of_pos fromLeft (mul_pos hit.1 leftRate)).ne' h).elim
    · have h := side_at_closed_point geo.right hit.2.1
      have atT := sideValue_advance q r.origin r.direction T
      rw [arrive,qZero] at atT
      rw [sideValue_advance] at h
      exact ⟨mul_right_cancel₀ outward.ne' (by linarith only [atT,h]),Or.inl rfl⟩
    · exact (nearClear t hit).elim
    · have h := level_at_closed_point geo.far hit.2.1
      have atT := congrArg Prod.snd arrive
      change r.origin.2+t*B=K at h
      change r.origin.2+T*B=K at atT
      exact ⟨mul_right_cancel₀ up.ne' (by linarith only [atT,h]),Or.inr rfl⟩
  have exterior {w : Point} (dominant : q*|w.2|<w.1) :
      EscapesWithReflectingTips ms ⟨(q*K,K),w⟩ :=
    ReflectingApexDrift.escape geo pNeg qPos Hpos (.inr ⟨.inr rfl,le_rfl⟩) dominant
  by_cases contact : ∃ i, ClosedContact r (ms i) T
  · obtain ⟨i,hit⟩ := contact
    have first : ClosedFirst ms r i T :=
      ⟨hit,fun _ _ early actual => early.ne (clearPrefix actual).1⟩
    apply ObtuseDirectTipEscape.reflect_and_escape first
    rcases (clearPrefix hit).2 with rfl | rfl
    · let j := AcuteCapRates.kick q X B
      have neg : j<0 := div_neg_of_neg_of_pos (by linarith only [fast] : 2*(q*B-X)<0)
        (AcuteCapRates.denom_pos q)
      have drift := mul_nonneg_of_nonpos_of_nonpos neg.le wide
      have upAfter : 0<B-q*j := by
        linarith only [up,mul_neg_of_pos_of_neg qPos neg]
      have leftAfter : 0<sideValue p (AcuteCapRates.turn q X B) := by
        have old : 0<X-p*B := leftRate
        change 0<X+j-p*(B-q*j)
        nlinarith only [old,drift]
      have rightAfter : sideValue q (AcuteCapRates.turn q X B)<0 := by
        have law := AcuteCapRates.kick_eq q X B
        change X+j-q*(B-q*j)<0
        nlinarith only [law,fast]
      change EscapesWithReflectingTips ms ⟨advance r.origin r.direction T,reflected (ms 1) r.direction⟩
      rw [arrive,moving,AcuteCapRates.reflection geo.right]
      exact clear_from_far geo rfl upAfter pPos.le leftAfter qZero.le rightAfter
    · change EscapesWithReflectingTips ms ⟨advance r.origin r.direction T,reflected (ms 3) r.direction⟩
      rw [arrive,moving,TrapezoidBase.reflected_base geo.far]
      exact exterior (by simpa only [abs_neg,abs_of_pos Bpos] using fast)
  · apply prepend_clear (T := T) time.le
    · intro i t _ hit
      exact contact ⟨i,(clearPrefix hit).1 ▸ hit⟩
    · rw [arrive,moving]
      exact exterior (by simpa only [abs_of_pos Bpos] using fast)

/-- An upward ray starting at or above the near mirror can use the
same terminal escape without a separate clearance hypothesis. -/
theorem upper_right_corner_arrival_escapes {ms : Fin 4 → Mirror} {p q H K T : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (Hpos : 0<H)
    (wide : 1+p*q≤0) {r : Ray}
    (high : H≤r.origin.2) (fromLeft : 0≤sideValue p r.origin)
    (up : 0<r.direction.2) (outward : 0<sideValue q r.direction) (time : 0<T)
    (arrive : advance r.origin r.direction T=(q*K,K)) :
    EscapesWithReflectingTips ms r := by
  apply right_corner_arrival_escapes_of_clear_near geo pNeg qPos Hpos wide ?_
    fromLeft up outward time arrive
  intro t hit
  have h := level_at_closed_point geo.near hit.2.1
  change r.origin.2+t*r.direction.2=H at h
  linarith only [h,high,mul_pos hit.1 up]

#print axioms right_corner_arrival_escapes_of_clear_near

#print axioms upper_right_corner_arrival_escapes

#print axioms right_corner_escape

/-- An exact right-corner aim can arrive from either side of the right
support, including along it. The near mirror must end no farther right
than its intersection with the right support. -/
theorem right_corner_arrival_escapes_of_departure_rates
    {ms : Fin 4 → Mirror} {p q H K T : ℝ} (geo : Layout ms p q H K)
    (pNeg : p<0) (qPos : 0<q) (Hpos : 0<H) {r : Ray}
    (nearBound : ∀ z∈(ms 2).closedSegment, z.1≤q*H)
    (nearClear : ∀ t, ¬ClosedContact r (ms 2) t)
    (fromLeft : 0≤sideValue p r.origin) (up : 0<r.direction.2)
    (farLeftRate : 0<sideValue p (r.direction.1,-r.direction.2))
    (tiltUp : 0<(reflected (ms 1) r.direction).2)
    (tiltLeftRate : 0<sideValue p (reflected (ms 1) r.direction))
    (time : 0<T) (arrive : advance r.origin r.direction T=(q*K,K)) :
    EscapesWithReflectingTips ms r := by
  let z : Point := (q*K,K)
  have xPos : 0<r.direction.1 := by
    change 0<r.direction.1-p*(-r.direction.2) at farLeftRate
    linarith only [farLeftRate,mul_pos_of_neg_of_neg pNeg (neg_neg_of_pos up)]
  have leftRate : 0<sideValue p r.direction :=
    sub_pos.mpr ((mul_neg_of_neg_of_pos pNeg up).trans xPos)
  have zLeft : 0<sideValue p z := by
    have Kpos := Hpos.trans geo.heights
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos pNeg Kpos).trans (mul_pos qPos Kpos))
  have zRight : sideValue q z=0 := by simp [z,sideValue]
  have transverse {w : Point} (h : (ms 1).sideRate w≠0) : sideValue q w≠0 := by
    intro rate
    apply h
    have line := geo.right
    have tangent : (ms 1).tangent.1=q*(ms 1).tangent.2 := by
      dsimp [Mirror.tangent]
      rw [line.1,line.2]
      ring
    rw [Mirror.sideRate,tangent,show w.1*(ms 1).tangent.2-w.2*(q*(ms 1).tangent.2)=
      sideValue q w*(ms 1).tangent.2 by unfold sideValue; ring,rate,zero_mul]
  have clearPrefix {i : Fin 4} {t : ℝ} (hit : ClosedContact r (ms i) t) :
      t=T ∧ (i=1 ∨ i=3) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · have h := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at h
      exact ((add_pos_of_nonneg_of_pos fromLeft (mul_pos hit.1 leftRate)).ne' h).elim
    · have h := side_at_closed_point geo.right hit.2.1
      have atT := sideValue_advance q r.origin r.direction T
      change advance r.origin r.direction T=z at arrive
      rw [arrive,zRight] at atT
      rw [sideValue_advance] at h
      exact ⟨mul_right_cancel₀ (transverse hit.2.2) (by linarith only [atT,h]),Or.inl rfl⟩
    · exact (nearClear t hit).elim
    · have h := level_at_closed_point geo.far hit.2.1
      have atT := congrArg Prod.snd arrive
      change r.origin.2+t*r.direction.2=K at h
      change r.origin.2+T*r.direction.2=K at atT
      exact ⟨mul_right_cancel₀ up.ne' (by linarith only [atT,h]),Or.inr rfl⟩
  have clearFromCorner {w : Point} (movingY : w.2≠0) (leftV : 0<sideValue p w)
      (nearV : 0<w.2 ∨ 0≤w.1) : EscapesWithReflectingTips ms ⟨z,w⟩ := by
    refine ⟨[],_,.nil _,fun stopped => movingY (congrArg Prod.snd stopped),?_⟩
    intro i t hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · have h := side_at_closed_point geo.left hit.2.1
      rw [sideValue_advance] at h
      exact (add_pos zLeft (mul_pos hit.1 leftV)).ne' h
    · have h := side_at_closed_point geo.right hit.2.1
      rw [sideValue_advance,zRight,zero_add] at h
      exact (mul_ne_zero hit.1.ne' (transverse hit.2.2)) h
    · rcases nearV with rises | rightward
      · have h := level_at_closed_point geo.near hit.2.1
        change K+t*w.2=H at h
        linarith only [h,geo.heights,mul_pos hit.1 rises]
      · have h := nearBound _ hit.2.1
        change q*K+t*w.1≤q*H at h
        linarith only [h,mul_lt_mul_of_pos_left geo.heights qPos,mul_nonneg hit.1.le rightward]
    · have h := level_at_closed_point geo.far hit.2.1
      change K+t*w.2=K at h
      exact (mul_ne_zero hit.1.ne' movingY) (by linarith only [h])
  by_cases contact : ∃ i, ClosedContact r (ms i) T
  · obtain ⟨i,hit⟩ := contact
    have first : ClosedFirst ms r i T :=
      ⟨hit,fun _ _ early actual => early.ne (clearPrefix actual).1⟩
    apply ObtuseDirectTipEscape.reflect_and_escape first
    rcases (clearPrefix hit).2 with rfl | rfl
    · change EscapesWithReflectingTips ms ⟨advance r.origin r.direction T,reflected (ms 1) r.direction⟩
      rw [arrive]
      exact clearFromCorner tiltUp.ne' tiltLeftRate (Or.inl tiltUp)
    · change EscapesWithReflectingTips ms ⟨advance r.origin r.direction T,reflected (ms 3) r.direction⟩
      rw [arrive,TrapezoidBase.reflected_base geo.far]
      exact clearFromCorner (neg_ne_zero.mpr up.ne') farLeftRate (Or.inr xPos.le)
  · apply prepend_clear (T := T) time.le
    · intro i t _ hit
      exact contact ⟨i,(clearPrefix hit).1 ▸ hit⟩
    · rw [arrive]
      exact clearFromCorner up.ne' leftRate (Or.inl up)

#print axioms right_corner_arrival_escapes_of_departure_rates

end OMA.S_mo_286155.ReflectingCornerAims
