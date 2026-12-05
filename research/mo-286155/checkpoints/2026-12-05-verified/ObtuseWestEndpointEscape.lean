import ObtuseHorizontalHeightBands

namespace OMA.S_mo_286155.ObtuseWestEndpointEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseClosedTiltBridge ObtuseLeftNearLeftEscape
open ObtuseWestLaunchEscape MirrorEndpointPerturbation

noncomputable def westUpVelocity (p u : ℝ) : Point :=
  ((1-p*p+2*p*u)/(1+p*p),(-2*p+(1-p*p)*u)/(1+p*p))

private theorem west_up_at_zero {p y : ℝ} :
    westUpVelocity p 0=(westRebound p y).direction := by
  simp [westUpVelocity,westRebound]

private theorem west_up_reflection {m : Mirror} {p u : ℝ} (line : side m p 0) :
    reflected m (-1,u)=westUpVelocity p u := by
  rw [AcuteCapRates.reflection line (-1) u]
  apply Prod.ext <;> dsimp only [AcuteCapRates.turn,AcuteCapRates.kick,westUpVelocity] <;>
    field_simp [(AcuteCapRates.denom_pos p).ne'] <;> ring

private theorem west_up_left_rate (p u : ℝ) :
    sideValue p (westUpVelocity p u)=1+p*u := by
  dsimp only [sideValue,westUpVelocity]
  field_simp [(AcuteCapRates.denom_pos p).ne']
  ring

private theorem west_up_right_rate (p q u : ℝ) :
    -sideValue q (westUpVelocity p u) =
      -sideValue q (westUpVelocity p 0)+((q*(1-p*p)-2*p)/(1+p*p))*u := by
  dsimp only [sideValue,westUpVelocity]
  field_simp [(AcuteCapRates.denom_pos p).ne']
  ring

private theorem x_at_height_after_shift (o v : Point) (h t : ℝ) (moving : v.2≠0) :
    xAtHeight ⟨advance o v t,v⟩ h=xAtHeight ⟨o,v⟩ h := by
  dsimp only [xAtHeight,advance]
  field_simp [moving]
  ring

private noncomputable def westVirtualOrigin (p x y : ℝ) : Point :=
  advance (p*y,y) (westUpVelocity p 0) (-(x-p*y))

private theorem west_virtual_contact {p x y u t : ℝ} (clock : t*(1+p*u)=x-p*y) :
    advance (x,y) (-1,u) t=advance (westVirtualOrigin p x y) (westUpVelocity p u) t := by
  have wx : (westUpVelocity p u).1=(1+p*u)*(westUpVelocity p 0).1+p*u := by
    dsimp only [westUpVelocity]
    field_simp [(AcuteCapRates.denom_pos p).ne']
    ring
  have wy : (westUpVelocity p u).2=(1+p*u)*(westUpVelocity p 0).2+u := by
    dsimp only [westUpVelocity]
    field_simp [(AcuteCapRates.denom_pos p).ne']
    ring
  apply Prod.ext
  · change x+t*(-1)=p*y+(-(x-p*y))*(westUpVelocity p 0).1+t*(westUpVelocity p u).1
    rw [wx]
    nlinarith only [clock,congrArg (fun z : ℝ => z*(westUpVelocity p 0).1) clock]
  · change y+t*u=y+(-(x-p*y))*(westUpVelocity p 0).2+t*(westUpVelocity p u).2
    rw [wy]
    nlinarith only [congrArg (fun z : ℝ => z*(westUpVelocity p 0).2) clock]

/-- At a positive cap level above the source, tilting the west ray
slightly upward moves the reflected landing strictly left. This
compares actual landings after the left reflection even if its
height changes with the launch angle. -/
theorem west_up_reflected_landing_left {p x y u t h : ℝ}
    (pNegative : p<0) (insideLeft : p*y<x) (height : y<h) (uPositive : 0<u)
    (clock : t*(1+p*u)=x-p*y) (rises : 0<(westUpVelocity p u).2) :
    xAtHeight ⟨advance (x,y) (-1,u) t,westUpVelocity p u⟩ h<westLanding p y h := by
  let o := westVirtualOrigin p x y
  let v := westUpVelocity p u
  let w := westUpVelocity p 0
  have wUp : 0<w.2 := by
    change 0<(-2*p+(1-p*p)*0)/(1+p*p)
    exact div_pos (by linarith only [pNegative]) (AcuteCapRates.denom_pos p)
  have offset : o.2<y := by
    change y+(-(x-p*y))*w.2<y
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr insideLeft)) wUp)
  have numerator : v.1*w.2-w.1*v.2= -u := by
    dsimp only [v,w,westUpVelocity]
    field_simp [(AcuteCapRates.denom_pos p).ne']
    ring
  have slope : v.1/v.2<w.1/w.2 := by
    apply (div_lt_div_iff₀ rises wUp).mpr
    linarith only [numerator,uPositive]
  have unchanged : xAtHeight ⟨o,w⟩ h=westLanding p y h := by
    dsimp only [o,westVirtualOrigin]
    rw [x_at_height_after_shift _ _ _ _ wUp.ne']
    rw [show w=(westRebound p y).direction from west_up_at_zero]
    exact x_at_height_of_west_rebound pNegative
  rw [west_virtual_contact clock,x_at_height_after_shift _ _ _ _ rises.ne',←unchanged]
  change o.1+(h-o.2)/v.2*v.1<o.1+(h-o.2)/w.2*w.1
  have travel := mul_lt_mul_of_pos_left slope (sub_pos.mpr (offset.trans height))
  simpa only [div_mul_eq_mul_div,←mul_div_assoc] using (add_lt_add_right travel o.1)

private theorem cap_misses_direct_west_up {m : Mirror} {x y u h : ℝ}
    (flat : base m h) (up : 0<u)
    (margin : u*(x-min m.startPoint.1 m.endPoint.1)<h-y) (t : ℝ) :
    ¬ClosedContact ⟨(x,y),(-1,u)⟩ m t := by
  apply (horizontal_miss_iff flat).mp
  refine .inr (.inr (.inl ?_))
  change x+(h-y)/u*(-1)<_
  have bound : x-min m.startPoint.1 m.endPoint.1<(h-y)/u :=
    (lt_div_iff₀ up).mpr (by nlinarith only [margin])
  linarith only [bound]

/-- If the horizontal west rebound reaches the left endpoints or
passes to their left, all sufficiently small upward perturbations
escape. If the perturbation skips a left tilt tip, it also misses
both horizontal mirrors along its unreflected flight. -/
theorem west_up_escape_at_or_left_of_cap_tips {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K x y : ℝ} (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0)
    (positive : 0<y) (below : y<H) (levels : H<K) (insideLeft : p*y<x) (insideRight : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (nearEdge : westLanding p y H≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (farEdge : westLanding p y K≤min (ms D).startPoint.1 (ms D).endPoint.1) :
    ∃ ε>0, ∀ u, 0<u → u<ε → EscapesWithReflectingTips ms ⟨(x,y),(-1,u)⟩ := by
  have chart := affine_positive (a:=1) (b:=p) (u:=0) (by norm_num)
  have baseline := (west_rebound_into_wedge pNegative qPositive wide positive).2.2.2
  have qNear : HoldsNear 0 (fun u => sideValue q (westUpVelocity p u)<0) := by
    have seed : 0< -sideValue q (westUpVelocity p 0)+((q*(1-p*p)-2*p)/(1+p*p))*0 := by
      rw [west_up_at_zero (p:=p) (y:=y),mul_zero,add_zero]
      exact neg_pos.mpr baseline
    exact (affine_positive seed).imp (fun u pos => neg_pos.mp ((west_up_right_rate p q u).symm ▸ pos))
  have flatNear (m : Mirror) (h : ℝ) (above : y<h) :
      HoldsNear 0 (fun u => u*(x-min m.startPoint.1 m.endPoint.1)<h-y) := by
    have seed : 0<(h-y)+(-(x-min m.startPoint.1 m.endPoint.1))*0 := by simpa using sub_pos.mpr above
    exact (affine_positive seed).imp (fun u sign => by linarith only [sign])
  obtain ⟨ε,epsPos,controls⟩ := ((chart.and qNear).and (flatNear (ms C) H below)).and
    (flatNear (ms D) K (below.trans levels))
  refine ⟨ε,epsPos,?_⟩
  intro u uPositive small
  obtain ⟨⟨⟨denominator,inwardRight⟩,directNear⟩,directFar⟩ :=
    controls u (by simpa only [sub_zero,abs_of_pos uPositive] using small)
  let r : Ray := ⟨(x,y),(-1,u)⟩
  let t := (x-p*y)/(1+p*u)
  let z := advance r.origin r.direction t
  have clock : t*(1+p*u)=x-p*y := div_mul_cancel₀ _ denominator.ne'
  have travel : 0<t := div_pos (sub_pos.mpr insideLeft) denominator
  have contactPoint : sideValue p z=0 := by
    change x+t*(-1)-p*(y+t*u)=0
    nlinarith only [clock]
  have noRight (s : ℝ) : ¬ClosedContact r (ms Q) s := by
    intro contact
    have onLine := side_at_closed_point right contact.2.1
    rw [sideValue_advance] at onLine
    change x-q*y+s*(-1-q*u)=0 at onLine
    have rate : -1-q*u<0 := by linarith only [mul_pos qPositive uPositive]
    linarith only [onLine,insideRight,mul_neg_of_pos_of_neg contact.1 rate]
  have noNear : ∀ s, ¬ClosedContact r (ms C) s := cap_misses_direct_west_up near uPositive directNear
  have noFar : ∀ s, ¬ClosedContact r (ms D) s := cap_misses_direct_west_up far uPositive directFar
  by_cases reaches : z∈(ms P).closedSegment
  · have hit : ClosedContact r (ms P) t := ⟨travel,reaches,transverse_to_tilt left (by
      change -1-p*u≠0
      linarith only [denominator])⟩
    have first : ClosedFirst ms r P t := by
      refine ⟨hit,?_⟩
      intro i s before contact
      rcases complete i with rfl | rfl | rfl | rfl
      · exact before.ne (closed_contact_time_unique contact hit)
      · exact noRight s contact
      · exact noNear s contact
      · exact noFar s contact
    let a : Ray := ⟨z,westUpVelocity p u⟩
    have reflectedState : afterHit r (ms P) t=a := by
      change (⟨z,reflected (ms P) (-1,u)⟩ : Ray)=_
      rw [west_up_reflection left]
    have zAbove : 0<z.2 := by
      change 0<y+t*u
      exact add_pos positive (mul_pos travel uPositive)
    have qOrigin : sideValue q z≤0 := by
      have xAtTilt : z.1=p*z.2 := sub_eq_zero.mp contactPoint
      change z.1-q*z.2≤0
      rw [xAtTilt,←sub_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pNegative.trans qPositive).le) zAbove.le
    have inside : MovesInsideWedge p q a := ⟨contactPoint.ge,qOrigin,by
      change 0<sideValue p (westUpVelocity p u)
      rwa [west_up_left_rate],inwardRight⟩
    have rises := moves_inside_wedge_rises (pNegative.trans qPositive) inside
    obtain ⟨missP,missQ⟩ := moves_inside_wedge_clears_tilts left right inside
    have missCap {m : Mirror} {h : ℝ} (flat : base m h) (above : y<h)
        (edge : westLanding p y h≤min m.startPoint.1 m.endPoint.1) :
        ∀ s, ¬ClosedContact a m s := by
      apply (horizontal_miss_iff flat).mp
      refine .inr (.inr (.inl ?_))
      exact (west_up_reflected_landing_left pNegative insideLeft above uPositive clock rises).trans_le edge
    apply reflect_and_escape first
    rw [reflectedState]
    refine ⟨[],a,.nil _,fun zero => rises.ne' (congrArg Prod.snd zero),?_⟩
    intro i s
    rcases complete i with rfl | rfl | rfl | rfl
    · exact missP s
    · exact missQ s
    · exact missCap near below nearEdge s
    · exact missCap far (below.trans levels) farEdge s
  · refine ⟨[],r,.nil _,?_,?_⟩
    · intro zero
      have horizontal := congrArg Prod.fst zero
      norm_num [r] at horizontal
    · intro i s contact
      rcases complete i with rfl | rfl | rfl | rfl
      · have onLine := side_at_closed_point left contact.2.1
        rw [sideValue_advance] at onLine
        change x-p*y+s*(-1-p*u)=0 at onLine
        have same : s=t := (eq_div_iff denominator.ne').mpr (by nlinarith only [onLine])
        apply reaches
        change advance r.origin r.direction t∈(ms i).closedSegment
        simpa only [same] using contact.2.1
      · exact noRight s contact
      · exact noNear s contact
      · exact noFar s contact

/-- Two horizontal height bands may meet at the cutoff. An upward
perturbation of the westward probe supplies escape at the boundary,
including when both tilted mirrors contain that height. -/
theorem escape_from_all_sources_with_touching_horizontal_bands {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    {p q H K cut : ℝ} (pNegative : p<0) (qPositive : 0<q) (wide : 1+p*q≤0) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (westNear : westHeightCut p H (min (ms C).startPoint.1 (ms C).endPoint.1)≤cut)
    (westFar : westHeightCut p K (min (ms D).startPoint.1 (ms D).endPoint.1)≤cut)
    (eastClear : Disjoint (Set.Ioo 0 cut)
      (ObtuseHorizontalHeightBands.eastBand q H (ms C) ∪ ObtuseHorizontalHeightBands.eastBand q K (ms D))) :
    ∀ x y : ℝ, 0<y → y<H → p*y<x → x<q*y →
      (y<cut ∧ EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩) ∨
      (cut≤y ∧ ∃ ε>0, ∀ u, 0<u → u<ε → EscapesWithReflectingTips ms ⟨(x,y),(-1,u)⟩) := by
  intro x y positive below insideLeft insideRight
  by_cases low : y<cut
  · refine .inl ⟨low,east_escape_of_horizontal_misses ms P Q C D pNegative qPositive wide
      positive below levels insideLeft insideRight complete left right near far ?_ ?_⟩
    · intro member
      exact Set.disjoint_left.mp eastClear ⟨positive,low⟩
        (.inl ((ObtuseHorizontalHeightBands.east_lands_iff_mem_band qPositive near).mp member))
    · intro member
      exact Set.disjoint_left.mp eastClear ⟨positive,low⟩
        (.inr ((ObtuseHorizontalHeightBands.east_lands_iff_mem_band qPositive far).mp member))
  · have high := le_of_not_gt low
    have byCut {h endpoint : ℝ} (bound : westHeightCut p h endpoint≤cut) : westLanding p y h≤endpoint := by
      have lower : westHeightCut p h endpoint≤y := bound.trans high
      rw [westHeightCut,div_le_iff₀ (AcuteCapRates.denom_pos p)] at lower
      rw [westLanding,div_le_iff_of_neg (show 2*p<0 by linarith only [pNegative])]
      linarith only [lower]
    exact .inr ⟨high,west_up_escape_at_or_left_of_cap_tips ms P Q C D pNegative qPositive wide
      positive below levels insideLeft insideRight complete left right near far (byCut westNear) (byCut westFar)⟩

/-- A concrete family with a possible shared cutoff at height 3/5.
The cap at height two stops the horizontal west rebound at that
height when its left endpoint is -9/4. The cap at height three
stops the horizontal east rebound when its left endpoint is 3. -/
theorem escape_for_opposite_caps_at_shared_cut {n : ℕ} (ms : Fin n → Mirror) (P Q C D : Fin n)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) (-2) 0) (right : side (ms Q) 2 0)
    (near : base (ms C) 2) (far : base (ms D) 3)
    (nearLow : -9/4≤min (ms C).startPoint.1 (ms C).endPoint.1)
    (nearHigh : max (ms C).startPoint.1 (ms C).endPoint.1≤0)
    (farLow : 3≤min (ms D).startPoint.1 (ms D).endPoint.1) :
    ∀ x y : ℝ, 0<y → y<2 → (-2)*y<x → x<2*y →
      (y<3/5 ∧ EscapesWithReflectingTips ms ⟨(x,y),(1,0)⟩) ∨
      (3/5≤y ∧ ∃ ε>0, ∀ u, 0<u → u<ε → EscapesWithReflectingTips ms ⟨(x,y),(-1,u)⟩) := by
  apply escape_from_all_sources_with_touching_horizontal_bands ms P Q C D
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) complete left right near far
  · norm_num [westHeightCut]
    linarith only [nearLow]
  · norm_num [westHeightCut]
    linarith only [farLow]
  · apply Set.disjoint_left.mpr
    intro y ⟨positive,below⟩ reaches
    rcases reaches with nearReaches | farReaches
    · have upper := nearReaches.2
      change y≤eastHeightCut 2 2 (max (ms C).startPoint.1 (ms C).endPoint.1) at upper
      norm_num [eastHeightCut] at upper
      linarith only [nearHigh,positive,upper]
    · have lower := farReaches.1
      change eastHeightCut 2 3 (min (ms D).startPoint.1 (ms D).endPoint.1)≤y at lower
      norm_num [eastHeightCut] at lower
      linarith only [farLow,below,lower]

#print axioms west_up_reflected_landing_left
#print axioms west_up_escape_at_or_left_of_cap_tips
#print axioms escape_from_all_sources_with_touching_horizontal_bands
#print axioms escape_for_opposite_caps_at_shared_cut

end OMA.S_mo_286155.ObtuseWestEndpointEscape
