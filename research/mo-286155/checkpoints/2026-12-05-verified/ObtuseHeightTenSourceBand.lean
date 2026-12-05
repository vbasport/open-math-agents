import ObtuseFixedFifthReflection

namespace OMA.S_mo_286155.FixedApex

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg AdaptiveApex
open ObtuseDirectApexRegion (sourceCutoff)

private noncomputable def heightTenVelocity (x : ℝ) : Point :=
  ((13224*x+77251)/1203566,(575*x+304296)/3008915)

/-- The source interval lies beyond the direct apex cutoff and
the former near projection clearance condition. -/
theorem height_ten_band_beyond_apex_cutoffs {x : ℝ} (lo : (37/25:ℝ)≤x) :
    sourceCutoff (3/5) (17/10)*(9/10)<x ∧
      (3/5:ℝ)*10*(2-9/10)<(10-2)*x := by
  norm_num [sourceCutoff]
  constructor <;> linarith only [lo]

private theorem band_clipped_slope {x : ℝ} (hi : x≤(38/25:ℝ)) :
    min (sourceCutoff (3/5) (17/10))
        (((3/5:ℝ)*10+x)/(10-9/10))=10*(x+6)/91 := by
  have order : (((3/5:ℝ)*10+x)/(10-9/10))≤sourceCutoff (3/5) (17/10) := by
    norm_num [sourceCutoff]
    linarith only [hi]
  rw [min_eq_right order]
  ring

private theorem height_ten_shifted_direction
    {ms : Fin 4 → Mirror} (geo : Layout ms (-(3/5)) (17/10) 1 10) (x : ℝ) :
    shiftedReturnDirection ms (1-9/10) (10*(x+6)/91) 0=heightTenVelocity x := by
  let inbound : Point := (-(x+6)/91,-(1/10))
  let afterRight : Point := (-(27*x+604)/5057,-(3400*x+3201)/353990)
  have firstTurn : reflected (ms 1) inbound=afterRight := by
    obtain ⟨first,second⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.right inbound
    apply Prod.ext
    · generalize (reflected (ms 1) inbound).1=z at first ⊢
      dsimp [inbound,afterRight] at first ⊢
      norm_num at first
      linarith only [first]
    · generalize (reflected (ms 1) inbound).2=z at second ⊢
      dsimp [inbound,afterRight] at second ⊢
      norm_num at second
      linarith only [second]
  have secondTurn : reflected (ms 0) afterRight=heightTenVelocity x := by
    obtain ⟨first,second⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.left afterRight
    apply Prod.ext
    · generalize (reflected (ms 0) afterRight).1=z at first ⊢
      dsimp [afterRight,heightTenVelocity] at first ⊢
      norm_num at first
      linarith only [first]
    · generalize (reflected (ms 0) afterRight).2=z at second ⊢
      dsimp [afterRight,heightTenVelocity] at second ⊢
      norm_num at second
      linarith only [second]
  unfold shiftedReturnDirection
  rw [show (0-(10*(x+6)/91)*(1-9/10),-(1-9/10))=inbound by
    apply Prod.ext <;> dsimp [inbound] <;> ring]
  rw [firstTurn,secondTurn]

private theorem margin_base_nonneg {a b : ℝ} (h : rightMargin a b) : 0≤a := by
  rcases h with pos | ⟨zero,_⟩
  · exact pos.le
  · exact zero.ge

private theorem strict_margin_base_nonneg {a b : ℝ} (h : strictRightMargin a b) : 0≤a := by
  rcases h with pos | ⟨zero,_⟩
  · exact pos.le
  · exact zero.ge

/-- Across a source band of width 1/25 beyond the direct apex
region, a trap must have a right segment reaching low enough to
intercept the near return or high enough to intercept the far
return. The horizontal spans are arbitrary. -/
theorem opposing_and_near_extents_for_height_ten_band_of_no_fan
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    {x : ℝ} (lo : (37/25:ℝ)≤x) (hi : x≤(38/25:ℝ))
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,9/10)) :
    (min (ms 1).startPoint.2 (ms 1).endPoint.2≤(41/100:ℝ) ∧
      min (ms 2).startPoint.1 (ms 2).endPoint.1<(23/100:ℝ)) ∨
      (613/100:ℝ)≤max (ms 1).startPoint.2 (ms 1).endPoint.2 := by
  have mapped : Layout ms (-(3/5)) (17/10) 1 10 := by
    convert geo using 2
    ring
  have picked := band_clipped_slope hi
  have velocity := height_ten_shifted_direction mapped x
  let w := heightTenVelocity x
  let N := (40*x-33)/455
  have virtual : (2*1-(9/10:ℝ))=11/10 := by norm_num
  have numerator : (1-(9/10:ℝ))*(x-(10*(x+6)/91)*(11/10))=N := by dsimp [N]; ring
  have up : 0<w.2 := by dsimp [w,heightTenVelocity]; linarith only [lo]
  have forward : 0<w.1+(17/10)*w.2 := by dsimp [w,heightTenVelocity]; linarith only [lo]
  have left : (-(3/5:ℝ))*(9/10)<x := by linarith only [lo]
  have right : x<(17/10:ℝ)*(9/10) := by linarith only [hi]
  have nonnegative : 0≤x := by linarith only [lo]
  have nearExtent : max (ms 2).startPoint.1 (ms 2).endPoint.1<(17/10:ℝ) := by
    simpa only [mul_one] using ObtuseApexDeparture.near_right_extent_of_no_fan
      mapped (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      left right disjoint noFan
  obtain ⟨j,P,chosen,nearIff,coverage⟩ := downward_return_coverage_of_no_fan
    mapped (by norm_num) (by norm_num) (by norm_num) nonnegative (by norm_num) (by norm_num)
    right apex
    (by
      simp only [picked,virtual,numerator]
      dsimp [N]
      linarith only [hi])
    (by
      simp only [picked,velocity]
      refine ⟨up,?_⟩
      dsimp [sideValue,heightTenVelocity]
      linarith only [hi]) disjoint noFan
  simp only [picked,velocity,virtual,numerator] at coverage
  have neededRight : downwardTiltWindow (ms 1) (17/10) 1 P N (11/10) w
      (reflected (ms 0) (reflected (ms 1) (1,0))) := by
    rcases coverage with leftTilt | rightTilt | ⟨farIndex,nearMirror⟩
    · obtain ⟨approach,_,_⟩ := leftTilt
      have bound := strict_margin_base_nonneg approach
      dsimp [heightTenVelocity] at bound
      linarith only [bound,lo]
    · exact rightTilt
    · have farHeight : P=10 := by
        rcases chosen with ⟨nearIndex,_⟩ | ⟨_,pEq⟩
        · exact ((by decide : (2:Fin 4)≠3) (nearIndex.symm.trans farIndex)).elim
        · exact pEq
      subst P
      obtain ⟨_,_,upper⟩ := nearMirror
      have bound := margin_base_nonneg upper
      change 0≤max (ms 2).startPoint.1 (ms 2).endPoint.1*w.2-((2*10-1)*w.1-N) at bound
      have nearGap := mul_lt_mul_of_pos_right nearExtent up
      have outside : (17/10)*w.2<19*w.1-N := by
        dsimp [w,heightTenVelocity,N]
        linarith only [lo,hi]
      linarith only [nearGap,outside,bound]
  obtain ⟨_,lower,upper⟩ := neededRight
  rcases chosen with ⟨index,level⟩ | ⟨_,level⟩
  · left
    refine ⟨?_,?_⟩
    swap
    · have covers := nearIff.mp index
      simp only [picked,velocity,virtual,numerator] at covers
      obtain ⟨low,_⟩ := covers
      have lower : min (ms 2).startPoint.1 (ms 2).endPoint.1*w.2≤1*w.1-N :=
        sub_nonneg.mp (margin_base_nonneg low)
      have room : 1*w.1-N<(23/100)*w.2 := by
        dsimp [w,heightTenVelocity,N]
        linarith only [lo]
      exact lt_of_mul_lt_mul_right (lower.trans_lt room) up.le
    · have bound : min (ms 1).startPoint.2 (ms 1).endPoint.2*(w.1+(17/10)*w.2)≤2*P*w.1-N := by
        have base := sub_nonneg.mp (margin_base_nonneg lower)
        simpa only [one_mul] using base
      have threshold : 2*1*w.1-N<(41/100)*(w.1+(17/10)*w.2) := by
        dsimp [w,heightTenVelocity,N]
        linarith only [lo]
      rw [level] at bound
      exact (lt_of_mul_lt_mul_right (bound.trans_lt threshold) forward.le).le
  · right
    have bound : 2*P*w.1-N≤max (ms 1).startPoint.2 (ms 1).endPoint.2*(w.1+(17/10)*w.2) := by
      have base := sub_nonneg.mp (margin_base_nonneg upper)
      simpa only [one_mul] using base
    have threshold : (613/100)*(w.1+(17/10)*w.2)<2*10*w.1-N := by
      dsimp [w,heightTenVelocity,N]
      linarith only [lo]
    rw [level] at bound
    exact (lt_of_mul_lt_mul_right (threshold.trans_le bound) forward.le).le

theorem opposing_extent_for_height_ten_source_band_of_no_fan
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    {x : ℝ} (lo : (37/25:ℝ)≤x) (hi : x≤(38/25:ℝ))
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,9/10)) :
    min (ms 1).startPoint.2 (ms 1).endPoint.2≤(41/100:ℝ) ∨
      (613/100:ℝ)≤max (ms 1).startPoint.2 (ms 1).endPoint.2 := by
  exact (opposing_and_near_extents_for_height_ten_band_of_no_fan
    geo lo hi apex disjoint noFan).imp And.left id

/-- Every source in the stated band has an open escape interval
when the right tilted mirror is strictly inside the two return
heights. No horizontal length or placement is specified. -/
theorem open_fan_for_height_ten_source_band
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    {x : ℝ} (lo : (37/25:ℝ)≤x) (hi : x≤(38/25:ℝ))
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (lower : (41/100:ℝ)<min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (upper : max (ms 1).startPoint.2 (ms 1).endPoint.2<(613/100:ℝ))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,9/10) := by
  by_contra noFan
  exact (opposing_extent_for_height_ten_source_band_of_no_fan geo lo hi apex disjoint noFan).elim
    (not_le_of_gt lower) (not_le_of_gt upper)

#print axioms height_ten_band_beyond_apex_cutoffs
#print axioms opposing_extent_for_height_ten_source_band_of_no_fan
#print axioms open_fan_for_height_ten_source_band

private noncomputable def heightTenRightTurn (x : ℝ) : Point :=
  ((16*x-177)/3094,(75*x+814)/7735)

private theorem height_ten_post_return_direction
    {ms : Fin 4 → Mirror} (geo : Layout ms (-(3/5)) (17/10) 1 10) (x : ℝ) :
    reflected (ms 1) ((heightTenVelocity x).1,-(heightTenVelocity x).2)=
      heightTenRightTurn x := by
  let v := heightTenVelocity x
  change reflected (ms 1) (v.1,-v.2)=_
  obtain ⟨first,second⟩ := ObtuseDirectTipEscape.reflection_coordinates geo.right (v.1,-v.2)
  apply Prod.ext
  · generalize (reflected (ms 1) (v.1,-v.2)).1=z at first ⊢
    dsimp [v,heightTenRightTurn,heightTenVelocity] at first ⊢
    norm_num at first
    linarith only [first]
  · generalize (reflected (ms 1) (v.1,-v.2)).2=z at second ⊢
    dsimp [v,heightTenRightTurn,heightTenVelocity] at second ⊢
    norm_num at second
    linarith only [second]

/-- Uniformly over the source band, a near segment that starts at
or to the right of 0.23 leaves the far mirror responsible for the
sixth contact. A trap's far segment must then reach beyond 8.82. -/
theorem far_extent_for_height_ten_source_band_of_no_fan
    {ms : Fin 4 → Mirror} (geo : Layout ms (-3/5) (17/10) 1 10)
    {x : ℝ} (lo : (37/25:ℝ)≤x) (hi : x≤(38/25:ℝ))
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (nearToRight : (23/100:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (noFan : ¬EscapeFan ms (x,9/10)) :
    (441/50:ℝ)<max (ms 3).startPoint.1 (ms 3).endPoint.1 := by
  have mapped : Layout ms (-(3/5)) (17/10) 1 10 := by
    convert geo using 2
    ring
  have picked := band_clipped_slope hi
  have velocity := height_ten_shifted_direction mapped x
  have postVelocity := height_ten_post_return_direction mapped x
  let v := heightTenVelocity x
  let u := heightTenRightTurn x
  let d := reflected (ms 0) (reflected (ms 1) (1,0))
  let g := reflected (ms 1) (d.1,-d.2)
  let N := (40*x-33)/455
  let V := (11/10:ℝ)
  have virtual : (2*1-(9/10:ℝ))=V := by norm_num [V]
  have numerator : (1-(9/10:ℝ))*(x-(10*(x+6)/91)*V)=N := by dsimp [N,V]; ring
  have up : 0<v.2 := by dsimp [v,heightTenVelocity]; linarith only [lo]
  have turnUp : 0<u.2 := by dsimp [u,heightTenRightTurn]; linarith only [lo]
  have right : x<(17/10:ℝ)*(9/10) := by linarith only [hi]
  have nonnegative : 0≤x := by linarith only [lo]
  have nearOutside : v.1-N<(23/100)*v.2 := by
    dsimp [v,heightTenVelocity,N]
    linarith only [lo]
  have interval := fixed_far_sixth_reflection_of_no_fan mapped
    (by norm_num) (by norm_num) (by norm_num) nonnegative (by norm_num) (by norm_num)
    right apex
    (by
      simp only [picked,virtual,numerator]
      dsimp [N]
      linarith only [hi])
    (by
      simp only [picked,velocity]
      refine ⟨up,?_⟩
      dsimp [sideValue,heightTenVelocity]
      linarith only [hi])
    (by
      simp only [picked,velocity]
      dsimp [heightTenVelocity]
      linarith only [lo])
    (by
      simp only [picked,velocity,virtual,numerator,horizontalCoversOnRight]
      intro cover
      have lower := sub_nonneg.mp (margin_base_nonneg cover.1)
      have threshold := mul_le_mul_of_nonneg_right nearToRight up.le
      change min (ms 2).startPoint.1 (ms 2).endPoint.1*v.2≤1*v.1-N at lower
      linarith only [nearOutside,lower,threshold])
    (by
      simp only [picked,velocity,virtual,numerator]
      dsimp [heightTenVelocity,N]
      linarith only [lo])
    (by
      simp only [picked,velocity,postVelocity]
      refine ⟨turnUp,?_⟩
      dsimp [sideValue,heightTenRightTurn]
      linarith only [lo]) disjoint noFan
  have ratios : ∃ δ>0, ∀ e∈Set.Ioo (0:ℝ) δ,
      0<u.2+e*g.2 ∧
      ((10*(u.1+e*g.1)-(-(20*v.1-N)+e*(-(20*d.1-V))))/(u.2+e*g.2),10)
        ∈(ms 3).reflectingSegment := by
    obtain ⟨δ,δPos,forShift⟩ := interval
    refine ⟨δ,δPos,?_⟩
    intro e span
    obtain ⟨shiftUp,hit,_⟩ := forShift e span
    let w := shiftedReturnDirection ms (1-9/10) (10*(x+6)/91) e
    let W := reflected (ms 1) (w.1,-w.2)
    have wEq : w=(v.1+e*d.1,v.2+e*d.2) := by
      have eq := shiftedReturnDirection_affine ms (1-9/10) (10*(x+6)/91) e
      simpa only [w,velocity,v,d] using eq
    have turnEq : W=(u.1+e*g.1,u.2+e*g.2) := by
      have linear : reflected (ms 1) (v.1+e*d.1,-(v.2+e*d.2))=
          ((reflected (ms 1) (v.1,-v.2)).1+e*g.1,(reflected (ms 1) (v.1,-v.2)).2+e*g.2) := by
        apply Prod.ext <;> dsimp [reflected,dot,g] <;> ring
      unfold W
      rw [wEq,linear,postVelocity]
    simp only [picked,virtual,numerator] at shiftUp hit
    change 0<W.2 at shiftUp
    change ((10*W.1+(2*10*w.1-(N+e*V)))/W.2,10)∈(ms 3).reflectingSegment at hit
    rw [turnEq,wEq] at hit
    have coordinate : 10*(u.1+e*g.1)+(2*10*(v.1+e*d.1)-(N+e*V))=
        10*(u.1+e*g.1)-(-(20*v.1-N)+e*(-(20*d.1-V))) := by ring
    rw [coordinate] at hit
    exact ⟨by simpa only [turnEq] using shiftUp,hit⟩
  have limit := horizontal_limit_of_interior_interval mapped.far turnUp ratios
  have requires := ((ObtuseCornerReduction.horizontal_closed mapped.far _).mp limit).2
  have strictly : (441/50:ℝ)<(10*u.1-(-(20*v.1-N)))/u.2 := by
    apply (lt_div_iff₀ turnUp).mpr
    dsimp [u,heightTenRightTurn,v,heightTenVelocity,N]
    linarith only [lo]
  exact strictly.trans_le requires

#print axioms far_extent_for_height_ten_source_band_of_no_fan

end OMA.S_mo_286155.FixedApex
